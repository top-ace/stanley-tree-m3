"""After lake build, run LEAN_NUM_THREADS=1 lake env python3 scripts/check.py.

Use --replay to run LeanChecker again on every project module, or specify
module names after --replay. No network access or dependency build is needed.
Reports in the source tree are inputs. New outputs go under .lake/check.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess

if not __debug__:
    raise SystemExit("Run without Python optimization flags")
parser = ArgumentParser(description=__doc__)
parser.add_argument("--replay", nargs="*", metavar="MODULE",
                    help="replay listed modules or, without arguments, all modules")
args = parser.parse_args()
os.chdir(Path(__file__).resolve().parents[1])
os.environ["LEAN_NUM_THREADS"] = "1"
out = Path(".lake/check").resolve()
out.mkdir(exist_ok=True)
lib = Path(".lake/build/lib/lean").resolve()
assert (lib / "StanleyM3.olean").is_file(), "Run lake build first"
assert lib in [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep)]
sources = [*sorted(Path("StanleyM3").rglob("*.lean")), Path("StanleyM3.lean")]
files = {".".join(p.with_suffix("").parts): p for p in sources}
allowed = {"propext", "Quot.sound", "Classical.choice"}


def run(*cmd, stdin=None, **extra):
    result = subprocess.run(cmd, input=stdin, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env={**os.environ, **extra})
    if result.returncode:
        print(result.stdout, flush=True)
        result.check_returncode()
    return result.stdout


def digest(b):
    return sha256(b).hexdigest()


@lru_cache(None)
def fingerprint(mod):
    """Same recursive hash format as REPLAY.txt, in source import order."""
    f = files[mod]
    raw = f.read_bytes()
    imports = re.findall(r"^(?:public )?import (StanleyM3\.[\w.]+)", raw.decode(), re.M)
    hashes = [digest(raw)]
    for suffix in (".olean", ".olean.server", ".olean.private"):
        p = lib / f.with_suffix(suffix)
        if suffix == ".olean" or p.is_file():
            hashes.append(digest(p.read_bytes()))
    hashes.extend(fingerprint(n) for n in imports)
    return digest("|".join(hashes).encode())


def receipts():
    fingerprint.cache_clear()
    return [f"OK {n} {fingerprint(n)}" for n in files]


def replay(mod):
    # leanchecker -v treats its argument as a prefix. Replay a prefix module
    # on its own via the same LeanChecker entry point.
    if any(other.startswith(mod + ".") for other in files):
        command = ('import LeanChecker\n#eval show IO Unit from do\n'
                   f'  replayFromImports `{mod}\n  IO.println "replaying {mod}"\n')
        result = run("lean", "-j1", "--stdin", stdin=command)
    else:
        result = run("leanchecker", "-v", mod)
    assert result.strip() == "replaying " + mod, (mod, result)


def parse_axioms(text):
    rows = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'([\w.']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        assert m and m[1] not in rows, line
        rows[m[1]] = frozenset(m[2].split(", ") if m[2] else [])
        assert rows[m[1]] <= allowed, line
    assert rows
    return rows


for f in sources + sorted(p for p in Path(".").glob("*.lean") if p not in sources):
    assert not re.search(r"\b(?:sorry|admit|native_decide|ofReduceBool|sorryAx|axiom)\b", f.read_text()), f
record = [s for s in Path("REPLAY.txt").read_text().splitlines() if s.startswith("OK ")]
assert receipts() == record, "Build or source differs from REPLAY.txt"
print(len(record), "source/artifact and project-import hashes match REPLAY.txt", flush=True)
compared = set()
for row in Path("RECOMPILE.tsv").read_text().splitlines():
    mod, sha, identical, *artifacts = row.split("\t")
    assert mod not in compared and identical == "True", mod
    compared.add(mod)
    source = files[mod]
    assert sha == digest(source.read_bytes()), source
    for suffix, value in zip((".olean", ".olean.server", ".olean.private"), artifacts, strict=True):
        artifact = lib / source.with_suffix(suffix)
        assert (digest(artifact.read_bytes()) if artifact.is_file() else "-") == value, artifact
assert compared == files.keys()
print(len(compared), "sets of isolated recompilation hashes verified", flush=True)

smoke = run("lean", "-j1", "Smoke.lean")
parse_axioms(smoke)
checked = run("lean", "-j1", "VerifyAxioms.lean")
assert checked.encode() == Path("AXIOMS.txt").read_bytes()
named = parse_axioms(checked)
assert list(named) == re.findall(r"^#print axioms (.+)$", Path("VerifyAxioms.lean").read_text(), re.M)
index = {}
for line in Path("THEOREMS.md").read_text().splitlines():
    if line.startswith("## "):
        file = Path(line[3:])
    if not re.match(r"^\| \d+ ", line):
        continue
    _, no, name, axs, _ = (v.strip() for v in line.split("|"))
    name = name.strip("`")
    assert name not in index
    assert frozenset([] if axs == "none" else axs.split(", ")) == named[name]
    index[name] = (file, int(no))
locations = {(p, j) for p in sources for j, line in enumerate(p.read_text().splitlines(), 1)
             if re.match(r"^\s*(?:@\[.*?\]\s+)?(?:(?:theorem|lemma) |(?:(?:local|scoped) )?instance )", line)}
assert list(index) == list(named) and len(index) == len(locations) and set(index.values()) == locations
print(len(named), "indexed declarations, source locations and exact #print axioms output verified", flush=True)

interface = run("lean", "-j1", "-o", str(out / "VerifyInterface.olean"), "VerifyInterface.lean")
iface = parse_axioms(interface)
assert list(iface) == re.findall(r"^#print axioms (.+)$", Path("VerifyInterface.lean").read_text(), re.M)
test = run("leanchecker", "-v", "VerifyInterface",
           LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
assert test.strip() == "replaying VerifyInterface"
type_query = """import Lean
import VerifyInterface
open Lean
run_cmd do
  let env ← getEnv
  let t ← getConstInfo `StanleyM3.InterfaceCheck.among_finite_trees
  let names := t.type.getUsedConstants
  for n in names do
    let some idx := env.getModuleIdxFor? n | throwError "Unresolved symbol {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    if (`StanleyM3).isPrefixOf mod || mod == `VerifyInterface then
      throwError "Local symbol in theorem statement {n} from {mod}"
  IO.println s!"External statement, {names.size} imported constants. No project symbols."
  IO.println s!"{names}"
"""
symbols = run("lean", "-j1", "--stdin", stdin=type_query,
              LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
assert symbols.startswith("External statement, ") and "No project symbols." in symbols
print(symbols.splitlines()[0], flush=True)
(out / "interface.txt").write_text(interface + test + symbols)
print("VerifyInterface passed,", len(iface), "declarations and a separate replay", flush=True)

details = run("lean", "-j1", "AuditEnvironment.lean", STANLEY_AUDIT_DETAILS="1")
(out / "environment.tsv").write_text(details)
counts = {}
deps = {}
axioms = {}
proofs = set()
lines = details.splitlines()
for line in lines[:-1]:
    kind, name, ax, *refs = line.split("\t")
    if kind == "module":
        mod = name
        assert mod not in counts
        counts[mod] = int(ax)
        continue
    assert kind in ("theorem", "decl")
    counts[mod] -= 1
    if kind == "theorem":
        proofs.add(name)
    if name in index:
        assert files[mod] == index[name][0], name
    a = frozenset(ax.split(",") if ax else [])
    assert a <= allowed and a == axioms.setdefault(name, a)
    refs = set(refs) - {""}
    assert refs == deps.setdefault(name, refs)
assert counts.keys() == files.keys() and all(n == 0 for n in counts.values())
assert set().union(*deps.values()) <= deps.keys()
assert all(axioms[n] == a for n, a in named.items())
stats = lines[-1].split("\t")
assert stats[:4] == ["OK", str(len(files)), str(len(lines)-1-len(files)), str(len(deps))]
print(lines[-1], flush=True)
print(len(proofs), "distinct proof names")
for a, k in Counter(axioms.values()).most_common():
    print(k, sorted(a))


def closure(start):
    seen = {"StanleyM3." + start}
    todo = deque(seen)
    while todo:
        for u in deps[todo.popleft()] - seen:
            seen.add(u)
            todo.append(u)
    return seen


def require(root, targets, present=True):
    reachable = closure(root)
    for n in targets.split():
        key = "StanleyM3." + n
        assert key in named and ((key in reachable) == present), (root, key)
    print(root, "reaches", len(reachable), "project names including", len(named.keys() & reachable), "indexed")


require("main_theorem", """NW.ordinaryX_eq_iff_X_eq NW.X_eq_iff_cutU_eq M3.reduce_graphs
Centroid.window M3.Comparison.small_lt M3.Comparison.active M3.Prepared.pass Obstruction.onecut
M3.Pair.terminal Path.first_failure Pairing.pair M3.Pair.repeated Shared.Data.primitive
HFT.theorem_HFT HFT.noncol Gamma.gamma Cross.threeback Many.late Many.Network.reflect_pair
GeoRows.rigid Three.three Disjoint.four_or_more""")
require("Four.four", """Disjoint.Row.long Disjoint.alpharoom Disjoint.budget Disjoint.spaced
Disjoint.local_budget Disjoint.room_four Disjoint.four_or_more Disjoint.geomnext main_theorem""", False)
for n in ("FiveDetails.gamder", "FiveDetails.room", "FiveDetails.extend"):
    require(n, "Gamma.gamma main_theorem", False)
for n in ("Triangle.twohigh", "Centroid.feasible_iff"):
    require(n, """main_theorem M3.Comparison.impossible Gamma.gamma
    Cross.Mixed.impossible Disjoint.Alpha.impossible""", False)
main = closure("main_theorem")
links = re.findall(r"\[`([^`]+)`\]\((StanleyM3/[^)]+\.lean)\)( ●)?", Path("PAPER_MAP.md").read_text())
for short, target, dot in links:
    n = "StanleyM3." + short
    assert index[n][0] == Path(target) and bool(dot) == (n in main), (short, target)
print(len(links), "paper-map links checked against source locations and proof dependencies")
if args.replay is not None:
    selected = args.replay or list(files)
    assert set(selected) <= files.keys() and len(set(selected)) == len(selected)
    with (out / "replayed.txt").open("w") as log:
        for j, n in enumerate(selected, 1):
            replay(n)
            print(f"OK {n} {fingerprint(n)}", file=log, flush=True)
            if j == 1 or j % 25 == 0 or j == len(selected):
                print(f"Replayed {j}/{len(selected)} {n}", flush=True)
    assert receipts() == record
    if not args.replay:
        assert (out / "replayed.txt").read_text().splitlines() == record
print("All requested checks passed.", flush=True)

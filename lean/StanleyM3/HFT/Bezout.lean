module
public import StanleyM3.HFT.Reduction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Eight explicit Bezout identities for the two columns in each row of
the HFT table. Each equality is proved in the polynomial ring itself. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Cert
open Polynomial

abbrev F := ZMod 101
instance prime101 : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem char101 : (101 : F[X]) = 0 := by
  have h : (101 : F) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (C : F →+* F[X]) h

-- Row 1, (), columns 0 and 0.
def left1 : F[X] := 1
def right1 : F[X] := 1
def u1 : F[X] := 0
def v1 : F[X] := 1

theorem bezout1 : u1 * left1 + v1 * right1 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (0) := by unfold u1 left1 v1 right1; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime1 : IsCoprime left1 right1 := ⟨u1,v1,bezout1⟩

-- Row 2, (()), columns 0 and 1.
def left2 : F[X] := 4 + 2 * X
def right2 : F[X] := 2
def u2 : F[X] := 0
def v2 : F[X] := 51

theorem bezout2 : u2 * left2 + v2 * right2 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (1) := by unfold u2 left2 v2 right2; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime2 : IsCoprime left2 right2 := ⟨u2,v2,bezout2⟩

-- Row 3, (()()), columns 0 and 1.
def left3 : F[X] := 57 + 18 * X + 95 * X ^ 2
def right3 : F[X] := 57 + 2 * X
def u3 : F[X] := 86
def v3 : F[X] := 54 + 56 * X

theorem bezout3 : u3 * left3 + v3 * right3 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (79 + 48 * X + 82 * X ^ 2) := by unfold u3 left3 v3 right3; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime3 : IsCoprime left3 right3 := ⟨u3,v3,bezout3⟩

-- Row 4, ((())), columns 0 and 1.
def left4 : F[X] := 99 + 52 * X + 6 * X ^ 2
def right4 : F[X] := 22 + 31 * X
def u4 : F[X] := 48
def v4 : F[X] := 9 + 7 * X

theorem bezout4 : u4 * left4 + v4 * right4 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (49 + 29 * X + 5 * X ^ 2) := by unfold u4 left4 v4 right4; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime4 : IsCoprime left4 right4 := ⟨u4,v4,bezout4⟩

-- Row 5, (()()()), columns 0 and 2.
def left5 : F[X] := 70 + 70 * X + 47 * X ^ 2 + 36 * X ^ 3 + 62 * X ^ 4 + 37 * X ^ 5
def right5 : F[X] := 2 + 90 * X + 62 * X ^ 2 + 36 * X ^ 3 + 44 * X ^ 4
def u5 : F[X] := 22 + 41 * X + 24 * X ^ 2 + 38 * X ^ 3
def v5 : F[X] := 89 + 52 * X + 88 * X ^ 2 + 53 * X ^ 3 + 92 * X ^ 4

theorem bezout5 : u5 * left5 + v5 * right5 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (17 + 124 * X + 158 * X ^ 2 + 213 * X ^ 3 + 226 * X ^ 4 + 228 * X ^ 5 + 157 * X ^ 6 + 88 * X ^ 7 + 54 * X ^ 8) := by unfold u5 left5 v5 right5; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime5 : IsCoprime left5 right5 := ⟨u5,v5,bezout5⟩

-- Row 6, (()(())), columns 0 and 1.
def left6 : F[X] := 79 + 77 * X + 37 * X ^ 2 + 48 * X ^ 3 + 28 * X ^ 4
def right6 : F[X] := 29 + 70 * X ^ 2 + 91 * X ^ 3 + 69 * X ^ 4
def u6 : F[X] := 81 + 100 * X + 43 * X ^ 2 + 27 * X ^ 3
def v6 : F[X] := 58 + 21 * X + 81 * X ^ 2 + 11 * X ^ 3

theorem bezout6 : u6 * left6 + v6 * right6 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (80 + 146 * X + 203 * X ^ 2 + 199 * X ^ 3 + 221 * X ^ 4 + 153 * X ^ 5 + 90 * X ^ 6 + 15 * X ^ 7) := by unfold u6 left6 v6 right6; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime6 : IsCoprime left6 right6 := ⟨u6,v6,bezout6⟩

-- Row 7, ((()())), columns 0 and 1.
def left7 : F[X] := 88 + 69 * X + 59 * X ^ 2 + 98 * X ^ 3 + 77 * X ^ 4
def right7 : F[X] := 66 + 6 * X + 65 * X ^ 2 + 70 * X ^ 3 + 24 * X ^ 4
def u7 : F[X] := 74 + 40 * X + 4 * X ^ 2 + 82 * X ^ 3
def v7 : F[X] := 10 + 36 * X ^ 2 + 82 * X ^ 3

theorem bezout7 : u7 * left7 + v7 * right7 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (71 + 86 * X + 104 * X ^ 2 + 232 * X ^ 3 + 184 * X ^ 4 + 160 * X ^ 5 + 148 * X ^ 6 + 82 * X ^ 7) := by unfold u7 left7 v7 right7; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime7 : IsCoprime left7 right7 := ⟨u7,v7,bezout7⟩

-- Row 8, (((()))), columns 0 and 1.
def left8 : F[X] := 14 + 2 * X + 88 * X ^ 2 + 28 * X ^ 3 + 23 * X ^ 4 + 64 * X ^ 5
def right8 : F[X] := 11 + 82 * X + 17 * X ^ 2 + 88 * X ^ 4
def u8 : F[X] := 38 + 20 * X + 79 * X ^ 2 + 10 * X ^ 3
def v8 : F[X] := 16 + 32 * X + 8 * X ^ 2 + 57 * X ^ 3 + 57 * X ^ 4

theorem bezout8 : u8 * left8 + v8 * right8 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (7 + 20 * X + 74 * X ^ 2 + 49 * X ^ 3 + 151 * X ^ 4 + 143 * X ^ 5 + 50 * X ^ 6 + 102 * X ^ 7 + 56 * X ^ 8) := by unfold u8 left8 v8 right8; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime8 : IsCoprime left8 right8 := ⟨u8,v8,bezout8⟩

end StanleyM3.HFT.Cert

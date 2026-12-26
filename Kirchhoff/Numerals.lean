module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Named proofs for real literals in separate statement modules

All the proofs are by ordinary instance synthesis. Using their names
avoids compiler-generated proof names that depend on the first use of
a numeral in a file.
-/

/-- A named proof for the ordinary numeral two. This keeps the implicit
proof in real and extended-real literals identical across module boundaries. -/
theorem Kirchhoff.numeralTwo : Nat.AtLeastTwo 2 := inferInstance

/-- Named evidence for the coefficient in powers of the spectral frequency. -/
theorem Kirchhoff.numeralFour : Nat.AtLeastTwo 4 := inferInstance

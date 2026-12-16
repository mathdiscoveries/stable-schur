/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Generalized 3-Colour Schur Numbers at `(4, 7)`: Core Definitions

Pure core Lean 4 definitions (no Mathlib) for generalized 3-colour Schur numbers
`S(3; s, t, u)`, Ahmed and Schaal's conjecture (Conjecture 2.1 in the authors' preprint;
Conjecture 2 in Song and Mao) at `(4, 7)`, the explicit Ahmed–Schaal lower-bound colouring
`lowF`, and DIMACS CNF satisfiability statements.
-/

@[expose] public section

namespace SchurT2

/-- The sum of a list of natural numbers. -/
def total (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- Colour `i` of `χ` holds a monochromatic solution of `x_1 + ⋯ + x_(k-1) = x_k` in
`[1, N]`: a list `xs` of `k - 1` summands (repetition allowed) and their sum `total xs`,
all in `[1, N]` and of colour `i`. -/
def HasSolution (χ : Nat → Fin 3) (N : Nat) (i : Fin 3) (k : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k - 1 ∧
    (∀ x, x ∈ xs → 1 ≤ x ∧ x ≤ N ∧ χ x = i) ∧
    1 ≤ total xs ∧ total xs ≤ N ∧ χ (total xs) = i

/-- The equation length for each colour: colour 0 avoids `L(s)`, colour 1 avoids `L(t)`,
and colour 2 avoids `L(u)`. -/
def params (s t u : Nat) (i : Fin 3) : Nat :=
  if i.val = 0 then s else if i.val = 1 then t else u

/-- `χ` is good on `[1, N]` for parameters `k`: no colour `i` holds a monochromatic
solution of `L(k i)`. Values of `χ` outside `[1, N]` play no part. -/
def Good (k : Fin 3 → Nat) (N : Nat) (χ : Nat → Fin 3) : Prop :=
  ∀ i : Fin 3, ¬ HasSolution χ N i (k i)

/-- `S(3; s, t, u) = n`: `n ≥ 1`, `[1, n - 1]` admits a good 3-colouring, and `[1, n]`
admits none. Together with `Restricts`, `n` is the least forcing threshold. -/
def SchurValue (s t u n : Nat) : Prop :=
  1 ≤ n ∧ (∃ χ, Good (params s t u) (n - 1) χ) ∧
    ¬ ∃ χ, Good (params s t u) n χ

/-- Ahmed and Schaal's conjecture (Conjecture 2.1 in the authors' preprint; Conjecture 2 in
Song and Mao) at the pair `(4, 7)`, where `M = 4 * 7 - 7 - 1 = 20`:
`S(3; 4, 7, u) = 20u - 1` for every `u ≥ 7`. -/
def Conjecture47 : Prop :=
  ∀ u : Nat, 7 ≤ u → SchurValue 4 7 u (20 * u - 1)

/-- Monotonicity of good colourings under interval restriction `N ≤ N'`. -/
def Restricts : Prop :=
  ∀ (k : Fin 3 → Nat) (N N' : Nat) (χ : Nat → Fin 3),
    N ≤ N' → Good k N' χ → Good k N χ

/-- Calibration value: with parameters `(3, 3, 2)`, colour 2 is unusable (`x_1 = x_2`),
and the threshold equals the classical 2-colour Schur number `S(2) = 5`. -/
def SmallValue : Prop := SchurValue 3 3 2 5

/-- The 3-colouring assigning `x` the colour `f x mod 3`. -/
def colOf (f : Nat → Nat) (x : Nat) : Fin 3 :=
  ⟨f x % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

/-- Explicit Ahmed–Schaal lower-bound colouring of `[1, 20u - 2]` at `(4, 7)`:
bottom block `[1, 19]` has colour 0 on `{1, 2, 18, 19}` and colour 1 on `[3, 17]`;
middle block `[20, 20u - 21]` has colour 2; top block `[20u - 20, 20u - 2]` repeats the
bottom block pattern. -/
def lowF (u x : Nat) : Nat :=
  if x ≤ 2 then 0 else if x ≤ 17 then 1 else if x ≤ 19 then 0
  else if x < 20 * u - 20 then 2 else if x ≤ 20 * u - 19 then 0
  else if x ≤ 20 * u - 4 then 1 else 0

/-- A CNF formula in DIMACS integer literals: positive `v ≥ 1` is variable `v`,
negative `-v` is its negation. -/
abbrev CNF := List (List Int)

/-- Every literal in every clause is nonzero (valid DIMACS variable reference). -/
def WellFormed (φ : CNF) : Prop :=
  ∀ c, c ∈ φ → ∀ l, l ∈ c → l ≠ 0

/-- There exists a Boolean assignment satisfying at least one literal of every clause. -/
def Satisfiable (φ : CNF) : Prop :=
  ∃ a : Nat → Bool, ∀ c, c ∈ φ → ∃ l, l ∈ c ∧ a l.natAbs = decide (0 < l)

/-- Master reduction statement linking symbolic formula `F` and direct formulas `D u`
(`7 ≤ u < u0`) to `Conjecture47`. -/
def ChainStatement (F : CNF) (D : Nat → CNF) (u0 : Nat) : Prop :=
  WellFormed F ∧ (∀ u, WellFormed (D u)) ∧
    (¬ Satisfiable F → (∀ u, 7 ≤ u → u < u0 → ¬ Satisfiable (D u)) →
      Conjecture47)

/-- Single-cell reduction statement: for `u ≥ 7`, `D` is well-formed and unsatisfiability
of `D` implies `S(3; 4, 7, u) = 20u - 1`. -/
def CellStatement (D : CNF) (u : Nat) : Prop :=
  7 ≤ u ∧ WellFormed D ∧ (¬ Satisfiable D → SchurValue 4 7 u (20 * u - 1))

end SchurT2

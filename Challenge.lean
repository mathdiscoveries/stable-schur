/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge Specification for `SchurT2`

Self-contained pure core Lean 4 statements (zero external dependencies, zero Mathlib
imports; zero `sorry` in `Solution.lean` and library modules outside `Challenge.lean`,
zero `native_decide`, standard axioms only; `Challenge.lean` holds 9 Palomar Comparator
`sorry` specification stubs) for the
generalized 3-colour Schur number family `S(3; 4, 7, u) = 20u - 1` (`u ≥ 7`), corresponding
to Ahmed and Schaal's conjecture (Conjecture 2.1 in the authors' preprint; Conjecture 2 in
Song and Mao) at the pair `(4, 7)`.

The proof splits into:
1. Unconditional explicit Ahmed–Schaal lower-bound 3-colourings of `[1, 20u - 2]` for every
   `u ≥ 7` (`lower_holds`).
2. Unconditional soundness and well-formedness of the direct SAT encoding
   `D(20u - 1; 4, 7, u)` (`encD u`, `dir_model`, `cell_D`) for every `u ≥ 7` and of the
   single fixed symbolic SAT encoding `F(4, 7, 30, 3)` (`encF ()`, `symbolic_tail`) for
   every `u ≥ 31`.
3. Master chain implication (`main`): if `encF ()` and the 24 direct formulas `encD u` for
   `7 ≤ u < 31` are unsatisfiable, then `S(3; 4, 7, u) = 20u - 1` for every `u ≥ 7`.
4. Definition-calibration theorems: interval restriction monotonicity (`restricts`) and the
   classical 2-colour Schur number `S(3; 3, 3, 2) = 5` (`smallValue`).
5. Unconditional satisfiability of two symbolic families: every control formula
   `F_ctl(4, 7, B, J)` (`symClauses 4 7 B J (-2)`, `control_sat`) for `B, J ≥ 1`, and the
   block-colouring range of `F(s, t, B, J)` (`symClauses s t B J (-1)`, `block_sat`) for
   `4 ≤ s ≤ t`, `B, J ≥ 1`, and `B ≤ M - 1` or `J (B - M) ≤ M - 2`, `M = st - t - 1`.

The unsatisfiability of `encF ()` and of `encD 7` through `encD 30` is not proved here. It
enters `main`, `symbolic_tail` and `cell_D` as a hypothesis. The records of the checks made
outside Lean are in `sources/external-checks/`.
-/

@[expose] public section

namespace SchurT2

/-! ### Generalized 3-colour Schur numbers -/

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

/-! ### DIMACS CNF formulas and satisfiability -/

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

/-! ### Symbolic and direct SAT encoders -/

/-- Integers from `lo` to `hi` inclusive in ascending order; empty when `hi < lo`. -/
def irange (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map (fun (k : Nat) => lo + (k : Int))

/-- Natural numbers from `lo` to `hi` inclusive in ascending order; empty when `hi < lo`. -/
def nrange (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).map (fun (k : Nat) => lo + k)

/-- Least constant offset `b` of row `a` in `E(M, B, top)`. -/
def exLo (B : Int) (a : Nat) : Int :=
  if a = 0 then 1 else -B

/-- Greatest constant offset `b` of row `a` in `E(M, B, top)`. -/
def exHi (M : Nat) (B top : Int) (a : Nat) : Int :=
  if a = M then top else B

/-- Zero-based index of the first member of row `a` in `E(M, B, top)`. -/
def exOff (B : Int) (a : Nat) : Int :=
  if a = 0 then 0 else B + ((a : Int) - 1) * (2 * B + 1)

/-- Zero-based index of expression `(a, b)` standing for `a * u + b`. -/
def exIndex (B : Int) (a : Nat) (b : Int) : Int :=
  exOff B a + b - exLo B a

/-- Total number of symbolic expressions in `E(M, B, top)`. -/
def exN (M : Nat) (B top : Int) : Int :=
  exOff B M + top - exLo B M + 1

/-- Ordered triples `(e, f, g)` of expression indices where `e + f - (0, shift) = g`. -/
def exPairs (M : Nat) (B top shift : Int) : List (Int × Int × Int) :=
  (List.range (M + 1)).flatMap fun a1 =>
    (List.range (M + 1 - a1)).flatMap fun a2 =>
      (irange (exLo B a1) (exHi M B top a1)).flatMap fun b1 =>
        (irange (max (exLo B a2) (exLo B (a1 + a2) + shift - b1))
            (min (exHi M B top a2) (exHi M B top (a1 + a2) + shift - b1))).map
          fun b2 =>
            (exOff B a1 + b1 - exLo B a1, exOff B a2 + b2 - exLo B a2,
              exOff B (a1 + a2) + b1 + b2 - shift - exLo B (a1 + a2))

/-- Colour variable of symbolic member `e` and colour `i ∈ {1, 2, 3}`. -/
def symCol (e i : Int) : Int := 3 * e + i

/-- First auxiliary variable index of reachability family `R_1`. -/
def symR1 (n : Int) : Int := 3 * n + 1

/-- First auxiliary variable index of reachability family `R_2`. -/
def symR2 (s : Nat) (n : Int) : Int := symR1 n + ((s : Int) - 1) * n

/-- First auxiliary variable index of shifted-sum families `P_c`. -/
def symPB (s t : Nat) (n : Int) : Int := symR2 s n + ((t : Int) - 1) * n

/-- Auxiliary variable `R_i[j][e]` for colour `i ∈ {1, 2}`. -/
def symR (s : Nat) (n i j e : Int) : Int :=
  (if i = 1 then symR1 n else symR2 s n) + (j - 1) * n + e

/-- Auxiliary variable `P_c[j][e]` for constant `c` and depth `j`. -/
def symP (s t J : Nat) (n c j e : Int) : Int :=
  symPB s t n + ((c - 1) * ((J : Int) + 1) + j) * n + e

/-- K1 clauses: every symbolic member receives exactly one of the three colours. -/
def symK1 (n : Int) : CNF :=
  (irange 0 (n - 1)).flatMap fun e =>
    [[symCol e 1, symCol e 2, symCol e 3], [-symCol e 1, -symCol e 2],
      [-symCol e 1, -symCol e 3], [-symCol e 2, -symCol e 3]]

/-- K2–K4 clauses for colour `i` avoiding `L(k)`. -/
def symKR (s : Nat) (n : Int) (pr : List (Int × Int × Int)) (i : Int)
    (k : Nat) : CNF :=
  (irange 0 (n - 1)).map (fun e => [-symCol e i, symR s n i 1 e]) ++
    (nrange 2 (k - 1)).flatMap (fun (j : Nat) =>
      pr.map fun (e, f, g) =>
        [-symR s n i ((j : Int) - 1) e, -symCol f i, symR s n i j g]) ++
    (irange 0 (n - 1)).map (fun e =>
      [-symR s n i ((k : Int) - 1) e, -symCol e i])

/-- K5–K7 clauses for colour 3 shifted-sum tracking at constant `c`. -/
def symKP (s t J M : Nat) (B top n : Int) (c : Nat) : CNF :=
  [[-symCol (exIndex B 0 c) 3,
      symP s t J n c 0 (exIndex B c (-(c : Int)))]] ++
    (nrange 1 J).flatMap (fun (j : Nat) =>
      (exPairs M B top c).map fun (x, y, z) =>
        [-symP s t J n c ((j : Int) - 1) x, -symCol y 3,
          symP s t J n c j z]) ++
    (nrange 0 J).flatMap (fun (j : Nat) =>
      (irange 0 (n - 1)).map fun x => [-symP s t J n c j x, -symCol x 3])

/-- Complete symbolic CNF formula `F(s, t, B, J)` with top row cutoff `top`. -/
def symClauses (s t B J : Nat) (top : Int) : CNF :=
  symK1 (exN (s * t - t - 1) B top) ++
    symKR s (exN (s * t - t - 1) B top) (exPairs (s * t - t - 1) B top 0)
      1 s ++
    symKR s (exN (s * t - t - 1) B top) (exPairs (s * t - t - 1) B top 0)
      2 t ++
    (nrange 1 (min B (s * t - t - 1))).flatMap (fun (c : Nat) =>
      symKP s t J (s * t - t - 1) B top (exN (s * t - t - 1) B top) c)

/-- Colour variable of integer `x` and colour `i ∈ {1, 2, 3}` in direct encoding `D`. -/
def dirCol (x i : Int) : Int := 3 * (x - 1) + i

/-- First auxiliary variable index of reachability family `R_i` in direct encoding `D`. -/
def dirBase (N : Nat) (ks : List Nat) (i : Nat) : Int :=
  3 * (N : Int) + 1 +
    ((ks.take (i - 1)).map
      (fun (k : Nat) => ((k : Int) - 1) * (N : Int))).foldl (· + ·) 0

/-- Auxiliary variable `R_i[j][x]` in direct encoding `D`. -/
def dirR (N : Nat) (ks : List Nat) (i : Nat) (j x : Int) : Int :=
  dirBase N ks i + (j - 1) * (N : Int) + x - 1

/-- Direct encoding reachability and forbidding clauses for colour `i` avoiding `L(k)`. -/
def dirKR (N : Nat) (ks : List Nat) (i k : Nat) : CNF :=
  (nrange 1 N).map (fun (x : Nat) => [-dirCol x i, dirR N ks i 1 x]) ++
    (nrange 2 (k - 1)).flatMap (fun (j : Nat) =>
      (nrange 1 N).flatMap fun (y : Nat) =>
        (nrange 1 (N - y)).map fun (a : Nat) =>
          [-dirR N ks i ((j : Int) - 1) y, -dirCol a i,
            dirR N ks i j ((y : Int) + a)]) ++
    (nrange 1 N).map (fun (x : Nat) =>
      [-dirR N ks i ((k : Int) - 1) x, -dirCol x i])

/-- Complete direct CNF formula `D(N; k_1, k_2, k_3)`. -/
def dirClauses (N : Nat) (ks : List Nat) : CNF :=
  (nrange 1 N).flatMap (fun (x : Nat) =>
    [[dirCol x 1, dirCol x 2, dirCol x 3], [-dirCol x 1, -dirCol x 2],
      [-dirCol x 1, -dirCol x 3], [-dirCol x 2, -dirCol x 3]]) ++
    (nrange 1 ks.length).flatMap (fun (i : Nat) =>
      dirKR N ks i (ks.getD (i - 1) 0))

/-- Symbolic formula `F(4, 7, 30, 3)` thunked by `Unit` to avoid eager evaluation on import. -/
def encF (_ : Unit) : CNF := symClauses 4 7 30 3 (-1)

/-- Direct formula `D(20u - 1; 4, 7, u)` for a given `u`. -/
def encD (u : Nat) : CNF := dirClauses (20 * u - 1) [4, 7, u]

/-! ### Compared theorems -/

/-- Master chain theorem: `encF ()` and every `encD u` are well-formed, and unsatisfiability
of `encF ()` together with `encD u` for `7 ≤ u < 31` implies `S(3; 4, 7, u) = 20u - 1`
for every `u ≥ 7`. -/
theorem main : ChainStatement (encF ()) encD 31 := by
  sorry

/-- Symbolic tail theorem: for every `U ≥ 31`, `encF ()` is well-formed and unsatisfiability
of `encF ()` implies `S(3; 4, 7, U) = 20U - 1`. -/
theorem symbolic_tail (U : Nat) (hU : 31 ≤ U) :
    WellFormed (encF ()) ∧ (¬ Satisfiable (encF ()) → SchurValue 4 7 U (20 * U - 1)) := by
  sorry

/-- Universal cell reduction: for every `u ≥ 7`, `encD u` is well-formed and unsatisfiability
of `encD u` implies `S(3; 4, 7, u) = 20u - 1`. -/
theorem cell_D (u : Nat) (hu : 7 ≤ u) : CellStatement (encD u) u := by
  sorry

/-- Unconditional Ahmed–Schaal lower bound: for every `u ≥ 7`, the explicit Ahmed–Schaal colouring
`colOf (lowF u)` of `[1, 20u - 2]` avoids solutions of `L(4)`, `L(7)`, `L(u)` in colours `0`, `1`, `2`, respectively. -/
theorem lower_holds (u : Nat) (hu : 7 ≤ u) :
    Good (params 4 7 u) (20 * u - 2) (colOf (lowF u)) := by
  sorry

/-- Unconditional direct SAT soundness: for every `N` and `u ≥ 2`, any good 3-colouring of
`[1, N]` for `(4, 7, u)` induces a satisfying assignment of `dirClauses N [4, 7, u]`. -/
theorem dir_model (N u : Nat) (hu : 2 ≤ u) (χ : Nat → Fin 3)
    (hg : Good (params 4 7 u) N χ) :
    Satisfiable (dirClauses N [4, 7, u]) := by
  sorry

/-- Interval restriction monotonicity: a good colouring of `[1, N']` restricts to `[1, N]`
whenever `N ≤ N'`. -/
theorem restricts : Restricts := by
  sorry

/-- Calibration theorem: `S(3; 3, 3, 2) = 5` (classical 2-colour Schur number `S(2) = 5`). -/
theorem smallValue : SmallValue := by
  sorry

/-- Control satisfiability: for all `B ≥ 1` and `J ≥ 1`, the control formula
`F_ctl(4, 7, B, J)` over the lattice `E(20, B, -2)` is satisfiable, so an encoder or solver
reporting it unsatisfiable is faulty. -/
theorem control_sat (B J : Nat) (hB : 1 ≤ B) (hJ : 1 ≤ J) :
    Satisfiable (symClauses 4 7 B J (-2)) := by
  sorry

/-- Block-colouring satisfiability: for `4 ≤ s ≤ t`, `B ≥ 1`, `J ≥ 1`, and
`M = s * t - t - 1`, the symbolic formula `F(s, t, B, J)` over `E(M, B, -1)` is satisfiable
whenever `B ≤ M - 1` or `J * (B - M) ≤ M - 2` (integer arithmetic). -/
theorem block_sat (s t B J : Nat) (hs : 4 ≤ s) (hst : s ≤ t) (hB : 1 ≤ B) (hJ : 1 ≤ J)
    (hr : (B : Int) ≤ ((s * t - t - 1 : Nat) : Int) - 1 ∨
      (J : Int) * ((B : Int) - ((s * t - t - 1 : Nat) : Int)) ≤
        ((s * t - t - 1 : Nat) : Int) - 2) :
    Satisfiable (symClauses s t B J (-1)) := by
  sorry

end SchurT2

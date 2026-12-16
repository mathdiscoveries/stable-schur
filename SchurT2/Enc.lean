/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Statement

/-!
# Symbolic and Direct SAT Encoders for `S(3; 4, 7, u)`

Pure core Lean 4 definitions of the symbolic formula `F(4, 7, 30, 3)` (`encF ()`) and the
direct formulas `D(20u - 1; 4, 7, u)` (`encD u`). Nothing in this file says that any of them is
unsatisfiable. The records of the checks made outside Lean are in `sources/external-checks/`.
-/

@[expose] public section

namespace SchurT2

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

end SchurT2

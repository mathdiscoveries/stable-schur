/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Enc
public import SchurT2.Lower

/-!
# Direct SAT Encoding Soundness for `S(3; 4, 7, u)`

Pure core Lean 4 proof that for every `N` and `u ≥ 2`, any good 3-colouring of `[1, N]` for
parameters `(4, 7, u)` induces a satisfying assignment of `dirClauses N [4, 7, u]`.
Consequently, unsatisfiability of `encD u` implies `S(3; 4, 7, u) = 20u - 1` for every
`u ≥ 7`.
-/

@[expose] public section

namespace SchurT2

/-! ## Sums of members of one colour -/

/-- `x` is the sum of `j` members of `[1, N]` of colour `c`, with repetition allowed. -/
def SumOf (χ : Nat → Fin 3) (N c j x : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = j ∧
    (∀ y, y ∈ xs → 1 ≤ y ∧ y ≤ N ∧ (χ y).val = c) ∧ total xs = x

theorem sumOf_one (χ : Nat → Fin 3) (N c x : Nat) (h1 : 1 ≤ x)
    (hN : x ≤ N) (hc : (χ x).val = c) : SumOf χ N c 1 x := by
  refine ⟨[x], rfl, ?_, ?_⟩
  · intro y hy
    have e : y = x := by simpa using hy
    subst e
    exact ⟨h1, hN, hc⟩
  · rw [total_cons, total_nil, Nat.add_zero]

theorem sumOf_step (χ : Nat → Fin 3) (N c j y a : Nat)
    (h : SumOf χ N c j y) (h1 : 1 ≤ a) (hN : a ≤ N)
    (hc : (χ a).val = c) : SumOf χ N c (j + 1) (y + a) := by
  obtain ⟨xs, hl, hm, ht⟩ := h
  refine ⟨a :: xs, by simp [hl], ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with e | hz'
    · subst e
      exact ⟨h1, hN, hc⟩
    · exact hm z hz'
  · rw [total_cons, ht]
    omega

/-- In a good colouring no member of colour `c` is a sum of `k c - 1` members of colour `c`. -/
theorem sumOf_good (χ : Nat → Fin 3) (N : Nat) (k : Fin 3 → Nat)
    (hg : Good k N χ) (c : Fin 3) (x : Nat)
    (h : SumOf χ N c.val (k c - 1) x) (h1 : 1 ≤ x) (hN : x ≤ N)
    (hc : (χ x).val = c.val) : False := by
  obtain ⟨xs, hl, hm, ht⟩ := h
  apply hg c
  refine ⟨xs, hl, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, b, d⟩ := hm y hy
    exact ⟨a, b, Fin.ext d⟩
  · rw [ht]
    exact h1
  · rw [ht]
    exact hN
  · rw [ht]
    exact Fin.ext hc

/-! ## Clauses held by a predicate on variable indices -/

/-- Clause `c` contains a literal consistent with truth predicate `T`. -/
def Holds (T : Nat → Prop) (c : List Int) : Prop :=
  ∃ l, l ∈ c ∧ ((0 < l ∧ T l.natAbs) ∨ (l < 0 ∧ ¬ T l.natAbs))

theorem holds_pos (T : Nat → Prop) (z : Int) (rest : List Int)
    (hz : 0 < z) (h : T z.natAbs) : Holds T (z :: rest) :=
  ⟨z, by simp, Or.inl ⟨hz, h⟩⟩

theorem holds_neg (T : Nat → Prop) (z : Int) (rest : List Int)
    (hz : 0 < z) (h : ¬ T z.natAbs) : Holds T (-z :: rest) := by
  refine ⟨-z, by simp, Or.inr ⟨by omega, ?_⟩⟩
  rw [Int.natAbs_neg]
  exact h

theorem holds_tail (T : Nat → Prop) (l : Int) (rest : List Int)
    (h : Holds T rest) : Holds T (l :: rest) := by
  obtain ⟨m, hm, hv⟩ := h
  exact ⟨m, List.mem_cons_of_mem l hm, hv⟩

/-- A formula whose every clause is held by `T` is satisfiable. -/
theorem sat_of_holds (φ : CNF) (T : Nat → Prop)
    (h : ∀ c, c ∈ φ → Holds T c) : Satisfiable φ := by
  refine ⟨fun v => @decide (T v) (Classical.propDecidable _), ?_⟩
  intro c hc
  obtain ⟨l, hl, hv⟩ := h c hc
  refine ⟨l, hl, ?_⟩
  rcases hv with ⟨hp, ht⟩ | ⟨hn, ht⟩
  · simp [hp, ht]
  · have hp : ¬ (0 < l) := by omega
    simp [hp, ht]

theorem mem_nrange (lo hi x : Nat) :
    x ∈ nrange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold nrange
  rw [List.mem_map]
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := h
    rw [List.mem_range] at hk
    omega
  · intro h
    exact ⟨x - lo, by rw [List.mem_range]; omega, by omega⟩

/-! ## Clauses of the direct formula -/

/-- K1: each member receives exactly one colour. -/
theorem k1_holds (T : Nat → Prop) (χ : Nat → Fin 3) (N : Nat)
    (h1 : ∀ x : Nat, 1 ≤ x → x ≤ N → 0 < dirCol x 1 ∧
      (T (dirCol x 1).natAbs ↔ (χ x).val = 0))
    (h2 : ∀ x : Nat, 1 ≤ x → x ≤ N → 0 < dirCol x 2 ∧
      (T (dirCol x 2).natAbs ↔ (χ x).val = 1))
    (h3 : ∀ x : Nat, 1 ≤ x → x ≤ N → 0 < dirCol x 3 ∧
      (T (dirCol x 3).natAbs ↔ (χ x).val = 2)) :
    ∀ c, c ∈ (nrange 1 N).flatMap (fun (x : Nat) =>
      [[dirCol x 1, dirCol x 2, dirCol x 3], [-dirCol x 1, -dirCol x 2],
        [-dirCol x 1, -dirCol x 3], [-dirCol x 2, -dirCol x 3]]) →
      Holds T c := by
  intro c hc
  rw [List.mem_flatMap] at hc
  obtain ⟨x, hx, hc⟩ := hc
  rw [mem_nrange] at hx
  obtain ⟨p1, t1⟩ := h1 x hx.1 hx.2
  obtain ⟨p2, t2⟩ := h2 x hx.1 hx.2
  obtain ⟨p3, t3⟩ := h3 x hx.1 hx.2
  have hv := (χ x).isLt
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with e | e | e | e
  · subst e
    by_cases a : (χ x).val = 0
    · exact holds_pos T _ _ p1 (t1.mpr a)
    · by_cases b : (χ x).val = 1
      · exact holds_tail T _ _ (holds_pos T _ _ p2 (t2.mpr b))
      · exact holds_tail T _ _ (holds_tail T _ _
          (holds_pos T _ _ p3 (t3.mpr (by omega))))
  · subst e
    by_cases a : (χ x).val = 0
    · exact holds_tail T _ _ (holds_neg T _ _ p2 (fun ht => by
        have := t2.mp ht
        omega))
    · exact holds_neg T _ _ p1 (fun ht => a (t1.mp ht))
  · subst e
    by_cases a : (χ x).val = 0
    · exact holds_tail T _ _ (holds_neg T _ _ p3 (fun ht => by
        have := t3.mp ht
        omega))
    · exact holds_neg T _ _ p1 (fun ht => a (t1.mp ht))
  · subst e
    by_cases a : (χ x).val = 1
    · exact holds_tail T _ _ (holds_neg T _ _ p3 (fun ht => by
        have := t3.mp ht
        omega))
    · exact holds_neg T _ _ p2 (fun ht => a (t2.mp ht))

/-- Reachability and forbidding clauses for one colour (`i` 1-based, `cn` in `Fin 3`,
avoiding `L(k)`). -/
theorem kr_holds (T : Nat → Prop) (χ : Nat → Fin 3) (N : Nat)
    (ks : List Nat) (i k cn : Nat) (hk : 2 ≤ k)
    (hc : ∀ x : Nat, 1 ≤ x → x ≤ N → 0 < dirCol x i ∧
      (T (dirCol x i).natAbs ↔ (χ x).val = cn))
    (hr : ∀ j x : Nat, 1 ≤ j → j ≤ k - 1 → 1 ≤ x → x ≤ N →
      0 < dirR N ks i j x ∧
        (T (dirR N ks i j x).natAbs ↔ SumOf χ N cn j x))
    (hg : ∀ x : Nat, 1 ≤ x → x ≤ N → SumOf χ N cn (k - 1) x →
      (χ x).val = cn → False) :
    ∀ c, c ∈ dirKR N ks i k → Holds T c := by
  intro c hm
  unfold dirKR at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_map] at h
    obtain ⟨x, hx, e⟩ := h
    subst e
    rw [mem_nrange] at hx
    obtain ⟨hcp, hcT⟩ := hc x hx.1 hx.2
    obtain ⟨hrp, hrT⟩ := hr 1 x (Nat.le_refl 1) (by omega) hx.1 hx.2
    by_cases hx' : (χ x).val = cn
    · exact holds_tail T _ _ (holds_pos T _ _ hrp
        (hrT.mpr (sumOf_one χ N cn x hx.1 hx.2 hx')))
    · exact holds_neg T _ _ hcp (fun ht => hx' (hcT.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨y, hy, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨a, ha, e⟩ := h
    subst e
    rw [mem_nrange] at hj hy ha
    show Holds T [_, _, _]
    have e1 : ((j : Int) - 1) = ((j - 1 : Nat) : Int) := by omega
    have e2 : ((y : Int) + (a : Int)) = ((y + a : Nat) : Int) := by omega
    rw [e1, e2]
    obtain ⟨hp1, hT1⟩ := hr (j - 1) y (by omega) (by omega) hy.1 hy.2
    obtain ⟨hcp, hcT⟩ := hc a ha.1 (by omega)
    obtain ⟨hp2, hT2⟩ := hr j (y + a) (by omega) hj.2 (by omega) (by omega)
    by_cases s1 : SumOf χ N cn (j - 1) y
    · by_cases s2 : (χ a).val = cn
      · have s3 := sumOf_step χ N cn (j - 1) y a s1 ha.1 (by omega) s2
        have e3 : j - 1 + 1 = j := by omega
        rw [e3] at s3
        exact holds_tail T _ _ (holds_tail T _ _
          (holds_pos T _ _ hp2 (hT2.mpr s3)))
      · exact holds_tail T _ _
          (holds_neg T _ _ hcp (fun ht => s2 (hcT.mp ht)))
    · exact holds_neg T _ _ hp1 (fun ht => s1 (hT1.mp ht))
  · rw [List.mem_map] at h
    obtain ⟨x, hx, e⟩ := h
    subst e
    rw [mem_nrange] at hx
    show Holds T [_, _]
    have e1 : ((k : Int) - 1) = ((k - 1 : Nat) : Int) := by omega
    rw [e1]
    obtain ⟨hp, hT⟩ := hr (k - 1) x (by omega) (Nat.le_refl _) hx.1 hx.2
    obtain ⟨hcp, hcT⟩ := hc x hx.1 hx.2
    by_cases s1 : SumOf χ N cn (k - 1) x
    · exact holds_tail T _ _ (holds_neg T _ _ hcp
        (fun ht => hg x hx.1 hx.2 s1 (hcT.mp ht)))
    · exact holds_neg T _ _ hp (fun ht => s1 (hT.mp ht))

/-! ## Truth assignment by variable number -/

/-- Truth predicate on variable indices of `dirClauses N [4, 7, u]` induced by `χ`. -/
def dirTrue (χ : Nat → Fin 3) (N v : Nat) : Prop :=
  if v ≤ 3 * N then (χ ((v - 1) / 3 + 1)).val = (v - 1) % 3
  else if v ≤ 6 * N then
    SumOf χ N 0 ((v - 3 * N - 1) / N + 1) ((v - 3 * N - 1) % N + 1)
  else if v ≤ 12 * N then
    SumOf χ N 1 ((v - 6 * N - 1) / N + 1) ((v - 6 * N - 1) % N + 1)
  else
    SumOf χ N 2 ((v - 12 * N - 1) / N + 1) ((v - 12 * N - 1) % N + 1)

theorem col_true (χ : Nat → Fin 3) (N x i : Nat) (hx1 : 1 ≤ x)
    (hxN : x ≤ N) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    0 < dirCol x i ∧
      (dirTrue χ N (dirCol x i).natAbs ↔ (χ x).val = i - 1) := by
  have hv : (dirCol x i).natAbs = 3 * (x - 1) + i := by
    unfold dirCol
    omega
  refine ⟨by unfold dirCol; omega, ?_⟩
  rw [hv]
  unfold dirTrue
  rw [ite_eq_left (by omega)]
  have e1 : (3 * (x - 1) + i - 1) / 3 + 1 = x := by omega
  have e2 : (3 * (x - 1) + i - 1) % 3 = i - 1 := by omega
  rw [e1, e2]

theorem row_div (N r x : Nat) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    (r * N + (x - 1)) / N = r ∧ (r * N + (x - 1)) % N = x - 1 := by
  have hN : 0 < N := by omega
  have hlt : x - 1 < N := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlt,
      Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem fam_row (N base v r x : Nat) (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hv : v = base + 1 + r * N + (x - 1)) :
    (v - base - 1) / N + 1 = r + 1 ∧ (v - base - 1) % N + 1 = x := by
  have e : v - base - 1 = r * N + (x - 1) := by omega
  obtain ⟨h1, h2⟩ := row_div N r x hx1 hxN
  rw [e, h1, h2]
  exact ⟨rfl, by omega⟩

theorem cast_row (j N : Nat) (hj : 1 ≤ j) :
    ((j : Int) - 1) * (N : Int) = (((j - 1) * N : Nat) : Int) := by
  rw [Int.natCast_mul]
  congr 1
  omega

theorem dirR_one (N u j x : Nat) (hj : 1 ≤ j) (hx : 1 ≤ x) :
    dirR N [4, 7, u] 1 j x =
      ((3 * N + 1 + (j - 1) * N + (x - 1) : Nat) : Int) := by
  have hb : dirBase N [4, 7, u] 1 = 3 * (N : Int) + 1 := by
    simp [dirBase]
  unfold dirR
  rw [hb, cast_row j N hj]
  omega

theorem dirR_two (N u j x : Nat) (hj : 1 ≤ j) (hx : 1 ≤ x) :
    dirR N [4, 7, u] 2 j x =
      ((6 * N + 1 + (j - 1) * N + (x - 1) : Nat) : Int) := by
  have hb : dirBase N [4, 7, u] 2 = 6 * (N : Int) + 1 := by
    simp [dirBase] <;> omega
  unfold dirR
  rw [hb, cast_row j N hj]
  omega

theorem dirR_three (N u j x : Nat) (hj : 1 ≤ j) (hx : 1 ≤ x) :
    dirR N [4, 7, u] 3 j x =
      ((12 * N + 1 + (j - 1) * N + (x - 1) : Nat) : Int) := by
  have hb : dirBase N [4, 7, u] 3 = 12 * (N : Int) + 1 := by
    simp [dirBase] <;> omega
  unfold dirR
  rw [hb, cast_row j N hj]
  omega

theorem r_one_true (χ : Nat → Fin 3) (N u j x : Nat) (hj1 : 1 ≤ j)
    (hj : j ≤ 3) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    0 < dirR N [4, 7, u] 1 j x ∧
      (dirTrue χ N (dirR N [4, 7, u] 1 j x).natAbs ↔
        SumOf χ N 0 j x) := by
  have hv := dirR_one N u j x hj1 hx1
  have hb : (j - 1) * N ≤ 2 * N := Nat.mul_le_mul_right N (by omega)
  refine ⟨by rw [hv]; omega, ?_⟩
  rw [hv, Int.natAbs_natCast]
  unfold dirTrue
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨h1, h2⟩ := fam_row N (3 * N) _ (j - 1) x hx1 hxN rfl
  rw [h1, h2]
  have e : j - 1 + 1 = j := by omega
  rw [e]

theorem r_two_true (χ : Nat → Fin 3) (N u j x : Nat) (hj1 : 1 ≤ j)
    (hj : j ≤ 6) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    0 < dirR N [4, 7, u] 2 j x ∧
      (dirTrue χ N (dirR N [4, 7, u] 2 j x).natAbs ↔
        SumOf χ N 1 j x) := by
  have hv := dirR_two N u j x hj1 hx1
  have hb : (j - 1) * N ≤ 5 * N := Nat.mul_le_mul_right N (by omega)
  refine ⟨by rw [hv]; omega, ?_⟩
  rw [hv, Int.natAbs_natCast]
  unfold dirTrue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨h1, h2⟩ := fam_row N (6 * N) _ (j - 1) x hx1 hxN rfl
  rw [h1, h2]
  have e : j - 1 + 1 = j := by omega
  rw [e]

theorem r_three_true (χ : Nat → Fin 3) (N u j x : Nat) (hj1 : 1 ≤ j)
    (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    0 < dirR N [4, 7, u] 3 j x ∧
      (dirTrue χ N (dirR N [4, 7, u] 3 j x).natAbs ↔
        SumOf χ N 2 j x) := by
  have hv := dirR_three N u j x hj1 hx1
  refine ⟨by rw [hv]; omega, ?_⟩
  rw [hv, Int.natAbs_natCast]
  unfold dirTrue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨h1, h2⟩ := fam_row N (12 * N) _ (j - 1) x hx1 hxN rfl
  rw [h1, h2]
  have e : j - 1 + 1 = j := by omega
  rw [e]

/-! ## Direct formula soundness -/

/-- Unconditional direct SAT soundness: for every `N` and `u ≥ 2`, any good 3-colouring of
`[1, N]` for `(4, 7, u)` induces a satisfying assignment of `dirClauses N [4, 7, u]`. -/
theorem dir_model (N u : Nat) (hu : 2 ≤ u) (χ : Nat → Fin 3)
    (hg : Good (params 4 7 u) N χ) :
    Satisfiable (dirClauses N [4, 7, u]) := by
  apply sat_of_holds _ (dirTrue χ N)
  intro c hc
  unfold dirClauses at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · exact k1_holds (dirTrue χ N) χ N
      (fun x a b => col_true χ N x 1 a b (by omega) (by omega))
      (fun x a b => col_true χ N x 2 a b (by omega) (by omega))
      (fun x a b => col_true χ N x 3 a b (by omega) (by omega)) c hc
  · have e : nrange 1 ([4, 7, u] : List Nat).length = [1, 2, 3] := rfl
    rw [e] at hc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hc
    rcases hc with hc | hc | hc
    · exact kr_holds (dirTrue χ N) χ N [4, 7, u] 1 4 0 (by omega)
        (fun x a b => col_true χ N x 1 a b (by omega) (by omega))
        (fun j x a b d e => r_one_true χ N u j x a b d e)
        (fun x a b s hx =>
          sumOf_good χ N (params 4 7 u) hg 0 x s a b hx) c hc
    · exact kr_holds (dirTrue χ N) χ N [4, 7, u] 2 7 1 (by omega)
        (fun x a b => col_true χ N x 2 a b (by omega) (by omega))
        (fun j x a b d e => r_two_true χ N u j x a b d e)
        (fun x a b s hx =>
          sumOf_good χ N (params 4 7 u) hg 1 x s a b hx) c hc
    · exact kr_holds (dirTrue χ N) χ N [4, 7, u] 3 u 2 hu
        (fun x a b => col_true χ N x 3 a b (by omega) (by omega))
        (fun j x a _ d e => r_three_true χ N u j x a d e)
        (fun x a b s hx =>
          sumOf_good χ N (params 4 7 u) hg 2 x s a b hx) c hc

/-- A good colouring of `[1, 20u - 1]` satisfies `encD u`. -/
theorem model_of_good_D (u : Nat) (hu : 2 ≤ u) (χ : Nat → Fin 3)
    (hg : Good (params 4 7 u) (20 * u - 1) χ) : Satisfiable (encD u) :=
  dir_model (20 * u - 1) u hu χ hg

/-- If `encD u` is unsatisfiable, `[1, 20u - 1]` has no good colouring. -/
theorem none_of_unsat_D (u : Nat) (hu : 2 ≤ u)
    (h : ¬ Satisfiable (encD u)) :
    ¬ ∃ χ, Good (params 4 7 u) (20 * u - 1) χ :=
  fun ⟨χ, hg⟩ => h (model_of_good_D u hu χ hg)

/-- For `u ≥ 7`, unsatisfiability of `encD u` implies `S(3; 4, 7, u) = 20u - 1`. -/
theorem value_of_unsat_D (u : Nat) (hu : 7 ≤ u)
    (h : ¬ Satisfiable (encD u)) : SchurValue 4 7 u (20 * u - 1) :=
  schurValue_of_none u hu (none_of_unsat_D u (by omega) h)

end SchurT2

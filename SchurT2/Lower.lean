/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Statement

/-!
# Generalized 3-Colour Schur Numbers at `(4, 7)`: Lower Bound and Calibration

Pure core Lean 4 proofs of:
- `restricts_holds : Restricts` (interval restriction monotonicity);
- `smallValue_holds : SmallValue` (`S(3; 3, 3, 2) = 5`, classical 2-colour Schur number);
- `lower_holds`: for every `u ≥ 7`, the explicit Ahmed–Schaal colouring `colOf (lowF u)`
  of `[1, 20u - 2]` avoids solutions of `L(4)`, `L(7)`, `L(u)` in colours `0`, `1`, `2`, respectively;
- `schurValue_of_none` and `conjecture_of_none`: lifting non-existence of good colourings
  on `[1, 20u - 1]` to exact Schur values.
-/

@[expose] public section

namespace SchurT2

/-! ## Sums of lists -/

theorem foldl_add (xs : List Nat) (acc : Nat) :
    List.foldl (· + ·) acc xs = acc + List.foldl (· + ·) 0 xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + x), ih (0 + x)]
    omega

theorem total_nil : total [] = 0 := rfl

theorem total_cons (x : Nat) (xs : List Nat) :
    total (x :: xs) = x + total xs := by
  unfold total
  simp only [List.foldl_cons]
  rw [foldl_add xs (0 + x)]
  omega

/-- A list whose members are all at least `m` sums to at least `m` times its length. -/
theorem total_ge (m : Nat) (xs : List Nat) (h : ∀ x, x ∈ xs → m ≤ x) :
    m * xs.length ≤ total xs := by
  induction xs with
  | nil => simp [total_nil]
  | cons x xs ih =>
    rw [total_cons, List.length_cons, Nat.mul_succ]
    have h1 : m ≤ x := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

/-- A list of length `n + 1` decomposes into a head and a tail of length `n`. -/
theorem list_succ (xs : List Nat) (n : Nat) (h : xs.length = n + 1) :
    ∃ a t, xs = a :: t ∧ t.length = n := by
  cases xs with
  | nil => simp at h
  | cons a t => exact ⟨a, t, rfl, by simpa using h⟩

/-! ## `Restricts` -/

theorem restricts_holds : Restricts := by
  intro k N N' χ hN hgood i hsol
  apply hgood i
  obtain ⟨xs, hlen, hmem, h1, h2, h3⟩ := hsol
  exact ⟨xs, hlen,
    fun x hx => ⟨(hmem x hx).1, Nat.le_trans (hmem x hx).2.1 hN,
      (hmem x hx).2.2⟩,
    h1, Nat.le_trans h2 hN, h3⟩

/-! ## Colourings from functions into the naturals -/

theorem colOf_eq (f : Nat → Nat) (x : Nat) (i : Fin 3) (h : f x < 3) :
    colOf f x = i ↔ f x = i.val := by
  constructor
  · intro e
    have e' : f x % 3 = i.val := congrArg Fin.val e
    omega
  · intro e
    apply Fin.ext
    show f x % 3 = i.val
    omega

/-! ## Short-equation exclusions -/

/-- Where colour `i` avoids `x_1 = x_2`, no member of `[1, N]` has colour `i`. -/
theorem no_single (χ : Nat → Fin 3) (N : Nat) (k : Fin 3 → Nat)
    (i : Fin 3) (hk : k i = 2) (hg : Good k N χ) (a : Nat) (ha : 1 ≤ a)
    (haN : a ≤ N) : χ a ≠ i := by
  intro h
  apply hg i
  refine ⟨[a], by simp [hk], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨ha, haN, h⟩
  · simp only [total_cons, total_nil]; omega
  · simp only [total_cons, total_nil]; omega
  · simp only [total_cons, total_nil]; exact h

/-- Where colour `i` avoids `x_1 + x_2 = x_3`, no `a`, `b`, and `a + b` in `[1, N]` all
have colour `i`. -/
theorem no_pair (χ : Nat → Fin 3) (N : Nat) (k : Fin 3 → Nat)
    (i : Fin 3) (hk : k i = 3) (hg : Good k N χ) (a b : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ N) :
    ¬ (χ a = i ∧ χ b = i ∧ χ (a + b) = i) := by
  intro ⟨h1, h2, h3⟩
  apply hg i
  refine ⟨[a, b], by simp [hk], ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · subst hx; exact ⟨ha, by omega, h1⟩
    · subst hx; exact ⟨hb, by omega, h2⟩
  · simp only [total_cons, total_nil]; omega
  · simp only [total_cons, total_nil]; omega
  · simp only [total_cons, total_nil]; exact h3

/-! ## `SmallValue`: `S(3; 3, 3, 2) = 5` -/

/-- Colouring of `[1, 4]`: `1` and `4` in colour 0; `2` and `3` in colour 1. -/
def smF (x : Nat) : Nat := if x = 1 ∨ x = 4 then 0 else 1

theorem smF_lt (x : Nat) : smF x < 2 := by
  unfold smF; split <;> omega

theorem smF_zero (x : Nat) : smF x = 0 ↔ (x = 1 ∨ x = 4) := by
  unfold smF; split <;> omega

theorem smF_one (x : Nat) : smF x = 1 ↔ ¬ (x = 1 ∨ x = 4) := by
  unfold smF; split <;> omega

theorem small_good : Good (params 3 3 2) (5 - 1) (colOf smF) := by
  intro i hsol
  obtain ⟨xs, hlen, hmem, h1, h2, h3⟩ := hsol
  have hi := i.isLt
  rw [colOf_eq smF _ i (by have := smF_lt (total xs); omega)] at h3
  have hm : ∀ x, x ∈ xs → 1 ≤ x ∧ x ≤ 5 - 1 ∧ smF x = i.val := by
    intro x hx
    have h := hmem x hx
    rw [colOf_eq smF _ i (by have := smF_lt x; omega)] at h
    exact h
  have hlt := smF_lt (total xs)
  by_cases h0 : i.val = 0
  · have hk : params 3 3 2 i = 3 := by simp [params, h0]
    rw [hk] at hlen
    obtain ⟨a, t1, rfl, hl1⟩ := list_succ xs 1 hlen
    obtain ⟨b, t0, rfl, hl0⟩ := list_succ t1 0 hl1
    have ht := List.eq_nil_of_length_eq_zero hl0
    subst ht
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    simp only [total_cons, total_nil] at h1 h2 h3
    rw [h0, smF_zero] at ha hb h3
    omega
  · by_cases h1' : i.val = 1
    · have hk : params 3 3 2 i = 3 := by simp [params, h1']
      rw [hk] at hlen
      obtain ⟨a, t1, rfl, hl1⟩ := list_succ xs 1 hlen
      obtain ⟨b, t0, rfl, hl0⟩ := list_succ t1 0 hl1
      have ht := List.eq_nil_of_length_eq_zero hl0
      subst ht
      have ha := hm a (by simp)
      have hb := hm b (by simp)
      simp only [total_cons, total_nil] at h1 h2 h3
      rw [h1', smF_one] at ha hb h3
      omega
    · omega

/-- A natural number below 3 that is not 2 is 0 or 1. -/
theorem zero_or_one (n : Nat) (h : n < 3) (h2 : n ≠ 2) : n = 0 ∨ n = 1 := by
  omega

/-- No two-valued assignment on `[1, 5]` avoids monochromatic instances of the five sums
`1 + 1 = 2`, `2 + 2 = 4`, `1 + 4 = 5`, `1 + 3 = 4`, and `2 + 3 = 5`. -/
theorem five_values (v1 v2 v3 v4 v5 : Nat)
    (d1 : v1 = 0 ∨ v1 = 1) (d2 : v2 = 0 ∨ v2 = 1) (d3 : v3 = 0 ∨ v3 = 1)
    (d4 : v4 = 0 ∨ v4 = 1) (d5 : v5 = 0 ∨ v5 = 1)
    (a11 : ¬ (v1 = 0 ∧ v1 = 0 ∧ v2 = 0))
    (a22 : ¬ (v2 = 0 ∧ v2 = 0 ∧ v4 = 0))
    (a14 : ¬ (v1 = 0 ∧ v4 = 0 ∧ v5 = 0))
    (a13 : ¬ (v1 = 0 ∧ v3 = 0 ∧ v4 = 0))
    (a23 : ¬ (v2 = 0 ∧ v3 = 0 ∧ v5 = 0))
    (b11 : ¬ (v1 = 1 ∧ v1 = 1 ∧ v2 = 1))
    (b22 : ¬ (v2 = 1 ∧ v2 = 1 ∧ v4 = 1))
    (b14 : ¬ (v1 = 1 ∧ v4 = 1 ∧ v5 = 1))
    (b13 : ¬ (v1 = 1 ∧ v3 = 1 ∧ v4 = 1))
    (b23 : ¬ (v2 = 1 ∧ v3 = 1 ∧ v5 = 1)) : False := by
  rcases d1 with c1 | c1
  · have c2 : v2 = 1 := by
      rcases d2 with c | c
      · exact absurd ⟨c1, c1, c⟩ a11
      · exact c
    have c4 : v4 = 0 := by
      rcases d4 with c | c
      · exact c
      · exact absurd ⟨c2, c2, c⟩ b22
    have c5 : v5 = 1 := by
      rcases d5 with c | c
      · exact absurd ⟨c1, c4, c⟩ a14
      · exact c
    have c3 : v3 = 1 := by
      rcases d3 with c | c
      · exact absurd ⟨c1, c, c4⟩ a13
      · exact c
    exact b23 ⟨c2, c3, c5⟩
  · have c2 : v2 = 0 := by
      rcases d2 with c | c
      · exact c
      · exact absurd ⟨c1, c1, c⟩ b11
    have c4 : v4 = 1 := by
      rcases d4 with c | c
      · exact absurd ⟨c2, c2, c⟩ a22
      · exact c
    have c5 : v5 = 0 := by
      rcases d5 with c | c
      · exact c
      · exact absurd ⟨c1, c4, c⟩ b14
    have c3 : v3 = 0 := by
      rcases d3 with c | c
      · exact c
      · exact absurd ⟨c1, c, c4⟩ b13
    exact a23 ⟨c2, c3, c5⟩

theorem smallValue_holds : SmallValue := by
  refine ⟨by decide, ⟨colOf smF, small_good⟩, ?_⟩
  intro ⟨χ, hg⟩
  have hk0 : params 3 3 2 (0 : Fin 3) = 3 := rfl
  have hk1 : params 3 3 2 (1 : Fin 3) = 3 := rfl
  have hk2 : params 3 3 2 (2 : Fin 3) = 2 := rfl
  have n2 : ∀ a, 1 ≤ a → a ≤ 5 → (χ a).val ≠ 2 :=
    fun a h1 h2 e => no_single χ 5 (params 3 3 2) 2 hk2 hg a h1 h2 (Fin.ext e)
  have p0 : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 5 →
      ¬ ((χ a).val = 0 ∧ (χ b).val = 0 ∧ (χ (a + b)).val = 0) :=
    fun a b ha hb hab ⟨e1, e2, e3⟩ =>
      no_pair χ 5 (params 3 3 2) 0 hk0 hg a b ha hb hab
        ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3⟩
  have p1 : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 5 →
      ¬ ((χ a).val = 1 ∧ (χ b).val = 1 ∧ (χ (a + b)).val = 1) :=
    fun a b ha hb hab ⟨e1, e2, e3⟩ =>
      no_pair χ 5 (params 3 3 2) 1 hk1 hg a b ha hb hab
        ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3⟩
  have l1 := (χ 1).isLt
  have l2 := (χ 2).isLt
  have l3 := (χ 3).isLt
  have l4 := (χ 4).isLt
  have l5 := (χ 5).isLt
  have m1 := n2 1 (by omega) (by omega)
  have m2 := n2 2 (by omega) (by omega)
  have m3 := n2 3 (by omega) (by omega)
  have m4 := n2 4 (by omega) (by omega)
  have m5 := n2 5 (by omega) (by omega)
  have a11 : ¬ ((χ 1).val = 0 ∧ (χ 1).val = 0 ∧ (χ 2).val = 0) :=
    p0 1 1 (by omega) (by omega) (by omega)
  have a22 : ¬ ((χ 2).val = 0 ∧ (χ 2).val = 0 ∧ (χ 4).val = 0) :=
    p0 2 2 (by omega) (by omega) (by omega)
  have a14 : ¬ ((χ 1).val = 0 ∧ (χ 4).val = 0 ∧ (χ 5).val = 0) :=
    p0 1 4 (by omega) (by omega) (by omega)
  have a13 : ¬ ((χ 1).val = 0 ∧ (χ 3).val = 0 ∧ (χ 4).val = 0) :=
    p0 1 3 (by omega) (by omega) (by omega)
  have a23 : ¬ ((χ 2).val = 0 ∧ (χ 3).val = 0 ∧ (χ 5).val = 0) :=
    p0 2 3 (by omega) (by omega) (by omega)
  have b11 : ¬ ((χ 1).val = 1 ∧ (χ 1).val = 1 ∧ (χ 2).val = 1) :=
    p1 1 1 (by omega) (by omega) (by omega)
  have b22 : ¬ ((χ 2).val = 1 ∧ (χ 2).val = 1 ∧ (χ 4).val = 1) :=
    p1 2 2 (by omega) (by omega) (by omega)
  have b14 : ¬ ((χ 1).val = 1 ∧ (χ 4).val = 1 ∧ (χ 5).val = 1) :=
    p1 1 4 (by omega) (by omega) (by omega)
  have b13 : ¬ ((χ 1).val = 1 ∧ (χ 3).val = 1 ∧ (χ 4).val = 1) :=
    p1 1 3 (by omega) (by omega) (by omega)
  have b23 : ¬ ((χ 2).val = 1 ∧ (χ 3).val = 1 ∧ (χ 5).val = 1) :=
    p1 2 3 (by omega) (by omega) (by omega)
  exact five_values (χ 1).val (χ 2).val (χ 3).val (χ 4).val (χ 5).val
    (zero_or_one _ l1 m1) (zero_or_one _ l2 m2) (zero_or_one _ l3 m3)
    (zero_or_one _ l4 m4) (zero_or_one _ l5 m5)
    a11 a22 a14 a13 a23 b11 b22 b14 b13 b23

/-! ## The lower bound: explicit good colouring of `[1, 20u - 2]` -/

theorem lowF_lt (u x : Nat) : lowF u x < 3 := by
  unfold lowF; (repeat' split) <;> omega

theorem lowF_zero (u x : Nat) (hu : 7 ≤ u) :
    lowF u x = 0 ↔ (x ≤ 2 ∨ (18 ≤ x ∧ x ≤ 19) ∨
      (20 * u - 20 ≤ x ∧ x ≤ 20 * u - 19) ∨ 20 * u - 3 ≤ x) := by
  unfold lowF; (repeat' split) <;> omega

theorem lowF_one (u x : Nat) (hu : 7 ≤ u) :
    lowF u x = 1 ↔ ((3 ≤ x ∧ x ≤ 17) ∨
      (20 * u - 18 ≤ x ∧ x ≤ 20 * u - 4)) := by
  unfold lowF; (repeat' split) <;> omega

theorem lowF_two (u x : Nat) :
    lowF u x = 2 ↔ (20 ≤ x ∧ x < 20 * u - 20) := by
  unfold lowF; (repeat' split) <;> omega

/-- Unconditional Ahmed–Schaal lower bound: for every `u ≥ 7`, the explicit Ahmed–Schaal colouring
`colOf (lowF u)` of `[1, 20u - 2]` avoids solutions of `L(4)`, `L(7)`, `L(u)` in colours `0`, `1`, `2`, respectively. -/
theorem lower_holds (u : Nat) (hu : 7 ≤ u) :
    Good (params 4 7 u) (20 * u - 2) (colOf (lowF u)) := by
  intro i hsol
  obtain ⟨xs, hlen, hmem, h1, h2, h3⟩ := hsol
  have hi := i.isLt
  rw [colOf_eq (lowF u) _ i (lowF_lt u _)] at h3
  have hm : ∀ x, x ∈ xs →
      1 ≤ x ∧ x ≤ 20 * u - 2 ∧ lowF u x = i.val := by
    intro x hx
    have h := hmem x hx
    rw [colOf_eq (lowF u) _ i (lowF_lt u _)] at h
    exact h
  by_cases h0 : i.val = 0
  · have hk : params 4 7 u i = 4 := by simp [params, h0]
    rw [hk] at hlen
    obtain ⟨a, t2, rfl, hl2⟩ := list_succ xs 2 hlen
    obtain ⟨b, t1, rfl, hl1⟩ := list_succ t2 1 hl2
    obtain ⟨c, t0, rfl, hl0⟩ := list_succ t1 0 hl1
    have ht := List.eq_nil_of_length_eq_zero hl0
    subst ht
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hc := hm c (by simp)
    simp only [total_cons, total_nil] at h1 h2 h3
    rw [h0, lowF_zero u _ hu] at ha hb hc h3
    omega
  · by_cases h1' : i.val = 1
    · have hk : params 4 7 u i = 7 := by simp [params, h1']
      rw [hk] at hlen
      obtain ⟨a, t5, rfl, hl5⟩ := list_succ xs 5 hlen
      obtain ⟨b, t4, rfl, hl4⟩ := list_succ t5 4 hl5
      obtain ⟨c, t3, rfl, hl3⟩ := list_succ t4 3 hl4
      obtain ⟨d, t2, rfl, hl2⟩ := list_succ t3 2 hl3
      obtain ⟨e, t1, rfl, hl1⟩ := list_succ t2 1 hl2
      obtain ⟨f, t0, rfl, hl0⟩ := list_succ t1 0 hl1
      have ht := List.eq_nil_of_length_eq_zero hl0
      subst ht
      have ha := hm a (by simp)
      have hb := hm b (by simp)
      have hc := hm c (by simp)
      have hd := hm d (by simp)
      have he := hm e (by simp)
      have hf := hm f (by simp)
      simp only [total_cons, total_nil] at h1 h2 h3
      rw [h1', lowF_one u _ hu] at ha hb hc hd he hf h3
      omega
    · have h2' : i.val = 2 := by omega
      have hk : params 4 7 u i = u := by simp [params, h2']
      rw [hk] at hlen
      rw [h2', lowF_two u _] at h3
      have hge : 20 * xs.length ≤ total xs := by
        apply total_ge
        intro x hx
        have h := (hm x hx).2.2
        rw [h2', lowF_two u _] at h
        exact h.1
      rw [hlen] at hge
      omega

/-- With the explicit lower bound, `SchurValue 4 7 u (20u - 1)` reduces to showing that
`[1, 20u - 1]` admits no good colouring. -/
theorem schurValue_of_none (u : Nat) (hu : 7 ≤ u)
    (h : ¬ ∃ χ, Good (params 4 7 u) (20 * u - 1) χ) :
    SchurValue 4 7 u (20 * u - 1) := by
  refine ⟨by omega, ⟨colOf (lowF u), ?_⟩, h⟩
  have e : 20 * u - 1 - 1 = 20 * u - 2 := by omega
  rw [e]
  exact lower_holds u hu

/-- `Conjecture47` reduces to showing that no `[1, 20u - 1]` (`u ≥ 7`) has a good colouring. -/
theorem conjecture_of_none
    (h : ∀ u, 7 ≤ u → ¬ ∃ χ, Good (params 4 7 u) (20 * u - 1) χ) :
    Conjecture47 :=
  fun u hu => schurValue_of_none u hu (h u hu)

end SchurT2

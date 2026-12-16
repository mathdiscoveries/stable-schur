/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Symbolic

/-!
# Satisfying Assignments of the Symbolic Formulas `symClauses s t B J top`

Pure core Lean 4 construction of satisfying assignments of the symbolic CNF formula
`symClauses s t B J top` from semantic data on the expression lattice `E(M, B, top)`,
`M = s * t - t - 1`: a colour `col a b ∈ {1, 2, 3}` of each lattice point, reachability
predicates `R i j a b` and shifted-sum predicates `P c j a b`. If the data obey the
lattice forms of clauses K2–K7 (`sym_sat`), the induced truth assignment satisfies every
clause.

The layers are: clause shapes over index-level predicates (`k1_shape`, `kr_shape`,
`kp_shape`); the bijection between lattice points and expression indices (`idx_row`,
`idx_inj`, `idx_lt`, `gmem_pairs`); the decoding of variable indices into the four
variable blocks (`genT`, `col_dec`, `r1_dec`, `r2_dec`, `p_dec`); and the assembly.
-/

@[expose] public section

namespace SchurT2

/-! ## Clause shapes -/

theorem k1_shape (T : Nat → Prop) (n : Int) (C1 C2 C3 : Int → Prop)
    (hc1 : ∀ e : Int, 0 ≤ e → e ≤ n - 1 →
      0 < symCol e 1 ∧ (T (symCol e 1).natAbs ↔ C1 e))
    (hc2 : ∀ e : Int, 0 ≤ e → e ≤ n - 1 →
      0 < symCol e 2 ∧ (T (symCol e 2).natAbs ↔ C2 e))
    (hc3 : ∀ e : Int, 0 ≤ e → e ≤ n - 1 →
      0 < symCol e 3 ∧ (T (symCol e 3).natAbs ↔ C3 e))
    (hex : ∀ e : Int, C1 e ∨ C2 e ∨ C3 e)
    (h12 : ∀ e : Int, C1 e → C2 e → False)
    (h13 : ∀ e : Int, C1 e → C3 e → False)
    (h23 : ∀ e : Int, C2 e → C3 e → False) :
    ∀ c, c ∈ symK1 n → Holds T c := by
  intro c hc
  unfold symK1 at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨e, he, hc⟩ := hc
  rw [mem_irange] at he
  obtain ⟨p1, t1⟩ := hc1 e he.1 he.2
  obtain ⟨p2, t2⟩ := hc2 e he.1 he.2
  obtain ⟨p3, t3⟩ := hc3 e he.1 he.2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with h | h | h | h <;> subst h
  · rcases hex e with a | a | a
    · exact holds_pos _ _ _ p1 (t1.mpr a)
    · exact holds_tail _ _ _ (holds_pos _ _ _ p2 (t2.mpr a))
    · exact holds_tail _ _ _ (holds_tail _ _ _ (holds_pos _ _ _ p3 (t3.mpr a)))
  · by_cases a : C1 e
    · exact holds_tail _ _ _ (holds_neg _ _ _ p2 (fun ht => h12 e a (t2.mp ht)))
    · exact holds_neg _ _ _ p1 (fun ht => a (t1.mp ht))
  · by_cases a : C1 e
    · exact holds_tail _ _ _ (holds_neg _ _ _ p3 (fun ht => h13 e a (t3.mp ht)))
    · exact holds_neg _ _ _ p1 (fun ht => a (t1.mp ht))
  · by_cases a : C2 e
    · exact holds_tail _ _ _ (holds_neg _ _ _ p3 (fun ht => h23 e a (t3.mp ht)))
    · exact holds_neg _ _ _ p2 (fun ht => a (t2.mp ht))

theorem kr_shape (T : Nat → Prop) (s : Nat) (n : Int)
    (pr : List (Int × Int × Int)) (i : Int) (k : Nat) (hk : 2 ≤ k)
    (C : Int → Prop) (R : Int → Int → Prop)
    (hc : ∀ e : Int, 0 ≤ e → e ≤ n - 1 →
      0 < symCol e i ∧ (T (symCol e i).natAbs ↔ C e))
    (hr : ∀ j e : Int, 1 ≤ j → j ≤ (k : Int) - 1 → 0 ≤ e → e ≤ n - 1 →
      0 < symR s n i j e ∧ (T (symR s n i j e).natAbs ↔ R j e))
    (hp : ∀ e f g : Int, (e, f, g) ∈ pr →
      0 ≤ e ∧ e ≤ n - 1 ∧ 0 ≤ f ∧ f ≤ n - 1 ∧ 0 ≤ g ∧ g ≤ n - 1)
    (h2 : ∀ e : Int, C e → R 1 e)
    (h3 : ∀ j : Int, 2 ≤ j → j ≤ (k : Int) - 1 → ∀ e f g : Int,
      (e, f, g) ∈ pr → R (j - 1) e → C f → R j g)
    (h4 : ∀ e : Int, R ((k : Int) - 1) e → C e → False) :
    ∀ c, c ∈ symKR s n pr i k → Holds T c := by
  intro c hm
  unfold symKR at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    rw [mem_irange] at he
    obtain ⟨hcp, hcT⟩ := hc e he.1 he.2
    obtain ⟨hrp, hrT⟩ := hr 1 e (Int.le_refl 1) (by omega) he.1 he.2
    by_cases hx : C e
    · exact holds_tail _ _ _ (holds_pos _ _ _ hrp (hrT.mpr (h2 e hx)))
    · exact holds_neg _ _ _ hcp (fun ht => hx (hcT.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨⟨e, f, g⟩, hpm, h⟩ := h
    subst h
    obtain ⟨e0, e1, f0, f1, g0, g1⟩ := hp e f g hpm
    obtain ⟨pe, te⟩ := hr ((j : Int) - 1) e (by omega) (by omega) e0 e1
    obtain ⟨pf, tf⟩ := hc f f0 f1
    obtain ⟨pg, tg⟩ := hr (j : Int) g (by omega) (by omega) g0 g1
    by_cases A : R ((j : Int) - 1) e
    · by_cases B : C f
      · exact holds_tail _ _ _ (holds_tail _ _ _ (holds_pos _ _ _ pg
          (tg.mpr (h3 j (by omega) (by omega) e f g hpm A B))))
      · exact holds_tail _ _ _ (holds_neg _ _ _ pf (fun ht => B (tf.mp ht)))
    · exact holds_neg _ _ _ pe (fun ht => A (te.mp ht))
  · rw [List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    rw [mem_irange] at he
    obtain ⟨hcp, hcT⟩ := hc e he.1 he.2
    obtain ⟨hrp, hrT⟩ :=
      hr ((k : Int) - 1) e (by omega) (Int.le_refl _) he.1 he.2
    by_cases A : R ((k : Int) - 1) e
    · exact holds_tail _ _ _ (holds_neg _ _ _ hcp
        (fun ht => h4 e A (hcT.mp ht)))
    · exact holds_neg _ _ _ hrp (fun ht => A (hrT.mp ht))

theorem kp_shape (T : Nat → Prop) (s t J M : Nat) (B top n : Int) (c : Nat)
    (C : Int → Prop) (P : Int → Int → Prop)
    (hc : ∀ e : Int, 0 ≤ e → e ≤ n - 1 →
      0 < symCol e 3 ∧ (T (symCol e 3).natAbs ↔ C e))
    (hpv : ∀ j e : Int, 0 ≤ j → j ≤ (J : Int) → 0 ≤ e → e ≤ n - 1 →
      0 < symP s t J n c j e ∧ (T (symP s t J n c j e).natAbs ↔ P j e))
    (hi0 : 0 ≤ exIndex B 0 c ∧ exIndex B 0 c ≤ n - 1)
    (hi1 : 0 ≤ exIndex B c (-(c : Int)) ∧ exIndex B c (-(c : Int)) ≤ n - 1)
    (hp : ∀ x y z : Int, (x, y, z) ∈ exPairs M B top c →
      0 ≤ x ∧ x ≤ n - 1 ∧ 0 ≤ y ∧ y ≤ n - 1 ∧ 0 ≤ z ∧ z ≤ n - 1)
    (h5 : C (exIndex B 0 c) → P 0 (exIndex B c (-(c : Int))))
    (h6 : ∀ j : Int, 1 ≤ j → j ≤ (J : Int) → ∀ x y z : Int,
      (x, y, z) ∈ exPairs M B top c → P (j - 1) x → C y → P j z)
    (h7 : ∀ j : Int, 0 ≤ j → j ≤ (J : Int) → ∀ x : Int, P j x → C x → False) :
    ∀ cl, cl ∈ symKP s t J M B top n c → Holds T cl := by
  intro cl hm
  unfold symKP at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_singleton] at h
    subst h
    obtain ⟨pc, tc⟩ := hc _ hi0.1 hi0.2
    obtain ⟨pp, tp⟩ := hpv 0 _ (Int.le_refl 0) (by omega) hi1.1 hi1.2
    by_cases A : C (exIndex B 0 c)
    · exact holds_tail _ _ _ (holds_pos _ _ _ pp (tp.mpr (h5 A)))
    · exact holds_neg _ _ _ pc (fun ht => A (tc.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨⟨x, y, z⟩, hpm, h⟩ := h
    subst h
    obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hp x y z hpm
    obtain ⟨px, tx⟩ := hpv ((j : Int) - 1) x (by omega) (by omega) x0 x1
    obtain ⟨py, ty⟩ := hc y y0 y1
    obtain ⟨pz, tz⟩ := hpv (j : Int) z (by omega) (by omega) z0 z1
    by_cases A : P ((j : Int) - 1) x
    · by_cases B : C y
      · exact holds_tail _ _ _ (holds_tail _ _ _ (holds_pos _ _ _ pz
          (tz.mpr (h6 j (by omega) (by omega) x y z hpm A B))))
      · exact holds_tail _ _ _ (holds_neg _ _ _ py (fun ht => B (ty.mp ht)))
    · exact holds_neg _ _ _ px (fun ht => A (tx.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨x, hx, h⟩ := h
    subst h
    rw [mem_irange] at hx
    obtain ⟨px, tx⟩ := hpv (j : Int) x (by omega) (by omega) hx.1 hx.2
    obtain ⟨pc, tc⟩ := hc x hx.1 hx.2
    by_cases A : P (j : Int) x
    · exact holds_tail _ _ _ (holds_neg _ _ _ pc
        (fun ht => h7 j (by omega) (by omega) x A (tc.mp ht)))
    · exact holds_neg _ _ _ px (fun ht => A (tx.mp ht))

/-! ## Lattice points and expression indices -/

/-- `(a, b)` belongs to the expression lattice `E(M, B, top)`. -/
def GMem (M : Nat) (B top : Int) (a : Nat) (b : Int) : Prop :=
  a ≤ M ∧ exLo B a ≤ b ∧ b ≤ exHi M B top a

theorem row_mul (x y K : Int) (h : x + 1 ≤ y) (hK : 0 ≤ K) :
    x * K + K ≤ y * K := by
  have := Int.mul_le_mul_of_nonneg_right h hK
  rw [Int.add_mul, Int.one_mul] at this
  exact this

/-- Row 0 occupies indices `[0, B - 1]`; row `a ≥ 1` occupies a block of `2B + 1`
indices starting at `B + (a - 1)(2B + 1)`. -/
theorem idx_row (M : Nat) (B top : Int) (a : Nat) (b : Int) (htB : top ≤ B)
    (h : GMem M B top a b) :
    (a = 0 ∧ exIndex B a b = b - 1 ∧ 1 ≤ b ∧ b ≤ B) ∨
    (1 ≤ a ∧ exIndex B a b = B + ((a : Int) - 1) * (2 * B + 1) + b + B ∧
      -B ≤ b ∧ b ≤ B) := by
  obtain ⟨-, hlo, hhi⟩ := h
  unfold exIndex exOff
  unfold exLo at hlo ⊢
  have hb : b ≤ B := by
    unfold exHi at hhi
    split at hhi <;> omega
  by_cases h0 : a = 0
  · rw [ite_eq_left h0] at hlo
    rw [ite_eq_left h0, ite_eq_left h0]
    exact Or.inl ⟨h0, by omega, hlo, hb⟩
  · rw [ite_eq_right h0] at hlo
    rw [ite_eq_right h0, ite_eq_right h0]
    exact Or.inr ⟨by omega, by omega, hlo, hb⟩

theorem idx_inj (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (a a' : Nat) (b b' : Int) (h : GMem M B top a b) (h' : GMem M B top a' b')
    (he : exIndex B a b = exIndex B a' b') : a = a' ∧ b = b' := by
  rcases idx_row M B top a b htB h with ⟨a0, i0, l0, u0⟩ | ⟨a1, i1, l1, u1⟩ <;>
    rcases idx_row M B top a' b' htB h' with
      ⟨a0', i0', l0', u0'⟩ | ⟨a1', i1', l1', u1'⟩
  · exact ⟨by omega, by omega⟩
  · have := Int.mul_nonneg (show (0 : Int) ≤ (a' : Int) - 1 by omega)
      (show 0 ≤ 2 * B + 1 by omega)
    omega
  · have := Int.mul_nonneg (show (0 : Int) ≤ (a : Int) - 1 by omega)
      (show 0 ≤ 2 * B + 1 by omega)
    omega
  · have hlt : ¬ a < a' := fun hl => by
      have := row_mul ((a : Int) - 1) ((a' : Int) - 1) (2 * B + 1) (by omega)
        (by omega)
      omega
    have hgt : ¬ a' < a := fun hl => by
      have := row_mul ((a' : Int) - 1) ((a : Int) - 1) (2 * B + 1) (by omega)
        (by omega)
      omega
    have e : a = a' := by omega
    subst e
    exact ⟨rfl, by omega⟩

theorem exN_eq (M : Nat) (B top : Int) (hM : 1 ≤ M) :
    exN M B top = B + ((M : Int) - 1) * (2 * B + 1) + top + B + 1 := by
  unfold exN exOff exLo
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

/-- Every lattice point has an index in `[0, exN M B top - 1]`. -/
theorem idx_lt (M : Nat) (B top : Int) (a : Nat) (b : Int) (hM : 1 ≤ M)
    (hB : 0 ≤ B) (htB : top ≤ B) (hn : 0 ≤ B + top + 1)
    (h : GMem M B top a b) :
    0 ≤ exIndex B a b ∧ exIndex B a b ≤ exN M B top - 1 := by
  rw [exN_eq M B top hM]
  have hm0 := Int.mul_nonneg (show (0 : Int) ≤ (M : Int) - 1 by omega)
    (show 0 ≤ 2 * B + 1 by omega)
  have haM := h.1
  have hhi := h.2.2
  rcases idx_row M B top a b htB h with ⟨a0, i0, l0, u0⟩ | ⟨a1, i1, l1, u1⟩
  · omega
  · by_cases hA : a = M
    · unfold exHi at hhi
      rw [ite_eq_left hA] at hhi
      subst hA
      omega
    · unfold exHi at hhi
      rw [ite_eq_right hA] at hhi
      have := row_mul ((a : Int) - 1) ((M : Int) - 1) (2 * B + 1) (by omega)
        (by omega)
      have := Int.mul_nonneg (show (0 : Int) ≤ (a : Int) - 1 by omega)
        (show 0 ≤ 2 * B + 1 by omega)
      omega

theorem gmem_pairs (M : Nat) (B top sh : Int) (p : Int × Int × Int)
    (hp : p ∈ exPairs M B top sh) :
    ∃ a1 a2 : Nat, ∃ b1 b2 : Int, GMem M B top a1 b1 ∧ GMem M B top a2 b2 ∧
      GMem M B top (a1 + a2) (b1 + b2 - sh) ∧
      p = (exIndex B a1 b1, exIndex B a2 b2,
        exIndex B (a1 + a2) (b1 + b2 - sh)) := by
  unfold exPairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨a1, ha1, hp⟩ := hp
  rw [List.mem_flatMap] at hp
  obtain ⟨a2, ha2, hp⟩ := hp
  rw [List.mem_flatMap] at hp
  obtain ⟨b1, hb1, hp⟩ := hp
  rw [List.mem_map] at hp
  obtain ⟨b2, hb2, hp⟩ := hp
  rw [List.mem_range] at ha1 ha2
  rw [mem_irange] at hb1 hb2
  obtain ⟨hl, hh⟩ := hb2
  rw [Int.max_le] at hl
  rw [Int.le_min] at hh
  refine ⟨a1, a2, b1, b2, ⟨by omega, hb1.1, hb1.2⟩,
    ⟨by omega, hl.1, hh.1⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  subst hp
  unfold exIndex
  exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))

/-- Index `e` is the index of a lattice point satisfying `Q`. -/
def Hit (M : Nat) (B top : Int) (Q : Nat → Int → Prop) (e : Int) : Prop :=
  ∃ a b, GMem M B top a b ∧ exIndex B a b = e ∧ Q a b

theorem hit_iff (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (Q : Nat → Int → Prop) (a : Nat) (b : Int) (h : GMem M B top a b) :
    Hit M B top Q (exIndex B a b) ↔ Q a b := by
  constructor
  · intro hh
    obtain ⟨a', b', h', he, hq⟩ := hh
    obtain ⟨e1, e2⟩ := idx_inj M B top hB htB a' a b' b h' h he
    subst e1 e2
    exact hq
  · intro hq
    exact ⟨a, b, h, rfl, hq⟩

theorem hit_unique (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (Q Q' : Nat → Int → Prop) (e : Int) (h : Hit M B top Q e)
    (h' : Hit M B top Q' e) :
    ∃ a b, GMem M B top a b ∧ exIndex B a b = e ∧ Q a b ∧ Q' a b := by
  obtain ⟨a, b, g, he, q⟩ := h
  subst he
  exact ⟨a, b, g, rfl, q, (hit_iff M B top hB htB Q' a b g).mp h'⟩

theorem hit_true (M : Nat) (B top : Int) (Q : Nat → Int → Prop) (e : Int)
    (h : Hit M B top Q e) : Hit M B top (fun _ _ => True) e := by
  obtain ⟨a, b, g, he, -⟩ := h
  exact ⟨a, b, g, he, trivial⟩

/-! ## Index-level semantics -/

/-- Colour variable meaning: the point at index `e` has colour `i`; an index with no
lattice point takes colour 1. -/
def gC (M : Nat) (B top : Int) (col : Nat → Int → Nat) (i : Nat) (e : Int) :
    Prop :=
  Hit M B top (fun a b => col a b = i) e ∨
    (i = 1 ∧ ¬ Hit M B top (fun _ _ => True) e)

/-- Reachability variable meaning: `R i j` holds at the point of index `e`; an index with
no lattice point holds only `R_1[1]`. -/
def gR (M : Nat) (B top : Int) (R : Nat → Nat → Nat → Int → Prop)
    (i j : Nat) (e : Int) : Prop :=
  Hit M B top (R i j) e ∨ (i = 1 ∧ j = 1 ∧ ¬ Hit M B top (fun _ _ => True) e)

/-- Shifted-sum variable meaning: `P c j` holds at the point of index `e`. -/
def gP (M : Nat) (B top : Int) (P : Nat → Nat → Nat → Int → Prop)
    (c j : Nat) (e : Int) : Prop :=
  Hit M B top (P c j) e

theorem gc_ex (M : Nat) (B top : Int) (col : Nat → Int → Nat)
    (hcol : ∀ a b, GMem M B top a b → 1 ≤ col a b ∧ col a b ≤ 3) (e : Int) :
    gC M B top col 1 e ∨ gC M B top col 2 e ∨ gC M B top col 3 e := by
  unfold gC
  by_cases hh : Hit M B top (fun _ _ => True) e
  · obtain ⟨a, b, g, he, -⟩ := hh
    have hc := hcol a b g
    have h3 : col a b = 1 ∨ col a b = 2 ∨ col a b = 3 := by omega
    rcases h3 with h | h | h
    · exact Or.inl (Or.inl ⟨a, b, g, he, h⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨a, b, g, he, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, g, he, h⟩))
  · exact Or.inl (Or.inr ⟨rfl, hh⟩)

theorem gc_uq (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (col : Nat → Int → Nat) (i i' : Nat) (hii : i ≠ i') (e : Int)
    (h : gC M B top col i e) (h' : gC M B top col i' e) : False := by
  unfold gC at h h'
  rcases h with h | ⟨hi, hn⟩ <;> rcases h' with h' | ⟨hi', hn'⟩
  · obtain ⟨a, b, -, -, q, q'⟩ := hit_unique M B top hB htB _ _ e h h'
    exact hii (q.symm.trans q')
  · exact hn' (hit_true M B top _ e h)
  · exact hn (hit_true M B top _ e h')
  · exact hii (hi.trans hi'.symm)

theorem gr_k2 (M : Nat) (B top : Int) (col : Nat → Int → Nat)
    (R : Nat → Nat → Nat → Int → Prop) (i : Nat)
    (h2 : ∀ a b, GMem M B top a b → col a b = i → R i 1 a b) (e : Int)
    (h : gC M B top col i e) : gR M B top R i 1 e := by
  unfold gC at h
  unfold gR
  rcases h with ⟨a, b, g, he, q⟩ | ⟨hi, hn⟩
  · exact Or.inl ⟨a, b, g, he, h2 a b g q⟩
  · exact Or.inr ⟨hi, rfl, hn⟩

theorem gr_k3 (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (col : Nat → Int → Nat) (R : Nat → Nat → Nat → Int → Prop) (i j : Nat)
    (h3 : ∀ a1 a2 b1 b2, GMem M B top a1 b1 → GMem M B top a2 b2 →
      GMem M B top (a1 + a2) (b1 + b2) → R i (j - 1) a1 b1 → col a2 b2 = i →
        R i j (a1 + a2) (b1 + b2))
    (e f g : Int) (hp : (e, f, g) ∈ exPairs M B top 0)
    (hr : gR M B top R i (j - 1) e) (hc : gC M B top col i f) :
    gR M B top R i j g := by
  obtain ⟨a1, a2, b1, b2, m1, m2, m3, hq⟩ := gmem_pairs M B top 0 _ hp
  simp only [Prod.mk.injEq] at hq
  obtain ⟨he, hf, hg⟩ := hq
  subst he hf hg
  rw [Int.sub_zero] at m3 ⊢
  have hr' : R i (j - 1) a1 b1 := by
    rcases hr with hr | ⟨-, -, hn⟩
    · exact (hit_iff M B top hB htB _ a1 b1 m1).mp hr
    · exact absurd ⟨a1, b1, m1, rfl, trivial⟩ hn
  have hc' : col a2 b2 = i := by
    rcases hc with hc | ⟨-, hn⟩
    · exact (hit_iff M B top hB htB (fun a b => col a b = i) a2 b2 m2).mp hc
    · exact absurd ⟨a2, b2, m2, rfl, trivial⟩ hn
  exact Or.inl ((hit_iff M B top hB htB _ _ _ m3).mpr
    (h3 a1 a2 b1 b2 m1 m2 m3 hr' hc'))

theorem gr_k4 (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (col : Nat → Int → Nat) (R : Nat → Nat → Nat → Int → Prop) (i k : Nat)
    (hk : i = 1 → 3 ≤ k)
    (h4 : ∀ a b, GMem M B top a b → R i (k - 1) a b → col a b = i → False)
    (e : Int) (hr : gR M B top R i (k - 1) e) (hc : gC M B top col i e) :
    False := by
  unfold gR at hr
  unfold gC at hc
  rcases hr with hr | ⟨hi, hk1, hn⟩
  · rcases hc with hc | ⟨-, hn'⟩
    · obtain ⟨a, b, g, -, q, q'⟩ := hit_unique M B top hB htB _ _ e hr hc
      exact h4 a b g q q'
    · exact hn' (hit_true M B top _ e hr)
  · have := hk hi
    omega

theorem gp_k5 (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (col : Nat → Int → Nat) (P : Nat → Nat → Nat → Int → Prop) (c : Nat)
    (g0 : GMem M B top 0 c) (g1 : GMem M B top c (-(c : Int)))
    (h5 : col 0 c = 3 → P c 0 c (-(c : Int)))
    (h : gC M B top col 3 (exIndex B 0 c)) :
    gP M B top P c 0 (exIndex B c (-(c : Int))) := by
  unfold gC at h
  unfold gP
  rcases h with h | ⟨h31, -⟩
  · exact (hit_iff M B top hB htB _ _ _ g1).mpr
      (h5 ((hit_iff M B top hB htB (fun a b => col a b = 3) 0 c g0).mp h))
  · exact absurd h31 (by decide)

theorem gp_k6 (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (col : Nat → Int → Nat) (P : Nat → Nat → Nat → Int → Prop) (c j : Nat)
    (h6 : ∀ a1 a2 b1 b2, GMem M B top a1 b1 → GMem M B top a2 b2 →
      GMem M B top (a1 + a2) (b1 + b2 - c) → P c (j - 1) a1 b1 →
        col a2 b2 = 3 → P c j (a1 + a2) (b1 + b2 - c))
    (x y z : Int) (hp : (x, y, z) ∈ exPairs M B top c)
    (hx : gP M B top P c (j - 1) x) (hc : gC M B top col 3 y) :
    gP M B top P c j z := by
  obtain ⟨a1, a2, b1, b2, m1, m2, m3, hq⟩ := gmem_pairs M B top c _ hp
  simp only [Prod.mk.injEq] at hq
  obtain ⟨he, hf, hg⟩ := hq
  subst he hf hg
  have hx' : P c (j - 1) a1 b1 := (hit_iff M B top hB htB _ a1 b1 m1).mp hx
  have hc' : col a2 b2 = 3 := by
    rcases hc with hc | ⟨h31, -⟩
    · exact (hit_iff M B top hB htB (fun a b => col a b = 3) a2 b2 m2).mp hc
    · exact absurd h31 (by decide)
  exact (hit_iff M B top hB htB _ _ _ m3).mpr (h6 a1 a2 b1 b2 m1 m2 m3 hx' hc')

theorem gp_k7 (M : Nat) (B top : Int) (hB : 0 ≤ B) (htB : top ≤ B)
    (col : Nat → Int → Nat) (P : Nat → Nat → Nat → Int → Prop) (c j : Nat)
    (h7 : ∀ a b, GMem M B top a b → P c j a b → col a b = 3 → False)
    (x : Int) (hx : gP M B top P c j x) (hc : gC M B top col 3 x) : False := by
  unfold gC at hc
  rcases hc with hc | ⟨h31, -⟩
  · obtain ⟨a, b, g, -, q, q'⟩ := hit_unique M B top hB htB _ _ x hx hc
    exact h7 a b g q q'
  · exact absurd h31 (by decide)

/-! ## Variable blocks -/

/-- Truth predicate on variable indices of `symClauses s t B J top` with `N` expressions:
colour variables `[1, 3N]`, `R_1` and `R_2` blocks of `(s - 1) N` and `(t - 1) N`
variables, then the `P_c[j]` blocks of `N` variables each. -/
def genT (s t J N : Nat) (CT : Nat → Nat → Prop) (RT : Nat → Nat → Nat → Prop)
    (PT : Nat → Nat → Nat → Prop) (v : Nat) : Prop :=
  if v ≤ 3 * N then CT ((v - 1) / 3) ((v - 1) % 3 + 1)
  else if v ≤ 3 * N + (s - 1) * N then
    RT 1 ((v - 3 * N - 1) / N + 1) ((v - 3 * N - 1) % N)
  else if v ≤ 3 * N + (s - 1) * N + (t - 1) * N then
    RT 2 ((v - 3 * N - (s - 1) * N - 1) / N + 1)
      ((v - 3 * N - (s - 1) * N - 1) % N)
  else
    PT ((v - 3 * N - (s - 1) * N - (t - 1) * N - 1) / N / (J + 1) + 1)
      ((v - 3 * N - (s - 1) * N - (t - 1) * N - 1) / N % (J + 1))
      ((v - 3 * N - (s - 1) * N - (t - 1) * N - 1) % N)

theorem dm (N q r : Nat) (hr : r < N) :
    (r + q * N) / N = q ∧ (r + q * N) % N = r := by
  constructor
  · rw [Nat.add_mul_div_right r q (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem col_dec (s t J N : Nat) (CT : Nat → Nat → Prop)
    (RT PT : Nat → Nat → Nat → Prop) (e i : Nat) (he : e < N) (hi1 : 1 ≤ i)
    (hi : i ≤ 3) :
    0 < symCol e i ∧
      (genT s t J N CT RT PT (symCol e i).natAbs ↔ CT e i) := by
  have hv : (symCol e i).natAbs = 3 * e + i := by
    unfold symCol
    omega
  refine ⟨by unfold symCol; omega, ?_⟩
  rw [hv]
  unfold genT
  rw [ite_eq_left (by omega)]
  have e1 : (3 * e + i - 1) / 3 = e := by omega
  have e2 : (3 * e + i - 1) % 3 + 1 = i := by omega
  rw [e1, e2]

theorem r1_dec (s t J N : Nat) (CT : Nat → Nat → Prop)
    (RT PT : Nat → Nat → Nat → Prop) (q e : Nat) (hq : q + 1 ≤ s - 1)
    (he : e < N) :
    0 < symR s N 1 ((q : Int) + 1) e ∧
      (genT s t J N CT RT PT (symR s N 1 ((q : Int) + 1) e).natAbs ↔
        RT 1 (q + 1) e) := by
  have hqN : (q : Int) * (N : Int) = ((q * N : Nat) : Int) :=
    (Int.natCast_mul q N).symm
  have hv : symR s N 1 ((q : Int) + 1) e = 3 * (N : Int) + 1 + (q : Int) * N + e := by
    unfold symR symR1
    rw [ite_eq_left rfl, Int.add_sub_cancel]
  have hb := Nat.mul_le_mul_right N hq
  rw [Nat.add_mul, Nat.one_mul] at hb
  have hv' : (symR s N 1 ((q : Int) + 1) e).natAbs = 3 * N + 1 + q * N + e := by
    rw [hv, hqN]
    omega
  refine ⟨by rw [hv, hqN]; omega, ?_⟩
  rw [hv']
  unfold genT
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have e1 : 3 * N + 1 + q * N + e - 3 * N - 1 = e + q * N := by omega
  rw [e1, (dm N q e he).1, (dm N q e he).2]

theorem r2_dec (s t J N : Nat) (CT : Nat → Nat → Prop)
    (RT PT : Nat → Nat → Nat → Prop) (q e : Nat) (hs : 1 ≤ s)
    (hq : q + 1 ≤ t - 1) (he : e < N) :
    0 < symR s N 2 ((q : Int) + 1) e ∧
      (genT s t J N CT RT PT (symR s N 2 ((q : Int) + 1) e).natAbs ↔
        RT 2 (q + 1) e) := by
  have hqN : (q : Int) * (N : Int) = ((q * N : Nat) : Int) :=
    (Int.natCast_mul q N).symm
  have hs' : (s : Int) - 1 = ((s - 1 : Nat) : Int) := by omega
  have hsN : ((s - 1 : Nat) : Int) * (N : Int) = (((s - 1) * N : Nat) : Int) :=
    (Int.natCast_mul (s - 1) N).symm
  have hv : symR s N 2 ((q : Int) + 1) e =
      3 * (N : Int) + 1 + (((s - 1) * N : Nat) : Int) + (q : Int) * N + e := by
    unfold symR symR2 symR1
    rw [ite_eq_right (by decide), Int.add_sub_cancel, hs', hsN]
  have hb := Nat.mul_le_mul_right N hq
  rw [Nat.add_mul, Nat.one_mul] at hb
  have hv' : (symR s N 2 ((q : Int) + 1) e).natAbs =
      3 * N + 1 + (s - 1) * N + q * N + e := by
    rw [hv, hqN]
    omega
  refine ⟨by rw [hv, hqN]; omega, ?_⟩
  rw [hv']
  unfold genT
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have e1 : 3 * N + 1 + (s - 1) * N + q * N + e - 3 * N - (s - 1) * N - 1 =
      e + q * N := by omega
  rw [e1, (dm N q e he).1, (dm N q e he).2]

theorem p_dec (s t J N : Nat) (CT : Nat → Nat → Prop)
    (RT PT : Nat → Nat → Nat → Prop) (c j e : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hc : 1 ≤ c) (hj : j ≤ J) (he : e < N) :
    0 < symP s t J N c j e ∧
      (genT s t J N CT RT PT (symP s t J N c j e).natAbs ↔ PT c j e) := by
  have hs' : (s : Int) - 1 = ((s - 1 : Nat) : Int) := by omega
  have ht' : (t : Int) - 1 = ((t - 1 : Nat) : Int) := by omega
  have hc' : (c : Int) - 1 = ((c - 1 : Nat) : Int) := by omega
  have hJ' : (J : Int) + 1 = ((J + 1 : Nat) : Int) := by omega
  have hr : (((c - 1) * (J + 1) : Nat) : Int) + (j : Int) =
      ((j + (c - 1) * (J + 1) : Nat) : Int) := by omega
  have hsN : ((s - 1 : Nat) : Int) * (N : Int) = (((s - 1) * N : Nat) : Int) :=
    (Int.natCast_mul (s - 1) N).symm
  have htN : ((t - 1 : Nat) : Int) * (N : Int) = (((t - 1) * N : Nat) : Int) :=
    (Int.natCast_mul (t - 1) N).symm
  have hrN : ((j + (c - 1) * (J + 1) : Nat) : Int) * (N : Int) =
      (((j + (c - 1) * (J + 1)) * N : Nat) : Int) :=
    (Int.natCast_mul _ N).symm
  have hv : symP s t J N c j e =
      3 * (N : Int) + 1 + (((s - 1) * N : Nat) : Int) +
        (((t - 1) * N : Nat) : Int) +
        (((j + (c - 1) * (J + 1)) * N : Nat) : Int) + e := by
    unfold symP symPB symR2 symR1
    rw [hs', ht', hc', hJ', ← Int.natCast_mul (c - 1) (J + 1), hr, hsN, htN, hrN]
  have hv' : (symP s t J N c j e).natAbs =
      3 * N + 1 + (s - 1) * N + (t - 1) * N + (e + (j + (c - 1) * (J + 1)) * N) := by
    rw [hv]
    omega
  refine ⟨by rw [hv]; omega, ?_⟩
  rw [hv']
  unfold genT
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e1 : 3 * N + 1 + (s - 1) * N + (t - 1) * N +
      (e + (j + (c - 1) * (J + 1)) * N) - 3 * N - (s - 1) * N - (t - 1) * N - 1 =
      e + (j + (c - 1) * (J + 1)) * N := by omega
  rw [e1, (dm N _ e he).1, (dm N _ e he).2,
    (dm (J + 1) (c - 1) j (by omega)).1, (dm (J + 1) (c - 1) j (by omega)).2]
  have e2 : c - 1 + 1 = c := by omega
  rw [e2]

theorem pairs_rng (M : Nat) (B top sh : Int) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (htB : top ≤ B) (hn : 0 ≤ B + top + 1) (x y z : Int)
    (hp : (x, y, z) ∈ exPairs M B top sh) :
    0 ≤ x ∧ x ≤ exN M B top - 1 ∧ 0 ≤ y ∧ y ≤ exN M B top - 1 ∧
      0 ≤ z ∧ z ≤ exN M B top - 1 := by
  obtain ⟨a1, a2, b1, b2, m1, m2, m3, hq⟩ := gmem_pairs M B top sh _ hp
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl, rfl⟩ := hq
  have := idx_lt M B top a1 b1 hM hB htB hn m1
  have := idx_lt M B top a2 b2 hM hB htB hn m2
  have := idx_lt M B top _ _ hM hB htB hn m3
  omega

/-- The truth assignment induced by lattice data `col`, `R`, `P`. -/
def symT (s t J N M : Nat) (B top : Int) (col : Nat → Int → Nat)
    (R P : Nat → Nat → Nat → Int → Prop) : Nat → Prop :=
  genT s t J N (fun e i => gC M B top col i (e : Int))
    (fun i j e => gR M B top R i j (e : Int))
    (fun c j e => gP M B top P c j (e : Int))

/-- Generic satisfiability of `symClauses s t B J top` from lattice data obeying the
lattice forms of clauses K2–K7. -/
theorem sym_sat (s t B J M : Nat) (top : Int) (hMst : s * t - t - 1 = M)
    (hs : 3 ≤ s) (ht : 2 ≤ t) (hM : 1 ≤ M) (htB : top ≤ (B : Int))
    (hn : 0 ≤ (B : Int) + top + 1) (hMt : -(M : Int) ≤ top)
    (col : Nat → Int → Nat) (R P : Nat → Nat → Nat → Int → Prop)
    (hcol : ∀ a b, GMem M B top a b → 1 ≤ col a b ∧ col a b ≤ 3)
    (h2 : ∀ i : Nat, (i = 1 ∨ i = 2) → ∀ a b, GMem M B top a b →
      col a b = i → R i 1 a b)
    (h3 : ∀ i k : Nat, (i = 1 ∧ k = s) ∨ (i = 2 ∧ k = t) →
      ∀ j : Nat, 2 ≤ j → j ≤ k - 1 → ∀ (a1 a2 : Nat) (b1 b2 : Int),
        GMem M B top a1 b1 → GMem M B top a2 b2 →
        GMem M B top (a1 + a2) (b1 + b2) → R i (j - 1) a1 b1 →
        col a2 b2 = i → R i j (a1 + a2) (b1 + b2))
    (h4 : ∀ i k : Nat, (i = 1 ∧ k = s) ∨ (i = 2 ∧ k = t) →
      ∀ a b, GMem M B top a b → R i (k - 1) a b → col a b = i → False)
    (h5 : ∀ c : Nat, 1 ≤ c → c ≤ B → c ≤ M → col 0 c = 3 →
      P c 0 c (-(c : Int)))
    (h6 : ∀ c : Nat, 1 ≤ c → c ≤ B → c ≤ M → ∀ j : Nat, 1 ≤ j → j ≤ J →
      ∀ (a1 a2 : Nat) (b1 b2 : Int), GMem M B top a1 b1 → GMem M B top a2 b2 →
        GMem M B top (a1 + a2) (b1 + b2 - c) → P c (j - 1) a1 b1 →
        col a2 b2 = 3 → P c j (a1 + a2) (b1 + b2 - c))
    (h7 : ∀ c : Nat, 1 ≤ c → c ≤ B → c ≤ M → ∀ j : Nat, j ≤ J →
      ∀ a b, GMem M B top a b → P c j a b → col a b = 3 → False) :
    Satisfiable (symClauses s t B J top) := by
  have hB : (0 : Int) ≤ (B : Int) := by omega
  have hm0 := Int.mul_nonneg (show (0 : Int) ≤ (M : Int) - 1 by omega)
    (show 0 ≤ 2 * (B : Int) + 1 by omega)
  have hE := exN_eq M B top hM
  obtain ⟨N, hN⟩ : ∃ N : Nat, exN M B top = (N : Int) :=
    ⟨(exN M B top).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hidx : ∀ a b, GMem M B top a b →
      0 ≤ exIndex B a b ∧ exIndex B a b ≤ (N : Int) - 1 := by
    intro a b g
    have := idx_lt M B top a b hM hB htB hn g
    rw [hN] at this
    exact this
  have hpr : ∀ (sh x y z : Int), (x, y, z) ∈ exPairs M B top sh →
      0 ≤ x ∧ x ≤ (N : Int) - 1 ∧ 0 ≤ y ∧ y ≤ (N : Int) - 1 ∧
        0 ≤ z ∧ z ≤ (N : Int) - 1 := by
    intro sh x y z hm
    have := pairs_rng M B top sh hM hB htB hn x y z hm
    rw [hN] at this
    exact this
  have hC : ∀ i : Nat, 1 ≤ i → i ≤ 3 → ∀ e : Int, 0 ≤ e → e ≤ (N : Int) - 1 →
      0 < symCol e i ∧ (symT s t J N M B top col R P (symCol e i).natAbs ↔
        gC M B top col i e) := by
    intro i hi1 hi3 e he0 he1
    obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    exact col_dec s t J N _ _ _ k i (by omega) hi1 hi3
  have hR1 : ∀ j e : Int, 1 ≤ j → j ≤ (s : Int) - 1 → 0 ≤ e →
      e ≤ (N : Int) - 1 → 0 < symR s N 1 j e ∧
        (symT s t J N M B top col R P (symR s N 1 j e).natAbs ↔
          gR M B top R 1 j.toNat e) := by
    intro j e hj1 hj2 he0 he1
    obtain ⟨q, rfl⟩ : ∃ q : Nat, j = (q : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    have e1 : ((q : Int) + 1).toNat = q + 1 := by omega
    rw [e1]
    exact r1_dec s t J N _ _ _ q k (by omega) (by omega)
  have hR2 : ∀ j e : Int, 1 ≤ j → j ≤ (t : Int) - 1 → 0 ≤ e →
      e ≤ (N : Int) - 1 → 0 < symR s N 2 j e ∧
        (symT s t J N M B top col R P (symR s N 2 j e).natAbs ↔
          gR M B top R 2 j.toNat e) := by
    intro j e hj1 hj2 he0 he1
    obtain ⟨q, rfl⟩ : ∃ q : Nat, j = (q : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    have e1 : ((q : Int) + 1).toNat = q + 1 := by omega
    rw [e1]
    exact r2_dec s t J N _ _ _ q k (by omega) (by omega) (by omega)
  have hP : ∀ c : Nat, 1 ≤ c → ∀ j e : Int, 0 ≤ j → j ≤ (J : Int) → 0 ≤ e →
      e ≤ (N : Int) - 1 → 0 < symP s t J N c j e ∧
        (symT s t J N M B top col R P (symP s t J N c j e).natAbs ↔
          gP M B top P c j.toNat e) := by
    intro c hc j e hj0 hj1 he0 he1
    obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) := ⟨j.toNat, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    have e1 : (m : Int).toNat = m := by omega
    rw [e1]
    exact p_dec s t J N _ _ _ c m k (by omega) (by omega) hc (by omega) (by omega)
  refine sat_of_holds _ (symT s t J N M B top col R P) ?_
  intro cl hcl
  unfold symClauses at hcl
  rw [hMst, hN] at hcl
  rw [List.mem_append, List.mem_append, List.mem_append] at hcl
  rcases hcl with ((h | h) | h) | h
  · exact k1_shape _ N (gC M B top col 1) (gC M B top col 2) (gC M B top col 3)
      (hC 1 (by decide) (by decide)) (hC 2 (by decide) (by decide))
      (hC 3 (by decide) (by decide)) (gc_ex M B top col hcol)
      (gc_uq M B top hB htB col 1 2 (by decide))
      (gc_uq M B top hB htB col 1 3 (by decide))
      (gc_uq M B top hB htB col 2 3 (by decide)) cl h
  · refine kr_shape _ s N _ 1 s (by omega) (gC M B top col 1)
      (fun j e => gR M B top R 1 j.toNat e) (hC 1 (by decide) (by decide)) hR1
      (hpr 0) ?_ ?_ ?_ cl h
    · exact fun e hc => gr_k2 M B top col R 1 (h2 1 (Or.inl rfl)) e hc
    · intro j hj1 hj2 e f g hm hr hc
      obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) := ⟨j.toNat, by omega⟩
      have e1 : ((m : Int) - 1).toNat = m - 1 := by omega
      have e2 : (m : Int).toNat = m := by omega
      rw [e1] at hr
      rw [e2]
      exact gr_k3 M B top hB htB col R 1 m
        (h3 1 s (Or.inl ⟨rfl, rfl⟩) m (by omega) (by omega)) e f g hm hr hc
    · intro e hr hc
      have e1 : ((s : Int) - 1).toNat = s - 1 := by omega
      rw [e1] at hr
      exact gr_k4 M B top hB htB col R 1 s (fun _ => hs)
        (h4 1 s (Or.inl ⟨rfl, rfl⟩)) e hr hc
  · refine kr_shape _ s N _ 2 t (by omega) (gC M B top col 2)
      (fun j e => gR M B top R 2 j.toNat e) (hC 2 (by decide) (by decide)) hR2
      (hpr 0) ?_ ?_ ?_ cl h
    · exact fun e hc => gr_k2 M B top col R 2 (h2 2 (Or.inr rfl)) e hc
    · intro j hj1 hj2 e f g hm hr hc
      obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) := ⟨j.toNat, by omega⟩
      have e1 : ((m : Int) - 1).toNat = m - 1 := by omega
      have e2 : (m : Int).toNat = m := by omega
      rw [e1] at hr
      rw [e2]
      exact gr_k3 M B top hB htB col R 2 m
        (h3 2 t (Or.inr ⟨rfl, rfl⟩) m (by omega) (by omega)) e f g hm hr hc
    · intro e hr hc
      have e1 : ((t : Int) - 1).toNat = t - 1 := by omega
      rw [e1] at hr
      exact gr_k4 M B top hB htB col R 2 t (fun h => absurd h (by decide))
        (h4 2 t (Or.inr ⟨rfl, rfl⟩)) e hr hc
  · rw [List.mem_flatMap] at h
    obtain ⟨c, hc, h⟩ := h
    rw [mem_nrange] at hc
    have hc1 : 1 ≤ c := hc.1
    have hcB : c ≤ B := by omega
    have hcM : c ≤ M := by omega
    have g0 : GMem M B top 0 c := ⟨by omega,
      by unfold exLo; rw [ite_eq_left rfl]; omega,
      by unfold exHi; rw [ite_eq_right (by omega)]; omega⟩
    have g1 : GMem M B top c (-(c : Int)) := ⟨hcM,
      by unfold exLo; rw [ite_eq_right (by omega)]; omega,
      by unfold exHi; split <;> omega⟩
    refine kp_shape _ s t J M B top N c (gC M B top col 3)
      (fun j e => gP M B top P c j.toNat e) (hC 3 (by decide) (by decide))
      (hP c hc1) (hidx 0 c g0) (hidx c _ g1) (hpr c) ?_ ?_ ?_ cl h
    · exact fun hc3 => gp_k5 M B top hB htB col P c g0 g1 (h5 c hc1 hcB hcM) hc3
    · intro j hj1 hj2 x y z hm hx hy
      obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) := ⟨j.toNat, by omega⟩
      have e1 : ((m : Int) - 1).toNat = m - 1 := by omega
      have e2 : (m : Int).toNat = m := by omega
      rw [e1] at hx
      rw [e2]
      exact gp_k6 M B top hB htB col P c m
        (h6 c hc1 hcB hcM m (by omega) (by omega)) x y z hm hx hy
    · intro j hj0 hj1 x hx hy
      obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) := ⟨j.toNat, by omega⟩
      have e2 : (m : Int).toNat = m := by omega
      rw [e2] at hx
      exact gp_k7 M B top hB htB col P c m (h7 c hc1 hcB hcM m (by omega)) x hx hy

end SchurT2

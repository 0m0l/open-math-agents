import OMAReductions.R_arxiv_2609_06717_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction arxiv-2609.06717.R1.H1.R1.

/-!
# A reduction of `arxiv-2609.06717.R1.H1`

The target compares, for `k ≤ 2n + 6`, the indecomposable 1324-avoiders of length `n` with `k`
inversions with the 1324-avoiders of length `n + 1` with `k` inversions and at most two
components.

This file formalizes the injection `f` of Linusson and Verkama (arXiv:2408.15075, Section 3,
Theorem 3.7) on the almost decomposable permutations: it is defined, shown to keep 1324-avoidance
and the inversion number, to land among the permutations with at most two components, and to be
injective (`card_le_of_almost_decomposable`). No bound on the number of inversions is used there.

Two statements remain.

* `H1`: the structure theorem of Linusson and Verkama (their Theorem 2.6): an indecomposable
  1324-avoider with at most `2n - 7` inversions is almost decomposable. It is a statement about
  single permutations, with no counting.
* `H2`: the target on the thirteen diagonals `2n - 6 ≤ k ≤ 2n + 6` added by Meng
  (arXiv:2609.06717v2, Theorem 1.2).
-/

namespace OMA.R_arxiv_2609_06717_R1_H1_R1

open OMA.S_arxiv_2609_06717

/-! ### Four-point form of 1324-avoidance -/

theorem avoids_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    Avoids1324 w ↔ ¬ (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a < w c ∧ w c < w b ∧ w b < w d) := by
  unfold Avoids1324
  apply not_congr
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), hv⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hv⟩
    refine ⟨![a, b, c, d], ?_, hv⟩
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> assumption

/-! ### The inverse symmetry -/

theorem avoids_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Avoids1324 w.symm ↔ Avoids1324 w := by
  have key : ∀ v : Equiv.Perm (Fin n), Avoids1324 v.symm → Avoids1324 v := by
    intro v h
    rw [avoids_iff] at h ⊢
    rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    refine h ⟨v a, v c, v b, v d, h1, h2, h3, ?_, ?_, ?_⟩
    · simpa using hab
    · simpa using hbc
    · simpa using hcd
  exact ⟨key w, fun h => key w.symm h⟩

theorem inversions_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions w.symm = inversions w := by
  classical
  unfold inversions
  refine Finset.card_bij (fun ij _ => (w.symm ij.2, w.symm ij.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.2, by simpa using h.1⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (w.symm.injective h.2) (w.symm.injective h.1)
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(w y, w x), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.2, by simpa using h.1⟩

theorem cut_symm {n : ℕ} (w : Equiv.Perm (Fin n)) (t : ℕ) :
    (∀ i : Fin n, i.val < t ↔ (w.symm i).val < t) ↔ (∀ i : Fin n, i.val < t ↔ (w i).val < t) := by
  constructor
  · intro h i
    have h1 := h (w i)
    simp only [Equiv.symm_apply_apply] at h1
    exact h1.symm
  · intro h i
    have h1 := h (w.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-! ### The reverse-complement symmetry -/

theorem rc_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Fin.revPerm.trans w).trans Fin.revPerm) i = (w i.rev).rev := rfl

theorem rc_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Fin.revPerm.trans ((Fin.revPerm.trans w).trans Fin.revPerm)).trans Fin.revPerm = w := by
  apply Equiv.ext
  intro i
  rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]

theorem rc_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ((Fin.revPerm.trans w).trans Fin.revPerm).symm = (Fin.revPerm.trans w.symm).trans Fin.revPerm := by
  apply Equiv.ext
  intro i
  rw [Equiv.symm_apply_eq, rc_apply, rc_apply, Fin.rev_rev, Equiv.apply_symm_apply, Fin.rev_rev]

theorem avoids_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Avoids1324 ((Fin.revPerm.trans w).trans Fin.revPerm) ↔ Avoids1324 w := by
  have key : ∀ v : Equiv.Perm (Fin n),
      Avoids1324 ((Fin.revPerm.trans v).trans Fin.revPerm) → Avoids1324 v := by
    intro v h
    rw [avoids_iff] at h ⊢
    rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    refine h ⟨d.rev, c.rev, b.rev, a.rev, Fin.rev_lt_rev.2 hcd, Fin.rev_lt_rev.2 hbc,
      Fin.rev_lt_rev.2 hab, ?_, ?_, ?_⟩
    · rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]
      exact Fin.rev_lt_rev.2 h3
    · rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]
      exact Fin.rev_lt_rev.2 h2
    · rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]
      exact Fin.rev_lt_rev.2 h1
  refine ⟨key w, fun h => key _ ?_⟩
  rwa [rc_rc]

theorem inversions_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions ((Fin.revPerm.trans w).trans Fin.revPerm) = inversions w := by
  classical
  unfold inversions
  refine Finset.card_bij (fun ij _ => (ij.2.rev, ij.1.rev)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rc_apply, Fin.rev_lt_rev] at h ⊢
    exact h
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(y.rev, x.rev), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rc_apply, Fin.rev_lt_rev, Fin.rev_rev]
    exact h

theorem cut_rc {n : ℕ} (w : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (∀ i : Fin n, i.val < t ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ↔
      (∀ i : Fin n, i.val < n - t ↔ (w i).val < n - t) := by
  constructor
  · intro h i
    have h1 := h i.rev
    rw [rc_apply, Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h1
    have h2 := i.isLt
    have h3 := (w i).isLt
    omega
  · intro h i
    have h1 := h i.rev
    rw [rc_apply, Fin.val_rev]
    rw [Fin.val_rev] at h1
    have h2 := i.isLt
    have h3 := (w i.rev).isLt
    omega

/-! ### Transport of the cut conditions -/

theorem indec_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w.symm i).val < t) ↔
    (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) := by
  simp only [cut_symm]

theorem indec_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ↔
    (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) := by
  constructor
  · rintro ⟨t, h0, hn, h⟩
    exact ⟨n - t, by omega, by omega, (cut_rc w hn.le).1 h⟩
  · rintro ⟨t, h0, hn, h⟩
    refine ⟨n - t, by omega, by omega, (cut_rc w (by omega)).2 ?_⟩
    rwa [Nat.sub_sub_self hn.le]

theorem two_cut_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ i : Fin n, i.val < t ↔ (w.symm i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (w.symm i).val < u)) ↔
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ i : Fin n, i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (w i).val < u)) := by
  simp only [cut_symm]

theorem two_cut_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧
      (∀ i : Fin n, i.val < t ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < u)) ↔
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ i : Fin n, i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (w i).val < u)) := by
  constructor
  · rintro ⟨t, u, h0, htu, hn, ht, hu⟩
    exact ⟨n - u, n - t, by omega, by omega, by omega, (cut_rc w hn.le).1 hu,
      (cut_rc w (by omega)).1 ht⟩
  · rintro ⟨t, u, h0, htu, hn, ht, hu⟩
    refine ⟨n - u, n - t, by omega, by omega, by omega, (cut_rc w (by omega)).2 ?_,
      (cut_rc w (by omega)).2 ?_⟩
    · rwa [Nat.sub_sub_self hn.le]
    · rwa [Nat.sub_sub_self (by omega)]

/-! ### Transport of the four deletion conditions -/

theorem d2_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ↔
    (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w.symm i < w.symm j) := by
  constructor
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi him hj => h (w.symm i) (w.symm j) ?_ ?_ ?_⟩
    · simpa using hi
    · simpa using him
    · simpa using hj
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi him hj => ?_⟩
    have h3 := h (w i) (w j) hi him hj
    simpa using h3

theorem d3_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ↔
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val →
      ((Fin.revPerm.trans w).trans Fin.revPerm) i < ((Fin.revPerm.trans w).trans Fin.revPerm) j) := by
  constructor
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨n - m, by omega, by omega, fun i j hi him hj => ?_⟩
    rw [rc_apply, rc_apply, Fin.rev_lt_rev]
    have e1 := Fin.val_rev i
    have e2 := Fin.val_rev j
    have e3 := i.isLt
    have e4 := j.isLt
    exact h j.rev i.rev (by omega) (by omega) (by omega)
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨n - m, by omega, by omega, fun i j hi hj hjn => ?_⟩
    have e1 := Fin.val_rev i
    have e2 := Fin.val_rev j
    have e3 := i.isLt
    have e4 := j.isLt
    have h3 := h j.rev i.rev (by omega) (by omega) (by omega)
    rw [rc_apply, rc_apply, Fin.rev_lt_rev, Fin.rev_rev, Fin.rev_rev] at h3
    exact h3

theorem d4_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j) ↔
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w.symm i < w.symm j) := by
  constructor
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi hj hjn => h (w.symm i) (w.symm j) ?_ ?_ ?_⟩
    · simpa using hi
    · simpa using hj
    · simpa using hjn
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi hj hjn => ?_⟩
    have h3 := h (w i) (w j) hi hj hjn
    simpa using h3

/-! ### Two counting lemmas for a block of positions -/

theorem block_small {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h : ∀ u ∈ S, ∀ x, x ∉ S → w u < w x) : ∀ u ∈ S, (w u).val < S.card := by
  classical
  intro u hu
  have hsub : (Finset.Iic (w u)).image w.symm ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [Finset.mem_Iic] at hv
    by_contra hxS
    have h1 := h u hu _ hxS
    rw [Equiv.apply_symm_apply] at h1
    exact absurd hv (not_le.2 h1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ w.symm.injective, Fin.card_Iic] at hcard
  omega

theorem block_large {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h1 : ∀ u ∈ S, (w u).val < S.card) : ∀ x, x ∉ S → S.card ≤ (w x).val := by
  classical
  intro x hx
  by_contra hlt
  have hlt' : (w x).val < S.card := not_le.1 hlt
  have hcn : S.card < n := by
    have h2 := Finset.card_le_univ (insert x S)
    rw [Finset.card_insert_of_notMem hx, Fintype.card_fin] at h2
    omega
  have hsub : (insert x S).image w ⊆ Finset.Iio (⟨S.card, hcn⟩ : Fin n) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    rw [Finset.mem_Iio, Fin.lt_def]
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hlt'
    · exact h1 y hy
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ w.injective, Finset.card_insert_of_notMem hx,
    Fin.card_Iio] at hcard
  simp at hcard

/-! ### Value formulas -/

theorem succAbove_val {n : ℕ} (q : Fin (n + 1)) (v : Fin n) :
    (q.succAbove v).val = if v.val < q.val then v.val else v.val + 1 := by
  rcases lt_or_ge v.castSucc q with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h, if_neg (by simpa [Fin.le_def] using h)]
    rfl

theorem swap_val {m : ℕ} (x y z : Fin m) :
    (Equiv.swap x y z).val =
      if z.val = x.val then y.val else if z.val = y.val then x.val else z.val := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff]


/-! ### The map on permutations whose first deletion is decomposable

`w` has first value `a`; its positions `1 .. t` carry the values `0 .. t - 1`. The image `σ` keeps
the first value, keeps positions `1 .. t`, gets a new point at position `t + 1` with value `t`,
and shifts the rest up by one, except that the old value `a - 1` jumps over `a`. -/

section core

variable {n : ℕ} {w : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} {t a : ℕ}

variable (hW : 0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val))

include hW

private lemma val_ne_a (i : Fin n) (hi : 0 < i.val) : (w i).val ≠ a := by
  intro h
  have htn := hW.2.1
  have h0 := hW.2.2.2.1 ⟨0, by omega⟩ rfl
  have h1 : w i = w ⟨0, by omega⟩ := Fin.ext (by rw [h, h0])
  have h2 := congrArg Fin.val (w.injective h1)
  simp only at h2
  omega

private lemma a_lt : a < n := by
  have htn := hW.2.1
  have h0 := hW.2.2.2.1 ⟨0, by omega⟩ rfl
  have h1 := (w ⟨0, by omega⟩).isLt
  omega

private lemma exists_corr (p : Fin (n + 1)) (hp : p.val ≠ t + 1) :
    ∃ i : Fin n, (i.val ≤ t ∧ p.val = i.val) ∨ (t < i.val ∧ p.val = i.val + 1) := by
  have htn := hW.2.1
  have hpn := p.isLt
  by_cases h : p.val ≤ t
  · exact ⟨⟨p.val, by omega⟩, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨⟨p.val - 1, by omega⟩, Or.inr ⟨by simp only []; omega, by simp only []; omega⟩⟩

private lemma exists_sigma : ∃ σ : Equiv.Perm (Fin (n + 1)),
    (∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧
    (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
    (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
      (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1) := by
  have han := a_lt hW
  have htn := hW.2.1
  have hat := hW.2.2.1
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q.val = t := ⟨⟨t, by omega⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1), x.val = a := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), y.val = a + 1 := ⟨⟨a + 1, by omega⟩, rfl⟩
  have hs : ∀ i : Fin n, (((finSuccEquiv' p).trans ((Equiv.optionCongr w).trans
      ((finSuccEquiv' q).symm.trans (Equiv.swap x y)))) (p.succAbove i)).val =
      (Equiv.swap x y (q.succAbove (w i))).val := by
    intro i
    simp
  have hpv : (((finSuccEquiv' p).trans ((Equiv.optionCongr w).trans
      ((finSuccEquiv' q).symm.trans (Equiv.swap x y)))) p).val = (Equiv.swap x y q).val := by
    simp
  refine ⟨(finSuccEquiv' p).trans ((Equiv.optionCongr w).trans
      ((finSuccEquiv' q).symm.trans (Equiv.swap x y))), ?_, ?_, ?_⟩
  · intro i j hi hj
    have e1 : j = p.succAbove i := by
      apply Fin.ext
      rw [succAbove_val, if_pos (by omega)]
      exact hj
    rw [e1, hs, swap_val, succAbove_val]
    have h0 := hW.2.2.2.1 i
    have hB := hW.2.2.2.2.1 i
    split_ifs <;> omega
  · intro j hj
    have e1 : j = p := Fin.ext (by omega)
    rw [e1, hpv, swap_val]
    split_ifs <;> omega
  · intro i j hi hj
    have e1 : j = p.succAbove i := by
      apply Fin.ext
      rw [succAbove_val, if_neg (by omega)]
      exact hj
    rw [e1, hs, swap_val, succAbove_val]
    have hE := hW.2.2.2.2.2 i hi
    have hne := val_ne_a hW i (by omega)
    split_ifs <;> omega

variable (hS : (∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧
      (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
        (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))

include hS

private lemma corr_summary (i : Fin n) (j : Fin (n + 1))
    (hc : (i.val ≤ t ∧ j.val = i.val) ∨ (t < i.val ∧ j.val = i.val + 1)) :
    (i.val ≤ t ∧ j.val = i.val ∧ (σ j).val = (w i).val ∧ (i.val = 0 → (w i).val = a) ∧
      (0 < i.val → (w i).val < t)) ∨
    (t < i.val ∧ j.val = i.val + 1 ∧ t ≤ (w i).val ∧ (w i).val ≠ a ∧
      (((w i).val + 1 = a ∧ (σ j).val = a + 1) ∨
        ((w i).val + 1 ≠ a ∧ (σ j).val = (w i).val + 1))) := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, hS.1 i j h1 h2, hW.2.2.2.1 i, fun h => hW.2.2.2.2.1 i h h1⟩
  · have h3 := hS.2.2 i j h1 h2
    have h4 := val_ne_a hW i (by omega)
    refine Or.inr ⟨h1, h2, hW.2.2.2.2.2 i h1, h4, ?_⟩
    by_cases h5 : (w i).val + 1 = a
    · rw [if_pos h5] at h3
      exact Or.inl ⟨h5, h3⟩
    · rw [if_neg h5] at h3
      exact Or.inr ⟨h5, h3⟩

private lemma sigma_class (q : Fin (n + 1)) :
    (q.val = 0 ∧ (σ q).val = a) ∨ (0 < q.val ∧ q.val ≤ t ∧ (σ q).val < t) ∨
    (q.val = t + 1 ∧ (σ q).val = t) ∨ (t + 1 < q.val ∧ t + 1 ≤ (σ q).val) := by
  by_cases hq : q.val = t + 1
  · exact Or.inr (Or.inr (Or.inl ⟨hq, hS.2.1 q hq⟩))
  · obtain ⟨i, hc⟩ := exists_corr hW q hq
    have hs := corr_summary hW hS i q hc
    omega

private lemma avoids_sigma (hav : Avoids1324 w) : Avoids1324 σ := by
  rw [avoids_iff] at hav ⊢
  rintro ⟨p1, p2, p3, p4, h12, h23, h34, v13, v32, v24⟩
  rw [Fin.lt_def] at h12 h23 h34 v13 v32 v24
  have ht0 := hW.1
  have htn := hW.2.1
  have hat := hW.2.2.1
  have c1 := sigma_class hW hS p1
  have c2 := sigma_class hW hS p2
  have c3 := sigma_class hW hS p3
  have c4 := sigma_class hW hS p4
  have hp2 : p2.val ≠ t + 1 := by omega
  have hp3 : p3.val ≠ t + 1 := by omega
  obtain ⟨q1, hq1, hq12, hq13⟩ : ∃ q1 : Fin (n + 1), q1.val ≠ t + 1 ∧ q1.val < p2.val ∧
      (σ q1).val < (σ p3).val := by
    by_cases h : p1.val = t + 1
    · obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
      have cr := sigma_class hW hS r
      exact ⟨r, by omega, by omega, by omega⟩
    · exact ⟨p1, h, h12, v13⟩
  obtain ⟨q4, hq4, hq34, hq24⟩ : ∃ q4 : Fin (n + 1), q4.val ≠ t + 1 ∧ p3.val < q4.val ∧
      (σ p2).val < (σ q4).val := by
    by_cases h : p4.val = t + 1
    · obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r.val = n := ⟨⟨n, by omega⟩, rfl⟩
      have cr := sigma_class hW hS r
      exact ⟨r, by omega, by omega, by omega⟩
    · exact ⟨p4, h, h34, v24⟩
  clear c1 c4 v13 v24 h12 h34
  obtain ⟨i1, k1⟩ := exists_corr hW q1 hq1
  obtain ⟨i2, k2⟩ := exists_corr hW p2 hp2
  obtain ⟨i3, k3⟩ := exists_corr hW p3 hp3
  obtain ⟨i4, k4⟩ := exists_corr hW q4 hq4
  have s1 := corr_summary hW hS i1 q1 k1
  have s2 := corr_summary hW hS i2 p2 k2
  have s3 := corr_summary hW hS i3 p3 k3
  have s4 := corr_summary hW hS i4 q4 k4
  clear k1 k2 k3 k4 c2 c3
  apply hav
  by_cases hflip : i1.val = 0 ∧ (w i3).val + 1 = a
  · obtain ⟨r, hr⟩ : ∃ r : Fin n, r.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have hr1 := hW.2.2.2.2.1 r (by omega) (by omega)
    refine ⟨r, i2, i3, i4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
  · refine ⟨i1, i2, i3, i4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega

private lemma cut_sigma
    (hind : ¬ ∃ s : ℕ, 0 < s ∧ s < n ∧ ∀ i : Fin n, i.val < s ↔ (w i).val < s)
    (s : ℕ) (hs0 : 0 < s) (hsn : s < n + 1)
    (hc : ∀ j : Fin (n + 1), j.val < s ↔ (σ j).val < s) : s = a + 1 := by
  by_contra hne
  have han := a_lt hW
  have ht0 := hW.1
  have htn := hW.2.1
  have hat := hW.2.2.1
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have c0 := sigma_class hW hS j0
  have h0 := hc j0
  apply hind
  refine ⟨s - 1, by omega, by omega, fun i => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1),
      (i.val ≤ t ∧ j.val = i.val) ∨ (t < i.val ∧ j.val = i.val + 1) := by
    have hin := i.isLt
    by_cases h : i.val ≤ t
    · exact ⟨⟨i.val, by omega⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨i.val + 1, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have sj := corr_summary hW hS i j hj
  have cj := hc j
  omega

private lemma no_two_cuts
    (hind : ¬ ∃ s : ℕ, 0 < s ∧ s < n ∧ ∀ i : Fin n, i.val < s ↔ (w i).val < s) :
    ¬ ∃ s u : ℕ, 0 < s ∧ s < u ∧ u < n + 1 ∧
      (∀ j : Fin (n + 1), j.val < s ↔ (σ j).val < s) ∧
      (∀ j : Fin (n + 1), j.val < u ↔ (σ j).val < u) := by
  rintro ⟨s, u, h0, hsu, hun, hs, hu⟩
  have e1 := cut_sigma hW hS hind s h0 (by omega) hs
  have e2 := cut_sigma hW hS hind u (by omega) hun hu
  omega

end core

section core_inv

variable {n : ℕ} {w : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} {t a : ℕ}

variable (hW : 0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val))
  (hS : (∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧
      (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
        (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))

include hW hS

/-- The inversions of `w` and of its image correspond one to one: the pair (first entry, entry
with value `a - 1`) is replaced by the pair (first entry, new point). -/
private lemma inversions_sigma : inversions σ = inversions w := by
  classical
  have ht0 := hW.1
  have htn := hW.2.1
  have hat := hW.2.2.1
  have han := a_lt hW
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hc : ∀ i : Fin n, (i.val ≤ t ∧ (p.succAbove i).val = i.val) ∨
      (t < i.val ∧ (p.succAbove i).val = i.val + 1) := by
    intro i
    rw [succAbove_val]
    split_ifs <;> omega
  have hsum := fun i : Fin n => corr_summary hW hS i (p.succAbove i) (hc i)
  have hz := hS.2.1 p hp
  unfold inversions
  symm
  refine Finset.card_bij (fun xy _ => if xy.1.val = 0 ∧ (w xy.2).val + 1 = a
    then (p.succAbove i0, p) else (p.succAbove xy.1, p.succAbove xy.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨hxy, hw⟩ := h
    rw [Fin.lt_def] at hxy hw
    have sx := hsum x
    have sy := hsum y
    split_ifs with hf
    · have s0 := hsum i0
      dsimp only
      constructor
      · rw [Fin.lt_def]; omega
      · rw [Fin.lt_def]; omega
    · dsimp only
      constructor
      · rw [Fin.lt_def]; omega
      · rw [Fin.lt_def]; omega
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ heq
    simp only at heq
    split_ifs at heq with h1 h2 h2
    · rw [Prod.mk.injEq]
      exact ⟨Fin.ext (by omega), w.injective (Fin.ext (by omega))⟩
    · exact absurd (congrArg Prod.snd heq).symm (Fin.succAbove_ne p y')
    · exact absurd (congrArg Prod.snd heq) (Fin.succAbove_ne p y)
    · exact Prod.ext ((Fin.strictMono_succAbove p).injective (congrArg Prod.fst heq))
        ((Fin.strictMono_succAbove p).injective (congrArg Prod.snd heq))
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨huv, hσ⟩ := h
    rw [Fin.lt_def] at huv hσ
    by_cases hv : v = p
    · rw [hv] at huv hσ
      have cu := sigma_class hW hS u
      obtain ⟨e, he⟩ : ∃ e : Fin n, (w e).val + 1 = a :=
        ⟨w.symm ⟨a - 1, by omega⟩, by rw [Equiv.apply_symm_apply]; simp only []; omega⟩
      have h0 := hW.2.2.2.1 i0 hi0
      have he0 : 0 < e.val := by
        by_contra hcon
        have h1 := hW.2.2.2.1 e (by omega)
        omega
      refine ⟨(i0, e), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rw [Fin.lt_def]; omega
        · rw [Fin.lt_def]; omega
      · have s0 := hsum i0
        simp only [hi0, he, and_self, if_true]
        rw [hv]
        exact Prod.ext (Fin.ext (by simp only []; omega)) rfl
    · by_cases hu : u = p
      · exfalso
        rw [hu] at huv hσ
        have cv := sigma_class hW hS v
        omega
      · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hu
        obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hv
        have sx := hsum x
        have sy := hsum y
        have hnf : ¬ (x.val = 0 ∧ (w y).val + 1 = a) := by
          intro hf
          omega
        refine ⟨(x, y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rw [Fin.lt_def]; omega
          · rw [Fin.lt_def]; omega
        · simp only [hnf, if_false]

end core_inv

/-! ### From the deletion condition to the block structure -/

private lemma structure_of_d1 {n : ℕ} (w : Equiv.Perm (Fin n))
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (hD : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) :
    ∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) := by
  classical
  obtain ⟨m, hm1, hmn, hm⟩ := hD
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hex : ∃ s : ℕ, 0 < s ∧ s + 1 < n ∧
      ∀ i : Fin n, 0 < i.val → i.val ≤ s → (w i).val < s := by
    refine ⟨m - 1, by omega, by omega, ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
    have hScard : (Finset.Ioc i0 b).card = m - 1 := by
      rw [Fin.card_Ioc]
      omega
    have hmem : ∀ x : Fin n, x ∈ Finset.Ioc i0 b ↔ 0 < x.val ∧ x.val < m := by
      intro x
      rw [Finset.mem_Ioc, Fin.lt_def, Fin.le_def]
      omega
    have hbelow : ∀ u ∈ Finset.Ioc i0 b, ∀ x, x ∉ Finset.Ioc i0 b → w u < w x := by
      intro u hu x hx
      rw [hmem] at hu hx
      by_cases hxm : m ≤ x.val
      · exact hm u x hu.1 hu.2 hxm
      · have hx0 : x = i0 := Fin.ext (by omega)
        rw [hx0]
        by_cases hcase : ∃ e : Fin n, m ≤ e.val ∧ w e < w i0
        · obtain ⟨e, he, hlt⟩ := hcase
          exact lt_trans (hm u e hu.1 hu.2 he) hlt
        · exfalso
          apply hind
          obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val = m := ⟨⟨m, hmn⟩, rfl⟩
          have hmem' : ∀ y : Fin n, y ∈ Finset.Iio c ↔ y.val < m := by
            intro y
            rw [Finset.mem_Iio, Fin.lt_def]
            omega
          have hcard' : (Finset.Iio c).card = m := by
            rw [Fin.card_Iio]
            exact hc
          have hb' : ∀ u ∈ Finset.Iio c, ∀ y, y ∉ Finset.Iio c → w u < w y := by
            intro u hu y hy
            rw [hmem'] at hu hy
            by_cases hu0 : u.val = 0
            · have hu0' : u = i0 := Fin.ext (by omega)
              rw [hu0']
              have h1 : ¬ (w y < w i0) := fun h => hcase ⟨y, by omega, h⟩
              have h2 : w i0 ≠ w y := by
                intro h
                have h3 := congrArg Fin.val (w.injective h)
                omega
              exact lt_of_le_of_ne (not_lt.1 h1) h2
            · exact hm u y (by omega) hu (by omega)
          have hsm := block_small w _ hb'
          have hlg := block_large w _ hsm
          refine ⟨m, by omega, hmn, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
          · have h1 := hsm i ((hmem' i).2 hi)
            omega
          · by_contra hcon
            have h1 := hlg i (fun h => hcon ((hmem' i).1 h))
            omega
    have hsm := block_small w _ hbelow
    intro i hi1 hi2
    have h1 := hsm i ((hmem i).2 ⟨hi1, by omega⟩)
    omega
  obtain ⟨t, ⟨ht0, htn, hB⟩, hmin⟩ : ∃ t : ℕ, (0 < t ∧ t + 1 < n ∧
      ∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      ∀ s : ℕ, s < t → ¬ (0 < s ∧ s + 1 < n ∧
        ∀ i : Fin n, 0 < i.val → i.val ≤ s → (w i).val < s) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = t := ⟨⟨t, by omega⟩, rfl⟩
  have hScard : (Finset.Ioc i0 b).card = t := by
    rw [Fin.card_Ioc]
    omega
  have hmem : ∀ x : Fin n, x ∈ Finset.Ioc i0 b ↔ 0 < x.val ∧ x.val ≤ t := by
    intro x
    rw [Finset.mem_Ioc, Fin.lt_def, Fin.le_def]
    omega
  have hlg := block_large w (Finset.Ioc i0 b) (fun u hu => by
    rw [hmem] at hu
    have h1 := hB u hu.1 hu.2
    omega)
  have hE : ∀ i : Fin n, t < i.val → t ≤ (w i).val := by
    intro i hi
    have h1 := hlg i (fun h => by
      rw [hmem] at h
      omega)
    omega
  have ha0 : t ≤ (w i0).val := by
    have h1 := hlg i0 (fun h => by
      rw [hmem] at h
      omega)
    omega
  have hat : t + 1 ≤ (w i0).val := by
    by_contra hcon
    apply hind
    refine ⟨t + 1, by omega, htn, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_cases hi0' : i.val = 0
      · have e : i = i0 := Fin.ext (by omega)
        rw [e]
        omega
      · have h1 := hB i (by omega) (by omega)
        omega
    · by_contra hcon2
      have h1 := hE i (by omega)
      have h2 : (w i).val ≠ (w i0).val := by
        intro h
        have h3 := congrArg Fin.val (w.injective (Fin.ext h))
        omega
      omega
  refine ⟨t, (w i0).val, ⟨ht0, htn, hat, ?_, hB, hE⟩, ?_⟩
  · intro i hi
    have e : i = i0 := Fin.ext (by omega)
    rw [e]
  · intro s hs0 hst
    by_contra hcon
    apply hmin s hst
    refine ⟨hs0, by omega, fun i h1 h2 => ?_⟩
    by_contra h3
    exact hcon ⟨i, h1, h2, not_lt.1 h3⟩

/-- The image of an indecomposable 1324-avoider whose first deletion is decomposable. -/
private lemma exists_image {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (hD : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), Avoids1324 σ ∧ inversions σ = inversions w ∧
      (¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (σ i).val < t) ∧ (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))) := by
  obtain ⟨t, a, hW, hmin⟩ := structure_of_d1 w hind hD
  obtain ⟨σ, hS⟩ := exists_sigma hW
  exact ⟨σ, avoids_sigma hW hS hav, inversions_sigma hW hS, no_two_cuts hW hS hind,
    t, a, hW, hmin, hS⟩

/-! ### Injectivity -/

private lemma image_injective {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : w = w' := by
  obtain ⟨t, a, hW, hmin, hS⟩ := h
  obtain ⟨t', a', hW', hmin', hS'⟩ := h'
  have key : ∀ (v v' : Equiv.Perm (Fin n)) (t t' a a' : ℕ), (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (v i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (v i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (v i).val)) → ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (v i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (v i).val + 1 = a then a + 1 else (v i).val + 1)) →
      (∀ s : ℕ, 0 < s → s < t' → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (v' i).val) → ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t' → j.val = i.val → (σ j).val = (v' i).val) ∧ (∀ j : Fin (n + 1), j.val = t' + 1 → (σ j).val = t') ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t' < i.val → j.val = i.val + 1 → (σ j).val = if (v' i).val + 1 = a' then a' + 1 else (v' i).val + 1)) → ¬ t < t' := by
    intro v v' t t' a a' hW hS hmin' hS' hlt
    obtain ⟨i, hi0, hit, hiv⟩ := hmin' t hW.1 hlt
    have hin := i.isLt
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
    have e1 := hS'.1 i j (by omega) hj
    have e2 := hS.1 i j hit hj
    have e3 := hW.2.2.2.2.1 i hi0 hit
    omega
  have htt : t = t' := by
    have h1 := key w w' t t' a a' hW hS hmin' hS'
    have h2 := key w' w t' t a' a hW' hS' hmin hS
    omega
  subst htt
  have htn := hW.2.1
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have haa : a = a' := by
    have e1 := hS.1 i0 j0 (by omega) (by omega)
    have e2 := hS'.1 i0 j0 (by omega) (by omega)
    have e3 := hW.2.2.2.1 i0 hi0
    have e4 := hW'.2.2.2.1 i0 hi0
    omega
  subst haa
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hin := i.isLt
  by_cases hi : i.val ≤ t
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
    rw [← hS.1 i j hi hj, ← hS'.1 i j hi hj]
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = i.val + 1 := ⟨⟨i.val + 1, by omega⟩, rfl⟩
    have e1 := hS.2.2 i j (by omega) hj
    have e2 := hS'.2.2 i j (by omega) hj
    have e3 := val_ne_a hW i (by omega)
    have e4 := val_ne_a hW' i (by omega)
    split_ifs at e1 e2 <;> omega

/-! ### The images of different cases do not collide -/

/-- An image of the first case is never the inverse of an image of the first case. -/
private lemma cross_inverse {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ.symm j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ.symm j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ.symm j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : False := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  obtain ⟨t', a', hW', -, hS'⟩ := h'
  have htn := hW.2.1
  have ht0 := hW.1
  have hat := hW.2.2.1
  have ht0' := hW'.1
  have hat' := hW'.2.2.1
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have c1 := sigma_class hW hS j0
  have c2 := sigma_class hW' hS' (σ j0)
  rw [Equiv.symm_apply_apply] at c2
  have c3 := sigma_class hW' hS' j0
  have c4 := sigma_class hW hS (σ.symm j0)
  rw [Equiv.apply_symm_apply] at c4
  omega

/-- If the reverse-complement of an image of the first case is again such an image, the second
preimage has a decomposable first deletion after reverse-complement. -/
private lemma cross_rc {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → ((Fin.revPerm.trans w').trans Fin.revPerm) i < ((Fin.revPerm.trans w').trans Fin.revPerm) j) := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  obtain ⟨t', a', hW', -, hS'⟩ := h'
  have ht0 := hW.1
  have htn := hW.2.1
  have htn' := hW'.2.1
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hL : (j0.rev).val = n := by
    rw [Fin.val_rev]
    omega
  have hlast : (σ j0.rev).val + a' = n := by
    have e1 := hS'.1 i0 j0 (by omega) (by omega)
    rw [rc_apply, Fin.val_rev] at e1
    have e2 := hW'.2.2.2.1 i0 hi0
    have e3 := (σ j0.rev).isLt
    omega
  have cL := sigma_class hW hS j0.rev
  have key : ∀ x : Fin n, (0 < x.val → x.val ≤ t → (((Fin.revPerm.trans w').trans Fin.revPerm) x).val < t) ∧
      (t < x.val → t ≤ (((Fin.revPerm.trans w').trans Fin.revPerm) x).val) := by
    intro x
    have hxn := x.isLt
    have hv : (((Fin.revPerm.trans w').trans Fin.revPerm) x).val + (w' x.rev).val + 1 = n := by
      rw [rc_apply, Fin.val_rev]
      have e := (w' x.rev).isLt
      omega
    have hi : x.rev.val + x.val + 1 = n := by
      rw [Fin.val_rev]
      omega
    by_cases hc : x.rev.val ≤ t'
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = x.rev.val := ⟨⟨x.rev.val, by omega⟩, rfl⟩
      have e1 := hS'.1 x.rev j hc hj
      rw [rc_apply, Fin.val_rev] at e1
      have hq : j.rev.val = x.val + 1 := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS j.rev
      have e3 := (σ j.rev).isLt
      omega
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = x.rev.val + 1 :=
        ⟨⟨x.rev.val + 1, by omega⟩, rfl⟩
      have e1 := hS'.2.2 x.rev j (by omega) hj
      rw [rc_apply, Fin.val_rev] at e1
      have hq : j.rev.val = x.val := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS j.rev
      have e3 := (σ j.rev).isLt
      split_ifs at e1 <;> omega
  refine ⟨t + 1, by omega, by omega, fun i j hi him hj => ?_⟩
  rw [Fin.lt_def]
  have k1 := (key i).1 hi (by omega)
  have k2 := (key j).2 (by omega)
  omega

/-- The same for the reverse-complement of the inverse. -/
private lemma cross_rc_inverse {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) :
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → ((Fin.revPerm.trans w').trans Fin.revPerm).symm i < ((Fin.revPerm.trans w').trans Fin.revPerm).symm j) := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  obtain ⟨t', a', hW', -, hS'⟩ := h'
  have ht0 := hW.1
  have htn := hW.2.1
  have htn' := hW'.2.1
  have han := a_lt hW
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hL : (j0.rev).val = n := by
    rw [Fin.val_rev]
    omega
  have hlast : (σ.symm j0.rev).val + a' = n := by
    have e1 := hS'.1 i0 j0 (by omega) (by omega)
    rw [rc_apply, Fin.val_rev] at e1
    have e2 := hW'.2.2.2.1 i0 hi0
    have e3 := (σ.symm j0.rev).isLt
    omega
  have cL := sigma_class hW hS (σ.symm j0.rev)
  rw [Equiv.apply_symm_apply] at cL
  have key : ∀ x : Fin n, (0 < x.val → x.val ≤ t → (((Fin.revPerm.trans w').trans Fin.revPerm).symm x).val < t) ∧
      (t < x.val → t ≤ (((Fin.revPerm.trans w').trans Fin.revPerm).symm x).val) := by
    intro x
    have hxn := x.isLt
    obtain ⟨y, hy⟩ : ∃ y : Fin n, ((Fin.revPerm.trans w').trans Fin.revPerm) y = x := ⟨((Fin.revPerm.trans w').trans Fin.revPerm).symm x, Equiv.apply_symm_apply _ x⟩
    have hyx : ((Fin.revPerm.trans w').trans Fin.revPerm).symm x = y := by
      rw [← hy, Equiv.symm_apply_apply]
    rw [hyx]
    have hyn := y.isLt
    have hwy : (w' y.rev).val + x.val + 1 = n := by
      have e := congrArg Fin.val hy
      rw [rc_apply, Fin.val_rev] at e
      have e' := (w' y.rev).isLt
      omega
    have hi : y.rev.val + y.val + 1 = n := by
      rw [Fin.val_rev]
      omega
    by_cases hc : y.rev.val ≤ t'
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = y.rev.val := ⟨⟨y.rev.val, by omega⟩, rfl⟩
      have e1 := hS'.1 y.rev j hc hj
      rw [rc_apply, Fin.val_rev] at e1
      have hr : j.rev.val = y.val + 1 := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS (σ.symm j.rev)
      rw [Equiv.apply_symm_apply] at cq
      have e3 := (σ.symm j.rev).isLt
      omega
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = y.rev.val + 1 :=
        ⟨⟨y.rev.val + 1, by omega⟩, rfl⟩
      have e1 := hS'.2.2 y.rev j (by omega) hj
      rw [rc_apply, Fin.val_rev] at e1
      have hr : j.rev.val = y.val := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS (σ.symm j.rev)
      rw [Equiv.apply_symm_apply] at cq
      have e3 := (σ.symm j.rev).isLt
      split_ifs at e1 <;> omega
  refine ⟨t + 1, by omega, by omega, fun i j hi him hj => ?_⟩
  rw [Fin.lt_def]
  have k1 := (key i).1 hi (by omega)
  have k2 := (key j).2 (by omega)
  omega

private lemma rc_injective {n : ℕ} {v v' : Equiv.Perm (Fin n)} (h : ((Fin.revPerm.trans v).trans Fin.revPerm) = ((Fin.revPerm.trans v').trans Fin.revPerm)) : v = v' := by
  rw [← rc_rc v, h, rc_rc]

private lemma symm_injective {n : ℕ} {v v' : Equiv.Perm (Fin n)} (h : v.symm = v'.symm) :
    v = v' := by
  rw [← Equiv.symm_symm v, h, Equiv.symm_symm]

/-! ### The injection on almost decomposable permutations

This is the map `f` of Linusson and Verkama (arXiv:2408.15075, Section 3) with the proof that it
is injective, keeps the inversion number and 1324-avoidance, and lands among the permutations with
at most two components. The four cases are tried in the order: first entry, entry `1`, last entry,
entry `n`. -/

/-- If every indecomposable 1324-avoider of length `n` with `k` inversions is almost decomposable,
the residual comparison holds for `(n, k)`. No bound on `k` is used here. -/
theorem card_le_of_almost_decomposable (n k : ℕ)
    (hAD : ∀ w : Equiv.Perm (Fin n), Avoids1324 w → inversions w = k → ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) →
      (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∨ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∨ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j)) :
    ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard := by
  classical
  have key : ∀ w : Equiv.Perm (Fin n), Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) →
      ∃ σ : Equiv.Perm (Fin (n + 1)), (Avoids1324 σ ∧ inversions σ = k ∧ ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (σ i).val < t) ∧ (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧
        ((∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))) ∨ (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w.symm i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w.symm i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w.symm i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w.symm i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ.symm j).val = (w.symm i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ.symm j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ.symm j).val = if (w.symm i).val + 1 = a then a + 1 else (w.symm i).val + 1)))) ∨
          (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧ ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = if (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1 = a then a + 1 else (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1)))) ∨
          (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧ ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∧ ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = if (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val + 1 = a then a + 1 else (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val + 1))))) := by
    rintro w ⟨hav, hk, hind⟩
    by_cases h1 : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image w hav hind h1
      exact ⟨σ, ⟨s1, s2.trans hk, s3⟩, Or.inl s4⟩
    by_cases h2 : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image w.symm ((avoids_symm w).2 hav)
        (fun h => hind ((indec_symm w).1 h)) ((d2_iff w).1 h2)
      refine ⟨σ.symm, ⟨(avoids_symm σ).2 s1, ?_, fun h => s3 ((two_cut_symm σ).1 h)⟩,
        Or.inr (Or.inl ⟨h1, s4⟩)⟩
      rw [inversions_symm, s2, inversions_symm, hk]
    by_cases h3 : (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image ((Fin.revPerm.trans w).trans Fin.revPerm) ((avoids_rc w).2 hav)
        (fun h => hind ((indec_rc w).1 h)) ((d3_iff w).1 h3)
      refine ⟨((Fin.revPerm.trans σ).trans Fin.revPerm), ⟨(avoids_rc σ).2 s1, ?_, fun h => s3 ((two_cut_rc σ).1 h)⟩,
        Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_⟩))⟩
      · rw [inversions_rc, s2, inversions_rc, hk]
      · rw [rc_rc]
        exact s4
    · have h4 : (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j) := by
        rcases hAD w hav hk hind with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact h
      have h4' : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → ((Fin.revPerm.trans w.symm).trans Fin.revPerm) i < ((Fin.revPerm.trans w.symm).trans Fin.revPerm) j) := (d3_iff w.symm).1 ((d4_iff w).1 h4)
      obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image ((Fin.revPerm.trans w.symm).trans Fin.revPerm)
        ((avoids_rc w.symm).2 ((avoids_symm w).2 hav))
        (fun h => hind ((indec_symm w).1 ((indec_rc w.symm).1 h))) h4'
      refine ⟨((Fin.revPerm.trans σ).trans Fin.revPerm).symm, ⟨(avoids_symm _).2 ((avoids_rc σ).2 s1), ?_,
        fun h => s3 ((two_cut_rc σ).1 ((two_cut_symm _).1 h))⟩,
        Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, ?_⟩))⟩
      · rw [inversions_symm, inversions_rc, s2, inversions_rc, inversions_symm, hk]
      · rw [Equiv.symm_symm, rc_rc]
        exact s4
  choose! f hf using key
  refine Set.ncard_le_ncard_of_injOn f (fun w hw => (hf w hw).1) ?_ (Set.toFinite _)
  intro w hw w' hw' heq
  have q := (hf w hw).2
  have q' := (hf w' hw').2
  rw [← heq] at q'
  rcases q with q | ⟨n1, q⟩ | ⟨n1, n2, q⟩ | ⟨n1, n2, n3, q⟩
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · exact image_injective q q'
    · exact (cross_inverse q q').elim
    · have h := cross_rc q q'
      rw [rc_rc] at h
      exact absurd h m1
    · have h := cross_rc_inverse q q'
      rw [rc_rc, Equiv.symm_symm] at h
      exact absurd h m1
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · exact (cross_inverse q' q).elim
    · exact symm_injective (image_injective q q')
    · have h := cross_rc_inverse q q'
      rw [rc_rc] at h
      exact absurd ((d2_iff w').2 h) m2
    · have h := cross_rc q q'
      rw [rc_rc] at h
      exact absurd ((d2_iff w').2 h) m2
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · have h := cross_rc q' q
      rw [rc_rc] at h
      exact absurd h n1
    · have h := cross_rc_inverse q' q
      rw [rc_rc] at h
      exact absurd ((d2_iff w).2 h) n2
    · exact rc_injective (image_injective q q')
    · rw [← rc_symm (f w)] at q'
      exact (cross_inverse q q').elim
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · have h := cross_rc_inverse q' q
      rw [rc_rc, Equiv.symm_symm] at h
      exact absurd h n1
    · have h := cross_rc q' q
      rw [rc_rc] at h
      exact absurd ((d2_iff w).2 h) n2
    · rw [← rc_symm (f w)] at q
      exact (cross_inverse q' q).elim
    · exact symm_injective (rc_injective (image_injective q q'))

/-- Linusson and Verkama, arXiv:2408.15075, Theorem 2.6: an indecomposable 1324-avoider of length
`n` with at most `2n - 7` inversions is almost decomposable. The four alternatives say that the
permutation becomes decomposable when its first entry, its entry `1`, its last entry or its entry
`n` is deleted. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), Avoids1324 w → inversions w + 7 ≤ 2 * n →
    (¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) →
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
    (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∨
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∨
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j)

/-- The residual comparison in the range that Meng, arXiv:2609.06717v2, adds to the range of
Linusson and Verkama: `2n - 6 ≤ k ≤ 2n + 6`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 * n ≤ k + 6 → k ≤ 2 * n + 6 →
    ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

/-- Below `2n - 6` the injection of Linusson and Verkama, proved above, turns the structure
theorem into the comparison; from `2n - 6` on the comparison is the second hypothesis. -/
theorem main : H1 → H2 → OMA.R_arxiv_2609_06717_R1.H1 := by
  intro h1 h2 n k hn hk
  by_cases hlow : k + 7 ≤ 2 * n
  · exact card_le_of_almost_decomposable n k
      (fun w hav hinv hind => h1 n w hav (by omega) hind)
  · exact h2 n k hn (by omega) hk

/-- The second hypothesis is the target on a smaller range, so it follows from the target. -/
theorem meng_range_of_target (h : OMA.R_arxiv_2609_06717_R1.H1) : H2 :=
  fun n k hn _ hk => h n k hn hk

end OMA.R_arxiv_2609_06717_R1_H1_R1

-- Adapted from proofs/arxiv-2609.06717.R1.H1.R1.H1.lean.
namespace Child0

/-!
# The structure theorem of Linusson and Verkama (arXiv:2408.15075, Theorem 2.6)

An indecomposable 1324-avoider of length `n` with at most `2n - 7` inversions is almost
decomposable. Equivalently: if a 1324-avoider is indecomposable and stays indecomposable when its
first entry, its entry `1`, its last entry or its entry `n` is deleted, it has at least `2n - 6`
inversions.
-/

namespace OMA.LV26

open OMA.S_arxiv_2609_06717 OMA.R_arxiv_2609_06717_R1_H1_R1

/-! ### Counting tools -/

/-- Distinct position gaps get distinct crossing inversions: take a crossing inversion of least
length for each gap. -/
theorem gap_injection {n : ℕ} (w : Equiv.Perm (Fin n)) (lo hi : ℕ) (G : Finset ℕ)
    (hG : ∀ m ∈ G, ∃ i j : Fin n, lo ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ hi ∧ w j < w i) :
    G.card ≤ (Finset.univ.filter fun ij : Fin n × Fin n =>
      lo ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1).card := by
  classical
  have hmin : ∀ m ∈ G, ∃ ij : Fin n × Fin n,
      (lo ≤ ij.1.val ∧ ij.1.val < m ∧ m ≤ ij.2.val ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1) ∧
      ∀ ij' : Fin n × Fin n,
        (lo ≤ ij'.1.val ∧ ij'.1.val < m ∧ m ≤ ij'.2.val ∧ ij'.2.val ≤ hi ∧ w ij'.2 < w ij'.1) →
        ij.2.val - ij.1.val ≤ ij'.2.val - ij'.1.val := by
    intro m hm
    obtain ⟨i, j, h⟩ := hG m hm
    have hne : (Finset.univ.filter fun ij : Fin n × Fin n =>
        lo ≤ ij.1.val ∧ ij.1.val < m ∧ m ≤ ij.2.val ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1).Nonempty :=
      ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    obtain ⟨ij, hij, hle⟩ := Finset.exists_min_image _
      (fun ij : Fin n × Fin n => ij.2.val - ij.1.val) hne
    exact ⟨ij, (Finset.mem_filter.1 hij).2,
      fun ij' h' => hle ij' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩
  rcases G.eq_empty_or_nonempty with hG0 | ⟨m0, hm0⟩
  · rw [hG0]
    simp
  obtain ⟨i0, j0, _⟩ := hG m0 hm0
  have hnonempty : Nonempty (Fin n × Fin n) := ⟨(i0, j0)⟩
  choose! f hf using hmin
  have hlt : ∀ m ∈ G, ∀ m' ∈ G, m < m' → f m ≠ f m' := by
    intro m hm m' hm' hmm heq
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hmin1⟩ := hf m hm
    obtain ⟨⟨h1', h2', h3', h4', h5'⟩, hmin2⟩ := hf m' hm'
    rw [← heq] at h1' h2' h3' h4' h5' hmin2
    have hjn := (f m).2.isLt
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x.val = m := ⟨⟨m, by omega⟩, rfl⟩
    by_cases hxi : w x < w (f m).1
    · have h6 := hmin1 ((f m).1, x) ⟨h1, h2, (show m ≤ x.val by omega),
        (show x.val ≤ hi by omega), hxi⟩
      simp only at h6
      omega
    · have hne : w (f m).1 ≠ w x := by
        intro h
        have h7 := congrArg Fin.val (w.injective h)
        omega
      have hgt : w (f m).1 < w x := lt_of_le_of_ne (not_lt.1 hxi) hne
      have h6 := hmin2 (x, (f m).2) ⟨(show lo ≤ x.val by omega), (show x.val < m' by omega),
        h3', h4', lt_trans h5 hgt⟩
      simp only at h6
      omega
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro m hm
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, _⟩ := hf m (Finset.mem_coe.1 hm)
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h1, Fin.lt_def.2 (by omega), h4, h5⟩)
  · intro m hm m' hm' heq
    rcases Nat.lt_trichotomy m m' with h | h | h
    · exact absurd heq (hlt m (Finset.mem_coe.1 hm) m' (Finset.mem_coe.1 hm') h)
    · exact h
    · exact absurd heq.symm (hlt m' (Finset.mem_coe.1 hm') m (Finset.mem_coe.1 hm) h)

/-- The number of positions whose value lies in a given set of values. -/
theorem card_preimage {n : ℕ} (w : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    (Finset.univ.filter fun j : Fin n => w j ∈ V).card = V.card := by
  classical
  have h1 : (Finset.univ.filter fun j : Fin n => w j ∈ V) = V.image w.symm := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨w j, h, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
  rw [h1, Finset.card_image_of_injective _ w.symm.injective]

/-! ### The case where the first value is larger than the last value

No pattern condition is needed here (Linusson and Verkama, Lemma 2.18). -/

theorem caseB {n : ℕ} (w : Equiv.Perm (Fin n)) (F L : Fin n) (hF : F.val = 0)
    (hL : L.val + 1 = n) (hab : w L < w F) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)) :
    2 * n ≤ inversions w + 6 := by
  classical
  by_cases hn : n ≤ 3
  · omega
  have hn4 : 4 ≤ n := by omega
  -- every uncrossed middle gap forces the later middle entries above the last value
  have hu1 : ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
      (¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) →
      ∀ j : Fin n, m ≤ j.val → j.val + 1 < n → w L < w j := by
    intro m hm2 hmn hnc j hj hjn
    have h1 : ∃ i j : Fin n, 0 < i.val ∧ i.val < m ∧ m ≤ j.val ∧ ¬ (w i < w j) := by
      by_contra hcon
      apply nd1
      refine ⟨m, by omega, by omega, fun i j hi him hj => ?_⟩
      by_contra hlt
      exact hcon ⟨i, j, hi, him, hj, hlt⟩
    obtain ⟨i0, j1, hi0, hi0m, hj1, hnlt⟩ := h1
    have hne : w j1 ≠ w i0 := by
      intro h
      have h2 := congrArg Fin.val (w.injective h)
      omega
    have hlt : w j1 < w i0 := lt_of_le_of_ne (not_lt.1 hnlt) hne
    have hj1L : j1 = L := by
      by_contra hne'
      apply hnc
      have h2 : j1.val ≠ L.val := fun h => hne' (Fin.ext h)
      have h3 := j1.isLt
      exact ⟨i0, j1, by omega, hi0m, hj1, by omega, hlt⟩
    rw [hj1L] at hlt
    have h2 : ¬ (w j < w i0) := fun h => hnc ⟨i0, j, by omega, hi0m, hj, by omega, h⟩
    have hne2 : w i0 ≠ w j := by
      intro h
      have h3 := congrArg Fin.val (w.injective h)
      omega
    exact lt_trans hlt (lt_of_le_of_ne (not_lt.1 h2) hne2)
  -- and the earlier middle entries below the first value
  have hu2 : ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
      (¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) →
      ∀ i : Fin n, 0 < i.val → i.val < m → w i < w F := by
    intro m hm2 hmn hnc i hi him
    have h1 : ∃ i j : Fin n, i.val < m ∧ m ≤ j.val ∧ j.val + 1 < n ∧ ¬ (w i < w j) := by
      by_contra hcon
      apply nd3
      refine ⟨m, by omega, by omega, fun i j him hj hjn => ?_⟩
      by_contra hlt
      exact hcon ⟨i, j, him, hj, hjn, hlt⟩
    obtain ⟨i1, j0, hi1m, hj0, hj0n, hnlt⟩ := h1
    have hne : w j0 ≠ w i1 := by
      intro h
      have h2 := congrArg Fin.val (w.injective h)
      omega
    have hlt : w j0 < w i1 := lt_of_le_of_ne (not_lt.1 hnlt) hne
    have hi1F : i1 = F := by
      by_contra hne'
      apply hnc
      have h2 : i1.val ≠ F.val := fun h => hne' (Fin.ext h)
      exact ⟨i1, j0, by omega, hi1m, hj0, by omega, hlt⟩
    rw [hi1F] at hlt
    have h2 : ¬ (w j0 < w i) := fun h => hnc ⟨i, j0, by omega, him, hj0, by omega, h⟩
    have hne2 : w i ≠ w j0 := by
      intro h
      have h3 := congrArg Fin.val (w.injective h)
      omega
    exact lt_trans (lt_of_le_of_ne (not_lt.1 h2) hne2) hlt
  -- crossed and uncrossed middle gaps
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (Finset.Icc 2 (n - 2)).filter (fun m =>
      ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = (Finset.Icc 2 (n - 2)).filter (fun m =>
      ¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) := ⟨_, rfl⟩
  have hGU : G.card + U.card = n - 3 := by
    rw [hG, hU, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hmid := gap_injection w 1 (n - 2) G (fun m hm => by
    rw [hG] at hm
    exact (Finset.mem_filter.1 hm).2)
  have hUmem : ∀ m ∈ U, 2 ≤ m ∧ m ≤ n - 2 ∧
      ¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i := by
    intro m hm
    rw [hU, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  -- middle entries below the first value, and above the last value
  obtain ⟨AF, hAF⟩ : ∃ AF : Finset (Fin n), AF = Finset.univ.filter (fun x : Fin n =>
      0 < x.val ∧ x.val + 1 < n ∧ w x < w F) := ⟨_, rfl⟩
  obtain ⟨AL, hAL⟩ : ∃ AL : Finset (Fin n), AL = Finset.univ.filter (fun x : Fin n =>
      0 < x.val ∧ x.val + 1 < n ∧ w L < w x) := ⟨_, rfl⟩
  have hmemF : ∀ x : Fin n, x ∈ AF ↔ 0 < x.val ∧ x.val + 1 < n ∧ w x < w F := by
    intro x
    rw [hAF, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hmemL : ∀ x : Fin n, x ∈ AL ↔ 0 < x.val ∧ x.val + 1 < n ∧ w L < w x := by
    intro x
    rw [hAL, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hunion : n - 2 ≤ (AF ∪ AL).card := by
    have hsub : Finset.Ioo F L ⊆ AF ∪ AL := by
      intro x hx
      rw [Finset.mem_Ioo, Fin.lt_def, Fin.lt_def] at hx
      rw [Finset.mem_union, hmemF, hmemL]
      by_cases h : w x < w F
      · exact Or.inl ⟨by omega, by omega, h⟩
      · have hne : w F ≠ w x := by
          intro h'
          have h2 := congrArg Fin.val (w.injective h')
          omega
        exact Or.inr ⟨by omega, by omega, lt_trans hab (lt_of_le_of_ne (not_lt.1 h) hne)⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ioo] at hcard
    omega
  have hinter : U.card ≤ (AF ∩ AL).card + 1 := by
    by_cases hne : U.Nonempty
    · have hle : (U.erase (U.max' hne)).card ≤ (AF ∩ AL).card := by
        refine Finset.card_le_card_of_injOn
          (fun m => if h : m < n then (⟨m, h⟩ : Fin n) else F) ?_ ?_
        · intro m hm
          have hm' := Finset.mem_coe.1 hm
          have hlt := Finset.lt_max'_of_mem_erase_max' U hne hm'
          obtain ⟨a1, a2, a3⟩ := hUmem m (Finset.mem_of_mem_erase hm')
          obtain ⟨b1, b2, b3⟩ := hUmem _ (Finset.max'_mem U hne)
          have hmn : m < n := by omega
          simp only [dif_pos hmn]
          rw [Finset.mem_coe, Finset.mem_inter, hmemF, hmemL]
          refine ⟨⟨by simp only []; omega, by simp only []; omega, ?_⟩,
            ⟨by simp only []; omega, by simp only []; omega, ?_⟩⟩
          · exact hu2 _ b1 b2 b3 ⟨m, hmn⟩ (by simp only []; omega) (by simp only []; omega)
          · exact hu1 m a1 a2 a3 ⟨m, hmn⟩ (by simp only []; omega) (by simp only []; omega)
        · intro m hm m' hm' heq
          have a := hUmem m (Finset.mem_of_mem_erase (Finset.mem_coe.1 hm))
          have a' := hUmem m' (Finset.mem_of_mem_erase (Finset.mem_coe.1 hm'))
          have hmn : m < n := by omega
          have hmn' : m' < n := by omega
          simp only [dif_pos hmn, dif_pos hmn'] at heq
          exact congrArg Fin.val heq
      rw [Finset.card_erase_of_mem (Finset.max'_mem U hne)] at hle
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  have hsum := Finset.card_union_add_card_inter AF AL
  -- the inversions found
  have hcount : (Finset.univ.filter fun ij : Fin n × Fin n =>
      1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1).card +
      AF.card + AL.card + 1 ≤ inversions w := by
    unfold inversions
    have hd1 : Disjoint (Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1)
        (AF.image fun x => (F, x)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_filter] at h1
      rw [Finset.mem_image] at h2
      obtain ⟨x, _, rfl⟩ := h2
      have h3 := h1.2.1
      simp only at h3
      omega
    have hd2 : Disjoint ((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) (AL.image fun x => (x, L)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨x, hx, rfl⟩ := h2
      rw [hmemL] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at h1
      rcases h1 with h1 | ⟨y, _, hy⟩
      · have h3 := h1.2.2.2.1
        simp only at h3
        omega
      · have h3 := congrArg Fin.val (congrArg Prod.fst hy)
        simp only at h3
        omega
    have hd3 : Disjoint (((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) ∪ (AL.image fun x => (x, L)))
        ({(F, L)} : Finset (Fin n × Fin n)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_singleton] at h2
      subst h2
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_image] at h1
      rcases h1 with (h1 | ⟨y, hy, hy'⟩) | ⟨y, hy, hy'⟩
      · have h3 := h1.2.1
        simp only at h3
        omega
      · rw [hmemF] at hy
        have h3 := congrArg Fin.val (congrArg Prod.snd hy')
        simp only at h3
        omega
      · rw [hmemL] at hy
        have h3 := congrArg Fin.val (congrArg Prod.fst hy')
        simp only at h3
        omega
    have hsub : (((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) ∪ (AL.image fun x => (x, L))) ∪
        ({(F, L)} : Finset (Fin n × Fin n)) ⊆
        Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 := by
      intro ij h1
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, Finset.mem_image, Finset.mem_singleton] at h1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases h1 with ((h1 | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | rfl
      · exact ⟨h1.2.2.1, h1.2.2.2.2⟩
      · rw [hmemF] at hy
        exact ⟨Fin.lt_def.2 (by simp only []; omega), hy.2.2⟩
      · rw [hmemL] at hy
        exact ⟨Fin.lt_def.2 (by simp only []; omega), hy.2.2⟩
      · exact ⟨Fin.lt_def.2 (by simp only []; omega), hab⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
      Finset.card_singleton] at hcard
    exact hcard
  omega

/-! ### Structure of an avoider whose first value is below its last value and whose minimum is
left of its maximum

`F`, `L` are the first and the last position, `Mn`, `Mx` the positions of the minimum and of the
maximum. -/

/-- An entry between the minimum and the maximum whose value is below the first value lies below
the second entry. Otherwise the permutation without its first entry is decomposable. -/
theorem second_above {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
    (F L Mn Mx x : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hab : w F < w L) (hpx : Mn < x) (hxq : x < Mx) (hxa : w x < w F) :
    2 ≤ Mn.val ∧ ∀ F' : Fin n, F'.val = 1 → w x < w F' := by
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpx hxq
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  -- everything to the right of `x` is above `x`
  have hright : ∀ j : Fin n, x.val < j.val → w x < w j := by
    intro j hj
    apply hwlt x j (hne _ _ (by omega))
    intro hlt
    by_cases hjq : j.val < Mx.val
    · exact hav ⟨Mn, x, j, Mx, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 hjq,
        hpos j (hne _ _ (by omega)), hlt, hmax x (hne _ _ (by omega))⟩
    · by_cases hjq' : j = Mx
      · rw [hjq'] at hlt
        exact absurd (hmax x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases hjL : j = L
        · rw [hjL] at hlt
          exact absurd (lt_trans hlt hxa) (not_lt.2 hab.le)
        · have hjn := j.isLt
          have h1 : j.val ≠ L.val := fun h => hjL (Fin.ext h)
          exact hav ⟨Mn, x, j, L, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 (by omega),
            hpos j (hne _ _ (by omega)), hlt, lt_trans hxa hab⟩
  by_contra hcon
  apply nd1
  have hMn0 : 0 < Mn.val := by
    by_contra h0
    have h2 : Mn = F := Fin.ext (by omega)
    rw [← h2, Fin.lt_def, hMn] at hxa
    omega
  refine ⟨x.val, by omega, x.isLt, fun i j hi hix hj => ?_⟩
  have hleft : w i < w x := by
    apply hwlt i x (hne _ _ (by omega))
    intro hlt
    by_cases hip : Mn.val < i.val
    · exact hav ⟨Mn, i, x, Mx, Fin.lt_def.2 hip, Fin.lt_def.2 hix, Fin.lt_def.2 hxq,
        hpos x (hne _ _ (by omega)), hlt, hmax i (hne _ _ (by omega))⟩
    · by_cases hip' : i = Mn
      · rw [hip'] at hlt
        exact absurd (hpos x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
        have h2 : 2 ≤ Mn.val := by omega
        have h3 : ∃ F' : Fin n, F'.val = 1 ∧ ¬ (w x < w F') := by
          by_contra h4
          apply hcon
          refine ⟨h2, fun F' hF' => ?_⟩
          by_contra h5
          exact h4 ⟨F', hF', h5⟩
        obtain ⟨F', hF', hF'x⟩ := h3
        have h4 : w F' < w x := hwlt F' x (hne _ _ (by omega)) hF'x
        by_cases hiF' : i = F'
        · rw [hiF'] at hlt
          exact absurd h4 (not_lt.2 hlt.le)
        · have h5 : i.val ≠ F'.val := fun h => hiF' (Fin.ext h)
          exact hav ⟨F', i, x, Mx, Fin.lt_def.2 (by omega), Fin.lt_def.2 hix, Fin.lt_def.2 hxq,
            h4, hlt, hmax i (hne _ _ (by omega))⟩
  by_cases hjx : j = x
  · rw [hjx]
    exact hleft
  · have h1 : j.val ≠ x.val := fun h => hjx (Fin.ext h)
    exact lt_trans hleft (hright j (by omega))

/-- An entry between the minimum and the maximum has a value below the first value or above the
last value. Otherwise the permutation has a cut at this entry. -/
theorem between_not_mid {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (F L Mn Mx x : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hpx : Mn < x) (hxq : x < Mx) : w x < w F ∨ w L < w x := by
  classical
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpx hxq
  by_contra hcon
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hMxn := Mx.isLt
  have hFx : w F < w x := hwlt F x (hne _ _ (by omega)) (fun h => hcon (Or.inl h))
  have hxL : w x < w L := hwlt x L (hne _ _ (by omega)) (fun h => hcon (Or.inr h))
  have hleft : ∀ u : Fin n, u.val < x.val → w u < w x := by
    intro u hu
    apply hwlt u x (hne _ _ (by omega))
    intro hlt
    by_cases hup : Mn.val < u.val
    · exact hav ⟨Mn, u, x, Mx, Fin.lt_def.2 hup, Fin.lt_def.2 hu, Fin.lt_def.2 hxq,
        hpos x (hne _ _ (by omega)), hlt, hmax u (hne _ _ (by omega))⟩
    · by_cases hu' : u = Mn
      · rw [hu'] at hlt
        exact absurd (hpos x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases huF : u = F
        · rw [huF] at hlt
          exact absurd hFx (not_lt.2 hlt.le)
        · have h1 : u.val ≠ F.val := fun h => huF (Fin.ext h)
          exact hav ⟨F, u, x, Mx, Fin.lt_def.2 (by omega), Fin.lt_def.2 hu, Fin.lt_def.2 hxq,
            hFx, hlt, hmax u (hne _ _ (by omega))⟩
  have hright : ∀ j : Fin n, x.val < j.val → w x < w j := by
    intro j hj
    apply hwlt x j (hne _ _ (by omega))
    intro hlt
    by_cases hjq : j.val < Mx.val
    · exact hav ⟨Mn, x, j, Mx, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 hjq,
        hpos j (hne _ _ (by omega)), hlt, hmax x (hne _ _ (by omega))⟩
    · by_cases hjq' : j = Mx
      · rw [hjq'] at hlt
        exact absurd (hmax x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases hjL : j = L
        · rw [hjL] at hlt
          exact absurd hxL (not_lt.2 hlt.le)
        · have hjn := j.isLt
          have h1 : j.val ≠ L.val := fun h => hjL (Fin.ext h)
          exact hav ⟨Mn, x, j, L, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 (by omega),
            hpos j (hne _ _ (by omega)), hlt, hxL⟩
  have hbelow : ∀ u ∈ Finset.Iio x, ∀ y, y ∉ Finset.Iio x → w u < w y := by
    intro u hu y hy
    rw [Finset.mem_Iio, Fin.lt_def] at hu hy
    by_cases hyx : y = x
    · rw [hyx]
      exact hleft u hu
    · have h1 : y.val ≠ x.val := fun h => hyx (Fin.ext h)
      exact lt_trans (hleft u hu) (hright y (by omega))
  have hsm := block_small w _ hbelow
  have hlg := block_large w _ hsm
  rw [Fin.card_Iio] at hsm hlg
  apply hind
  refine ⟨x.val, by omega, x.isLt, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · exact hsm i (by rw [Finset.mem_Iio, Fin.lt_def]; exact hi)
  · by_contra h
    have h1 := hlg i (by rw [Finset.mem_Iio, Fin.lt_def]; exact h)
    omega

/-- An inversion that the counting below needs in one special configuration. Otherwise the
permutation without its first entry is decomposable. -/
theorem extra_inversion {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hpq : Mn < Mx) (hp : 0 < Mn.val) :
    (∃ u : Fin n, 0 < u.val ∧ u < Mn ∧ w L < w u) ∨
    (∃ i j : Fin n, 0 < i.val ∧ i < Mn ∧ Mx < j ∧ w j < w F ∧ w j < w i) := by
  classical
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpq
  by_contra hcon
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hMxn := Mx.isLt
  -- the first position after the minimum whose value is at least the last value
  have hex : ∃ m : ℕ, ∃ x : Fin n, x.val = m ∧ Mn.val < x.val ∧ w L ≤ w x :=
    ⟨L.val, L, rfl, by omega, le_refl _⟩
  obtain ⟨m, ⟨xm, hxm, hpxm, hLxm⟩, hmmin⟩ : ∃ m : ℕ,
      (∃ x : Fin n, x.val = m ∧ Mn.val < x.val ∧ w L ≤ w x) ∧
      ∀ k : ℕ, k < m → ¬ ∃ x : Fin n, x.val = k ∧ Mn.val < x.val ∧ w L ≤ w x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  -- every entry before position `m`, except the first, is below the last value
  have hlow : ∀ i : Fin n, 0 < i.val → i.val < m → w i < w L := by
    intro i hi him
    have hxmn := xm.isLt
    apply hwlt i L (hne _ _ (by omega))
    intro hlt
    by_cases hip : Mn.val < i.val
    · exact hmmin i.val him ⟨i, rfl, hip, hlt.le⟩
    · by_cases hip' : i = Mn
      · rw [hip'] at hlt
        exact absurd (hpos L (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
        exact hcon (Or.inl ⟨i, hi, Fin.lt_def.2 (by omega), hlt⟩)
  apply nd1
  refine ⟨m, by omega, by rw [← hxm]; exact xm.isLt, fun i j hi him hj => ?_⟩
  have hiL := hlow i hi him
  by_cases hjL : j = L
  · rw [hjL]
    exact hiL
  have hjL' : j.val ≠ L.val := fun h => hjL (Fin.ext h)
  have hjn := j.isLt
  by_cases hLj : w L < w j
  · exact lt_trans hiL hLj
  have hjlt : w j < w L := hwlt j L hjL hLj
  -- `j` is to the right of the maximum
  have hjq : Mx.val < j.val := by
    by_contra h
    by_cases hjq' : j = Mx
    · rw [hjq'] at hjlt
      exact absurd (hmax L (Ne.symm (hjq' ▸ hjL))) (not_lt.2 hjlt.le)
    · have h1 : j.val ≠ Mx.val := fun h' => hjq' (Fin.ext h')
      by_cases hjm : j = xm
      · rw [hjm] at hjlt
        exact absurd hjlt (not_lt.2 hLxm)
      · have h2 : j.val ≠ xm.val := fun h' => hjm (Fin.ext h')
        exact hav ⟨Mn, xm, j, Mx, Fin.lt_def.2 hpxm, Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega), hpos j (hne _ _ (by omega)),
          lt_of_lt_of_le hjlt hLxm, hmax xm (hne _ _ (by omega))⟩
  apply hwlt i j (hne _ _ (by omega))
  intro hlt
  by_cases hip : Mn.val < i.val
  · exact hav ⟨Mn, i, j, L, Fin.lt_def.2 hip, Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
      hpos j (hne _ _ (by omega)), hlt, hiL⟩
  · by_cases hip' : i = Mn
    · rw [hip'] at hlt
      exact absurd (hpos j (hne _ _ (by omega))) (not_lt.2 hlt.le)
    · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
      by_cases hjF : w j < w F
      · exact hcon (Or.inr ⟨i, j, hi, Fin.lt_def.2 (by omega), Fin.lt_def.2 hjq, hjF, hlt⟩)
      · have hFj : w F < w j := hwlt F j (hne _ _ (by omega)) hjF
        exact hav ⟨F, i, j, L, Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega), hFj, hlt, hiL⟩

/-! ### Half of the count

The inversions whose left entry is left of the minimum and whose right entry is below the first
value. Four disjoint families: the first entry with every smaller entry; the entries before the
minimum with the minimum; the second entry with the low entries between minimum and maximum; the
entries left of the minimum with value between first and last value, each with the entry of
value `1`. -/

theorem half_count {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n) (hab : w F < w L) (hpq : Mn < Mx) :
    (w F).val + (Mn.val - 1) +
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card +
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card ≤
    (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧
      ij.1 < Mn ∧ w ij.2 < w F ∧ ¬ (w L < w ij.1 ∧ Mx < ij.2)).card := by
  classical
  have hn : 2 ≤ n := by
    have h1 := Mx.isLt
    rw [Fin.lt_def] at hpq
    omega
  obtain ⟨F', hF'⟩ : ∃ F' : Fin n, F'.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Fin n, (w N').val = 1 :=
    ⟨w.symm ⟨1, by omega⟩, by rw [Equiv.apply_symm_apply]⟩
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hwne : ∀ i j : Fin n, i ≠ j → (w i).val ≠ (w j).val :=
    fun i j h h' => h (w.injective (Fin.ext h'))
  have hsF : w.symm F = Mn := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [hMn, hF])
  have hsL : w.symm L = Mx := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by omega)
  -- the low entries between minimum and maximum
  have hBL : ∀ x : Fin n, Mn < x → x < Mx → w x < w F → 2 ≤ Mn.val ∧ w x < w F' := by
    intro x h1 h2 h3
    have h4 := second_above w hav nd1 F L Mn Mx x hF hL hMn hMx hab h1 h2 h3
    exact ⟨h4.1, h4.2 F' hF'⟩
  -- the middle-valued entries left of the minimum: the same statement for the inverse
  have hAM : ∀ y : Fin n, y < Mn → w F < w y → w y < w L → 2 ≤ (w F).val ∧ y < N' := by
    intro y h1 h2 h3
    have h4 := second_above w.symm ((avoids_symm w).2 hav) (fun h => nd2 ((d2_iff w).2 h))
      F L (w F) (w L) (w y) hF hL (by rw [Equiv.symm_apply_apply]; exact hF)
      (by rw [Equiv.symm_apply_apply]; exact hL) (by rw [hsF, hsL]; exact hpq) h2 h3
      (by rw [Equiv.symm_apply_apply, hsF]; exact h1)
    have h5 := h4.2 (w N') hN'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h5
    exact ⟨h4.1, h5⟩
  -- the special configuration and its extra inversion
  obtain ⟨coll, hcoll⟩ : ∃ coll : Prop, coll ↔
      ((F' < Mn ∧ w F < w F' ∧ w F' < w L) ∧ (Mn < N' ∧ N' < Mx)) := ⟨_, Iff.rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n × Fin n, coll →
      (e.1 < e.2 ∧ w e.2 < w e.1 ∧ 0 < e.1.val ∧ e.1 < Mn ∧ w e.2 < w F ∧
        ¬ (w L < w e.1 ∧ Mx < e.2) ∧ e.2 ≠ Mn ∧ (e.1 = F' → ¬ (Mn < e.2 ∧ e.2 < Mx)) ∧
        (e.2 = N' → ¬ (w F < w e.1 ∧ w e.1 < w L))) := by
    by_cases hc : coll
    · obtain ⟨⟨c1, c2, c3⟩, c4, c5⟩ := hcoll.1 hc
      have ha2 := (hAM F' c1 c2 c3).1
      have hp0 : 0 < Mn.val := by
        rw [Fin.lt_def] at c1
        omega
      have key : ∀ u : Fin n, 0 < u.val → u < Mn → w L < w u →
          ∃ e : Fin n × Fin n, coll →
          (e.1 < e.2 ∧ w e.2 < w e.1 ∧ 0 < e.1.val ∧ e.1 < Mn ∧ w e.2 < w F ∧
            ¬ (w L < w e.1 ∧ Mx < e.2) ∧ e.2 ≠ Mn ∧ (e.1 = F' → ¬ (Mn < e.2 ∧ e.2 < Mx)) ∧
            (e.2 = N' → ¬ (w F < w e.1 ∧ w e.1 < w L))) := by
        intro u hu0 hup hLu
        refine ⟨(u, N'), fun _ => ⟨lt_trans hup c4, ?_, hu0, hup, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Fin.lt_def] at hLu hab ⊢
          simp only []
          omega
        · rw [Fin.lt_def]
          simp only []
          omega
        · exact fun h => absurd h.2 (not_lt.2 c5.le)
        · apply hne
          rw [Fin.lt_def] at c4
          simp only []
          omega
        · intro h
          simp only [] at h
          rw [h] at hLu
          exact absurd hLu (not_lt.2 c3.le)
        · intro _ h
          exact absurd hLu (not_lt.2 h.2.le)
      rcases extra_inversion w hav nd1 F L Mn Mx hF hL hMn hMx hpq hp0 with
        ⟨u, hu0, hup, hLu⟩ | ⟨i, j, hi0, hip, hqj, hjF, hji⟩
      · exact key u hu0 hup hLu
      · by_cases hLi : w L < w i
        · exact key i hi0 hip hLi
        · refine ⟨(i, j), fun _ => ⟨lt_trans hip (lt_trans hpq hqj), hji, hi0, hip, hjF,
            fun h => hLi h.1, ?_, ?_, ?_⟩⟩
          · apply hne
            rw [Fin.lt_def] at hpq hqj
            simp only []
            omega
          · intro _ h
            exact absurd h.2 (not_lt.2 hqj.le)
          · intro h
            simp only [] at h
            rw [h] at hqj
            exact absurd hqj (not_lt.2 c5.le)
    · exact ⟨(F, F), fun h => absurd h hc⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n × Fin n,
      ∀ y : Fin n, (¬ (y = F' ∧ coll) → g y = (y, N')) ∧ ((y = F' ∧ coll) → g y = e) :=
    ⟨fun y => if y = F' ∧ coll then e else (y, N'),
      fun y => ⟨fun h => if_neg h, fun h => if_pos h⟩⟩
  -- the four families
  obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun j : Fin n => w j ∈ Finset.Iio (w F)).image (fun j => (F, j)) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.Ioo F Mn).image (fun i => (i, Mn)) := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).image
        (fun x => (F', x)) := ⟨_, rfl⟩
  obtain ⟨S7, hS7⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).image g := ⟨_, rfl⟩
  have m1 : ∀ ij : Fin n × Fin n, ij ∈ S1 ↔ ∃ j : Fin n, w j < w F ∧ (F, j) = ij := by
    intro ij
    rw [hS1, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  have m2 : ∀ ij : Fin n × Fin n, ij ∈ S2 ↔ ∃ i : Fin n, (F < i ∧ i < Mn) ∧ (i, Mn) = ij := by
    intro ij
    rw [hS2, Finset.mem_image]
    simp only [Finset.mem_Ioo]
  have m5 : ∀ ij : Fin n × Fin n, ij ∈ S5 ↔
      ∃ x : Fin n, (Mn < x ∧ x < Mx ∧ w x < w F) ∧ (F', x) = ij := by
    intro ij
    rw [hS5, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have m7 : ∀ ij : Fin n × Fin n, ij ∈ S7 ↔
      ∃ y : Fin n, (y < Mn ∧ w F < w y ∧ w y < w L) ∧ g y = ij := by
    intro ij
    rw [hS7, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- the image of a middle-valued entry
  have hgy : ∀ y : Fin n, y < Mn → w F < w y → w y < w L →
      (g y = (y, N') ∧ ¬ (y = F' ∧ coll)) ∨ (g y = e ∧ y = F' ∧ coll) := by
    intro y _ _ _
    by_cases h : y = F' ∧ coll
    · exact Or.inr ⟨(hg y).2 h, h⟩
    · exact Or.inl ⟨(hg y).1 h, h⟩
  have hd1 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m1] at h1
    rw [m2] at h2
    obtain ⟨j, _, rfl⟩ := h1
    obtain ⟨i, hi, hi'⟩ := h2
    have h3 := congrArg Prod.fst hi'
    simp only [] at h3
    rw [h3] at hi
    exact absurd hi.1 (lt_irrefl _)
  have hd2 : Disjoint (S1 ∪ S2) S5 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m5] at h2
    obtain ⟨x, hx, rfl⟩ := h2
    rw [Finset.mem_union, m1, m2] at h1
    rcases h1 with ⟨j, _, hj⟩ | ⟨i, _, hi⟩
    · have h3 := congrArg Fin.val (congrArg Prod.fst hj)
      simp only [] at h3
      omega
    · have h3 := congrArg Prod.snd hi
      simp only [] at h3
      rw [← h3] at hx
      exact absurd hx.1 (lt_irrefl _)
  have hd3 : Disjoint ((S1 ∪ S2) ∪ S5) S7 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m7] at h2
    obtain ⟨y, ⟨y1, y2, y3⟩, rfl⟩ := h2
    rw [Finset.mem_union, Finset.mem_union, m1, m2, m5] at h1
    rcases hgy y y1 y2 y3 with ⟨hgn, hnc⟩ | ⟨hge, hyF', hc⟩
    · rw [hgn] at h1
      rcases h1 with (⟨j, _, hj⟩ | ⟨i, _, hi⟩) | ⟨x, hx, hx'⟩
      · have h3 := congrArg Prod.fst hj
        simp only [] at h3
        rw [← h3] at y2
        exact absurd y2 (lt_irrefl _)
      · have h3 := congrArg (fun v => (w v).val) (congrArg Prod.snd hi)
        simp only [] at h3
        omega
      · have h3 := congrArg Prod.fst hx'
        have h4 := congrArg Prod.snd hx'
        simp only [] at h3 h4
        apply hnc
        refine ⟨h3.symm, hcoll.2 ⟨?_, ?_⟩⟩
        · rw [h3]
          exact ⟨y1, y2, y3⟩
        · rw [← h4]
          exact ⟨hx.1, hx.2.1⟩
    · obtain ⟨_, _, e3, _, _, _, e7, e8, _⟩ := he hc
      rw [hge] at h1
      rcases h1 with (⟨j, _, hj⟩ | ⟨i, _, hi⟩) | ⟨x, hx, hx'⟩
      · have h3 := congrArg Fin.val (congrArg Prod.fst hj)
        simp only [] at h3
        omega
      · have h3 := congrArg Prod.snd hi
        simp only [] at h3
        exact e7 h3.symm
      · have h3 := congrArg Prod.fst hx'
        have h4 := congrArg Prod.snd hx'
        simp only [] at h3 h4
        apply e8 h3.symm
        rw [← h4]
        exact ⟨hx.1, hx.2.1⟩
  have hginj : Set.InjOn g
      ↑(Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L) := by
    intro y hy y' hy' heq
    have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hy1' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).2
    rcases hgy y hy1.1 hy1.2.1 hy1.2.2 with ⟨hgn, _⟩ | ⟨hge, hyF', hc⟩
    · rcases hgy y' hy1'.1 hy1'.2.1 hy1'.2.2 with ⟨hgn', _⟩ | ⟨hge', _, hc'⟩
      · rw [hgn, hgn'] at heq
        exact congrArg Prod.fst heq
      · obtain ⟨_, _, _, _, _, _, _, _, e9⟩ := he hc'
        rw [hgn, hge'] at heq
        have h3 := congrArg Prod.fst heq
        have h4 := congrArg Prod.snd heq
        simp only [] at h3 h4
        exact absurd (h3 ▸ ⟨hy1.2.1, hy1.2.2⟩) (e9 h4.symm)
    · rcases hgy y' hy1'.1 hy1'.2.1 hy1'.2.2 with ⟨hgn', _⟩ | ⟨_, hyF'', _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, e9⟩ := he hc
        rw [hge, hgn'] at heq
        have h3 := congrArg Prod.fst heq
        have h4 := congrArg Prod.snd heq
        simp only [] at h3 h4
        exact absurd (h3 ▸ ⟨hy1'.2.1, hy1'.2.2⟩) (e9 h4)
      · rw [hyF', hyF'']
  have hsub : ((S1 ∪ S2) ∪ S5) ∪ S7 ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧
        ij.1 < Mn ∧ w ij.2 < w F ∧ ¬ (w L < w ij.1 ∧ Mx < ij.2) := by
    intro ij h1
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, m1, m2, m5, m7] at h1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases h1 with ((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩
    · have h3 : j ≠ F := fun h => by
        rw [h] at hj
        exact absurd hj (lt_irrefl _)
      have h4 : (w F).val ≠ 0 := by
        rw [Fin.lt_def] at hj
        omega
      have h5 : Mn ≠ F := fun h => by
        rw [← h] at h4
        exact h4 hMn
      have h6 : j.val ≠ F.val := fun h => h3 (Fin.ext h)
      have h7 : Mn.val ≠ F.val := fun h => h5 (Fin.ext h)
      exact ⟨Fin.lt_def.2 (by simp only []; omega), hj, Fin.lt_def.2 (by simp only []; omega),
        hj, fun h => absurd h.1 (not_lt.2 hab.le)⟩
    · have h3 := hwne i Mn (ne_of_lt hi.2)
      have h4 := hwne F Mn (ne_of_lt (lt_trans hi.1 hi.2))
      exact ⟨hi.2, Fin.lt_def.2 (by simp only []; omega), hi.2,
        Fin.lt_def.2 (by simp only []; omega), fun h => absurd h.2 (not_lt.2 hpq.le)⟩
    · obtain ⟨h3, h4⟩ := hBL x hx.1 hx.2.1 hx.2.2
      have h5 := hx.1
      rw [Fin.lt_def] at h5
      exact ⟨Fin.lt_def.2 (by simp only []; omega), h4, Fin.lt_def.2 (by simp only []; omega),
        hx.2.2, fun h => absurd h.2 (not_lt.2 hx.2.1.le)⟩
    · rcases hgy y hy.1 hy.2.1 hy.2.2 with ⟨hgn, _⟩ | ⟨hge, _, hc⟩
      · obtain ⟨h3, h4⟩ := hAM y hy.1 hy.2.1 hy.2.2
        have h5 := hy.2.1
        rw [Fin.lt_def] at h5
        rw [hgn]
        exact ⟨h4, Fin.lt_def.2 (by simp only []; omega), hy.1,
          Fin.lt_def.2 (by simp only []; omega), fun h => absurd h.1 (not_lt.2 hy.2.2.le)⟩
      · obtain ⟨e1, e2, _, e4, e5, e6, _, _, _⟩ := he hc
        rw [hge]
        exact ⟨e1, e2, e4, e5, e6⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1] at hcard
  have c1 : S1.card = (w F).val := by
    rw [hS1, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), card_preimage,
      Fin.card_Iio]
  have c2 : S2.card = Mn.val - 1 := by
    rw [hS2, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Fin.card_Ioo]
    omega
  have c5 : S5.card =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card := by
    rw [hS5, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
  have c7 : S7.card =
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card := by
    rw [hS7, Finset.card_image_of_injOn hginj]
  omega

/-! ### The other half, by reverse-complement -/

theorem card_filter_rev {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x.rev) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ => x.rev) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (h x).1 hx.2⟩
  · intro a _ b _ hab
    exact Fin.rev_injective hab
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h b.rev).2 ?_⟩
    rw [Fin.rev_rev]
    exact hb.2

theorem card_filter_rev_pair {n : ℕ} (P Q : Fin n × Fin n → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ ij, P ij ↔ Q (ij.2.rev, ij.1.rev)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun ij _ => (ij.2.rev, ij.1.rev)) ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_filter] at hij ⊢
    exact ⟨Finset.mem_univ _, (h ij).1 hij.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Fin.rev_injective hab.2) (Fin.rev_injective hab.1)
  · rintro ⟨a, b⟩ hb
    rw [Finset.mem_filter] at hb
    refine ⟨(b.rev, a.rev), ?_, by simp only [Fin.rev_rev]⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h (b.rev, a.rev)).2 ?_⟩
    simp only [Fin.rev_rev]
    exact hb.2

/-! ### The case where the first value is below the last value and the minimum is left of the
maximum -/

theorem caseA {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t))
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j)) (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)) (nd4 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n) (hab : w F < w L) (hpq : Mn < Mx) :
    2 * n ≤ inversions w + 6 := by
  classical
  have hn : 2 ≤ n := by
    have h1 := Mx.isLt
    rw [Fin.lt_def] at hpq
    omega
  have hFrev : F.rev = L := Fin.ext (by rw [Fin.val_rev]; omega)
  have hLrev : L.rev = F := Fin.ext (by rw [Fin.val_rev]; omega)
  have hwne : ∀ i j : Fin n, i ≠ j → (w i).val ≠ (w j).val :=
    fun i j h h' => h (w.injective (Fin.ext h'))
  -- the minimum is not first and the maximum is not last
  have hp : 0 < Mn.val := by
    by_contra h0
    apply hind
    refine ⟨1, by omega, by omega, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h1 : i = Mn := Fin.ext (by omega)
      rw [h1, hMn]
      omega
    · by_contra h1
      have h2 := hwne i Mn (fun h => h1 (by rw [h]; omega))
      omega
  have hq : Mx.val + 2 ≤ n := by
    by_contra h0
    have hMxn := Mx.isLt
    apply hind
    refine ⟨n - 1, by omega, by omega, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h2 := hwne i Mx (fun h => by rw [h] at hi; omega)
      have h3 := (w i).isLt
      omega
    · by_contra h1
      have h2 : i = Mx := Fin.ext (by have := i.isLt; omega)
      rw [h2] at hi
      omega
  -- the two halves
  have h1 := half_count w hav nd1 nd2 F L Mn Mx hF hL hMn hMx hab hpq
  have h2 := half_count ((Fin.revPerm.trans w).trans Fin.revPerm) ((avoids_rc w).2 hav) (fun h => nd3 ((d3_iff w).2 h))
    (fun h => by
      have h3 := (d2_iff _).1 h
      rw [rc_symm] at h3
      exact nd4 ((d4_iff w).2 ((d3_iff w.symm).2 h3)))
    F L Mx.rev Mn.rev hF hL
    (by rw [rc_apply, Fin.rev_rev, Fin.val_rev]; omega)
    (by rw [rc_apply, Fin.rev_rev, Fin.val_rev]; omega)
    (by rw [rc_apply, rc_apply, hFrev, hLrev]; exact Fin.rev_lt_rev.2 hab)
    (Fin.rev_lt_rev.2 hpq)
  have e1 : (((Fin.revPerm.trans w).trans Fin.revPerm) F).val = n - ((w L).val + 1) := by
    rw [rc_apply, hFrev, Fin.val_rev]
  have e2 : Mx.rev.val = n - (Mx.val + 1) := Fin.val_rev Mx
  have e3 : (Finset.univ.filter fun x : Fin n =>
      Mx.rev < x ∧ x < Mn.rev ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) x < ((Fin.revPerm.trans w).trans Fin.revPerm) F).card =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w L < w x).card := by
    apply card_filter_rev
    intro x
    rw [rc_apply, rc_apply, hFrev, Fin.rev_lt_rev, Fin.rev_lt_iff, Fin.lt_rev_iff]
    constructor
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a2, a1, a3⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a2, a1, a3⟩
  have e4 : (Finset.univ.filter fun y : Fin n =>
      y < Mx.rev ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) F < ((Fin.revPerm.trans w).trans Fin.revPerm) y ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) y < ((Fin.revPerm.trans w).trans Fin.revPerm) L).card =
      (Finset.univ.filter fun y : Fin n => Mx < y ∧ w F < w y ∧ w y < w L).card := by
    apply card_filter_rev
    intro y
    rw [rc_apply, rc_apply, rc_apply, hFrev, hLrev, Fin.rev_lt_rev, Fin.rev_lt_rev,
      Fin.lt_rev_iff]
    constructor
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a1, a3, a2⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a1, a3, a2⟩
  have e5 : (Finset.univ.filter fun ij : Fin n × Fin n =>
      ij.1 < ij.2 ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) ij.2 < ((Fin.revPerm.trans w).trans Fin.revPerm) ij.1 ∧ ij.1 < Mx.rev ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) ij.2 < ((Fin.revPerm.trans w).trans Fin.revPerm) F ∧
        ¬ (((Fin.revPerm.trans w).trans Fin.revPerm) L < ((Fin.revPerm.trans w).trans Fin.revPerm) ij.1 ∧ Mn.rev < ij.2)).card =
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ Mx < ij.2 ∧ w L < w ij.1 ∧
          ¬ (w ij.2 < w F ∧ ij.1 < Mn)).card := by
    apply card_filter_rev_pair
    intro ij
    simp only [rc_apply, hFrev, hLrev, Fin.lt_rev_iff, Fin.rev_lt_iff, Fin.rev_rev]
  rw [e1, e2, e3, e4, e5] at h2
  -- the two families of inversions are disjoint
  have hdis : Disjoint (Finset.univ.filter fun ij : Fin n × Fin n =>
      ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ ij.1 < Mn ∧ w ij.2 < w F ∧
        ¬ (w L < w ij.1 ∧ Mx < ij.2))
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ Mx < ij.2 ∧ w L < w ij.1 ∧
          ¬ (w ij.2 < w F ∧ ij.1 < Mn)) := by
    rw [Finset.disjoint_left]
    intro ij a1 a2
    rw [Finset.mem_filter] at a1 a2
    exact a1.2.2.2.2.2 ⟨a2.2.2.2.2.1, a2.2.2.2.1⟩
  have hsub : (Finset.univ.filter fun ij : Fin n × Fin n =>
      ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ ij.1 < Mn ∧ w ij.2 < w F ∧
        ¬ (w L < w ij.1 ∧ Mx < ij.2)) ∪
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ Mx < ij.2 ∧ w L < w ij.1 ∧
          ¬ (w ij.2 < w F ∧ ij.1 < Mn)) ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 := by
    intro ij a1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at a1
    rw [Finset.mem_filter]
    rcases a1 with a1 | a1
    · exact ⟨Finset.mem_univ _, a1.2.1, a1.2.2.1⟩
    · exact ⟨Finset.mem_univ _, a1.2.1, a1.2.2.1⟩
  have hinv := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hinv
  -- the entries between the minimum and the maximum
  have hB : Mx.val - Mn.val - 1 ≤
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card +
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w L < w x).card := by
    have hsubB : Finset.Ioo Mn Mx ⊆
        (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F) ∪
        (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w L < w x) := by
      intro x hx
      rw [Finset.mem_Ioo] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases between_not_mid w hav hind F L Mn Mx x hF hL hMn hMx hx.1 hx.2 with h | h
      · exact Or.inl ⟨Finset.mem_univ _, hx.1, hx.2, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, hx.1, hx.2, h⟩
    have hc := (Finset.card_le_card hsubB).trans (Finset.card_union_le _ _)
    rw [Fin.card_Ioo] at hc
    exact hc
  -- the entries with a value between the first and the last value
  have hM : (w L).val - (w F).val - 1 ≤
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card +
      (Finset.univ.filter fun y : Fin n => Mx < y ∧ w F < w y ∧ w y < w L).card := by
    have hsubM : (Finset.univ.filter fun y : Fin n => w y ∈ Finset.Ioo (w F) (w L)) ⊆
        (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L) ∪
        (Finset.univ.filter fun y : Fin n => Mx < y ∧ w F < w y ∧ w y < w L) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Ioo] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hy1 := hy.2.1
      have hy2 := hy.2.2
      by_cases hyp : y < Mn
      · exact Or.inl ⟨Finset.mem_univ _, hyp, hy1, hy2⟩
      · by_cases hyq : Mx < y
        · exact Or.inr ⟨Finset.mem_univ _, hyq, hy1, hy2⟩
        · exfalso
          have hyMn : y ≠ Mn := fun h => by
            rw [h, Fin.lt_def, hMn] at hy1
            omega
          have hyMx : y ≠ Mx := fun h => by
            rw [h, Fin.lt_def] at hy2
            have h3 := (w L).isLt
            omega
          have a1 : Mn < y := lt_of_le_of_ne (not_lt.1 hyp) (Ne.symm hyMn)
          have a2 : y < Mx := lt_of_le_of_ne (not_lt.1 hyq) hyMx
          rcases between_not_mid w hav hind F L Mn Mx y hF hL hMn hMx a1 a2 with h | h
          · exact absurd h (not_lt.2 hy1.le)
          · exact absurd h (not_lt.2 hy2.le)
    have hc := (Finset.card_le_card hsubM).trans (Finset.card_union_le _ _)
    rw [card_preimage, Fin.card_Ioo] at hc
    exact hc
  unfold inversions
  rw [Fin.lt_def] at hab hpq
  have hbn := (w L).isLt
  omega

/-- If a 1324-avoider is indecomposable and stays indecomposable when its first entry, its entry
`1`, its last entry or its entry `n` is deleted, it has at least `2n - 6` inversions. -/
theorem lv_structure {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t))
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j)) (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)) (nd4 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j)) :
    2 * n ≤ inversions w + 6 := by
  by_cases hn : n ≤ 3
  · omega
  obtain ⟨F, hF⟩ : ∃ F : Fin n, F.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin n, L.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp only []; omega⟩
  obtain ⟨Mn, hMn⟩ : ∃ Mn : Fin n, (w Mn).val = 0 :=
    ⟨w.symm F, by rw [Equiv.apply_symm_apply]; exact hF⟩
  obtain ⟨Mx, hMx⟩ : ∃ Mx : Fin n, (w Mx).val + 1 = n :=
    ⟨w.symm L, by rw [Equiv.apply_symm_apply]; exact hL⟩
  rcases lt_trichotomy (w F) (w L) with hab | hab | hab
  · rcases lt_trichotomy Mn Mx with hpq | hpq | hpq
    · exact caseA w hav hind nd1 nd2 nd3 nd4 F L Mn Mx hF hL hMn hMx hab hpq
    · exfalso
      rw [hpq] at hMn
      omega
    · have hsF : w.symm F = Mn := by
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by rw [hMn, hF])
      have hsL : w.symm L = Mx := by
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by omega)
      have h := caseB w.symm F L hF hL (by rw [hsF, hsL]; exact hpq)
        (fun h => nd2 ((d2_iff w).2 h)) (fun h => nd4 ((d4_iff w).2 h))
      rw [inversions_symm] at h
      exact h
  · exfalso
    have h1 := congrArg Fin.val (w.injective hab)
    omega
  · exact caseB w F L hF hL hab nd1 nd3

end OMA.LV26

theorem result : OMA.R_arxiv_2609_06717_R1_H1_R1.H1 := by
  intro n w hav hinv hind
  by_contra hno
  have h := OMA.LV26.lv_structure w hav hind (fun h => hno (Or.inl h))
    (fun h => hno (Or.inr (Or.inl h))) (fun h => hno (Or.inr (Or.inr (Or.inl h))))
    (fun h => hno (Or.inr (Or.inr (Or.inr h))))
  omega

end Child0

-- Adapted from proofs/arxiv-2609.06717.R1.H1.R1.H2.lean.
namespace Child1
-- Specialized to the central strip from https://github.com/lefttosolve2/open-math-agents/pull/275939 (proofs/arxiv-2609.06717.R1.H1.lean)

-- Credit: @dywsy21
/-!
Inversion monotonicity for 1324-avoiding permutations when k ≤ 2n+6,
the range of Lingsen Meng, arXiv:2609.06717v2. The range k ≤ 2n-7
was proved by Svante Linusson and Emil Verkama, arXiv:2408.15075.

We give a proof by recurrences. All ranks start at zero and coefficients
in negative degree vanish.

* A n a k counts avoiders with k inversions whose letters of rank at
  least a avoid 213. Prepending rank b costs b inversions. If b ≤ a
  the remaining word is counted by A at parameter b. If b > a, two
  groups of high ranks are forced into skew order. Inverting the word
  makes these two groups consecutive, with a unrestricted positions
  in front of them. See A_rec and C_pair.
* PP a k is the stable value of A n a k for n ≥ k+2. We subtract the
  contribution D of these coefficients from the first difference in
  n. For the unrestricted problem put t = k-2n+6. The resulting error
  is zero for t < 0. For fixed t ≤ 12 it has constant first difference
  for n ≥ 45. The main term is convex. Thus it suffices to check the
  finitely many inequalities in Tests. See F_rec, rows_affine,
  total_convex and of_tests.
* The last part verifies these inequalities by integer arithmetic in
  the kernel. The tables are certificates. The proof checks their
  entries using the recurrences, including the initial conditions.
  The final theorem applies the parent reduction via residual_iff.
-/

/-!
The extra parameter a records the requirement that the entries of rank at
least a avoid 213. Inserting a new first entry of rank b is legal precisely
when this requirement holds for b. We number both ranks and positions from 0.
-/

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717

abbrev Word (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

/-- The large letters avoid 213. -/
def High (w : Word n) (a : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → w j < w i → w i < w k → (w j).val < a

/-- No letter in the given interval precedes a letter above it. -/
def Gap (w : Word n) (a b : ℕ) : Prop :=
  ∀ i j, i < j → (w i).val < b → b ≤ (w j).val → (w i).val < a

/-- Prepend a letter, preserving the order of the old letters. -/
def front (b : Fin (n+1)) (w : Word n) : Word (n+1) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr w).trans (finSuccEquiv' b).symm)

@[simp] theorem front_zero (b : Fin (n+1)) (w : Word n) : front b w 0 = b := by
  simp [front]

@[simp] theorem front_succ (b : Fin (n+1)) (w : Word n) (i : Fin n) :
    front b w i.succ = b.succAbove (w i) := by
  simp [front]

lemma raise_val (b : Fin (n+1)) (i : Fin n) :
    (b.succAbove i).val = if i.val < b.val then i.val else i.val + 1 := by
  by_cases h : i.val < b.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (show b.val ≤ i.val by omega), if_neg h]
    rfl

lemma raise_lt (b : Fin (n+1)) (i : Fin n) : b.succAbove i < b ↔ i.val < b.val :=
  Fin.succAbove_lt_iff_castSucc_lt b i

lemma lt_raise (b : Fin (n+1)) (i : Fin n) : b < b.succAbove i ↔ b.val ≤ i.val :=
  Fin.lt_succAbove_iff_le_castSucc b i

theorem sum_front (f : Word (n+1) → ℤ) :
    ∑ w, f w = ∑ b : Fin (n+1), ∑ w : Word n, f (front b w) := by
  classical
  let g : Fin (n+1) × Word n → Word (n+1) := fun u => front u.1 u.2
  have inj : Function.Injective g := by
    rintro ⟨b,w⟩ ⟨c,v⟩ h
    change front b w = front c v at h
    have hbc := DFunLike.congr_fun h 0
    simp only [front_zero] at hbc
    subst c
    have hwv : w = v := by
      apply Equiv.ext
      intro i
      apply (Fin.strictMono_succAbove b).injective
      simpa only [front_succ] using DFunLike.congr_fun h i.succ
    rw [hwv]
  have hg : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2
      ⟨inj, by simp [Word, Fintype.card_perm, Nat.factorial_succ]⟩
  rw [← (Equiv.ofBijective g hg).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem inv_front (b : Fin (n+1)) (w : Word n) :
    inversions (front b w) = b.val + inversions w := by
  classical
  let v := front b w
  let S := Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2 ∧ v p.2 < v p.1)
  have l : (S.filter fun p => p.1 = 0).card = b.val := by
    rw [← Fin.card_Iio b]
    refine Finset.card_bij (fun p _ => v p.2) ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [Finset.mem_Iio]
      simpa only [h.2, v, front_zero] using h.1.2
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
      exact Prod.ext (((Finset.mem_filter.mp h).2).trans (Finset.mem_filter.mp h').2.symm)
        (v.injective e)
    · intro x hx
      rw [Finset.mem_Iio] at hx
      have v0 : v 0 = b := front_zero b w
      have hn : v.symm x ≠ 0 := fun e => hx.ne (by
        simpa only [v.apply_symm_apply, v0] using congrArg v e)
      refine ⟨(0,v.symm x), ?_, v.apply_symm_apply _⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, v.apply_symm_apply, v0]
      exact ⟨⟨Fin.pos_of_ne_zero hn,hx⟩,trivial⟩
  have r : (S.filter fun p => ¬p.1 = 0).card = inversions w := by
    symm
    unfold inversions
    refine Finset.card_bij (fun p _ => (p.1.succ, p.2.succ)) ?_ ?_ ?_
    · intro p hp
      simpa only [S, v, Finset.mem_filter, Finset.mem_univ, true_and, front_succ,
        Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff, Fin.succ_ne_zero,
        not_false_eq_true, and_true] using hp
    · intro p _ q _ h
      exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
        (Fin.succ_injective _ (congrArg Prod.snd h))
    · rintro ⟨i,j⟩ h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨x,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h.2
      obtain ⟨y,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt h.1.1))
      refine ⟨(x,y), ?_, rfl⟩
      simpa only [v, Finset.mem_filter, Finset.mem_univ, true_and, front_succ,
        Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff] using h.1
  change S.card = _
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1 = 0), l, r]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/arxiv-2609.06717.R1.H1.R1.lean#L30-L41 (via LTS Wiki)
theorem avoids_iff {w : Word n} :
    Avoids1324 w ↔ ¬ (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a < w c ∧ w c < w b ∧ w b < w d) := by
  unfold Avoids1324
  apply not_congr
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), hv⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hv⟩
    refine ⟨![a, b, c, d], ?_, hv⟩
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> assumption

theorem avoid_front (b : Fin (n+1)) (w : Word n) :
    Avoids1324 (front b w) ↔ Avoids1324 w ∧ High w b.val := by
  rw [avoids_iff, avoids_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨i,j,k,l,hi,hj,hk,h₁,h₂,h₃⟩
      exact h ⟨i.succ,j.succ,k.succ,l.succ,Fin.succ_lt_succ_iff.mpr hi,
        Fin.succ_lt_succ_iff.mpr hj,Fin.succ_lt_succ_iff.mpr hk, by
          simpa only [front_succ, Fin.succAbove_lt_succAbove_iff] using And.intro h₁ ⟨h₂,h₃⟩⟩
    · intro i j k hi hj h₁ h₂
      by_contra! h₃
      exact h ⟨0,i.succ,j.succ,k.succ,Fin.succ_pos i,Fin.succ_lt_succ_iff.mpr hi,
        Fin.succ_lt_succ_iff.mpr hj, by
          simpa only [front_zero, front_succ, Fin.succAbove_lt_succAbove_iff,
            lt_raise] using And.intro h₃ ⟨h₁,h₂⟩⟩
  · rintro ⟨ha,hh⟩ ⟨i,j,k,l,hi,hj,hk,h₁,h₂,h₃⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hi))
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hj))
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hk))
    simp only [Fin.succ_lt_succ_iff, front_succ, Fin.succAbove_lt_succAbove_iff] at hi hj hk h₁ h₂ h₃
    by_cases h : i = 0
    · rw [h, front_zero, lt_raise] at h₁
      exact (hh j k l hj hk h₂ h₃).not_ge h₁
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
    rw [front_succ, Fin.succAbove_lt_succAbove_iff] at h₁
    exact ha ⟨i,j,k,l,Fin.succ_lt_succ_iff.mp hi,hj,hk,h₁,h₂,h₃⟩

theorem high_front (b : Fin (n+1)) (w : Word n) {a : ℕ} (hab : a ≤ b.val) :
    High (front b w) a ↔ High w a ∧ Gap w a b.val := by
  have sub (i : Fin n) : (b.succAbove i).val < a ↔ i.val < a := by
    rw [raise_val]
    split <;> omega
  constructor
  · intro h
    constructor
    · intro i j k hi hj hu hv
      have ht := h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hi)
        (Fin.succ_lt_succ_iff.mpr hj) (by simpa only [front_succ,
          Fin.succAbove_lt_succAbove_iff] using hu) (by simpa only [front_succ,
          Fin.succAbove_lt_succAbove_iff] using hv)
      exact (sub _).mp (by simpa only [front_succ] using ht)
    · intro i j hij hu hv
      have ht := h 0 i.succ j.succ (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hij)
        (by simpa only [front_zero,front_succ,raise_lt] using hu)
        (by simpa only [front_zero,front_succ,lt_raise] using hv)
      exact (sub _).mp (by simpa only [front_succ] using ht)
  · rintro ⟨hh,hg⟩ i j k hij hjk hu hv
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hij))
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hjk))
    simp only [front_succ, sub, Fin.succ_lt_succ_iff] at hij hjk hu hv ⊢
    by_cases hi : i = 0
    · rw [hi,front_zero,raise_lt] at hu
      rw [hi,front_zero,lt_raise] at hv
      exact hg j k hjk hu hv
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    simp only [front_succ, Fin.succAbove_lt_succAbove_iff, Fin.succ_lt_succ_iff] at hij hu hv
    exact hh i j k hij hjk hu hv

lemma High.mono {w : Word n} {a b : ℕ} (h : High w a) (hab : a ≤ b) : High w b :=
  fun i j k h₁ h₂ h₃ h₄ => (h i j k h₁ h₂ h₃ h₄).trans_le hab

theorem high_front_of_le (b : Fin (n+1)) (w : Word n) {a : ℕ} (hba : b.val ≤ a)
    (h : High w b.val) : High (front b w) a :=
  ((high_front b w le_rfl).mpr ⟨h, fun _ _ _ hlt _ => hlt⟩).mono hba

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! We use integer arguments for coefficients. All generating series have
coefficient zero in negative degree. -/

variable {n a b m : ℕ} {k : ℤ}

noncomputable def flag (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

lemma flag_congr {p q : Prop} (h : p ↔ q) : flag p = flag q := by rw [h]

lemma flag_false {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]

lemma flag_true {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]

noncomputable def count (n : ℕ) (P : Word n → Prop) (k : ℤ) : ℤ :=
  ∑ w : Word n, flag (P w ∧ (inversions w : ℤ) = k)

lemma count_congr {P Q : Word n → Prop} {j : ℤ}
    (he : k = j) (h : ∀ w, P w ↔ Q w) : count n P k = count n Q j := by
  rw [he]
  exact Fintype.sum_congr _ _ fun w => flag_congr (and_congr_left' (h w))

lemma count_neg (P : Word n → Prop) (h : k < 0) : count n P k = 0 := by
  exact sum_eq_zero fun w _ => flag_false fun hw => by have := hw.2; omega

lemma count_nonneg (P : Word n → Prop) (k : ℤ) : 0 ≤ count n P k := by
  apply sum_nonneg
  intro i _
  unfold flag
  split <;> decide

noncomputable def A (n a : ℕ) (k : ℤ) : ℤ :=
  count n (fun w => Avoids1324 w ∧ High w a) k

noncomputable def K (n a b : ℕ) (k : ℤ) : ℤ :=
  count n (fun w => Avoids1324 w ∧ High w a ∧ Gap w a b) k

/-- The two groups of high letters have sizes y and x in order of
appearance. Every high letter in the first group exceeds every letter
in the second group. Charge these xy inversions separately. -/
noncomputable def C (a x y : ℕ) (k : ℤ) : ℤ :=
  K (a+x+y) a (a+x) (k + x * (y : ℤ))

/-- The exceptional first ranks above a, normalized by removing the
first n-1 forced inversions from a word of length n = a+m+1. -/
noncomputable def B (a m : ℕ) (d : ℤ) : ℤ :=
  ∑ j ∈ range m, C a (j+1) (m-1-j) (d - j * ((m-1-j : ℕ) : ℤ))

lemma high_full (w : Word n) (h : n ≤ a+2) : High w a := by
  intro i j l _ _ h₁ h₂
  rw [Fin.lt_def] at h₁ h₂
  omega

theorem A_full (n a k : ℕ) (h : n ≤ a+2) : A n a k = (avoidanceCount n k : ℤ) := by
  classical
  unfold A count flag avoidanceCount
  rw [← sum_boole]
  apply Fintype.sum_congr
  intro w
  by_cases e : Avoids1324 w ∧ inversions w = k
  · simp [high_full w h,e.1,e.2]
  · simp [high_full w h, e]

lemma A_same {b : ℕ} (ha : n ≤ a+2) (hb : n ≤ b+2) (k : ℤ) : A n a k = A n b k := by
  apply count_congr rfl
  intro w
  simp only [high_full w ha, high_full w hb]

lemma A_neg (n a : ℕ) (hk : k < 0) : A n a k = 0 := count_neg _ hk

lemma C_end (a x : ℕ) (k : ℤ) : C a x 0 k = A (a+x) a k := by
  simp only [C, Nat.cast_zero, mul_zero, add_zero, K, A]
  apply count_congr rfl
  intro w
  have h : Gap w a (a+x) := fun _ j _ _ hj => False.elim (hj.not_gt (w j).isLt)
  simp only [h, and_true]

lemma K_small (n a b : ℕ) (k : ℤ) (hb : b ≤ a) : K n a b k = A n a k := by
  apply count_congr rfl
  intro w
  have h : Gap w a b := fun _ _ _ hi _ => hi.trans_le hb
  simp only [h,and_true]

theorem front_low_iff (w : Word n) (b : Fin (n+1)) (h : b.val ≤ a) :
    Avoids1324 (front b w) ∧ High (front b w) a ↔ Avoids1324 w ∧ High w b.val := by
  rw [avoid_front]
  exact ⟨And.left, fun hw => ⟨hw,high_front_of_le b w h hw.2⟩⟩

theorem front_high_iff (w : Word n) (b : Fin (n+1)) (h : a ≤ b.val) :
    Avoids1324 (front b w) ∧ High (front b w) a ↔ Avoids1324 w ∧ High w a ∧ Gap w a b.val := by
  rw [avoid_front,high_front b w h]
  exact ⟨fun hw => ⟨hw.1.1,hw.2⟩, fun hw => ⟨⟨hw.1,hw.2.1.mono h⟩,hw.2⟩⟩

/-- Split by the first rank. -/
theorem A_rank (n a : ℕ) (k : ℤ) :
    A (n+1) a k = ∑ b ∈ range (n+1),
      if b ≤ a then A n b (k-b) else K n a b (k-b) := by
  unfold A count
  rw [sum_front, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro b
  split
  next h =>
    apply Fintype.sum_congr
    intro w
    apply flag_congr
    dsimp only
    rw [front_low_iff w b h, inv_front]
    push_cast
    exact and_congr Iff.rfl (by omega)
  next h =>
    unfold K count
    apply Fintype.sum_congr
    intro w
    apply flag_congr
    dsimp only
    rw [front_high_iff w b (by omega : a ≤ b.val), inv_front]
    push_cast
    exact and_congr Iff.rfl (by omega)

theorem A_rec (a m : ℕ) (k : ℤ) :
    A (a+m+1) a k = (∑ b ∈ range (a+1), A (a+m) b (k-b)) + B a m (k-(a+m : ℕ)) := by
  rw [A_rank]
  conv_lhs => arg 1; rw [show a+m+1 = a+1+m by omega]
  rw [sum_range_add]
  congr 1
  · refine sum_congr rfl fun b hb => if_pos ?_
    have := mem_range.mp hb
    omega
  · unfold B
    apply sum_congr rfl
    intro j hj
    have hjm := mem_range.mp hj
    rw [if_neg (by omega : ¬ a+1+j ≤ a), C]
    rw [show a+(j+1)+(m-1-j) = a+m by omega, show a+1+j = a+(j+1) by omega]
    congr 1
    rw [Int.ofNat_sub (by omega : j ≤ m-1), Int.ofNat_sub (by omega : 1 ≤ m)]
    push_cast
    ring

theorem A_all (n : ℕ) (k : ℤ) :
    A (n+1) (n+1) k = ∑ b ∈ range (n+1), A n b (k-b) := by
  rw [A_rank]
  refine sum_congr rfl fun b hb => if_pos (le_of_lt (mem_range.mp hb))

theorem A_zero (a : ℕ) (k : ℤ) : A 0 a k = if k = 0 then 1 else 0 := by
  have ha : ∀ w : Word 0, Avoids1324 w := by
    intro w
    rw [avoids_iff]
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  have hi : ∀ w : Word 0, inversions w = 0 := by
    intro w
    simp [inversions]
  classical
  simp only [A, count, ha, high_full _ (by omega : 0 ≤ a+2), hi,
    true_and, Nat.cast_zero, flag, eq_comm (a := (0 : ℤ))]
  simp [Word]

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! The entry g(b) is the least permissible rank to prepend after b.
We also use it when b itself is too small to prepend. -/

variable {n a k : ℕ} {w : Word n}

lemma gap_mono {a b k : ℕ} (h : Gap w a k) (hab : a ≤ b) : Gap w b k :=
  fun i j h₁ h₂ h₃ => (h i j h₁ h₂ h₃).trans_le hab

lemma high_gap_exists (w : Word n) (k : ℕ) :
    ∃ a : ℕ, High w a ∧ Gap w a k :=
  ⟨n, high_full _ (by omega), fun i _ _ _ _ => (w i).isLt⟩

noncomputable def prof (w : Word n) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (high_gap_exists w k)

lemma prof_le : prof w k ≤ a ↔ High w a ∧ Gap w a k := by
  classical
  unfold prof
  constructor
  · intro h
    have hh := Nat.find_spec (high_gap_exists w k)
    exact ⟨hh.1.mono h, gap_mono hh.2 h⟩
  exact fun h => Nat.find_min' (high_gap_exists w k) h

lemma prof_zero : prof w 0 ≤ a ↔ High w a := by
  rw [prof_le]
  exact and_iff_left (fun _ _ _ h _ => (Nat.not_lt_zero _ h).elim)

lemma prof_last (w : Word n) {k : ℕ} (hk : n ≤ k) : prof w k = prof w 0 := by
  refine le_antisymm (prof_le.mpr ⟨prof_zero.mp le_rfl, fun _ j _ _ h =>
    ((w j).isLt.not_ge (hk.trans h)).elim⟩) ?_
  exact prof_zero.mpr (prof_le.mp (le_refl (prof w k))).1

lemma prof_bound (w : Word n) (k : ℕ) :
    prof w 0 ≤ prof w k ∧ prof w k ≤ max (prof w 0) k := by
  refine ⟨prof_zero.mpr (prof_le.mp (le_refl _)).1, prof_le.mpr ?_⟩
  exact ⟨prof_zero.mp (le_max_left _ _), fun _ _ _ h _ => h.trans_le (le_max_right _ _)⟩

/-- State transition at a new first rank b. The value at index zero
is the lower bound on the next rank. -/
def step (n : ℕ) (g : ℕ → ℕ) (b k : ℕ) : ℕ :=
  if k ≤ b then max (g b) (g k)
  else if k ≤ n then max b (g (k-1)) + 1
  else g b

lemma prof_front_zero (b : Fin (n+1)) (hb : prof w 0 ≤ b.val) :
    prof (front b w) 0 = prof w b.val := by
  have h : prof w b.val ≤ b.val :=
    prof_le.mpr ⟨prof_zero.mp hb, fun _ _ _ hlt _ => hlt⟩
  have hp := prof_zero.mpr ((high_front b w h).mpr (prof_le.mp le_rfl))
  exact le_antisymm hp (prof_le.mpr ((high_front b w (hp.trans h)).mp (prof_zero.mp le_rfl)))

lemma gap_front_small (b : Fin (n+1)) (hk : k ≤ b.val) :
    Gap (front b w) a k ↔ Gap w a k := by
  constructor
  · intro h i j hij hi hj
    have e := h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    simp only [front_succ,raise_val] at e
    split_ifs at e <;> omega
  · intro h i j hij hi hj
    have hn : i ≠ 0 := fun e => by rw [e,front_zero] at hi; omega
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hij))
    have e := h i j (Fin.succ_lt_succ_iff.mp hij)
    simp only [front_succ,raise_val] at hi hj ⊢
    split_ifs at hi hj ⊢ <;> omega

lemma gap_front_large (b : Fin (n+1)) (hk : b.val < k) (hn : k ≤ n) :
    Gap (front b w) a k ↔ b.val < a ∧ Gap w (a-1) (k-1) := by
  constructor
  · intro h
    have ha : b.val < a := by
      let x : Fin n := ⟨k-1,by omega⟩
      let j := w.symm x
      have hj : w j = x := w.apply_symm_apply _
      have hj' : k ≤ (front b w j.succ).val := by
        rw [front_succ, hj, raise_val, if_neg (show ¬ x.val < b.val from
          show ¬ k-1 < b.val by omega)]
        change k ≤ k-1+1
        omega
      simpa only [front_zero] using
        h 0 j.succ (Fin.succ_pos _) (by simpa only [front_zero] using hk) hj'
    refine ⟨ha, ?_⟩
    intro i j hij hi hj
    have e := h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    simp only [front_succ,raise_val] at e
    split_ifs at e <;> omega
  · rintro ⟨ha,h⟩ i j hij hi hj
    by_cases e : i = 0
    · rwa [e,front_zero]
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero e
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hij))
    have ht := h i j (Fin.succ_lt_succ_iff.mp hij)
    simp only [front_succ,raise_val] at hi hj ⊢
    split_ifs at hi hj ⊢ <;> omega

theorem prof_front (b : Fin (n+1)) (hb : prof w 0 ≤ b.val) :
    prof (front b w) = step n (prof w) b.val := by
  have h₀ := prof_front_zero b hb
  have h₁ : prof w b.val ≤ b.val := prof_le.mpr ⟨prof_zero.mp hb,fun _ _ _ h _ => h⟩
  funext k
  suffices h : ∀ a, prof (front b w) k ≤ a ↔ step n (prof w) b.val k ≤ a from
    le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro a
  by_cases hkb : k ≤ b.val
  · rw [prof_le, ← prof_zero, h₀, gap_front_small b hkb, step, if_pos hkb, max_le_iff]
    exact ⟨fun h => ⟨h.1,prof_le.mpr ⟨prof_zero.mp ((prof_bound _ _).1.trans h.1),h.2⟩⟩,
      fun h => ⟨h.1,(prof_le.mp h.2).2⟩⟩
  by_cases hkn : k ≤ n
  · rw [prof_le, ← prof_zero, h₀, gap_front_large b (by omega) hkn, step,
      if_neg hkb, if_pos hkn]
    constructor
    · rintro ⟨_,h,hg⟩
      have ht : prof w (k-1) ≤ a-1 := prof_le.mpr ⟨prof_zero.mp (by omega),hg⟩
      omega
    · intro h
      refine ⟨by omega, by omega, (prof_le.mp (show prof w (k-1) ≤ a-1 by omega)).2⟩
  rw [prof_last _ (by omega : n+1 ≤ k), h₀, step, if_neg hkb, if_neg hkn]

lemma prof_empty (w : Word 0) : prof w = fun _ => 0 := by
  funext k
  rw [prof_last _ (Nat.zero_le _)]
  exact Nat.eq_zero_of_le_zero (prof_zero.mpr (high_full _ (by decide)))

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Count strings of legal prepends by total cost. We will only need
the state at ranks that can still be afforded. -/

def L : ℕ → ℕ → (ℕ → ℕ) → ℤ → ℤ
  | 0, _, _, k => if k = 0 then 1 else 0
  | a+1, n, g, k =>
    ∑ b ∈ range (n+1), if g 0 ≤ b then L a (n+1) (step n g b) (k-b) else 0

variable {a n m r : ℕ} {g h : ℕ → ℕ} {k : ℤ}

lemma step_zero (n : ℕ) (g : ℕ → ℕ) (b : ℕ) : step n g b 0 = max (g b) (g 0) := by
  simp [step]

lemma L_short (g : ℕ → ℕ) (n a : ℕ) (k : ℤ) (hk : k < (a : ℤ) * g 0) :
    L a n g k = 0 := by
  induction a generalizing g n k with
  | zero =>
    rw [L,if_neg (by push_cast at hk; omega)]
  | succ a ih =>
    rw [L]
    refine sum_eq_zero fun b _ => ?_
    split
    next hb =>
      apply ih
      rw [step_zero]
      have hh : (a : ℤ) * g 0 ≤ (a : ℤ) * (max (g b) (g 0) : ℕ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right (g b) (g 0)) (by omega)
      push_cast at hk
      rw [add_mul,one_mul] at hk
      omega
    rfl

lemma L_neg (a n : ℕ) (g : ℕ → ℕ) (hk : k < 0) : L a n g k = 0 :=
  L_short _ _ _ _ (hk.trans_le (by positivity))

lemma sum_trunc {N R : ℕ} {f : ℕ → ℤ} (h : R ≤ N)
    (hz : ∀ b, R < b → b ≤ N → f b = 0) :
    ∑ b ∈ range (N+1), f b = ∑ b ∈ range (R+1), f b := by
  symm
  apply sum_subset (range_mono (by omega : R+1 ≤ N+1))
  intro b hb hb'
  simp only [mem_range] at hb hb'
  exact hz b (by omega) (by omega)

/-- Agreement on affordable ranks suffices for the whole enumeration. -/
theorem L_agree (a : ℕ) (hn : r ≤ n) (hm : r ≤ m) (hk : k ≤ (r : ℤ))
    (e : ∀ i ≤ r, g i = h i) : L a n g k = L a m h k := by
  induction a generalizing k n m g h with
  | zero => rw [L,L]
  | succ a ih =>
    rw [L,L]
    rw [sum_trunc hn (by
      intro b hb _
      split
      · exact L_neg _ _ _ (by omega)
      rfl), sum_trunc hm (by
      intro b hb _
      split
      · exact L_neg _ _ _ (by omega)
      rfl)]
    refine sum_congr rfl fun b hb => ?_
    have hbr : b ≤ r := Nat.le_of_lt_succ (mem_range.mp hb)
    rw [e 0 (Nat.zero_le _)]
    split
    · refine ih (by omega) (by omega) (by omega) fun i hi => ?_
      simp only [step, e b hbr, e i hi, e (i-1) (by omega), if_pos (hi.trans hn),
        if_pos (hi.trans hm)]
    rfl

def dL (a n : ℕ) (g : ℕ → ℕ) (k : ℤ) : ℤ :=
  L (a+1) n g k - L a n g k

lemma dL_next (a n : ℕ) (g : ℕ → ℕ) (k : ℤ) :
    dL (a+1) n g k =
      ∑ b ∈ range (n+1), if g 0 ≤ b then dL a (n+1) (step n g b) (k-b) else 0 := by
  rw [dL, L]
  conv_lhs => rhs; rw [L]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  split <;> simp only [dL,sub_self]

lemma dL_identity (a : ℕ) (hk : k < a) :
    dL a (a+1) id k = 0 := by
  unfold dL
  rw [L]
  have hz : ∀ b ∈ range (a+1+1), b ≠ 0 →
      (if id 0 ≤ b then L a (a+1+1) (step (a+1) id b) (k-b) else 0) = 0 := by
    intro b _ hb
    rw [if_pos (show id 0 ≤ b from Nat.zero_le b)]
    apply L_short
    rw [step_zero]
    simp only [id, max_eq_left (Nat.zero_le b)]
    have hh : (a : ℤ) * 1 ≤ (a : ℤ) * b := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) hz, if_pos (show id 0 ≤ 0 from le_rfl),
    Nat.cast_zero, sub_zero, sub_eq_zero]
  refine L_agree a (r := a) (by omega) (by omega) hk.le fun i hi => ?_
  unfold step
  split
  · simp_all
  rw [if_pos (by omega : i ≤ a+1)]
  simp only [id, max_eq_right (Nat.zero_le _)]
  omega

/-- A first difference needs even less of the state. If the cost is
less than the number of prepends the difference vanishes. These two
facts propagate together. -/
theorem dL_locality (a : ℕ) :
    (∀ {n m r : ℕ} {g h : ℕ → ℕ} {k : ℤ}, r < n → r < m →
      k+1 ≤ (r : ℤ)+a → (∀ i ≤ r, g i = h i) → dL a n g k = dL a m h k) ∧
    (∀ {n : ℕ} {g : ℕ → ℕ} {k : ℤ}, 0 < n → k < a → dL a n g k = 0) := by
  induction a with
  | zero =>
    constructor
    · intro n m r g h k hn hm hk e
      unfold dL
      rw [L_agree 1 hn.le hm.le (by omega) e,L,L]
    · intro n g k _ hk
      rw [dL, L_neg _ _ _ (by omega), L_neg _ _ _ (by omega), sub_self]
  | succ a ih =>
    have agr : ∀ {n m r : ℕ} {g h : ℕ → ℕ} {k : ℤ}, r < n → r < m →
        k+1 ≤ (r : ℤ)+(↑(a+1 : ℕ) : ℤ) → (∀ i ≤ r, g i = h i) →
        dL (a+1) n g k = dL (a+1) m h k := by
      intro n m r g h k hn hm hk e
      rw [dL_next, dL_next]
      rw [sum_trunc hn.le (by
        intro b hb _
        split
        · apply ih.2 <;> omega
        rfl),sum_trunc hm.le (by
        intro b hb _
        split
        · apply ih.2 <;> omega
        rfl)]
      refine sum_congr rfl fun b hb => ?_
      have hbr : b ≤ r := Nat.le_of_lt_succ (mem_range.mp hb)
      rw [e 0 (Nat.zero_le _)]
      split
      · refine ih.1 (r := r+1-b) (by omega) (by omega) (by omega) fun i hi => ?_
        simp only [step, e b hbr, e (i-1) (by omega), if_pos (by omega : i ≤ n),
          if_pos (by omega : i ≤ m)]
        split
        · next hib => rw [e i (hib.trans hbr)]
        rfl
      rfl
    refine ⟨agr, ?_⟩
    intro n g k hn hk
    by_cases h₀ : g 0 = 0
    · rw [agr (r := 0) (h := id) (m := a+1+1) hn (by omega) (by omega) (by
        intro i hi
        simpa [show i = 0 by omega] using h₀)]
      exact dL_identity _ hk
    have h : (a : ℤ) + 1 ≤ (a+1 : ℕ) * (g 0 : ℤ) := by
      calc
        _ = ((a+1 : ℕ) : ℤ) * 1 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h' : ((a+1 : ℕ) : ℤ) * g 0 ≤ ((a+1+1 : ℕ) : ℤ) * g 0 :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [dL,L_short _ _ _ _ (by omega), L_short _ _ _ _ (by omega),sub_self]

theorem L_stable (g : ℕ → ℕ) (hn : 0 < n) (hk : k < a) :
    L (a+1) n g k = L a n g k :=
  sub_eq_zero.mp ((dL_locality a).2 hn hk)

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! On inverting the word, restrictions on the top ranks become
restrictions on a suffix. This lets us enumerate the unrestricted
low letters by the same prepending recursion. -/

variable {a b n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/arxiv-2609.06717.R1.H1.R1.lean#L45-L55 (via LTS Wiki)
theorem avoids_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Avoids1324 w.symm ↔ Avoids1324 w := by
  have key : ∀ v : Equiv.Perm (Fin n), Avoids1324 v.symm → Avoids1324 v := by
    intro v h
    rw [avoids_iff] at h ⊢
    rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    refine h ⟨v a, v c, v b, v d, h1, h2, h3, ?_, ?_, ?_⟩
    · simpa using hab
    · simpa using hbc
    · simpa using hcd
  exact ⟨key w, fun h => key w.symm h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/arxiv-2609.06717.R1.H1.R1.lean#L57-L72 (via LTS Wiki)
theorem inversions_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions w.symm = inversions w := by
  classical
  unfold inversions
  refine Finset.card_bij (fun ij _ => (w.symm ij.2, w.symm ij.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.2, by simpa using h.1⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (w.symm.injective h.2) (w.symm.injective h.1)
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(w y, w x), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.2, by simpa using h.1⟩

def Tail (w : Word n) (a : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → w j < w i → w i < w k → i.val < a

def Skew (w : Word n) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i.val → i.val < b → b ≤ j.val → w j < w i

lemma inverse_high (w : Word n) : High w.symm a ↔ Tail w a := by
  constructor
  · intro h i j k hi hj hu hv
    simpa using h (w j) (w i) (w k) hu hv (by simpa using hi) (by simpa using hj)
  · intro h i j k hi hj hu hv
    exact h (w.symm j) (w.symm i) (w.symm k) hu hv (by simpa using hi) (by simpa using hj)

lemma inverse_gap (w : Word n) : Gap w.symm a b ↔ Skew w a b := by
  constructor
  · intro h i j hi hj hk
    by_contra! hle
    have hlt : w i < w j := lt_of_le_of_ne hle (w.injective.ne (Fin.ne_of_val_ne (by omega)))
    have hx := h (w i) (w j) hlt (by simpa using hj) (by simpa using hk)
    exact hi.not_gt (by simpa using hx)
  · intro h i j hi hj hk
    by_contra! ha
    have hx := h (w.symm i) (w.symm j) ha hj hk
    exact hi.not_gt (by simpa using hx)

lemma tail_front (w : Word n) (c : Fin (n+1)) :
    Tail (front c w) (a+1) ↔ Tail w a := by
  constructor
  · intro h i j k hi hj hu hv
    have e := h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hi)
      (Fin.succ_lt_succ_iff.mpr hj) (by simpa only [front_succ,
        Fin.succAbove_lt_succAbove_iff] using hu) (by simpa only [front_succ,
        Fin.succAbove_lt_succAbove_iff] using hv)
    simpa only [Fin.val_succ, Nat.add_lt_add_iff_right] using e
  · intro h i j k hij hjk hu hv
    by_cases e : i = 0
    · simp [e]
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero e
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hij))
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hjk))
    simp only [front_succ,Fin.succ_lt_succ_iff,Fin.succAbove_lt_succAbove_iff,
      Fin.val_succ,Nat.add_lt_add_iff_right] at hij hjk hu hv ⊢
    exact h i j k hij hjk hu hv

lemma skew_front (w : Word n) (c : Fin (n+1)) :
    Skew (front c w) (a+1) (b+1) ↔ Skew w a b := by
  constructor
  · intro h i j hi hj hk
    simpa only [front_succ,Fin.succAbove_lt_succAbove_iff] using
      h i.succ j.succ (by simpa) (by simpa) (by simpa)
  · intro h i j hi hj hk
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 by rintro rfl; simp at hi)
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 by rintro rfl; simp at hk)
    simpa only [front_succ, Fin.succAbove_lt_succAbove_iff] using
      h i j (by simpa using hi) (by simpa using hj) (by simpa using hk)

lemma tail_zero (w : Word n) : Tail w 0 ↔ High w 0 := by
  exact ⟨fun h i j k h₁ h₂ h₃ h₄ => (Nat.not_lt_zero _ (h i j k h₁ h₂ h₃ h₄)).elim,
    fun h i j k h₁ h₂ h₃ h₄ => (Nat.not_lt_zero _ (h i j k h₁ h₂ h₃ h₄)).elim⟩

lemma high_avoid (w : Word n) (h : High w 0) : Avoids1324 w := by
  rw [avoids_iff]
  rintro ⟨i,j,k,l,_,hj,hk,_,h₂,h₃⟩
  exact Nat.not_lt_zero _ (h j k l hj hk h₂ h₃)

lemma K_tail (n a b : ℕ) (k : ℤ) :
    K n a b k = count n (fun w => Avoids1324 w ∧ Tail w a ∧ Skew w a b) k := by
  let e : Word n ≃ Word n := ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩
  unfold K count
  symm
  apply Fintype.sum_equiv e
  intro w
  change flag _ = flag ((Avoids1324 w.symm ∧ High w.symm a ∧ Gap w.symm a b) ∧
    (inversions w.symm : ℤ) = k)
  rw [avoids_symm,inverse_high,inverse_gap,inversions_symm]

/-- The high letters alone, keeping the whole initial state available
to the continuation f. -/
noncomputable def top (y x : ℕ) (f : (ℕ → ℕ) → ℤ → ℤ) (k : ℤ) : ℤ := by
  classical
  exact ∑ w : Word (y+x), if High w 0 ∧ Skew w 0 x then
    f (prof w) (k + x * (y : ℤ) - inversions w) else 0

noncomputable def below (a x y r : ℕ) (k : ℤ) : ℤ := by
  classical
  exact ∑ w : Word (y+x+a), if Avoids1324 w ∧ Tail w a ∧ Skew w a (a+x) then
    L r (y+x+a) (prof w) (k + x * (y : ℤ) - inversions w) else 0

lemma C_below (a x y : ℕ) (k : ℤ) : C a x y k = below a x y 0 k := by
  classical
  rw [C, show a+x+y = y+x+a by omega, K_tail]
  unfold count below
  apply Fintype.sum_congr
  intro w
  dsimp only
  rw [L]
  let R := Avoids1324 w ∧ Tail w a ∧ Skew w a (a+x)
  change flag (R ∧ (inversions w : ℤ) = k + x * (y : ℤ)) =
    if R then (if k+x*(y : ℤ)-inversions w = 0 then 1 else 0) else 0
  unfold flag
  by_cases h : R
  · simp only [h, true_and, if_true, sub_eq_zero, eq_comm (a := k + x * (y : ℤ))]
  simp [h]

lemma below_next (a x y r : ℕ) (k : ℤ) :
    below (a+1) x y r k = below a x y (r+1) k := by
  classical
  unfold below
  rw [← Nat.add_assoc (y+x) a 1, sum_front, sum_comm]
  apply Fintype.sum_congr
  intro w
  rw [L, ← Fin.sum_univ_eq_sum_range]
  let R := Avoids1324 w ∧ Tail w a ∧ Skew w a (a+x)
  by_cases h : R
  · rw [if_pos (show Avoids1324 w ∧ Tail w a ∧ Skew w a (a+x) from h)]
    apply Fintype.sum_congr
    intro b
    have e : (Avoids1324 (front b w) ∧ Tail (front b w) (a+1) ∧
        Skew (front b w) (a+1) (a+1+x)) ↔ prof w 0 ≤ b.val := by
      rw [show a+1+x = a+x+1 by omega, avoid_front, tail_front, skew_front, prof_zero]
      simp only [h.1, h.2.1, h.2.2, true_and, and_true]
    simp only [e]
    split
    next hb =>
      rw [prof_front b hb, inv_front]
      push_cast
      congr 1
      ring
    rfl
  · rw [if_neg (show ¬(Avoids1324 w ∧ Tail w a ∧ Skew w a (a+x)) from h)]
    refine sum_eq_zero fun b _ => if_neg ?_
    rw [show a+1+x = a+x+1 by omega, avoid_front, tail_front, skew_front]
    exact fun h' => h ⟨h'.1.1,h'.2⟩

lemma below_top (a x y r : ℕ) (k : ℤ) :
    below a x y r k = top y x (L (a+r) (y+x)) k := by
  classical
  induction a generalizing r with
  | zero =>
    unfold below top
    apply Fintype.sum_congr
    intro w
    have e : (Avoids1324 w ∧ Tail w 0 ∧ Skew w 0 (0+x)) ↔ High w 0 ∧ Skew w 0 x := by
      rw [tail_zero, zero_add]
      exact ⟨And.right,fun h => ⟨high_avoid w h.1,h⟩⟩
    simp only [e]
    simp only [zero_add]
    rfl
  | succ a ih => rw [below_next, ih, show a+1+r = a+(r+1) by omega]

theorem C_top (a x y : ℕ) (k : ℤ) :
    C a x y k = top y x (L a (y+x)) k := by rw [C_below, below_top, add_zero]

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! A skew sum of two 213-avoiders has independent components. -/
variable {n x y : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/arxiv-2609.06717.R1.H1.R1.lean#L257-L296 (via LTS Wiki)
theorem block_small {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h : ∀ u ∈ S, ∀ x, x ∉ S → w u < w x) : ∀ u ∈ S, (w u).val < S.card := by
  classical
  intro u hu
  have hsub : (Finset.Iic (w u)).image w.symm ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [Finset.mem_Iic] at hv
    by_contra hxS
    have h1 := h u hu _ hxS
    rw [Equiv.apply_symm_apply] at h1
    exact absurd hv (not_le.2 h1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ w.symm.injective, Fin.card_Iic] at hcard
  omega

theorem block_large {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h1 : ∀ u ∈ S, (w u).val < S.card) : ∀ x, x ∉ S → S.card ≤ (w x).val := by
  classical
  intro x hx
  by_contra hlt
  have hlt' : (w x).val < S.card := not_le.1 hlt
  have hcn : S.card < n := by
    have h2 := Finset.card_le_univ (insert x S)
    rw [Finset.card_insert_of_notMem hx, Fintype.card_fin] at h2
    omega
  have hsub : (insert x S).image w ⊆ Finset.Iio (⟨S.card, hcn⟩ : Fin n) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    rw [Finset.mem_Iio, Fin.lt_def]
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hlt'
    · exact h1 y hy
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ w.injective, Finset.card_insert_of_notMem hx,
    Fin.card_Iio] at hcard
  simp at hcard

lemma skew_iff (w : Word n) (hn : n = y+x) :
    Skew w 0 x ↔ ∀ i, i.val < x ↔ y ≤ (w i).val := by
  constructor
  · intro h
    by_cases hy : y = 0
    · intro i
      omega
    let a : Fin n := ⟨x, by omega⟩
    have ha : ∀ i, i ∈ Ici a ↔ x ≤ i.val := fun i => mem_Ici
    have hc : (Ici a).card = y := by rw [Fin.card_Ici]; change n-x = y; omega
    have hs := block_small w (Ici a) (by
      intro u hu i hi
      rw [ha] at hu hi
      exact h _ _ (Nat.zero_le _) (by omega) hu)
    have hl := block_large w (Ici a) hs
    intro i
    specialize hs i
    specialize hl i
    rw [ha, hc] at hs hl
    omega
  · intro h i j _ hi hj
    have := (h i).mp hi
    have := h j
    rw [Fin.lt_def]
    omega

lemma skew_next (w : Word (y+x)) (b : Fin (y+x+1)) :
    Skew (front b w) 0 (x+1) ↔ y ≤ b.val ∧ Skew w 0 x := by
  rw [skew_iff _ (show y+x+1 = y+(x+1) by omega), skew_iff w rfl]
  constructor
  · intro h
    have hb := (h 0).mp (by simp)
    rw [front_zero] at hb
    refine ⟨hb, fun i => ?_⟩
    have e := h i.succ
    simp only [front_succ, raise_val, Fin.val_succ] at e
    split_ifs at e <;> omega
  · rintro ⟨hb,h⟩ i
    cases i using Fin.cases with
    | zero => simp [hb]
    | succ i =>
      specialize h i
      simp only [front_succ, raise_val, Fin.val_succ]
      split <;> omega

abbrev FunZ := (ℕ → ℕ) → ℤ → ℤ

def advance (y x : ℕ) (f : FunZ) (g : ℕ → ℕ) (k : ℤ) : ℤ :=
  ∑ j ∈ range (x+1), if g (y+j) = 0 then f (step (y+x) g (y+j)) (k-j) else 0

theorem top_next (y x : ℕ) (f : FunZ) (k : ℤ) :
    top y (x+1) f k = top y x (advance y x f) k := by
  classical
  unfold top
  rw [← Nat.add_assoc, sum_front, sum_comm]
  apply Fintype.sum_congr
  intro w
  have hh (b : Fin (y+x+1)) : High (front b w) 0 ↔ prof w b.val = 0 := by
    rw [high_front b w (Nat.zero_le _), ← prof_le, Nat.le_zero]
  by_cases e : High w 0 ∧ Skew w 0 x
  · rw [if_pos e]
    let g := prof w
    let q : ℕ → ℤ := fun b => if g b = 0 ∧ y ≤ b then
      f (step (y+x) g b) (k + (↑(x+1) : ℤ) * y - (b + (inversions w : ℤ))) else 0
    trans ∑ b ∈ range (y+x+1), q b
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Fintype.sum_congr
      intro b
      simp only [hh, skew_next, e.2, and_true,
        prof_front b ((prof_zero.mpr e.1).trans (Nat.zero_le _)), inv_front, q, g]
      push_cast
      rfl
    rw [Nat.add_assoc, sum_range_add]
    have h0 : ∑ b ∈ range y, q b = 0 := by
      exact sum_eq_zero fun i hi => if_neg (fun h => (mem_range.mp hi).not_ge h.2)
    rw [h0,zero_add]
    unfold advance
    apply sum_congr rfl
    intro j _
    simp only [q,g, Nat.le_add_right, and_true]
    push_cast
    ring_nf
  · rw [if_neg e]
    refine sum_eq_zero fun b _ => if_neg ?_
    rw [high_front _ _ (Nat.zero_le _),skew_next]
    exact fun h => e ⟨h.1.1,h.2.2⟩

noncomputable def plain (n : ℕ) (f : FunZ) (k : ℤ) : ℤ := by
  classical
  exact ∑ w : Word n, if High w 0 then f (prof w) (k - inversions w) else 0

lemma top_zero_left (n : ℕ) : top 0 n = plain n := by
  classical
  funext f k
  unfold top plain
  rw [Nat.zero_add]
  apply Fintype.sum_congr
  intro w
  have h : Skew w 0 n := fun _ j _ _ hj => (j.isLt.not_ge hj).elim
  simp [h]

lemma top_zero_right (n : ℕ) : top n 0 = plain n := by
  classical
  funext f k
  unfold top plain
  apply Fintype.sum_congr
  intro w
  have h : Skew w 0 0 := fun _ _ _ hi _ => (Nat.not_lt_zero _ hi).elim
  simp [h]

lemma plain_zero (f : FunZ) (k : ℤ) : plain 0 f k = f (fun _ => 0) k := by
  classical
  have hi : ∀ w : Word 0, inversions w = 0 := by intro w; simp [inversions]
  simp only [plain, high_full _ (by decide : 0 ≤ 0+2), if_true, hi, prof_empty,
    Nat.cast_zero, sub_zero]
  simp [Word]

lemma plain_next (n : ℕ) (f : FunZ) (k : ℤ) :
    plain (n+1) f k = plain n (advance 0 n f) k := by
  simpa only [top_zero_left] using top_next 0 n f k

lemma plain_congr {f q : FunZ} {k : ℤ} (h : ∀ w : Word n, High w 0 →
    f (prof w) (k-inversions w) = q (prof w) (k-inversions w)) :
    plain n f k = plain n q k := by
  classical
  apply Fintype.sum_congr
  intro w
  split
  next hw => exact h w hw
  rfl

/-- A threshold internal to the large block is shifted by y, except
when no smaller rank can precede a larger one at this threshold. -/
def join (y : ℕ) (g h : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ y then g i else if h (i-y) = 0 then 0 else y + h (i-y)

lemma join_step (g h : ℕ → ℕ) {i : ℕ} (hi : h i = 0) (hg : g y = 0) :
    step (y+x) (join y g h) (y+i) = join y g (step x h i) := by
  have h0 : join y g h (y+i) = 0 := by
    by_cases e : i = 0
    · simp [join, e, hg]
    simp [join, e, hi]
  funext j
  rw [step,h0]
  by_cases e : j ≤ y
  · simp [join,e,show j ≤ y+i by omega]
  by_cases e' : j ≤ y+i
  · rw [if_pos e', join, if_neg e, join, if_neg e, step, if_pos (by omega : j-y ≤ i),hi,
      max_eq_right (Nat.zero_le _),max_eq_right (Nat.zero_le _)]
  conv_rhs => rw [join,if_neg e,step,if_neg (by omega : ¬j-y ≤ i),hi]
  rw [if_neg e']
  by_cases hj : j ≤ y+x
  · rw [if_pos hj,if_pos (by omega : j-y ≤ x),if_neg (Nat.succ_ne_zero _),join]
    rw [show j-y-1 = j-1-y by omega]
    by_cases hj' : j-1 ≤ y
    · have he : j-1 = y := by omega
      have hi0 : i = 0 := by omega
      rw [if_pos hj', he,hg, Nat.sub_self, ← hi0,hi]
      omega
    rw [if_neg hj']
    split <;> omega
  rw [if_neg hj, if_neg (by omega : ¬j-y ≤ x),if_pos rfl]

lemma join_good {g h : ℕ → ℕ} (hg : g y = 0) (hh : h 0 = 0) (i : ℕ) :
    join y g h (y+i) = 0 ↔ h i = 0 := by
  by_cases e : i = 0
  · simp [e,join,hg,hh]
  rw [join, if_neg (by omega), Nat.add_sub_cancel_left]
  split <;> omega

theorem top_pair (y x : ℕ) (f : FunZ) (k : ℤ) :
    top y x f k = plain y (fun g => plain x (fun h => f (join y g h))) k := by
  induction x generalizing f with
  | zero =>
    rw [top_zero_right]
    apply plain_congr
    intro w hw
    rw [plain_zero]
    have he : join y (prof w) (fun _ => 0) = prof w := by
      funext i
      rw [join]
      split
      · rfl
      next h => rw [if_pos rfl, prof_last _ (by omega)]
                exact (Nat.eq_zero_of_le_zero (prof_zero.mpr hw)).symm
    rw [he]
  | succ x ih =>
    rw [top_next,ih]
    apply plain_congr
    intro w hw
    rw [plain_next]
    apply plain_congr
    intro v hv
    have hg : prof w y = 0 := (prof_last _ le_rfl).trans (Nat.eq_zero_of_le_zero (prof_zero.mpr hw))
    have hh := Nat.eq_zero_of_le_zero (prof_zero.mpr hv)
    unfold advance
    apply sum_congr rfl
    intro i _
    simp only [zero_add, join_good hg hh]
    split
    next e => rw [join_step _ _ e hg]
    rfl

theorem C_pair (a x y : ℕ) (k : ℤ) :
    C a x y k = plain y (fun g => plain x (fun h => L a (y+x) (join y g h))) k :=
  (C_top a x y k).trans (top_pair _ _ _ _)

theorem A_plain (a y : ℕ) (k : ℤ) : A (a+y) a k = plain y (L a y) k := by
  have ht := C_top a 0 y k
  simpa only [C, zero_mul, Nat.cast_zero, add_zero, K_small _ _ _ _ le_rfl, top_zero_right] using ht

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! The inversion polynomials of the 213-avoiders. A finite interval of
degrees below zero is empty. -/

variable {n a b x y : ℕ} {d k : ℤ} {f q : FunZ}

def upto (k : ℤ) := range (k+1).toNat

lemma mem_upto {i : ℕ} : i ∈ upto k ↔ (i : ℤ) ≤ k := by
  rw [upto,mem_range]
  omega

lemma upto_neg (hk : k < 0) : upto k = ∅ := by
  rw [upto,show (k+1).toNat = 0 by omega,range_zero]

lemma upto_nat (n : ℕ) : upto n = range (n+1) := by simp [upto]

lemma upto_lt (n : ℕ) : upto ((n : ℤ)-1) = range n := by simp [upto]

noncomputable def cat (n : ℕ) (k : ℤ) := A n 0 k

lemma cat_nonneg (n : ℕ) (k : ℤ) : 0 ≤ cat n k := count_nonneg _ _

lemma cat_neg (n : ℕ) (hk : k < 0) : cat n k = 0 := A_neg _ _ hk

lemma cat_zero (k : ℤ) : cat 0 k = if k = 0 then 1 else 0 := A_zero _ _

lemma cat_eq (n : ℕ) (k : ℤ) :
    cat n k = count n (fun w => High w 0) k := by
  apply count_congr rfl
  exact fun w => and_iff_right_of_imp (high_avoid w)

lemma plain_sub (n : ℕ) (f q : FunZ) (k : ℤ) :
    plain n (fun g d => f g d - q g d) k = plain n f k - plain n q k := by
  classical
  unfold plain
  rw [← sum_sub_distrib]
  apply Fintype.sum_congr
  intro w
  split <;> simp only [sub_self]

lemma plain_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → FunZ) (k : ℤ) :
    plain n (fun g d => ∑ i ∈ s, f i g d) k = ∑ i ∈ s, plain n (f i) k := by
  classical
  unfold plain
  rw [sum_comm (s := s)]
  exact Fintype.sum_congr _ _ fun w => by split <;> simp_all

lemma plain_vanish (h : ∀ w : Word n, High w 0 → f (prof w) (k-inversions w) = 0) :
    plain n f k = 0 := by
  classical
  apply sum_eq_zero
  intro w _
  split
  next hw => exact h _ hw
  rfl

lemma plain_weight (F : ℤ → ℤ) (hz : ∀ d < 0, F d = 0)
    (h : ∀ w : Word n, High w 0 → f (prof w) (k-inversions w) = F (k-inversions w)) :
    plain n f k = ∑ i ∈ upto k, cat n i * F (k-i) := by
  classical
  simp only [cat_eq, count, sum_mul, flag]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro w
  by_cases hw : High w 0
  · rw [if_pos hw, h w hw]
    by_cases he : inversions w ∈ upto k
    · rw [sum_eq_single_of_mem (inversions w) he]
      · simp [hw]
      intro i _ hi
      simp [Ne.symm hi]
    rw [mem_upto] at he
    rw [hz _ (by omega)]
    symm
    apply sum_eq_zero
    intro i hi
    have := mem_upto.mp hi
    rw [if_neg (by omega : ¬ (High w 0 ∧ (inversions w : ℤ) = i)),zero_mul]
  simp [hw]

lemma C_neg (a x y : ℕ) (hk : k < 0) : C a x y k = 0 := by
  rw [C_pair]
  refine plain_vanish fun v _ => plain_vanish fun w _ => ?_
  apply L_neg
  omega

lemma B_neg (a m : ℕ) (hk : k < 0) : B a m k = 0 := by
  refine sum_eq_zero fun i _ => C_neg _ _ _ ?_
  exact lt_of_le_of_lt (sub_le_self _ (by positivity)) hk

lemma cat_small (hk : k < (n : ℤ)) : cat (n+1) k = cat n k := by
  have h := A_rec 0 n k
  simpa only [cat,zero_add,zero_mul,sum_range_one,Nat.cast_zero,sub_zero,
    B_neg 0 n (sub_neg.mpr hk), add_zero] using h

noncomputable def p (k : ℤ) : ℤ := cat (k.toNat+1) k

lemma cat_stable (hn : k < (n : ℤ)) : cat n k = p k := by
  by_cases hk : k < 0
  · exact (cat_neg _ hk).trans (cat_neg _ hk).symm
  have h : k.toNat+1 ≤ n := by omega
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [cat_small (by omega), ih (by omega)]

lemma p_neg (hk : k < 0) : p k = 0 := cat_neg _ hk

lemma p_nonneg (k : ℤ) : 0 ≤ p k := cat_nonneg _ _

lemma C0 (x y : ℕ) (k : ℤ) :
    C 0 x y k = ∑ i ∈ upto k, cat y i * cat x (k-i) := by
  rw [C_pair]
  apply plain_weight (cat x) (fun _ hk => cat_neg _ hk)
  intro w _
  have e := A_plain 0 x (k-inversions w)
  rw [zero_add] at e
  rw [cat,e]
  apply plain_congr
  intro v _
  rw [L,L]

lemma C0_symm (x y : ℕ) (k : ℤ) : C 0 x y k = C 0 y x k := by
  rw [C0,C0]
  refine sum_bij' (fun i _ => (k-i).toNat) (fun i _ => (k-i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_upto] at *
    omega
  · intro i hi
    rw [mem_upto] at *
    omega
  · intro i hi
    rw [mem_upto] at hi
    omega
  · intro i hi
    rw [mem_upto] at hi
    omega
  intro i hi
  rw [mem_upto] at hi
  rw [Int.toNat_of_nonneg (by omega),sub_sub_cancel,mul_comm]

lemma C_zero (a y : ℕ) (k : ℤ) : C a 0 y k = A (a+y) a k := by
  simp only [C, Nat.cast_zero, zero_mul, add_zero, K_small _ _ _ _ le_rfl]

lemma cat_diff (n : ℕ) (k : ℤ) :
    cat (n+1) k - cat n k =
    ∑ j ∈ range n, C 0 (j+1) (n-1-j) (k-n - j*((n-1-j : ℕ) : ℤ)) := by
  have h := A_rec 0 n k
  simp only [zero_add,sum_range_one,Nat.cast_zero,sub_zero] at h
  exact sub_eq_of_eq_add' h

lemma A_one (n : ℕ) (k : ℤ) :
    A (n+1) 1 k = ∑ i ∈ range (n+1), cat n (k-i) := by
  conv_lhs => rw [Nat.add_comm n,A_plain]
  simp only [cat]
  have h (i : ℕ) : A n 0 (k-i) = plain n (L 0 n) (k-i) := by
    simpa only [zero_add] using A_plain 0 n (k-i)
  simp_rw [h]
  trans plain n (fun g d => ∑ i ∈ range (n+1), L 0 n g (d-i)) k
  · apply plain_congr
    intro w hw
    rw [L]
    apply sum_congr rfl
    intro i _
    rw [if_pos ((prof_zero.mpr hw).trans (Nat.zero_le i)),L,L]
  rw [plain_sum n _ (fun i g d => L 0 n g (d-i))]
  apply sum_congr rfl
  intro i _
  unfold plain
  apply Fintype.sum_congr
  intro w
  rw [sub_right_comm]

/-- When a threshold i is missing, the letter of rank i-1 follows all
n-i larger letters. -/
lemma prof_id {w : Word n} (hw : High w 0) {i : ℕ} (hi : i + inversions w < n) :
    prof w i = i := by
  have hu : prof w i ≤ i :=
    prof_le.mpr ⟨hw.mono (Nat.zero_le _),fun _ _ _ h _ => h⟩
  apply le_antisymm hu
  by_contra! he
  let b : Fin n := ⟨i-1, by omega⟩
  have hb : b.val+1 = i := by change i-1+1 = i; omega
  have h : (Ioi b).card ≤ inversions w := by
    classical
    unfold inversions
    refine card_le_card_of_injOn (fun j => (w.symm j, w.symm b)) ?_ ?_
    · intro j hj
      rw [SetLike.mem_coe,mem_Ioi] at hj
      simp only [SetLike.mem_coe, mem_filter, mem_univ, true_and,w.apply_symm_apply]
      refine ⟨?_,hj⟩
      by_contra! he'
      have hlt := lt_of_le_of_ne he' (w.symm.injective.ne hj.ne)
      have t := (prof_le.mp (le_refl (prof w i))).2 _ _ hlt
      rw [w.apply_symm_apply, w.apply_symm_apply] at t
      rw [Fin.lt_def] at hj
      omega
    exact fun _ _ _ _ e => w.symm.injective (Prod.mk.inj e).1
  rw [Fin.card_Ioi] at h
  omega

lemma plain_stable (hn : k < n) (hz : ∀ g d, d < 0 → f g d = 0)
    (hc : ∀ w : Word n, High w 0 → (inversions w : ℤ) ≤ k →
      f (prof w) (k-inversions w) = f id (k-inversions w)) :
    plain n f k = ∑ i ∈ upto k, p i * f id (k-i) := by
  rw [plain_weight (f id) (hz id) (by
    intro w hw
    by_cases h : (inversions w : ℤ) ≤ k
    · exact hc w hw h
    rw [hz _ _ (by omega), hz _ _ (by omega)])]
  apply sum_congr rfl
  intro i hi
  rw [cat_stable ((mem_upto.mp hi).trans_lt hn)]

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

variable {n a b x y : ℕ} {d k : ℤ}

lemma C_stable_a (h : 0 < y+x) (hk : k < a) :
    C (a+1) x y k = C a x y k := by
  rw [C_pair,C_pair]
  refine plain_congr fun w _ => plain_congr fun v _ => ?_
  apply L_stable _ h
  omega

lemma C_large_y (a x : ℕ) (hk : k < y) :
    C a x y k = ∑ i ∈ upto k, p i *
      plain x (fun _ => L a k.toNat id) (k-i) := by
  rw [C_pair]
  rw [plain_stable hk (by
      intro g d hd
      refine plain_vanish fun _ _ => ?_
      apply L_neg
      omega) (by
      intro w hw hi
      refine plain_congr fun v _ => ?_
      refine L_agree a (r := (k-inversions w).toNat) (by omega) (by omega)
        (by omega) fun j hj => ?_
      simp only [join,if_pos (by omega : j ≤ y),prof_id hw (by omega : j+inversions w < y)]
      rfl)]
  apply sum_congr rfl
  intro i _
  congr 1
  refine plain_congr fun v _ => ?_
  refine L_agree a (r := k.toNat) (by omega) le_rfl (by omega) fun j hj => ?_
  rw [join, if_pos (by omega)]

lemma C_stable_y (a x : ℕ) (hk : k < y) : C a x (y+1) k = C a x y k := by
  rw [C_large_y _ _ hk,C_large_y _ _ (by omega)]

lemma C_large_x (a y : ℕ) (hk : k < x) :
    C a x y k = plain y (fun g d => ∑ i ∈ upto d, p i *
      L a (y+k.toNat) (join y g id) (d-i)) k := by
  rw [C_pair]
  apply plain_congr
  intro v _
  rw [plain_stable (show k-inversions v < x by omega)
    (by intro g d hd; exact L_neg _ _ _ hd) (by
      intro w hw hi
      refine L_agree a (r := (k-inversions v-inversions w).toNat)
        (by omega) (by omega) (by omega) fun j hj => ?_
      simp only [join,prof_id hw (by omega : j-y+inversions w < x)]
      rfl)]
  apply sum_congr rfl
  intro i _
  congr 1
  exact L_agree a (r := k.toNat) (by omega) (by omega) (by omega) (fun _ _ => rfl)

lemma C_stable_x (a y : ℕ) (hk : k < x) : C a (x+1) y k = C a x y k := by
  rw [C_large_x _ _ hk,C_large_x _ _ (by omega)]

lemma A0 (n : ℕ) (k : ℤ) : A n 0 k = cat n k := rfl

lemma cat_one (k : ℤ) : cat 1 k = cat 0 k := by
  have h := cat_diff 0 k
  simpa [sub_eq_zero] using h

lemma cat_two (k : ℤ) : cat 2 k = cat 0 k + cat 0 (k-1) := by
  have h := cat_diff 1 k
  simp only [sum_range_one, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, Nat.sub_self, C_end,
    zero_add, A0, cat_one] at h
  exact sub_eq_iff_eq_add'.mp h

lemma C0_one (y : ℕ) (k : ℤ) : C 0 1 y k = cat y k := by
  have h := C0 0 y k
  rw [C_zero,zero_add, A0] at h
  rw [C0,h]
  simp only [cat_one]

lemma C0_two (y : ℕ) (k : ℤ) : C 0 2 y k = cat y k + cat y (k-1) := by
  have h (q : ℤ) := C0 0 y q
  simp only [C_zero,zero_add, A0] at h
  rw [C0,h k,h (k-1)]
  simp only [cat_two,mul_add,sum_add_distrib]
  congr 1
  have eq : ∑ i ∈ upto k, cat y i * cat 0 (k-i-1) =
      ∑ i ∈ upto (k-1), cat y i * cat 0 (k-i-1) := by
    symm
    refine sum_subset (fun i hi => mem_upto.mpr (by have := mem_upto.mp hi; omega)) ?_
    intro i _ hi
    rw [mem_upto] at hi
    rw [cat_neg _ (by omega : k-i-1 < 0),mul_zero]
  rw [eq]
  exact sum_congr rfl fun i _ => by rw [sub_right_comm k (i : ℤ) 1]

/-- Remove the two extreme terms. The two end terms arise from either
an empty lower block or a singleton upper block. -/
lemma cat_diff_split (n : ℕ) (k : ℤ) :
    cat (n+2+1) k - cat (n+2) k =
    cat (n+1) (k-(n+2 : ℕ)) + cat (n+2) (k-(n+2 : ℕ)) +
      ∑ j ∈ range n, C 0 (j+2) (n-j) (k-(n+2 : ℕ)-(j+1:ℕ)*((n-j : ℕ) : ℤ)) := by
  rw [cat_diff, sum_range_succ,sum_range_succ']
  simp only [show n+2-1=n+1 by omega,Nat.sub_self, Nat.sub_zero, Nat.cast_zero, zero_mul, mul_zero,
    sub_zero, C0_one, C_end, zero_add, A0, Nat.add_sub_add_right]
  ring

lemma cat_diff_low (hn : 2 ≤ n) (hk : k < 2*n-2) :
    cat (n+1) k - cat n k = cat (n-1) (k-n) + cat n (k-n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cat_diff_split, sum_eq_zero,add_zero,show n+2-1=n+1 by omega]
  intro j hj
  have h := mem_range.mp hj
  apply C_neg
  have hp : (j : ℤ) ≤ j*((n-j : ℕ) : ℤ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ (n-j:ℕ) by omega) (show (0:ℤ) ≤ j by omega)
  push_cast
  rw [add_mul, one_mul]
  omega

lemma cat_diff_high (hn : 4 ≤ n) (hk : k < 3*n-6) :
    cat (n+1) k - cat n k = cat (n-1) (k-n) + cat n (k-n) +
      (cat (n-2) (k-2*n+2) + cat (n-2) (k-2*n+1) + cat (n-1) (k-2*n+2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m+4 = m+2+2 by omega, cat_diff_split, sum_range_succ, sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_add, C0_two]
  rw [show m+2-(m+1)=1 by omega, C0_symm (m+1+2) 1, C0_one]
  have hz : ∑ j ∈ range m, C 0 (j+1+2) (m+2-(j+1))
      (k - ((m+2+2:ℕ) : ℤ) - ((j+1+1:ℕ) : ℤ) * ((m+2-(j+1) : ℕ) : ℤ)) = 0 := by
    refine sum_eq_zero fun j hj => C_neg _ _ _ ?_
    have := mem_range.mp hj
    have hp : 2*(j : ℤ) ≤ j*((m+1-j:ℕ) : ℤ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    push_cast
    rw [add_mul,add_mul,one_mul]
    omega
  rw [hz]
  simp only [show m+2+2-1=m+1+2 by omega]
  push_cast
  ring_nf

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! A new largest high letter changes only the end of the threshold
list. To measure its effect we pair up all the common first ranks.
We reserve n units of degree for reaching the changed threshold. -/

variable {a n m b s : ℕ} {g h : ℕ → ℕ} {d k : ℤ}

def extg (n : ℕ) (g : ℕ → ℕ) (s i : ℕ) : ℕ :=
  if i < n then g i else if i = n then s else g n

def corr (a n : ℕ) (g : ℕ → ℕ) (s : ℕ) (d : ℤ) : ℤ :=
  L a (n+1) (extg n g s) (n+d) - L a n g (n+d)

lemma corr_neg (a n : ℕ) (g : ℕ → ℕ) (s : ℕ) (hd : d < 0) :
    corr a n g s d = 0 := by
  rw [corr,sub_eq_zero]
  by_cases hn : n = 0
  · rw [L_neg _ _ _ (by omega),L_neg _ _ _ (by omega)]
  refine L_agree a (r := n-1) (by omega) (by omega) (by omega) fun i hi => ?_
  rw [extg,if_pos (by omega)]

lemma corr_stable_a (hn : 0 < n) (hd : d+2 ≤ a) :
    corr (a+1) n g s d = corr a n g s d := by
  have h := (dL_locality a).1 (n := n+1) (m := n) (r := n-1) (g := extg n g s)
    (h := g) (k := n+d) (by omega) (by omega) (by omega) (by
      intro i hi
      rw [extg, if_pos (by omega)])
  unfold dL at h
  unfold corr
  omega

lemma step_extg (g : ℕ → ℕ) (s : ℕ) (hb : b < n) :
    step (n+1) (extg n g s) b = extg (n+1) (step n g b) (max b s + 1) := by
  funext i
  simp only [step, extg, if_pos hb]
  by_cases hi : i ≤ b
  · simp only [if_pos hi, if_pos (hi.trans_lt hb),if_pos (by omega : i < n+1)]
  by_cases hi' : i ≤ n
  · simp only [if_neg hi,if_pos hi',if_pos (by omega : i < n+1),
      if_pos (by omega : i ≤ n+1), if_pos (by omega : i-1 < n)]
  by_cases hie : i = n+1
  · simp [hie,show ¬ n+1 ≤ b by omega]
  simp only [if_neg hi, if_neg (by omega : ¬ i < n+1), if_neg hie,
    if_neg (by omega : ¬i ≤ n+1),if_neg (by omega : ¬n+1 ≤ b),if_neg (by omega : ¬n+1 ≤ n)]

lemma corr_zero (n : ℕ) (g : ℕ → ℕ) (s : ℕ) (d : ℤ) : corr 0 n g s d = 0 := by
  rw [corr,L,L,sub_self]

lemma corr_next (a : ℕ) (s : ℕ) (d : ℤ) (hn : 0 < n) (hg : g 0 ≤ n) :
    corr (a+1) n g s d =
    (∑ b ∈ range n, if g 0 ≤ b then
      corr a (n+1) (step n g b) (max b s+1) (d-b-1) else 0) +
      L a (n+1+1) (step (n+1) (extg n g s) n) d +
      L a (n+1+1) (step (n+1) (extg n g s) (n+1)) (d-1) -
      L a (n+1) (step n g n) d := by
  rw [corr,L,L,sum_range_succ,sum_range_succ,sum_range_succ]
  have he : extg n g s 0 = g 0 := by rw [extg,if_pos hn]
  simp only [he, if_pos hg, if_pos (by omega : g 0 ≤ n+1),
    show (n:ℤ)+d-n=d by omega,show (n:ℤ)+d-↑(n+1:ℕ)=d-1 by omega]
  rw [show ∀ u v w x y : ℤ, u+v+w-(x+y)=(u-x)+v+w-y by intros; ring]
  rw [← sum_sub_distrib]
  congr 3
  apply sum_congr rfl
  intro b hb
  split
  · rw [corr,step_extg g s (mem_range.mp hb),show ((n+1:ℕ):ℤ)+(d-b-1)=(n:ℤ)+d-b by omega]
  rw [sub_self]

lemma corr_trunc (a : ℕ) (g : ℕ → ℕ) (s : ℕ) (h : d < n) :
    (∑ b ∈ range n, if g 0 ≤ b then
      corr a (n+1) (step n g b) (max b s+1) (d-b-1) else 0) =
    ∑ b ∈ range d.toNat, if g 0 ≤ b then
      corr a (n+1) (step n g b) (max b s+1) (d-b-1) else 0 := by
  symm
  refine sum_subset (range_mono (by omega : d.toNat ≤ n)) ?_
  intro b _ hb
  rw [mem_range] at hb
  rw [corr_neg _ _ _ _ (by omega : d-b-1 < 0),ite_self]

lemma step_le (hb : b ≤ n) (hg : ∀ i, g i ≤ n) : ∀ i, step n g b i ≤ n+1 := by
  intro i
  have := hg i
  have := hg (i-1)
  have := hg b
  unfold step
  split_ifs <;> omega

lemma corr_agree (a : ℕ) (s : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hd : d < n) (he : d < m) (hg : ∀ i, g i ≤ n) (hh : ∀ i, h i ≤ m) (hl : g n = h m)
    (eq : ∀ i ≤ d.toNat, g i = h i) :
    corr a n g s d = corr a m h s d := by
  induction a generalizing n m g h s d with
  | zero => rw [corr_zero,corr_zero]
  | succ a ih =>
    rw [corr_next a s d hn (hg 0), corr_next a s d hm (hh 0),
      corr_trunc a g s hd,corr_trunc a h s he]
    have h0 := eq 0 (Nat.zero_le _)
    have h₁ : ∀ i ≤ d.toNat, extg n g s i = extg m h s i := by
      intro i hi
      rw [extg,extg, if_pos (by omega), if_pos (by omega),eq i hi]
    congr 1
    · congr 1
      · congr 1
        · apply sum_congr rfl
          intro b hb
          rw [mem_range] at hb
          rw [h0]
          split
          next hb' =>
            refine ih _ (by omega) (by omega) (by omega) (by omega)
              (step_le (by omega) hg) (step_le (by omega) hh) ?_ ?_
            · simp only [step,if_neg (by omega : ¬n+1 ≤ b), if_neg (by omega : ¬m+1 ≤ b),
                if_neg (by omega : ¬ n+1 ≤ n),if_neg (by omega : ¬m+1 ≤ m),eq b hb.le]
            intro i hi
            simp only [step,if_pos (by omega : i ≤ n),if_pos (by omega : i ≤ m),
              eq b hb.le,eq i (by omega),eq (i-1) (by omega)]
          rfl
        refine L_agree a (r := d.toNat) (by omega) (by omega) (by omega) fun i hi => ?_
        rw [step,step, if_pos (by omega),if_pos (by omega),h₁ i hi]
        simp [extg]
      refine L_agree a (r := d.toNat) (by omega) (by omega) (by omega) fun i hi => ?_
      rw [step,step, if_pos (by omega),if_pos (by omega),h₁ i hi]
      simp [extg, hl]
    refine L_agree a (r := d.toNat) (by omega) (by omega) (by omega) fun i hi => ?_
    rw [step,step, if_pos (by omega),if_pos (by omega),eq i hi,hl]

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

variable {a n m : ℕ} {t k : ℤ}

def rising (n i : ℕ) : ℕ := if i < n then i else 0

lemma prof_le_n (w : Word n) (i : ℕ) : prof w i ≤ n :=
  prof_le.mpr ⟨high_full _ (by omega), fun u _ _ _ _ => (w u).isLt⟩

lemma rising_le (n i : ℕ) : rising n i ≤ n := by unfold rising; split <;> omega

noncomputable def marker (a n : ℕ) (t : ℤ) : ℤ :=
  plain n (fun g => corr a n g 0) (t-1)

lemma marker_neg (a n : ℕ) (ht : t ≤ 0) : marker a n t = 0 := by
  apply plain_vanish
  intro w _
  exact corr_neg _ _ _ _ (by omega)

lemma marker_stable_a (hn : 0 < n) (ht : t+1 ≤ a) :
    marker (a+1) n t = marker a n t := by
  apply plain_congr
  intro w _
  exact corr_stable_a hn (by omega)

lemma marker_large (a : ℕ) (hn : 0 < n) (ht : t ≤ n) :
    marker a n t = ∑ i ∈ upto (t-1), p i * corr a n (rising n) 0 (t-1-i) := by
  unfold marker
  rw [plain_weight (corr a n (rising n) 0) (fun _ hk => corr_neg _ _ _ _ hk) (by
    intro w hw
    have hw0 := Nat.eq_zero_of_le_zero (prof_zero.mpr hw)
    by_cases hk : t-1-(inversions w : ℤ) < 0
    · rw [corr_neg _ _ _ _ hk,corr_neg _ _ _ _ hk]
    refine corr_agree _ _ hn hn (by omega) (by omega) (prof_le_n w) (rising_le _) ?_ ?_
    · rw [prof_last _ le_rfl,hw0,rising,if_neg (by omega)]
    intro i hi
    rw [rising,if_pos (by omega),prof_id hw (by omega)])]
  apply sum_congr rfl
  intro i hi
  rw [mem_upto] at hi
  rw [cat_stable (by omega)]

lemma marker_stable_n (a : ℕ) (hn : 0 < n) (ht : t ≤ n) :
    marker a (n+1) t = marker a n t := by
  rw [marker_large a hn ht,marker_large a (by omega) (by omega)]
  apply sum_congr rfl
  intro i _
  congr 1
  refine corr_agree _ _ (by omega) hn (by omega) (by omega)
    (rising_le _) (rising_le _) ?_ ?_
  · simp [rising]
  intro j hj
  rw [rising,rising,if_pos (by omega),if_pos (by omega)]

lemma C_marker (a n : ℕ) (t : ℤ) :
    C a 1 n (n-1+t) = A (a+n) a (n-1+t) + marker a n t := by
  rw [C_top,top_next,top_zero_right,A_plain,marker]
  have h (w : Word n) (hw : High w 0) : step n (prof w) n = extg n (prof w) 0 := by
    have h0 := Nat.eq_zero_of_le_zero (prof_zero.mpr hw)
    have he := (prof_last w le_rfl).trans h0
    funext i
    rw [step,he,extg,he]
    by_cases e : i = n
    · simp [e, he]
    split_ifs <;> omega
  unfold plain
  rw [← sum_add_distrib]
  apply Fintype.sum_congr
  intro w
  split
  next hw =>
    have h0 := Nat.eq_zero_of_le_zero (prof_zero.mpr hw)
    rw [advance,sum_range_one,Nat.add_zero,prof_last _ le_rfl,h0,if_pos rfl, h w hw,
      Nat.cast_zero,sub_zero]
    dsimp only
    rw [corr]
    rw [show (n:ℤ)+(t-1-inversions w)=n-1+t-inversions w by omega]
    ring
  rw [add_zero]

/-- The rank x=i+2 leaves y=j+1 high letters in the other block.
The mandatory additional cost is ij. -/
noncomputable def inside (a m : ℕ) (t : ℤ) : ℤ :=
  ∑ i ∈ range (m-2), C a (i+2) (m-2-i) (t-i*((m-3-i : ℕ) : ℤ))

lemma inside_neg (a m : ℕ) (ht : t < 0) : inside a m t = 0 := by
  refine sum_eq_zero fun i _ => C_neg _ _ _ ?_
  exact lt_of_le_of_lt (sub_le_self _ (by positivity)) ht

lemma inside_stable_a (m : ℕ) (ht : t < a) :
    inside (a+1) m t = inside a m t := by
  refine sum_congr rfl fun i _ => C_stable_a (by omega) ?_
  exact lt_of_le_of_lt (sub_le_self _ (by positivity)) ht

lemma inside_large (a : ℕ) (hm : 4 ≤ m) (ht : t < m-4) :
    inside a m t = C a 2 (m-2) t + C a (m-1) 1 t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [inside,show m+4-2=m+1+1 by omega, sum_range_succ,sum_range_succ']
  simp only [Nat.zero_add,Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero,
    show m+1+1-(m+1)=1 by omega,show m+4-3-(m+1)=0 by omega,mul_zero,
    show m+4-1=m+1+2 by omega]
  rw [sum_eq_zero,zero_add]
  intro i hi
  rw [mem_range] at hi
  apply C_neg
  have hp : (i:ℤ) ≤ i*((m+4-3-(i+1):ℕ) : ℤ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ (m+4-3-(i+1):ℕ) by omega) (show (0:ℤ) ≤ i by omega)
  rw [Nat.cast_add, Nat.cast_one,add_mul,one_mul]
  omega

lemma inside_stable_m (a : ℕ) (hm : 4 ≤ m) (ht : t < m-4) :
    inside a (m+1) t = inside a m t := by
  rw [inside_large a hm ht,inside_large a (by omega) (by omega),
    show m+1-2=m-2+1 by omega,show m+1-1=m-1+1 by omega,
    C_stable_y _ _ (by omega),C_stable_x a 1 (by omega)]

lemma B_split (a m : ℕ) (t : ℤ) :
    B a (m+2) (m+t) = A (a+(m+2)) a (m+t) + A (a+(m+1)) a (m+t) +
      marker a (m+1) t + inside a (m+2) t := by
  rw [B,sum_range_succ,sum_range_succ',inside]
  simp only [show m+2-1=m+1 by omega, Nat.sub_self,Nat.sub_zero, Nat.cast_zero,zero_mul,
    mul_zero,sub_zero,C_end, Nat.add_sub_cancel,Nat.add_sub_add_right]
  have hc := C_marker a (m+1) t
  rw [show ((m+1:ℕ):ℤ)-1+t=m+t by omega] at hc
  rw [hc]
  have eq : (∑ i ∈ range m, C a (i+1+1) (m-i)
        (m+t-((i+1:ℕ):ℤ)*((m-i:ℕ):ℤ))) =
      ∑ i ∈ range m, C a (i+2) (m-i) (t-i*((m+2-3-i:ℕ):ℤ)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show m+2-3-i=m-i-1 by omega,Int.ofNat_sub (by omega : 1 ≤ m-i),
      Int.ofNat_sub (by omega : i ≤ m)]
    push_cast
    congr 1
    ring
  rw [eq]
  ring

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! First stabilize the unshifted coefficients. PP a k is the limiting
value of A n a k. At a ≥ k the extra restriction no longer matters. -/

variable {n m a b : ℕ} {k d : ℤ}

lemma A_rec_small (ha : a ≤ n) (hk : k < (n:ℤ)) :
    A (n+1) a k = ∑ b ∈ range (a+1), A n b (k-b) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [A_rec,B_neg _ _ (by omega),add_zero]

lemma A_stable_step (n a : ℕ) (hk : k+1 < n) : A (n+1) a k = A n a k := by
  induction n generalizing a k with
  | zero => rw [A_neg _ _ (by omega),A_neg _ _ (by omega)]
  | succ n ih =>
    let c := min a n
    have hc : c ≤ n := min_le_right _ _
    have e (m : ℕ) (h : m ≤ n+2) : A m a k = A m c k := by
      by_cases ha : a ≤ n
      · rw [show c = a from min_eq_left ha]
      rw [show c = n from min_eq_right (by omega)]
      exact A_same (by omega) (by omega) _
    rw [e _ le_rfl,e (n+1) (by omega), A_rec_small (by omega : c ≤ n+1) (by omega),
      A_rec_small hc (by omega)]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · rw [hb,A0,A0,cat_small (by omega)]
    exact ih b (by omega)

noncomputable def PP (a : ℕ) (k : ℤ) := A (k.toNat+2) a k
noncomputable def p2 (k : ℤ) := PP k.toNat k

lemma A_stable (a : ℕ) (hk : k+1 < n) : A n a k = PP a k := by
  by_cases he : k < 0
  · exact (A_neg _ _ he).trans (A_neg _ _ he).symm
  have h : k.toNat+2 ≤ n := by omega
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [A_stable_step _ _ (by omega),ih (by omega)]

lemma PP0 (k : ℤ) : PP 0 k = p k := by
  rw [PP,A0,cat_stable (by omega)]

lemma PP_nonneg (a : ℕ) (k : ℤ) : 0 ≤ PP a k := count_nonneg _ _

lemma PP_neg (a : ℕ) (hk : k < 0) : PP a k = 0 := A_neg _ _ hk

lemma p2_nonneg (k : ℤ) : 0 ≤ p2 k := PP_nonneg _ _

lemma p2_neg (hk : k < 0) : p2 k = 0 := PP_neg _ hk

lemma PP_full (hk : k ≤ a) : PP a k = p2 k := by
  exact A_same (by omega) le_rfl _

lemma PP_rec (a : ℕ) (k : ℤ) :
    PP a k = ∑ b ∈ range (a+1), PP b (k-b) := by
  let n := a+k.toNat+2
  have hn : k+1 < n := by unfold n; omega
  rw [← A_stable a (by omega : k+1 < (n+1:ℕ)), A_rec_small (by unfold n; omega) (by omega)]
  exact sum_congr rfl fun b _ => A_stable b (by omega)

lemma PP_succ (a : ℕ) (k : ℤ) :
    PP (a+1) k = PP a k + PP (a+1) (k-(a+1:ℕ)) := by
  rw [PP_rec (a+1) k,sum_range_succ, ← PP_rec]

lemma PP1 (k : ℤ) : PP 1 k = p k + PP 1 (k-1) := by
  simpa only [PP0,Nat.zero_add,Nat.cast_one] using PP_succ 0 k

lemma sum_last (f : ℤ → ℤ) (hf : ∀ i, i < 0 → f i = 0) (k : ℤ) :
    (∑ i ∈ upto k, (f (k-i) - f (k-i-1))) = f k := by
  conv_lhs =>
    arg 2
    ext i
    rw [show k-(i:ℤ)-1=k-↑(i+1:ℕ) by omega]
  rw [upto,sum_range_sub' (fun i => f (k-i)),Nat.cast_zero, sub_zero,
    hf (k-↑(k+1).toNat) (by omega),sub_zero]

lemma PP1_sum (k : ℤ) : PP 1 k = ∑ i ∈ upto k, p (k-i) := by
  conv_lhs => rw [← sum_last (PP 1) (fun _ e => PP_neg _ e) k]
  apply sum_congr rfl
  intro i _
  rw [PP1 (k-i), add_sub_cancel_right]

noncomputable def D (a : ℕ) (d : ℤ) : ℤ :=
  if a = 0 then 2*p (d-1)
  else 2*PP (a-1) d + PP (a-1) (d-1) + 2*PP a (d-1)

noncomputable def main (d : ℤ) : ℤ := 4*p2 d + 2*p2 (d-1)

lemma D0 (d : ℤ) : D 0 d = 2*p (d-1) := if_pos rfl

lemma D_succ (a : ℕ) (d : ℤ) :
    D (a+1) d = 2*PP a d + PP a (d-1) + 2*PP (a+1) (d-1) := by
  rw [D, if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]

lemma D_neg (a : ℕ) (hd : d < 0) : D a d = 0 := by
  simp [D,PP_neg _ hd,PP_neg _ (by omega : d-1 < 0),p_neg (by omega : d-1 < 0)]

lemma D_large (ha : 1 ≤ a) (hd : d < a) :
    D a d = 2*p2 d + 3*p2 (d-1) := by
  rw [D, if_neg (by omega), PP_full (by omega), PP_full (by omega), PP_full (by omega)]
  ring

lemma main_neg (hd : d < 0) : main d = 0 := by
  rw [main,p2_neg hd,p2_neg (by omega)]
  ring

lemma main_nonneg (d : ℤ) : 0 ≤ main d := by
  unfold main
  have := p2_nonneg d
  have := p2_nonneg (d-1)
  omega

lemma D_sum (a : ℕ) (d : ℤ) :
    (∑ b ∈ range (a+1), D b (d+1-b)) = D a d + 2*(PP a d - PP a (d-1)) := by
  induction a with
  | zero =>
    rw [sum_range_one,Nat.cast_zero,sub_zero,D0,D0,PP0,PP0,add_sub_cancel_right]
    ring
  | succ a ih =>
    rw [sum_range_succ,ih,D_succ,D_succ,show d+1-↑(a+1:ℕ)-1=d-↑(a+1:ℕ) by omega]
    cases a with
    | zero =>
      rw [D0]
      push_cast
      rw [add_sub_cancel_right,PP1 d]
      simp only [PP0]
      ring
    | succ b =>
      rw [D_succ]
      have e := PP_succ (b+1) d
      have h := PP_succ b d
      have q := PP_succ b (d-1)
      have t := PP_succ (b+1) (d-1)
      rw [show d+1-↑(b+1+1:ℕ)=d-↑(b+1:ℕ) by omega,
        show d-↑(b+1+1:ℕ)=d-1-↑(b+1:ℕ) by omega]
      rw [show d-↑(b+1+1:ℕ)=d-1-↑(b+1:ℕ) by omega] at e
      omega

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! Convexity of the leading term. The stable numbers of 213-avoiders
are nondecreasing: reverse and complement, then raise the first rank. -/

variable {n a b : ℕ} {k d : ℤ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/arxiv-2609.06717.R1.H1.R1.lean#L88-L97 (via LTS Wiki)
theorem rc_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Fin.revPerm.trans w).trans Fin.revPerm) i = (w i.rev).rev := rfl

theorem rc_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Fin.revPerm.trans ((Fin.revPerm.trans w).trans Fin.revPerm)).trans Fin.revPerm = w := by
  apply Equiv.ext
  intro i
  rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/arxiv-2609.06717.R1.H1.R1.lean#L121-L137 (via LTS Wiki)
theorem inversions_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions ((Fin.revPerm.trans w).trans Fin.revPerm) = inversions w := by
  classical
  unfold inversions
  refine Finset.card_bij (fun ij _ => (ij.2.rev, ij.1.rev)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rc_apply, Fin.rev_lt_rev] at h ⊢
    exact h
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(y.rev, x.rev), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rc_apply, Fin.rev_lt_rev, Fin.rev_rev]
    exact h

def Small (w : Word n) : Prop := ∀ i j k, i < j → j < k → w i < w k → w k < w j → False

lemma high_rc (w : Word n) : High ((Fin.revPerm.trans w).trans Fin.revPerm) 0 ↔ Small w := by
  constructor
  · intro h i j k hi hj hu hv
    have e := h k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hj) (Fin.rev_lt_rev.mpr hi)
      (by simpa only [rc_apply,Fin.rev_rev,Fin.rev_lt_rev] using hv)
      (by simpa only [rc_apply,Fin.rev_rev,Fin.rev_lt_rev] using hu)
    exact Nat.not_lt_zero _ e
  · intro h i j k hi hj hu hv
    exact (h k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hj) (Fin.rev_lt_rev.mpr hi)
      (by simpa only [rc_apply,Fin.rev_lt_rev] using hv)
      (by simpa only [rc_apply,Fin.rev_lt_rev] using hu)).elim

lemma cat_rc (n : ℕ) (k : ℤ) : cat n k = count n Small k := by
  let rc := fun (w : Word n) => (Fin.revPerm.trans w).trans Fin.revPerm
  let e : Word n ≃ Word n := ⟨rc,rc,rc_rc,rc_rc⟩
  rw [cat_eq]
  symm
  apply Fintype.sum_equiv e
  intro w
  change _ = flag (High ((Fin.revPerm.trans w).trans Fin.revPerm) 0 ∧
    (inversions ((Fin.revPerm.trans w).trans Fin.revPerm) : ℤ) = k)
  rw [inversions_rc,high_rc]

def Below (w : Word n) (b : ℕ) : Prop :=
  ∀ i j, i < j → w j < w i → (w j).val < b

lemma small_front (w : Word n) (b : Fin (n+1)) :
    Small (front b w) ↔ Small w ∧ Below w b.val := by
  constructor
  · intro h
    constructor
    · intro i j k hi hj hu hv
      exact h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hi)
        (Fin.succ_lt_succ_iff.mpr hj)
        (by simpa only [front_succ,Fin.succAbove_lt_succAbove_iff] using hu)
        (by simpa only [front_succ,Fin.succAbove_lt_succAbove_iff] using hv)
    intro i j hi hj
    by_contra! hb
    exact h 0 i.succ j.succ (Fin.succ_pos _) (Fin.succ_lt_succ_iff.mpr hi)
      (by simpa only [front_zero,front_succ,lt_raise] using hb)
      (by simpa only [front_succ,Fin.succAbove_lt_succAbove_iff] using hj)
  · rintro ⟨h,hb⟩ i j k hi hj hu hv
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hi))
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hj))
    cases i using Fin.cases with
    | zero =>
      simp only [front_zero,front_succ,Fin.succAbove_lt_succAbove_iff,lt_raise,
        Fin.succ_lt_succ_iff] at hu hv hj
      exact hu.not_gt (hb j k hj hv)
    | succ i =>
      simp only [front_succ,Fin.succAbove_lt_succAbove_iff,Fin.succ_lt_succ_iff] at hi hj hu hv
      exact h i j k hi hj hu hv

noncomputable def amt (n b : ℕ) (k : ℤ) :=
  count n (fun w => Small w ∧ Below w b) k

lemma cat_amt (n : ℕ) (k : ℤ) : cat (n+1) k = ∑ b ∈ range (n+1), amt n b (k-b) := by
  rw [cat_rc]
  unfold amt count
  rw [sum_front,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro b
  apply Fintype.sum_congr
  intro w
  apply flag_congr
  dsimp only
  rw [small_front,inv_front]
  push_cast
  exact and_congr Iff.rfl (by omega)

lemma amt_mono (n b : ℕ) (k : ℤ) : amt n b k ≤ amt n (b+1) k := by
  refine sum_le_sum fun w _ => ?_
  unfold flag
  split
  next h =>
    rw [if_pos ⟨⟨h.1.1,fun i j hi hj => (h.1.2 i j hi hj).trans_le (Nat.le_succ b)⟩,h.2⟩]
  split <;> decide

lemma p_step (k : ℤ) : p k ≤ p (k+1) := by
  let n := k.toNat+1
  have hn : k < n := by unfold n; omega
  rw [← cat_stable (by omega : k < (n+1:ℕ)),← cat_stable (by omega : k+1 < (n+1:ℕ)),
    cat_amt,cat_amt,sum_range_succ,show amt n n (k-n) = 0 from
      count_neg _ (by omega), add_zero]
  conv_rhs => rw [sum_range_succ']
  apply le_add_of_le_of_nonneg
  · refine sum_le_sum fun b _ => ?_
    rw [show k+1-↑(b+1:ℕ)=k-b by omega]
    exact amt_mono _ _ _
  exact count_nonneg _ _

lemma PP_convex (ha : 1 ≤ a) (k : ℤ) :
    2*PP a k ≤ PP a (k+1) + PP a (k-1) := by
  induction a, ha using Nat.le_induction generalizing k with
  | base =>
    have e := PP1 (k+1)
    rw [add_sub_cancel_right] at e
    have := PP1 k
    have := p_step k
    omega
  | succ a ha ih =>
    suffices aux : ∀ t : ℕ, ∀ u : ℤ, u < t-1 →
        2*PP (a+1) u ≤ PP (a+1) (u+1) + PP (a+1) (u-1) by
      exact aux (k.toNat+2) k (by omega)
    intro t
    induction t with
    | zero =>
      intro u hu
      rw [PP_neg _ (by omega : u < 0),PP_neg _ (by omega : u+1 < 0),
        PP_neg _ (by omega : u-1 < 0)]
      omega
    | succ t iht =>
      intro u hu
      have e := iht (u-↑(a+1:ℕ)) (by omega)
      rw [PP_succ a u, PP_succ a (u+1), PP_succ a (u-1),
        show u+1-↑(a+1:ℕ)=u-↑(a+1:ℕ)+1 by omega,sub_right_comm u 1]
      have := ih u
      omega

lemma p2_convex (k : ℤ) : 2*p2 k ≤ p2 (k+1) + p2 (k-1) := by
  have h := PP_convex (show 1 ≤ k.toNat+1 by omega) k
  rw [PP_full (by omega),PP_full (by omega),PP_full (by omega)] at h
  exact h

lemma main_convex (k : ℤ) : 2*main k ≤ main (k+1) + main (k-1) := by
  have h := p2_convex k
  have e := p2_convex (k-1)
  rw [sub_add_cancel] at e
  unfold main
  rw [add_sub_cancel_right]
  omega

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Subtract the limiting first differences, shifting the inversion
index to measure the distance from the first possible exception. -/

noncomputable def F (n a : ℕ) (t : ℤ) : ℤ :=
  let k := 2*(n:ℤ)-4-a+t
  A (n+1) a k - A n a k - D a (k-n+1)

noncomputable def G (a m : ℕ) (t : ℤ) : ℤ :=
  B a m (m-2+t) - 2*PP a (m-2+t)

noncomputable def miss (n a : ℕ) (k : ℤ) : ℤ := PP a k - A n a k

variable {n m a b : ℕ} {t k d : ℤ}

lemma dA (n a : ℕ) (k : ℤ) :
    A (n+1) a k - A n a k = D a (k-n+1) + F n a (k-2*n+4+a) := by
  unfold F
  dsimp only
  rw [show 2*(n:ℤ)-4-a+(k-2*n+4+a)=k by omega]
  ring

lemma miss_zero (a : ℕ) (hk : k+1 < n) : miss n a k = 0 := by
  rw [miss,A_stable _ hk,sub_self]

lemma miss_sum (n a : ℕ) (k : ℤ) :
    miss n a k = ∑ j ∈ upto (k-n+1),
      (D a (k-n+1-j) + F (n+j) a (k-2*n-2*j+4+a)) := by
  have h : k+1 < ((n+(k-n+1+1).toNat:ℕ) : ℤ) := by omega
  have e := sum_range_sub (fun j => A (n+j) a k) (k-n+1+1).toNat
  rw [Nat.add_zero] at e
  rw [miss, ← A_stable a h,upto,← e]
  apply sum_congr rfl
  intro j _
  rw [← Nat.add_assoc,dA,show k-↑(n+j:ℕ)+1=k-n+1-j by omega,
    show k-2*↑(n+j:ℕ)+4+a=k-2*n-2*j+4+a by omega]

lemma F_diag (n : ℕ) (t : ℤ) :
    F (n+1) (n+1) t = F (n+1) n (t-1) + D n (t-3) - D (n+1) (t-3) := by
  unfold F
  dsimp only
  rw [show 2*↑(n+1:ℕ)-4-↑(n+1:ℕ)+t=2*↑(n+1:ℕ)-4-n+(t-1) by omega,
    show 2*↑(n+1:ℕ)-4-n+(t-1)-↑(n+1:ℕ)+1=t-3 by omega,
    A_same (a := n+1) (b := n) (by omega) (by omega),
    A_same (a := n+1) (b := n) (by omega) (by omega)]
  ring

/-- The only row at the end of the sum that can propagate unchanged
in t is a = 2. -/
lemma F_rec (a m : ℕ) (t : ℤ) :
    F (a+m+1) a t = (∑ b ∈ range (a+1), F (a+m) b (t+2-a)) -
      G a m t + G a (m+1) (t-2) := by
  let k := 2*↑(a+m+1:ℕ)-4-a+t
  let d := (m:ℤ)-2+t
  have hd : k-↑(a+m:ℕ)=d := by unfold k d; omega
  have he : k-↑(a+m+1:ℕ)=d-1 := by omega
  have h : A (a+m+1+1) a k =
      (∑ b ∈ range (a+1), A (a+m+1) b (k-b)) + B a (m+1) (d-1) := by
    rw [← he,Nat.add_assoc a m 1,A_rec]
  change A (a+m+1+1) a k - A (a+m+1) a k - D a (k-↑(a+m+1:ℕ)+1) = _
  rw [h,A_rec a m k,hd,he,sub_add_cancel,add_sub_add_comm,←sum_sub_distrib]
  have hs : (∑ b ∈ range (a+1), (A (a+m+1) b (k-b) - A (a+m) b (k-b))) =
      (∑ b ∈ range (a+1), D b (d+1-b)) + ∑ b ∈ range (a+1), F (a+m) b (t+2-a) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [dA,show k-b-↑(a+m:ℕ)+1=d+1-b by omega,
      show k-b-2*↑(a+m:ℕ)+4+b=t+2-a by unfold k; omega]
  rw [hs,D_sum,G,G,show ↑(m+1:ℕ)-2+(t-2)=d-1 by unfold d; omega]
  change _ = _ - (B a m d - 2*PP a d) + _
  ring

lemma cat_low (hk : k < 2*n-2) :
    cat (n+1) k - cat n k = 2*p (k-n) := by
  by_cases hn : 2 ≤ n
  · rw [cat_diff_low hn hk,cat_stable (by omega),cat_stable (by omega)]
    ring
  rw [cat_neg _ (by omega),cat_neg _ (by omega),p_neg (by omega)]
  ring

lemma cat_tail (hk : k < 2*n-2) :
    cat n k = p k - 2*PP 1 (k-n) := by
  have h := sum_range_sub (fun j => cat (n+j) k) (k-n+1).toNat
  rw [Nat.add_zero, cat_stable (by omega : k < ↑(n+(k-n+1).toNat:ℕ))] at h
  have e : (∑ i ∈ range (k-n+1).toNat,
      (cat (n+(i+1)) k-cat (n+i) k)) = 2*PP 1 (k-n) := by
    rw [PP1_sum,upto,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Nat.add_assoc,cat_low (by omega),show k-↑(n+j:ℕ)=k-n-j by omega]
  omega

lemma F0 (n : ℕ) (t : ℤ) :
    F n 0 t = cat (n+1) (2*n-4+t) - cat n (2*n-4+t) - 2*p (n-4+t) := by
  unfold F
  dsimp only
  rw [Nat.cast_zero,sub_zero,D0,A0,A0,show 2*↑n-4+t-↑n+1-1=↑n-4+t by omega]

lemma F0_zero (n : ℕ) (ht : t < 2) : F n 0 t = 0 := by
  rw [F0,cat_low (by omega),show 2*↑n-4+t-↑n=↑n-4+t by omega,sub_self]

noncomputable def edge0 (t : ℤ) : ℤ :=
  2*p (t-2)+p (t-3)-2*PP 1 (t-3)-2*PP 1 (t-4)

lemma F0_large (hn : 4 ≤ n) (ht : t < n-2) : F n 0 t = edge0 t := by
  rw [F0,cat_diff_high hn (by omega),
    show 2*↑n-4+t-↑n=↑n-4+t by omega, show 2*↑n-4+t-2*↑n+2=t-2 by omega,
    show 2*↑n-4+t-2*↑n+1=t-3 by omega,cat_tail (by omega),cat_tail (by omega),
    cat_stable (by omega),cat_stable (by omega),cat_stable (by omega),
    show ↑n-4+t-↑(n-1:ℕ)=t-3 by omega, show ↑n-4+t-↑n=t-4 by omega,edge0]
  ring

lemma A_one_diff (n : ℕ) (k : ℤ) :
    A (n+1+1) 1 k - A (n+1) 1 k =
      (∑ i ∈ range (n+1), (cat (n+1) (k-i)-cat n (k-i))) + cat (n+1) (k-↑(n+1:ℕ)) := by
  rw [A_one,A_one,sum_range_succ,sum_sub_distrib,add_sub_right_comm]

lemma F1 (n : ℕ) (t : ℤ) :
    F (n+1) 1 t = (∑ i ∈ range (n+1), F n 0 (t+1-i)) +
      cat (n+1) (n-4+t) - p (n-4+t) - 2*PP 1 (t-4) := by
  let k := 2*↑(n+1:ℕ)-4-↑(1:ℕ)+t
  have h (i : ℕ) : cat (n+1) (k-i) - cat n (k-i) =
      F n 0 (t+1-i) + 2*(PP 1 (k-n-i) - PP 1 (k-n-↑(i+1:ℕ))) := by
    rw [F0,show 2*↑n-4+(t+1-i)=k-i by unfold k; omega,
      show ↑n-4+(t+1-i)=k-n-i by unfold k; omega,
      PP1 (k-n-i),show k-n-↑(i+1:ℕ)=k-n-i-1 by omega]
    ring
  change A (n+1+1) 1 k - A (n+1) 1 k - D 1 (k-↑(n+1:ℕ)+1) = _
  rw [A_one_diff]
  simp_rw [h]
  rw [sum_add_distrib, ←mul_sum, sum_range_sub' (fun i => PP 1 (k-n-i)),
    Nat.cast_zero,sub_zero,show k-n-↑(n+1:ℕ)=t-4 by unfold k; omega,
    show k-↑(n+1:ℕ)=↑n-4+t by unfold k; omega,
    show k-n=↑n-4+t+1 by unfold k; omega, D_succ,PP0,PP0, add_sub_cancel_right,
    PP1 (↑n-4+t+1),add_sub_cancel_right]
  ring

lemma F1_zero (n : ℕ) (ht : t < 0) : F (n+1) 1 t = 0 := by
  rw [F1,sum_eq_zero (fun (i : ℕ) _ => F0_zero n (by omega : t+1-i < 2)),
    cat_stable (by omega), PP_neg _ (by omega)]
  ring

noncomputable def edge1 (t : ℤ) : ℤ :=
  (∑ i ∈ upto (t+1), edge0 (t+1-i)) - 2*PP 1 (t-5) - 2*PP 1 (t-4)

lemma F1_large (hn : 16 ≤ n) (ht : t ≤ 12) : F (n+1) 1 t = edge1 t := by
  rw [F1,cat_tail (by omega),show ↑n-4+t-↑(n+1:ℕ)=t-5 by omega]
  have h : (∑ i ∈ range (n+1), F n 0 (t+1-i)) = ∑ i ∈ upto (t+1), edge0 (t+1-i) := by
    trans ∑ i ∈ upto (t+1), F n 0 (t+1-i)
    · symm
      refine sum_subset (fun i hi => mem_range.mpr (by have := mem_upto.mp hi; omega)) ?_
      intro i _ hi
      rw [mem_upto] at hi
      exact F0_zero _ (by omega)
    exact sum_congr rfl fun i _ => F0_large (by omega) (by omega)
  rw [h,edge1]
  ring

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

variable {n m a b : ℕ} {t k d : ℤ}

lemma G0 (a : ℕ) (t : ℤ) : G a 0 t = -(2*PP a (t-2)) := by
  simp [G,B,show (-2:ℤ)+t=t-2 by omega]

lemma G1 (a : ℕ) (t : ℤ) :
    G a 1 t = -miss (a+1) a (t-1) - PP a (t-1) := by
  rw [G,B,sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.sub_self,
    C_end, Nat.cast_one,show (1:ℤ)-2+t=t-1 by omega,miss]
  ring

lemma G2 (a m : ℕ) (t : ℤ) :
    G a (m+2) t = -miss (a+(m+2)) a (m+t) - miss (a+(m+1)) a (m+t) +
      marker a (m+1) t + inside a (m+2) t := by
  rw [G,show ↑(m+2:ℕ)-2+t=m+t by omega,B_split,miss,miss]
  ring

lemma G_neg (ha : 2 ≤ a) (m : ℕ) (ht : t < 0) : G a m t = 0 := by
  match m with
  | 0 => rw [G0,PP_neg _ (by omega)]; ring
  | 1 => rw [G1,miss_zero _ (by omega),PP_neg _ (by omega)]; ring
  | m+2 =>
    rw [G2,miss_zero _ (by omega),miss_zero _ (by omega),marker_neg _ _ ht.le,
      inside_neg _ _ ht]
    ring

lemma G_stable_a (ha : 13 ≤ a) (m : ℕ) (ht : t ≤ 12) :
    G (a+1) m t = G a m t := by
  match m with
  | 0 => rw [G0,G0,PP_full (by omega),PP_full (by omega)]
  | 1 => rw [G1,G1,miss_zero _ (by omega),miss_zero _ (by omega),
      PP_full (by omega),PP_full (by omega)]
  | m+2 =>
    rw [G2,G2,miss_zero _ (by omega),miss_zero _ (by omega),
      miss_zero _ (by omega),miss_zero _ (by omega),marker_stable_a (by omega) (by omega),
      inside_stable_a _ (by omega)]

lemma F_neg (ha : a ≤ n) (ht : t < 0) : F n a t = 0 := by
  induction n generalizing a t with
  | zero => rw [show a=0 by omega, F0_zero _ (by omega)]
  | succ n ih =>
    have h : ∀ b ≤ n, ∀ u : ℤ, u < 0 → F (n+1) b u = 0 := by
      intro b hb u hu
      by_cases h0 : b = 0
      · rw [h0,F0_zero _ (by omega)]
      by_cases h1 : b = 1
      · rw [h1,F1_zero _ hu]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [F_rec,G_neg (by omega) _ hu,G_neg (by omega) _ (by omega),sum_eq_zero]
      · ring
      intro i hi
      rw [mem_range] at hi
      exact ih (by omega) (by omega)
    by_cases hn : a ≤ n
    · exact h a hn t ht
    rw [show a=n+1 by omega,F_diag,h n le_rfl _ (by omega), D_neg _ (by omega),D_neg _ (by omega)]
    ring

lemma miss_up (ha : a ≤ n) (hk : k-2*n+4+a < 0) :
    miss (n+1) a (k+1) = miss n a k := by
  rw [miss_sum,miss_sum,show k+1-↑(n+1:ℕ)+1=k-n+1 by omega]
  refine sum_congr rfl fun j _ => ?_
  rw [F_neg (by omega) (by omega),F_neg (by omega) (by omega)]

lemma G_stable_m (a : ℕ) (hm : 17 ≤ m) (ht : t ≤ 12) :
    G a (m+1) t = G a m t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  rw [show m+2+1=m+1+2 by omega,G2,G2,show ↑(m+1:ℕ)+t=m+t+1 by omega,
    show a+(m+1+2)=a+(m+2)+1 by omega, show a+(m+1+1)=a+(m+1)+1 by omega,
    miss_up (by omega) (by omega),miss_up (by omega) (by omega),
    marker_stable_n _ (by omega) (by omega),show m+1+2=m+2+1 by omega,
    inside_stable_m _ (by omega) (by omega)]

lemma G_clip (a m : ℕ) (ht : t ≤ 12) : G a m t = G (min a 13) (min m 17) t := by
  have h (b : ℕ) : G b m t = G b (min m 17) t := by
    by_cases hm : m ≤ 17
    · rw [min_eq_left hm]
    rw [min_eq_right (by omega : 17 ≤ m)]
    have h0 : 17 ≤ m := by omega
    clear hm
    induction m, h0 using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [G_stable_m b hn (by omega), ih]
  rw [← h]
  by_cases ha : a ≤ 13
  · rw [min_eq_left ha]
  rw [min_eq_right (by omega : 13 ≤ a)]
  have h0 : 13 ≤ a := by omega
  clear ha
  induction a, h0 using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [G_stable_a hn _ ht, ih]

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Beyond a fixed rectangle, the rows either shift diagonally or
have constant first difference. -/

variable {n m a b : ℕ} {t k d : ℤ}

lemma F_far (ha : 15 ≤ a) (m : ℕ) (ht : t ≤ 12) :
    F (a+m+1) a t = -G a m t + G a (m+1) (t-2) := by
  rw [F_rec,sum_eq_zero,zero_sub]
  intro b hb
  rw [mem_range] at hb
  exact F_neg (by omega) (by omega)

lemma F_slant (ha : 15 ≤ a) (hn : a < n) (ht : t ≤ 12) :
    F (n+1) (a+1) t = F n a t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show a+1+m=a+m+1 by omega]
  conv_lhs => rw [show a+m+1+1=a+1+m+1 by omega]
  rw [F_far (by omega) _ ht,F_far ha _ ht,G_stable_a (by omega) _ ht,
    G_stable_a (by omega) _ (by omega)]

lemma F_slant_le (ha : 15 ≤ a) (hna : a ≤ n) (hn : 16 ≤ n) (ht : t ≤ 12) :
    F (n+1) (a+1) t = F n a t := by
  by_cases e : a < n
  · exact F_slant ha e ht
  rw [show a=n by omega]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [F_diag,F_diag m,F_slant (by omega : 15 ≤ m) (by omega) (by omega),
    D_large (by omega) (by omega),D_large (by omega) (by omega),D_large (by omega) (by omega)]


noncomputable def ff (n a : ℕ) (t : ℤ) := F (n+1) a t - F n a t

lemma ff_neg (ha : a ≤ n) (ht : t < 0) : ff n a t = 0 := by
  rw [ff,F_neg (by omega) ht,F_neg ha ht,sub_self]

lemma ff0 (hn : 17 ≤ n) (ht : t ≤ 12) : ff n 0 t = 0 := by
  rw [ff,F0_large (by omega) (by omega),F0_large (by omega) (by omega),sub_self]

lemma ff1 (hn : 17 ≤ n) (ht : t ≤ 12) : ff n 1 t = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [ff,F1_large (by omega) ht,F1_large (by omega) ht,sub_self]

lemma ff15 (hn : 33 ≤ n) (ht : t ≤ 12) : ff n 15 t = 0 := by
  let m := n-16
  have hm : 17 ≤ m := by unfold m; omega
  rw [ff,show n=15+m+1 by unfold m; omega]
  conv_lhs => lhs; rw [show 15+m+1+1=15+(m+1)+1 by omega]
  rw [F_far le_rfl _ ht,F_far le_rfl _ ht, G_stable_m _ hm ht,
    G_stable_m _ (by omega : 17 ≤ m+1) (by omega), sub_self]

lemma ff_rec (hn : a+17 ≤ n) (ht : t ≤ 12) :
    ff (n+1) a t = ∑ b ∈ range (a+1), ff n b (t+2-a) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
  rw [ff]
  conv_lhs => lhs; rw [show a+m+1+1=a+(m+1)+1 by omega]
  rw [F_rec,F_rec,G_stable_m _ (by omega : 17 ≤ m) ht,
    G_stable_m _ (by omega : 17 ≤ m+1) (by omega)]
  unfold ff
  rw [sum_sub_distrib,Nat.add_assoc a m 1]
  ring

lemma ff_const (ha : a ≤ 14) (hn : 32 ≤ n) (htn : 32+t ≤ n) (ht : t ≤ 12) :
    ff (n+1) a t = ff n a t := by
  by_cases ht0 : t < 0
  · rw [ff_neg (by omega) ht0,ff_neg (by omega) ht0]
  induction ht' : t.toNat using Nat.strong_induction_on generalizing n a t with
  | h r ih =>
    by_cases ha0 : a = 0
    · rw [ha0,ff0 (by omega) ht,ff0 (by omega) ht]
    by_cases ha1 : a = 1
    · rw [ha1,ff1 (by omega) ht,ff1 (by omega) ht]
    rw [ff_rec (by omega) ht]
    by_cases ha2 : a = 2
    · rw [ha2,sum_range_succ,sum_range_succ,sum_range_one,
        show t+2-↑(2:ℕ)=t by omega,ff0 (by omega) ht,ff1 (by omega) ht,zero_add,zero_add]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [ff_rec (by omega) ht]
    apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    by_cases hu : t+2-a < 0
    · rw [ff_neg (by omega) hu,ff_neg (by omega) hu]
    exact ih (t+2-a).toNat (by omega) (by omega) (by omega) (by omega) (by omega) hu rfl

noncomputable def rows (n : ℕ) (t : ℤ) : ℤ := ∑ a ∈ range (n+1), F n a t

lemma rows_diff (hn : 32 ≤ n) (ht : t ≤ 12) :
    rows (n+1) t - rows n t = (∑ a ∈ range 15, ff n a t) + F (n+1) 15 t := by
  let m := n+1-15
  have hm : 15+m=n+1 := by unfold m; omega
  have hl : rows (n+1) t =
      (∑ b ∈ range 15, F (n+1) b t) + (F (n+1) 15 t + ∑ i ∈ range m, F n (15+i) t) := by
    rw [rows]
    conv_lhs => arg 1; rw [show n+1+1=15+(m+1) by omega]
    rw [sum_range_add,sum_range_succ' _ m,Nat.add_zero,add_comm _ (F (n+1) 15 t)]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [←Nat.add_assoc,F_slant_le (by omega) (by omega) (by omega) ht]
  have hr : rows n t = (∑ b ∈ range 15, F n b t) + ∑ i ∈ range m, F n (15+i) t := by
    rw [rows]
    conv_lhs => arg 1; rw [← hm]
    rw [sum_range_add]
  rw [hl,hr]
  unfold ff
  rw [sum_sub_distrib]
  ring

lemma rows_affine (hn : 44 ≤ n) (ht : t ≤ 12) :
    rows (n+1+1) t - rows (n+1) t = rows (n+1) t - rows n t := by
  rw [rows_diff (by omega) ht,rows_diff (by omega) ht]
  congr 1
  · exact sum_congr rfl fun a ha =>
      ff_const (by have := mem_range.mp ha; omega) (by omega) (by omega) ht
  exact sub_eq_zero.mp (ff15 (by omega) ht)

end OMA.MengStrip

namespace OMA.MengStrip
open OMA.S_arxiv_2609_06717 Finset

/-! Reassemble all first ranks. At n ≥ 45, the only part with a
nonzero second difference is the convex main term. -/

variable {n m a b : ℕ} {t k d : ℤ}

noncomputable def diff (n : ℕ) (t : ℤ) : ℤ :=
  A (n+1) (n+1) (2*n-6+t) - A n n (2*n-6+t)

noncomputable def total (n : ℕ) (t : ℤ) : ℤ :=
  let d := (n:ℤ)-5+t
  rows (n-1) t + 2*PP (n-2) d + 2*PP (n-1) d + PP (n-2) (d-1) +
    PP n (d-1) - miss n n (d-1)

lemma diff_one (t : ℤ) : 0 ≤ diff 1 t := by
  let k := (2:ℤ)*↑(1:ℕ)-6+t
  have h : diff 1 t = cat 2 k - cat 1 k := by
    unfold diff
    rw [A_same (a := 2) (b := 0) (by decide) (by decide),
      A_same (a := 1) (b := 0) (by decide) (by decide)]
    rfl
  rw [h,cat_two,cat_one,add_sub_cancel_left]
  exact cat_nonneg _ _

lemma diff_eq (hn : 2 ≤ n) (t : ℤ) : diff n t = total n t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let k := 2*↑(m+2:ℕ)-6+t
  let d := (↑(m+2:ℕ):ℤ)-5+t
  have e : k-↑(m+2:ℕ)=d-1 := by unfold k d; omega
  have h : diff (m+2) t =
      (∑ b ∈ range (m+2), (D b (d+1-b) + F (m+1) b t)) + A (m+2) (m+2) (d-1) := by
    change A (m+2+1) (m+2+1) k - A (m+1+1) (m+1+1) k = _
    rw [A_all,A_all,sum_range_succ _ (m+2),add_sub_right_comm,← sum_sub_distrib,e]
    congr 1
    apply sum_congr rfl
    intro b _
    rw [dA,show k-b-↑(m+1:ℕ)+1=d+1-b by unfold d k; omega,
      show k-b-2*↑(m+1:ℕ)+4+b=t by unfold k; omega]
  rw [h,sum_add_distrib,D_sum (m+1),D_succ]
  unfold total rows miss
  dsimp only
  rw [show m+2-1=m+1 by omega, Nat.add_sub_cancel]
  unfold d
  ring

lemma diff_low (hn : 2 ≤ n) (ht : t < 0) : diff n t = main (n-5+t) := by
  rw [diff_eq hn]
  unfold total
  dsimp only
  rw [miss_zero _ (by omega),PP_full (by omega),PP_full (by omega),PP_full (by omega),
    PP_full (by omega),rows,sum_eq_zero,main]
  · ring
  intro b hb
  rw [mem_range] at hb
  exact F_neg (by omega) ht

lemma PP_tail (a : ℕ) (k : ℤ) :
    p2 k - PP a k = ∑ i ∈ upto (k-a-1), PP (a+i+1) (k-↑(a+i+1:ℕ)) := by
  have h := sum_range_sub (fun i => PP (a+i) k) (k-a-1+1).toNat
  rw [Nat.add_zero,PP_full (by omega : k ≤ ↑(a+(k-a-1+1).toNat:ℕ))] at h
  rw [← h, upto]
  refine sum_congr rfl fun i _ => ?_
  rw [←Nat.add_assoc,PP_succ,add_sub_cancel_left]

lemma PP_up (hk : k ≤ 2*(a:ℤ)+2) :
    PP (a+1) (k+1) - PP a k = p2 (k+1) - p2 k := by
  suffices h : p2 (k+1)-PP (a+1) (k+1) = p2 k-PP a k by omega
  rw [PP_tail, PP_tail,show k+1-↑(a+1:ℕ)-1=k-a-1 by omega]
  refine sum_congr rfl fun i _ => ?_
  rw [PP_full (by omega),PP_full (by omega),show k+1-↑(a+1+i+1:ℕ)=k-↑(a+i+1:ℕ) by omega]

lemma miss_diag_up (hn : 16 ≤ n) (hk : k ≤ n+6) :
    miss (n+1) (n+1) (k+1) = miss n n k := by
  rw [miss_sum,miss_sum,show k+1-↑(n+1:ℕ)+1=k-n+1 by omega]
  refine sum_congr rfl fun j _ => ?_
  rw [D_large (by omega) (by omega),D_large (by omega) (by omega),
    show k+1-2*↑(n+1:ℕ)-2*j+4+↑(n+1:ℕ)=k-2*n-2*j+4+n by omega,
    show n+1+j=n+j+1 by omega,F_slant_le (by omega) (by omega) (by omega) (by omega)]

lemma total_step (hn : 16 ≤ n) (ht : t ≤ 12) :
    total (n+1) t - total n t = rows n t - rows (n-1) t +
      (main (n-5+t+1) - main (n-5+t)) := by
  let d := (n:ℤ)-5+t
  have e₁ := PP_up (a := n-2) (k := d) (by unfold d; omega)
  have e₂ := PP_up (a := n-1) (k := d) (by unfold d; omega)
  have e₃ := PP_up (a := n-2) (k := d-1) (by unfold d; omega)
  have e₄ := PP_up (a := n) (k := d-1) (by unfold d; omega)
  have he := miss_diag_up hn (k := d-1) (by unfold d; omega)
  rw [show n-2+1=n-1 by omega] at e₁ e₃
  rw [show n-1+1=n by omega] at e₂
  rw [sub_add_cancel] at e₃ e₄ he
  unfold total main
  dsimp only
  rw [Nat.add_sub_cancel,show n+1-2=n-1 by omega,
    show ↑(n+1:ℕ)-5+t=d+1 by unfold d; omega,add_sub_cancel_right]
  unfold d at *
  omega

lemma total_convex (hn : 45 ≤ n) (ht : t ≤ 12) :
    total (n+1) t - total n t ≤ total (n+1+1) t - total (n+1) t := by
  rw [total_step (by omega) ht,total_step (by omega) ht,Nat.add_sub_cancel]
  have hr := rows_affine (show 44 ≤ n-1 by omega) ht
  rw [show n-1+1=n by omega] at hr
  have hc := main_convex (n-5+t+1)
  rw [add_sub_cancel_right] at hc
  rw [show ↑(n+1:ℕ)-5+t=n-5+t+1 by omega]
  omega

/-- The two finite tests needed for every length. -/
def Tests : Prop :=
  (∀ n : ℕ, 2 ≤ n → n ≤ 45 → ∀ t : ℤ, 0 ≤ t → t ≤ 12 → 0 ≤ total n t) ∧
  (∀ t : ℤ, 0 ≤ t → t ≤ 12 → total 45 t ≤ total 46 t)

lemma diff_nonneg (h : Tests) (hn : 1 ≤ n) (ht : t ≤ 12) : 0 ≤ diff n t := by
  by_cases he : n = 1
  · rw [he]; exact diff_one _
  by_cases hl : t < 0
  · rw [diff_low (by omega) hl]
    exact main_nonneg _
  rw [diff_eq (by omega)]
  by_cases hm : n ≤ 45
  · exact h.1 n (by omega) hm t (by omega) ht
  suffices hx : ∀ m : ℕ, 45 ≤ m → 0 ≤ total m t ∧ total m t ≤ total (m+1) t from
    (hx n (by omega)).1
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h.1 45 (by decide) le_rfl t (by omega) ht,h.2 t (by omega) ht⟩
  | succ m hm ih =>
    have := total_convex hm ht
    omega

theorem of_tests (h : Tests) : OMA.R_arxiv_2609_06717_R1.H1 := by
  intro n k hn hk
  apply (OMA.R_arxiv_2609_06717_R1.residual_iff n k).mp
  have e := diff_nonneg h hn (show (k:ℤ)-2*n+6 ≤ 12 by omega)
  rw [diff,show 2*(n:ℤ)-6+(↑k-2*n+6)=↑k by omega,
    A_full _ _ _ (by omega), A_full _ _ _ (by omega)] at e
  omega

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! We verify the small rectangle by integer arithmetic in the kernel.
For a list of coefficients through degree d, use its value at 2^128.
The uniqueness argument below only requires a bound on the final
coefficients. The intermediate sums can have either sign. -/

def radix : ℕ := 2^128
def q (b : ℕ) := Nat.shiftLeft 1 (Nat.mul b 128)

lemma q_pow (b : ℕ) : q b = radix^b := by
  change 1 <<< (b*128) = (2^128)^b
  rw [Nat.shiftLeft_eq,one_mul,←pow_mul,Nat.mul_comm b]

lemma q0 : q 0 = 1 := by rw [q_pow,pow_zero]
lemma q1 : q 1 = radix := by rw [q_pow,pow_one]
lemma q_add (i j : ℕ) : q (i+j) = q i*q j := by rw [q_pow,q_pow,q_pow,pow_add]

def wt (d : ℕ) (f : ℤ → ℤ) := ∑ i ∈ range (d+1), (q i : ℤ)*f i

variable {n m a b d : ℕ} {f g : ℤ → ℤ}

lemma wt_congr (e : ∀ k : ℤ, 0 ≤ k → k ≤ d → f k = g k) :
    wt d f = wt d g := by
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [e i (by omega) (by omega)]

lemma wt_const_zero (d : ℕ) : wt d (fun _ => 0) = 0 := by simp [wt]

lemma wt_add (d : ℕ) (f g : ℤ → ℤ) :
    wt d (fun k => f k + g k) = wt d f + wt d g := by
  simp only [wt,mul_add,sum_add_distrib]

lemma wt_sub (d : ℕ) (f g : ℤ → ℤ) :
    wt d (fun k => f k - g k) = wt d f - wt d g := by
  simp only [wt,mul_sub,sum_sub_distrib]

lemma wt_sum (d n : ℕ) (f : ℕ → ℤ → ℤ) :
    wt d (fun k => ∑ b ∈ range n, f b k) = ∑ b ∈ range n, wt d (f b) := by
  unfold wt
  simp only [mul_sum]
  rw [sum_comm]

lemma wt_shift (d b : ℕ) (hf : ∀ k < 0, f k = 0) :
    wt d (fun k => f (k-b)) = if b ≤ d then (q b : ℤ) * wt (d-b) f else 0 := by
  split
  next h =>
    unfold wt
    conv_lhs => arg 1; rw [show d+1=b+(d-b+1) by omega]
    rw [sum_range_add,sum_eq_zero,zero_add,mul_sum]
    · refine sum_congr rfl fun i _ => ?_
      dsimp only
      rw [q_add, Nat.cast_mul,Nat.cast_add,add_sub_cancel_left,mul_assoc]
    intro i hi
    rw [mem_range] at hi
    dsimp only
    rw [hf _ (by omega),mul_zero]
  next h =>
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    dsimp only
    rw [hf _ (by omega),mul_zero]

lemma wt_fold (n d : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℤ → ℤ) (hf : ∀ b k, k < 0 → f b k = 0) :
    wt d (fun k => ∑ b ∈ range (n+1), if P b then f b (k-b) else 0) =
    ∑ b ∈ range (min n d+1), if P b then (q b:ℤ) * wt (d-b) (f b) else 0 := by
  rw [wt_sum d _ (fun b k => if P b then f b (k-b) else 0)]
  have he (b : ℕ) :
      wt d (fun k => if P b then f b (k-b) else 0) =
        if P b then (if b ≤ d then (q b : ℤ) * wt (d-b) (f b) else 0) else 0 := by
    by_cases hb : P b
    · simp only [hb,if_true,wt_shift d b (hf b)]
    simp only [hb,if_false,wt_const_zero]
  simp_rw [he]
  rw [sum_trunc (min_le_left n d) (by
    intro b hb h
    simp only [if_neg (by omega : ¬ b ≤ d),ite_self])]
  refine sum_congr rfl fun b hb => ?_
  rw [if_pos (by have := mem_range.mp hb; omega : b ≤ d)]

lemma wt_unique_zero (f : ℤ → ℤ) (d : ℕ) (hb : ∀ i : ℕ, i ≤ d → (f i).natAbs < radix)
    (h : wt d f = 0) : ∀ i : ℕ, i ≤ d → f i = 0 := by
  induction d generalizing f with
  | zero =>
    intro i hi
    rw [show i=0 by omega]
    simpa only [wt,Nat.zero_add,sum_range_one,q0,Nat.cast_one,one_mul] using h
  | succ d ih =>
    let g := fun j : ℤ => f (j+1)
    have e : wt (d+1) f = wt d g * radix + f 0 := by
      rw [wt,sum_range_succ',wt,sum_mul,q0,Nat.cast_one,one_mul,Nat.cast_zero]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [q_add,q1,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      unfold g
      ring
    have hd : (radix:ℤ) ∣ f 0 := ⟨-wt d g, by rw [e] at h; linear_combination h⟩
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hb 0 (Nat.zero_le _))
    rw [e,h0,add_zero] at h
    have hg := (mul_eq_zero.mp h).resolve_right (by exact_mod_cast (show radix ≠ 0 by decide))
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      have hh := ih g (by
        intro j hj
        simpa only [g,Nat.cast_succ] using hb (j+1) (by omega)) hg i (by omega)
      simpa only [g,Nat.cast_succ] using hh

lemma wt_unique (hb : ∀ i : ℕ, i ≤ d → (f i-g i).natAbs < radix)
    (h : wt d f = wt d g) : ∀ i : ℕ, i ≤ d → f i = g i := by
  have he := wt_unique_zero (fun j => f j-g j) d hb (by rw [wt_sub,h,sub_self])
  exact fun i hi => sub_eq_zero.mp (he i hi)

/-- This identity makes equal numerical arguments share the same
reduction, even when reached along different paths in a sum. -/
def forceN (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.casesOn (Nat.add n 1) 0 f
lemma forceN_eq (n : ℕ) (f : ℕ → ℕ) : forceN n f = f n := rfl

def nm (a b : ℕ) := Nat.sub a (Nat.sub a b)
def mx (a b : ℕ) := Nat.add a (Nat.sub b a)
lemma nm_eq (a b : ℕ) : nm a b = min a b := by change a-(a-b)=_; omega
lemma mx_eq (a b : ℕ) : mx a b = max a b := by change a+(b-a)=_; omega

noncomputable def addR (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i t => Nat.add t (f i)) n

noncomputable def addZ (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec 0 (fun i t => t + f i) n

lemma addR_eq (f : ℕ → ℕ) (n : ℕ) : addR f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [range_zero,sum_empty]; rfl
  | succ n ih => rw [sum_range_succ,←ih]; rfl

lemma addZ_eq (f : ℕ → ℤ) (n : ℕ) : addZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [range_zero,sum_empty]; rfl
  | succ n ih => rw [sum_range_succ,←ih]; rfl

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Six bits per entry suffice for all the states that occur in the
bounded computation. We retain exactly the affordable ranks. -/

noncomputable def pk (g : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i t =>
  Nat.add t (Nat.shiftLeft (g i) (Nat.mul i 6))) n

def get (s i : ℕ) := Nat.mod (Nat.shiftRight s (Nat.mul i 6)) 64

def newProf (n s b i : ℕ) :=
  bif Nat.ble i b then mx (get s b) (get s i)
  else bif Nat.ble i n then Nat.add (mx b (get s (Nat.sub i 1))) 1 else get s b

lemma newProf_eq (n s b : ℕ) : newProf n s b = step n (get s) b := by
  funext i
  simp only [newProf,cond_eq_ite,Nat.ble_eq,mx_eq,step,Nat.add_eq,Nat.sub_eq]

lemma pk_next (g : ℕ → ℕ) (n : ℕ) : pk g (n+1) = pk g n + g n * 64^n := by
  change pk g n + (g n <<< (n*6)) = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm n,pow_mul]
  rfl

lemma get_eq (s i : ℕ) : get s i = s / 64^i % 64 := by
  change (s >>> (i*6)) % 64 = _
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm i,pow_mul]
  rfl

variable {g h : ℕ → ℕ} {a b n m i d s : ℕ}

lemma pk_lt (hg : ∀ i < n, g i < 64) : pk g n < 64^n := by
  induction n with
  | zero => change 0 < (64:ℕ)^0; decide
  | succ n ih =>
    rw [pk_next,pow_succ]
    have hl := ih fun i hi => hg i (by omega)
    have e := Nat.mul_le_mul_right (64^n) (hg n (by omega))
    rw [Nat.succ_mul,Nat.mul_comm 64] at e
    omega

lemma get_pk (hg : ∀ i < n, g i < 64) (hi : i < n) : get (pk g n) i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pk_next,get_eq]
    have h : ∀ j < n, g j < 64 := fun j hj => hg j (by omega)
    by_cases e : i = n
    · subst i
      rw [Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (pk_lt h),
        zero_add,Nat.mod_eq_of_lt (hg _ (by omega))]
    specialize ih h (by omega)
    rw [get_eq] at ih
    have hp : g n*64^n = (g n*64^(n-(i+1)))*64*64^i := by
      conv_lhs => rhs; arg 2; rw [show n=n-(i+1)+1+i by omega]
      rw [pow_add,pow_succ]
      ring
    rw [hp,Nat.add_mul_div_right _ _ (by positivity),Nat.add_mul_mod_self_right,ih]

lemma step_agree (b : ℕ) (hb : b ≤ n) (e : ∀ i ≤ n, g i = h i) (hi : i ≤ n+1) :
    step n g b i = step n h b i := by
  rw [step,step,e b hb,e (i-1) (by omega)]
  split
  next hib => rw [e i (by omega)]
  rfl

/-- The geometric sum for one free letter. -/
def iq (first last : ℕ) :=
  Nat.div (Nat.sub (q (Nat.add last 1)) (q first)) (Nat.sub (q 1) 1)

lemma iq_eq (a n : ℕ) : iq a n = ∑ b ∈ range (n+1), if a ≤ b then q b else 0 := by
  change (q (n+1) - q a) / (q 1 - 1) = _
  have hb : 1 < radix := by decide
  rw [q1]
  by_cases h : a ≤ n
  · apply Nat.div_eq_of_eq_mul_left (by omega)
    have e : q (n+1) - q a =
        ∑ b ∈ range (n+1), (if a ≤ b then q b else 0)*(radix-1) := by
      conv_rhs => arg 1; rw [show n+1=a+(n+1-a) by omega]
      rw [sum_range_add,sum_eq_zero,zero_add]
      · have ht : ∀ b : ℕ, (q b:ℤ)*(radix-1 : ℤ) = ↑(q (b+1))-↑(q b) := by
          intro b
          rw [q_add,q1,Nat.cast_mul]
          ring
        have hm : q a ≤ q (n+1) := by
          rw [q_pow,q_pow]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        apply Int.ofNat_inj.mp
        rw [Int.ofNat_sub hm,Nat.cast_sum]
        simp only [if_pos (Nat.le_add_right _ _),Nat.cast_mul,
          Int.ofNat_sub hb.le,Nat.cast_one,ht,Nat.add_assoc]
        rw [sum_range_sub (fun b => (q (a+b):ℤ)),Nat.add_zero,Nat.add_sub_of_le (by omega)]
        rfl
      intro b hb'
      rw [mem_range] at hb'
      rw [if_neg (by omega),zero_mul]
    rw [e,sum_mul]
  have he : q (n+1) ≤ q a := by
    rw [q_pow,q_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.sub_eq_zero_of_le he,Nat.zero_div]
  symm
  exact sum_eq_zero fun b hb' => if_neg (by have := mem_range.mp hb'; omega)

lemma wt_L0 (d n : ℕ) (g : ℕ → ℕ) : wt d (L 0 n g) = 1 := by
  rw [wt,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [L,Nat.cast_zero,if_pos rfl,q0,Nat.cast_one,mul_one]
  intro i _ hi
  rw [L,if_neg (by omega),mul_zero]

lemma wt_L1 (hn : n ≤ d) (g : ℕ → ℕ) : wt d (L 1 n g) = iq (g 0) n := by
  rw [show L 1 n g = fun k => ∑ b ∈ range (n+1), if g 0 ≤ b then
      L 0 (n+1) (step n g b) (k-b) else 0 by funext k; rw [L]]
  rw [wt_fold n d (fun b => g 0 ≤ b) (fun b => L 0 (n+1) (step n g b))
    (fun _ _ e => L_neg _ _ _ e), min_eq_left hn,iq_eq,Nat.cast_sum]
  simp only [wt_L0,mul_one,Nat.cast_ite,Nat.cast_zero]

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Evaluate the free letters. A branch at b requires not only b units
of degree, but at least the new threshold for every later letter too. -/

noncomputable def low : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | a+1,n,s,d =>
    bif Nat.beq a 0 then iq (get s 0) n
    else addR (fun b =>
      bif Nat.ble (get s 0) b then bif Nat.ble (Nat.add (Nat.mul a (get s b)) b) d then
        Nat.mul (q b) (forceN (Nat.sub d b) fun r =>
        forceN (nm (Nat.add n 1) r) fun m =>
        forceN (pk (newProf n s b) (Nat.add m 1)) fun u =>
        low a m u r) else 0 else 0) (Nat.add n 1)

noncomputable def lowRun (a n : ℕ) (g : ℕ → ℕ) (d : ℕ) :=
  forceN d fun d =>
  forceN (nm n d) fun m =>
  forceN (pk g (Nat.add m 1)) fun u =>
  forceN (nm a (Nat.add d 1)) fun c =>
  low c m u d

variable {g h : ℕ → ℕ} {a b n m i d s r : ℕ}

lemma wt_L_clip (a n d : ℕ) (g : ℕ → ℕ) :
    wt d (L a n g) = wt d (L a (min n d) g) := by
  apply wt_congr
  intro k _ hk
  by_cases hn : n ≤ d
  · rw [min_eq_left hn]
  rw [min_eq_right (by omega : d ≤ n)]
  exact L_agree a (by omega : d ≤ n) le_rfl hk (fun _ _ => rfl)

lemma wt_L_next (a : ℕ) (hn : n ≤ d) (g : ℕ → ℕ) :
    wt d (L (a+1) n g) =
    ∑ b ∈ range (n+1), if g 0 ≤ b then (q b:ℤ) * wt (d-b) (L a (n+1) (step n g b))
      else 0 := by
  rw [show L (a+1) n g = fun k => ∑ b ∈ range (n+1), if g 0 ≤ b then
      L a (n+1) (step n g b) (k-b) else 0 by funext k; rw [L]]
  rw [wt_fold n d (fun b => g 0 ≤ b) (fun b => L a (n+1) (step n g b))
    (fun _ _ e => L_neg _ _ _ e), min_eq_left hn]

lemma wt_L_short (g : ℕ → ℕ) (h : d < a*g 0) : wt d (L a n g) = 0 := by
  rw [wt]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  have hl : i < a*g 0 := by omega
  rw [L_short g n a _ (by exact_mod_cast hl),mul_zero]

lemma low_eq (a : ℕ) (hn : n ≤ d) (hr : n ≤ r) (har : a+r < 64)
    (hg : ∀ i ≤ n, g i ≤ r) (he : ∀ i ≤ n, get s i = g i) :
    (low a n s d : ℤ) = wt d (L a n g) := by
  induction a generalizing n d s g r with
  | zero => rw [low,wt_L0,Nat.cast_one]
  | succ a ih =>
    by_cases ha : a = 0
    · subst a
      rw [low,cond_eq_ite,if_pos (by rfl),he 0 (Nat.zero_le _),Nat.zero_add,wt_L1 hn]
    rw [low,cond_eq_ite,if_neg (by simpa only [Nat.beq_eq] using ha),addR_eq,Nat.cast_sum,wt_L_next _ hn]
    apply sum_congr rfl
    intro b hb
    have hb' : b ≤ n := Nat.le_of_lt_succ (mem_range.mp hb)
    simp only [cond_eq_ite,Nat.ble_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,he 0 (Nat.zero_le _),
      he b hb', Nat.cast_ite,Nat.cast_zero,forceN_eq,nm_eq,newProf_eq,Nat.cast_mul]
    split
    next hgb =>
      split
      next hd =>
        congr 1
        rw [wt_L_clip]
        let m := min (n+1) (d-b)
        have hm : m ≤ n+1 := min_le_left _ _
        have hu : ∀ i ≤ m, step n g b i ≤ r+1 := by
          intro i hi
          have h₁ := hg b hb'
          have h₂ := hg (i-1) (by omega)
          unfold step
          split
          next e => have := hg i (by omega); omega
          split <;> omega
        refine ih (min_le_right _ _) (show m ≤ r+1 by omega) (by omega) hu ?_
        intro i hi
        have ht : ∀ j < m+1, step n (get s) b j < 64 := by
          intro j hj
          rw [step_agree b hb' he (by omega)]
          have := hu j (by omega)
          omega
        rw [get_pk ht (by omega : i < m+1),step_agree b hb' he (by omega)]
      next hd =>
        have h : d-b < a * step n g b 0 := by
          rw [step_zero]
          have := Nat.mul_le_mul_left a (le_max_left (g b) (g 0))
          omega
        rw [wt_L_short _ h,mul_zero]
    rfl

lemma wt_L_cap (a : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (d : ℕ) :
    wt d (L a n g) = wt d (L (min a (d+1)) n g) := by
  by_cases ha : a ≤ d+1
  · rw [min_eq_left ha]
  rw [min_eq_right (by omega : d+1 ≤ a)]
  have h : d+1 ≤ a := by omega
  clear ha
  induction a, h using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    rw [← ih]
    apply wt_congr
    intro k _ hk
    exact L_stable g hn (by omega)

lemma lowRun_eq (hn : 0 < n) (ha : a+n < 64) (hg : ∀ i, g i ≤ n) (d : ℕ) :
    (lowRun a n g d : ℤ) = wt d (L a n g) := by
  simp only [lowRun,forceN_eq,nm_eq,Nat.add_eq]
  rw [wt_L_cap a hn,wt_L_clip]
  refine low_eq _ (min_le_right n d) (min_le_left n d) (by omega) (fun i _ => hg i) ?_
  intro i hi
  exact get_pk (fun j _ => by have := hg j; omega) (by omega)

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Fold through the high letters, without enumerating high permutations
that exceed the degree budget. -/

def highS (n b : ℕ) (g : ℕ → ℕ) (i : ℕ) :=
  bif Nat.ble i b then g i else bif Nat.ble i n then Nat.add (mx b (g (Nat.sub i 1))) 1 else 0

abbrev EvalZ := (ℕ → ℕ) → ℕ → ℤ

noncomputable def hiR : ℕ → ℕ → EvalZ → ℤ
  | 0, d, f => f (fun _ => 0) d
  | n+1, d, f => hiR n d (fun g e => addZ (fun b =>
      bif Nat.beq (g b) 0 then (q b:ℤ) * f (highS n b g) (Nat.sub e b) else 0)
      (Nat.add (nm n e) 1))

noncomputable def insC (a x y d : ℕ) : ℤ :=
  hiR y d fun g e => hiR x e fun h r => (lowRun a (y+x) (join y g h) r : ℤ)

noncomputable def insVal (a m d : ℕ) : ℤ :=
  addZ (fun i => let c := i*(m-3-i)
                 if c ≤ d then (q c:ℤ) * insC a (i+2) (m-2-i) (d-c) else 0) (m-2)

variable {n a b x y m d : ℕ} {g : ℕ → ℕ} {f : FunZ} {u : EvalZ}

lemma highS_eq (n : ℕ) (hb : g b = 0) : highS n b g = step n g b := by
  funext i
  simp only [highS,cond_eq_ite,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,mx_eq,step,hb,
    max_eq_right (Nat.zero_le _)]

def Good (n : ℕ) (g : ℕ → ℕ) := g 0 = 0 ∧ ∀ i, g i ≤ n

lemma Good.next (hg : Good n g) (hb : b ≤ n) (he : g b = 0) :
    Good (n+1) (step n g b) := by
  refine ⟨?_, step_le hb hg.2⟩
  rw [step_zero,he,hg.1,max_self]

lemma hiR_eq
    (hz : ∀ g, Good n g → ∀ k : ℤ, k < 0 → f g k = 0)
    (he : ∀ g, Good n g → ∀ i ≤ d, u g i = wt i (f g)) :
    hiR n d u = wt d (plain n f) := by
  induction n generalizing u f with
  | zero =>
    rw [hiR,he _ ⟨rfl,fun _ => le_rfl⟩ d le_rfl]
    exact wt_congr fun _ _ _ => (plain_zero _ _).symm
  | succ n ih =>
    have hp : plain (n+1) f = plain n (advance 0 n f) := funext (plain_next _ _)
    rw [hp,hiR]
    apply ih
    · intro g hg k hk
      unfold advance
      simp only [zero_add]
      refine sum_eq_zero fun b hb => ?_
      split
      next h => exact hz _ (hg.next (Nat.le_of_lt_succ (mem_range.mp hb)) h) _ (by omega)
      rfl
    intro g hg i hi
    unfold advance
    simp only [addZ_eq,Nat.add_eq, nm_eq,cond_eq_ite,Nat.beq_eq,Nat.sub_eq,zero_add]
    let B := fun b k => if g b = 0 ∧ b ≤ n then f (step n g b) k else 0
    have hh : ∀ b k, k < (0:ℤ) → B b k = 0 := by
      intro b k hk
      unfold B
      split
      next h => exact hz _ (hg.next h.2 h.1) k hk
      rfl
    have hfold := wt_fold n i (fun b => g b = 0) B hh
    have e (k : ℤ) :
        (∑ b ∈ range (n+1), if g b = 0 then B b (k-b) else 0) =
        ∑ b ∈ range (n+1), if g b = 0 then f (step n g b) (k-b) else 0 := by
      apply sum_congr rfl
      intro b hb
      have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
      by_cases h : g b = 0 <;> simp only [h,B,hb',and_true,if_true,if_false]
    simp_rw [e] at hfold
    rw [hfold]
    apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    split
    next h =>
      have hb' : b ≤ n := by omega
      rw [highS_eq _ h,he _ (hg.next hb' h) _ (by omega)]
      simp only [B,h,hb',and_self,if_true]
    rfl

lemma join_le {h : ℕ → ℕ} (hg : Good y g) (hh : Good x h) (i : ℕ) :
    join y g h i ≤ y+x := by
  have := hg.2 i
  have := hh.2 (i-y)
  unfold join
  split_ifs <;> omega

lemma insC_eq (hs : 0 < y+x) (ha : a+(y+x) < 64) (d : ℕ) :
    insC a x y d = wt d (C a x y) := by
  unfold insC
  rw [show C a x y = plain y (fun g => plain x (fun h => L a (y+x) (join y g h)))
    from funext (C_pair _ _ _)]
  refine hiR_eq ?_ ?_
  · intro g _ k hk
    apply plain_vanish
    intro w _
    exact L_neg _ _ _ (by omega)
  intro g hg j _
  refine hiR_eq (fun _ _ _ hk => L_neg _ _ _ hk) ?_
  exact fun h hh r _ => lowRun_eq hs ha (join_le hg hh) r

lemma insVal_eq (ha : a+m < 64) (d : ℕ) : insVal a m d = wt d (inside a m) := by
  unfold insVal inside
  rw [addZ_eq, wt_sum d _ (fun i k => C a (i+2) (m-2-i) (k-i*((m-3-i:ℕ):ℤ)))]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  dsimp only
  rw [←Nat.cast_mul,wt_shift d _ (fun _ hk => C_neg _ _ _ hk)]
  split
  · rw [insC_eq (by omega) (by omega)]
  rfl

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

variable {a n b d s : ℕ} {g h : ℕ → ℕ} {k : ℤ}

lemma L_all (a : ℕ) (e : ∀ i ≤ n, g i = h i) (k : ℤ) :
    L a n g k = L a n h k := by
  induction a generalizing n g h k with
  | zero => rw [L,L]
  | succ a ih =>
    rw [L,L,e 0 (Nat.zero_le _)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    split
    · exact ih (fun _ hj => step_agree _ (by omega) e hj) _
    rfl

lemma corr_all (a s : ℕ) (e : ∀ i ≤ n, g i = h i) (k : ℤ) :
    corr a n g s k = corr a n h s k := by
  rw [corr,corr,L_all a e]
  congr 1
  exact L_all a (fun i _ => by
    rw [extg,extg,e n le_rfl]
    split
    next hi => rw [e i hi.le]
    rfl) _

lemma corr_short (a : ℕ) (hn : 0 < n) (hg : ∀ i, g i ≤ n) (hk : k < (a:ℤ)*g 0)
    (s : ℕ) : corr (a+1) n g s k = 0 := by
  induction a generalizing g n s k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hk
    exact corr_neg _ _ _ _ hk
  | succ a ih =>
    have e : (↑(a+1:ℕ):ℤ)*g 0 = a*(g 0:ℤ)+g 0 := by push_cast; ring
    have h (p : ℕ → ℕ) (j m : ℕ) (d : ℤ) (he : p 0 = g 0) (hd : d ≤ k) :
        L (a+1) (m+1) (step m p j) d = 0 := by
      apply L_short
      rw [step_zero,he]
      exact hd.trans_lt (hk.trans_le (mul_le_mul_of_nonneg_left
        (by exact_mod_cast le_max_right (p j) (g 0)) (by omega)))
    have he : extg n g s 0 = g 0 := by rw [extg,if_pos hn]
    rw [corr_next _ _ _ hn (hg 0), h _ _ _ _ he le_rfl,h _ _ _ _ he (by omega),h g _ _ _ rfl le_rfl]
    rw [sum_eq_zero]
    · ring
    intro b hb
    rw [mem_range] at hb
    split
    next h0 =>
      apply ih (by omega) (step_le (by omega) hg)
      rw [step_zero]
      have hmul := mul_le_mul_of_nonneg_left
        (show (g 0 : ℤ) ≤ (max (g b) (g 0):ℕ) by omega)
        (show (0:ℤ) ≤ a by omega)
      omega
    rfl

lemma wt_corr_cap (a : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (s d : ℕ) :
    wt d (corr a n g s) = wt d (corr (min a (d+2)) n g s) := by
  by_cases ha : a ≤ d+2
  · rw [min_eq_left ha]
  rw [min_eq_right (by omega : d+2 ≤ a)]
  have h : d+2 ≤ a := by omega
  clear ha
  induction a, h using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    rw [← ih]
    apply wt_congr
    intro k _ hk
    exact corr_stable_a hn (by omega)

def forceZ (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.casesOn (Nat.add n 1) 0 f

lemma forceZ_eq (n : ℕ) (f : ℕ → ℤ) : forceZ n f = f n := rfl

noncomputable def safeL (a n : ℕ) (g : ℕ → ℕ) (d : ℕ) : ℕ :=
  bif Nat.ble (Nat.mul a (g 0)) d then lowRun a n g d else 0

lemma safeL_eq (hn : 0 < n) (ha : a+n < 64) (hg : ∀ i, g i ≤ n) (d : ℕ) :
    (safeL a n g d : ℤ) = wt d (L a n g) := by
  simp only [safeL,cond_eq_ite,Nat.ble_eq,Nat.mul_eq]
  split
  · exact lowRun_eq hn ha hg d
  next h => rw [Nat.cast_zero,wt_L_short _ (by omega)]

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Weighted form of the paired computation for the largest letter. -/

noncomputable def corrR : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 0
  | a+1, n, g, s, d =>
    bif Nat.ble (Nat.mul a (g 0)) d then
    let h := extg n g s
    addZ (fun b => bif Nat.ble (g 0) b then
        (q (b+1):ℤ) * corrR a (n+1) (step n g b) (mx b s+1) (d-(b+1))
        else 0) (nm n d) +
      (safeL a (n+2) (step (n+1) h n) d : ℤ) +
      (bif Nat.beq d 0 then 0 else (q 1:ℤ) *
        (safeL a (n+2) (step (n+1) h (n+1)) (d-1) : ℤ)) -
      (safeL a (n+1) (step n g n) d : ℤ)
    else 0

noncomputable def startR (a n : ℕ) (g : ℕ → ℕ) (d : ℕ) : ℤ :=
  forceZ d fun d =>
  forceZ (nm a (d+2)) fun a =>
  forceZ (g n) fun v =>
  forceZ (pk g (nm (d+1) n)) fun s =>
  corrR a n (fun i => bif Nat.beq i n then v else get s i) 0 d

noncomputable def markVal (a n d : ℕ) : ℤ :=
  if d = 0 then 0 else (q 1:ℤ) * hiR n (d-1) (startR a n)

noncomputable def rectVal (a m : ℕ) : ℤ := markVal a (m-1) 12 + insVal a m 12

noncomputable def rect (a m : ℕ) (t : ℤ) : ℤ := marker a (m-1) t + inside a m t

variable {a b n m s d : ℕ} {g : ℕ → ℕ}

lemma extg_le (hg : ∀ i, g i ≤ n) (hs : s ≤ n) : ∀ i, extg n g s i ≤ n+1 := by
  intro i
  have := hg i
  have := hg n
  unfold extg
  split_ifs <;> omega

lemma wt_corr_part (a n s d : ℕ) (g : ℕ → ℕ) :
    wt d (fun k => ∑ b ∈ range n, if g 0 ≤ b then
        corr a (n+1) (step n g b) (max b s+1) (k-b-1) else 0) =
    ∑ b ∈ range (min n d), if g 0 ≤ b then
        (q (b+1):ℤ) * wt (d-(b+1)) (corr a (n+1) (step n g b) (max b s+1)) else 0 := by
  let H b := corr a (n+1) (step n g b) (max b s+1)
  rw [wt_sum d n (fun b k => if g 0 ≤ b then H b (k-b-1) else 0)]
  have e (b : ℕ) : wt d (fun k => if g 0 ≤ b then H b (k-b-1) else 0) =
      if g 0 ≤ b then (if b+1 ≤ d then (q (b+1):ℤ)*wt (d-(b+1)) (H b) else 0) else 0 := by
    by_cases hb : g 0 ≤ b
    · simp only [if_pos hb, show ∀ k : ℤ, k-b-1=k-↑(b+1:ℕ) by intro; omega]
      exact wt_shift d (b+1) (fun _ hk => corr_neg _ _ _ _ hk)
    simp only [if_neg hb,wt_const_zero]
  simp_rw [e]
  trans ∑ b ∈ range (min n d), if g 0 ≤ b then
      (if b+1 ≤ d then (q (b+1):ℤ)*wt (d-(b+1)) (H b) else 0) else 0
  · symm
    refine sum_subset (range_mono (min_le_left _ _)) ?_
    intro i hi hi'
    rw [mem_range] at hi hi'
    rw [if_neg (by omega : ¬i+1 ≤ d),ite_self]
  refine sum_congr rfl fun b hb => ?_
  rw [if_pos (by have := mem_range.mp hb; omega : b+1 ≤ d)]

lemma corrR_eq (a : ℕ) (hn : 0 < n) (ha : a+n < 63) (hs : s ≤ n) (hg : ∀ i, g i ≤ n)
    (d : ℕ) : corrR a n g s d = wt d (corr a n g s) := by
  induction a generalizing n s g d with
  | zero =>
    rw [corrR,show corr 0 n g s = fun _ => 0 from funext (corr_zero _ _ _),wt_const_zero]
  | succ a ih =>
    rw [corrR]
    simp only [cond_eq_ite,Nat.ble_eq,Nat.mul_eq]
    by_cases hd : a*g 0 ≤ d
    case neg =>
      rw [if_neg hd]
      symm
      rw [← wt_const_zero d]
      apply wt_congr
      intro k _ hk
      apply corr_short a hn hg
      exact hk.trans_lt (by exact_mod_cast (show d < a*g 0 by omega))
    rw [if_pos hd]
    have e := funext (f := corr (a+1) n g s) (fun k => corr_next a s k hn (hg 0))
    have w1 := wt_shift (f := L a (n+1+1) (step (n+1) (extg n g s) (n+1))) d 1 (fun _ hk => L_neg _ _ _ hk)
    simp only [Nat.cast_one] at w1
    rw [e,wt_sub,wt_add,wt_add,wt_corr_part,w1]
    simp only [Nat.beq_eq,nm_eq,mx_eq,addZ_eq]
    have hh := extg_le hg hs
    rw [safeL_eq (by omega) (by omega) (step_le (by omega : n ≤ n+1) hh),
      safeL_eq (by omega) (by omega) (step_le (le_refl (n+1)) hh),
      safeL_eq (by omega) (by omega) (step_le le_rfl hg)]
    have he (v : ℤ) : (if d=0 then 0 else v) = if 1 ≤ d then v else 0 := by
      split_ifs <;> omega
    rw [he]
    congr 3
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [ih (by omega) (by omega) (by omega) (step_le (by omega) hg)]

lemma startR_eq (a : ℕ) (hn : 0 < n) (ha : a+n < 63) (hg : ∀ i, g i ≤ n)
    (d : ℕ) : startR a n g d = wt d (corr a n g 0) := by
  simp only [startR,forceZ_eq,nm_eq,cond_eq_ite,Nat.beq_eq]
  let r := min (d+1) n
  let h := fun i => if i=n then g n else get (pk g r) i
  have hp : ∀ i < r, g i < 64 := fun i _ => by have := hg i; omega
  have he : ∀ i < r, h i = g i := by
    intro i hi
    unfold h
    rw [if_neg (by unfold r at hi; omega), get_pk hp hi]
  have hl : h n = g n := if_pos rfl
  have hh : ∀ i, h i ≤ n := by
    intro i
    by_cases hi : i < r
    · rw [he i hi]; exact hg i
    have hu := (pk_lt hp).trans_le (Nat.pow_le_pow_right (by decide : 0 < 64)
      (show r ≤ i by omega))
    unfold h
    rw [get_eq,Nat.div_eq_of_lt hu,Nat.zero_mod]
    split
    · exact hg n
    omega
  change corrR (min a (d+2)) n h 0 d = _
  rw [corrR_eq _ hn (by omega) (Nat.zero_le _) hh, wt_corr_cap a hn g]
  apply wt_congr
  intro k hk hkd
  by_cases hd : d < n
  · exact corr_agree _ _ hn hn (by omega) (by omega) hh hg hl
      (fun i hi => he i (by unfold r; omega))
  apply corr_all
  intro i hi
  by_cases hie : i=n
  · rwa [hie]
  exact he i (by unfold r; omega)

lemma markVal_eq (hn : 0 < n) (ha : a+n < 63) (d : ℕ) :
    markVal a n d = wt d (marker a n) := by
  let f := fun g => corr a n g 0
  have hz (k : ℤ) (hk : k < 0) : plain n f k = 0 := by
    apply plain_vanish
    exact fun _ _ => corr_neg _ _ _ _ (by omega)
  rw [show marker a n = fun t => plain n f (t-↑(1:ℕ)) by rfl,wt_shift d 1 hz,markVal]
  by_cases hd : d = 0
  · rw [if_pos hd,if_neg (by omega)]
  rw [if_neg hd,if_pos (by omega)]
  congr 1
  refine hiR_eq (fun _ _ _ hk => corr_neg _ _ _ _ hk) ?_
  exact fun g hg r _ => startR_eq _ hn ha hg.2 r

lemma rectVal_eq (hm : 2 ≤ m) (ha : a+m < 63) : rectVal a m = wt 12 (rect a m) := by
  unfold rectVal rect
  rw [markVal_eq (by omega) (by omega), insVal_eq (by omega),wt_add]

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! The rectangle has 16 columns indexed by m. Each column records
t = 0 through 12, in order, for each of a = 2 through 13. The entries
are written to base 2^14 and verified by the preceding recursions. -/

noncomputable def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i t => t && f i) n

lemma allN_iff {f : ℕ → Bool} {n : ℕ} : allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    change (allN n f && f n) = true ↔ _
    rw [Bool.and_eq_true,ih]
    exact ⟨fun h i hi => if e : i = n then e.symm ▸ h.2 else h.1 i (by omega),
      fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

def rectData (m : ℕ) : ℕ :=
  if m = 2 then
    0x2000000000000000000000000000000000000000000001400200000000000000000000000000000000000000000C001400200000000000000000000000000000000000006400C00140020000000000000000000000000000000002A006400C00140020000000000000000000000000000019002E005400C001400200000000000000000000000000F70238048007400B0014002000000000000000000000029409201B8047009C011001400200000000000000000000A004C01D008C023006C010001C0020000000000000000000000000001000C0060020008001400200000000000000000000000000000000000000400200080010000000 else
  if m = 3 then
    0x16703A50950177039808B014402E006400D0018003000459C0E9425405DC0E6022C05100B80190034006000C00116643A50950177039808B014402E006400D001800300045910E8825405DC0E6022C05100B80190034006000C00115EC39A0944177039808B014402E006400D0018003000454E0E1024905D00E6022C05100B80190034006000C00113BC35608CC16C038C08B014402E006400D001800300044760C3420B055C0DB022005100B80190034006000C0010C5825C06E8137032C082013802E006400D001800300040E303C80E6031009601A804800B00190034006000C001001400D006402700C403300B4021005400D00180030004000000000000000010010008002C00C0024005000C001 else
  if m = 4 then
    0x35488A416243780890148030406C00EC01E003C0060008D5222905890DE022405200C101B003B007800F001800235348A416243780890148030406C00EC01E003C0060008D3D227C5890DE022405200C101B003B007800F0018002345C88F16103780890148030406C00EC01E003C0060008CC221A45740DCC22405200C101B003B007800F0018002306C8161538363087C148030406C00EC01E003C0060008AFE1DFC5020CFC20F050C0C101B003B007800F001800221B062F117C2F907C013502F006C00EC01E003C00600084250DFC2CE088818D043C0AE01A003B007800F001800202D00DB03B00E603300A501EC05400D401E003C0060008001001400D006402500B803200AC021005C00E0018002 else
  if m = 5 then
    0x541CD97227C5610D141F204780A0015002A00480070009507365C89F158434507C811E028005400A8012001C002540CD97227C5610D141F204780A0015002A004800700094F6364C89F158434507C811E028005400A8012001C0025340D86226C5610D141F204780A0015002A00480070009478358088E157434507C811E028005400A8012001C0024EF8D0A21A05500D041F204780A0015002A00480070009285317481514B033407B811E028005400A8012001C0023FF4B201DCC4E00C481E304680A0015002A00480070008A5F1FCC5DB106C2BF06F810E027405400A8012001C0020F283790BF426A0758156039008E013C02A0048007000806D02480AE02EC0B4027007F01840400094011001C002 else
  if m = 6 then
    0x6821095299C65E0F4823604F80A8015802700440060009A084254A6719783D208D813E02A0056009C01100180026811095299C65E0F4823604F80A80158027004400600099F94244A6719783D208D813E02A0056009C0110018002676D086298C65E0F4823604F80A801580270044006000999441A0A5819683D208D813E02A0056009C011001800263ED02328E864F0F3823604F80A80158027004400600097D73E449F818CC3C308C813E02A0056009C011001800256B0E6E25A05F30EA422904E80A8015802700440060009144306C834156C36308281300294056009C011001800225AC77316A44140B0C1C204400980144027004400600082B20A2824907C019004A80CA01E804600880100018002 else
  if m = 7 then
    0x6B110D229546370E8020F047C097012C023003C0060009AC44348A5518DC3A0083C11F025C04B008C00F00180026B010D229546370E8020F047C097012C023003C0060009AB54338A5518DC3A0083C11F025C04B008C00F00180026A690C329446370E8020F047C097012C023003C0060009A5D42A0A4618CC3A0083C11F025C04B008C00F0018002677106D28AC6280E7020F047C097012C023003C00600098ED3FCC9F3183C391082C11F025C04B008C00F00180025C48EFE25D85D90DE8202046C097012C023003C00600093B4346C87D155433C0798111025004B008C00F001800238249EB1AC44600AF41AA03D00870118023003C006000867714C83F20B601EA04E40BE01B803B007800E0018002 else
  if m = 8 then
    0x6214F3725305890CF01D404100880118021003C00600098853CDC94C162433C07501040220046008400F00180026204F3725305890CF01D404100880118021003C00600098763CCC94C162433C07501040220046008400F0018002616CF2825205890CF01D404100880118021003C00600098213C3493D161433C07501040220046008400F00180025EB0ED5248857A0CE01D404100880118021003C00600096D7399C8ED158432D07401040220046008400F001800254C0D8721F052E0C581C704000880118021003C00600092512FA879A12D02DB06AC0F60214046008400F0018002377094818603E309A817203640780104021003C006000882C17283FE0A901B804480A8017C036007000E0018002 else
  if m = 9 then
    0x58A4DD521EC51B0C041BA03D80840110021003C0060009629375487B146C30106E80F60210044008400F00180025894DD521EC51B0C041BA03D80840110021003C006000961A374487B146C30106E80F60210044008400F001800257FCDC621DC51B0C041BA03D80840110021003C00600095C536AC86C145C30106E80F60210044008400F0018002554CD73214450C0BF41BA03D80840110021003C0060009489342081C13CC2F206D80F60210044008400F00180024BE0C331EB84C00B6C1AD03C80840110021003C006000905F2AB86D511242A006440E80204044008400F001800231C485815E038508C8158032C07400FC021003C00600087A1152439A099C19003F409A016C034007000E0018002 else
  if m = 10 then
    0x53B4D20207C4E90BAC1AE03C80820110021003C00600094ED348081F13A42EB06B80F20208044008400F001800253A4D20207C4E90BAC1AE03C80820110021003C00600094DE347081F13A42EB06B80F20208044008400F0018002530CD11206C4E90BAC1AE03C80820110021003C006000948933D881013942EB06B80F20208044008400F0018002505CCBE1FD44DA0B9C1AE03C80820110021003C0060009350314C7C013042DC06A80F20208044008400F00180024728B811D4848E0B141A103B80820110021003C0060008F47281467C105C28A06140E401FC044008400F00180022E8C7D214B0356087014C031C07200FC021003C006000873013F836D092017F03C40960164034007000E0018002 else
  if m = 11 then
    0x5154CD11FC84D50B7C1AA03C00820110021003C006000945533447F213542DF06A80F00208044008400F00180025144CD11FC84D50B7C1AA03C00820110021003C006000944633347F213542DF06A80F00208044008400F001800250ACCC21FB84D50B7C1AA03C00820110021003C00600093F1329C7E313442DF06A80F00208044008400F00180024DFCC6F1F204C60B6C1AA03C00820110021003C00600092B8301079312B42D006980F00208044008400F001800244D4B321C9447A0AE419D03B00820110021003C0060008EBB26E464F100C27E06040E201FC044008400F00180022CE879314083420840148031407200FC021003C0060008700137835308E417303B40940164034007000E0018002 else
  if m = 12 then
    0x5028CA61F784C90B6C1A803C00820110021003C006000940A32987DE13242DB06A00F00208044008400F00180025018CA61F784C90B6C1A803C00820110021003C00600093FB32887DE13242DB06A00F00208044008400F00180024F80C971F684C90B6C1A803C00820110021003C00600093A631F07CF13142DB06A00F00208044008400F00180024CD0C441ED04BA0B5C1A803C00820110021003C006000926D2F6477F12842CC06900F00208044008400F001800243A8B071C4446E0AD419B03B00820110021003C0060008E73263863B0FDC27A05FC0E201FC044008400F00180022BFC76B13B83360830146031407200FC021003C00600086E4131834408B416F03AC0940164034007000E0018002 else
  if m = 13 then
    0x4F7CC921F484C50B641A803C00820110021003C00600093DF32487D213142D906A00F00208044008400F00180024F6CC921F484C50B641A803C00820110021003C00600093D032387D213142D906A00F00208044008400F00180024ED4C831F384C50B641A803C00820110021003C006000937B31A07C313042D906A00F00208044008400F00180024C24C301EA04B60B541A803C00820110021003C00600092422F1477312742CA06900F00208044008400F001800242FCAF31C1446A0ACC19B03B00820110021003C0060008E4825E862F0FCC27805FC0E201FC044008400F00180022B5C75713883320828146031407200FC021003C00600086CC12DC33808A416D03AC0940164034007000E0018002 else
  if m = 14 then
    0x4F2CC861F384C30B641A803C00820110021003C00600093CB32187CE130C2D906A00F00208044008400F00180024F1CC861F384C30B641A803C00820110021003C00600093BC32087CE130C2D906A00F00208044008400F00180024E84C771F284C30B641A803C00820110021003C006000936731707BF12FC2D906A00F00208044008400F00180024BD4C241E904B40B541A803C00820110021003C006000922E2EE476F126C2CA06900F00208044008400F001800242ACAE71C044680ACC19B03B00820110021003C0060008E3425B862B0FC427805FC0E201FC044008400F00180022B0C74B13783300828146031407200FC021003C00600086BD12AC334089C16D03AC0940164034007000E0018002 else
  if m = 15 then
    0x4EFCC821F304C30B641A803C00820110021003C00600093BF32087CC130C2D906A00F00208044008400F00180024EECC821F304C30B641A803C00820110021003C00600093B031F87CC130C2D906A00F00208044008400F00180024E54C731F204C30B641A803C00820110021003C006000935B31607BD12FC2D906A00F00208044008400F00180024BA4C201E884B40B541A803C00820110021003C00600092222ED476D126C2CA06900F00208044008400F0018002427CAE31BFC4680ACC19B03B00820110021003C0060008E2825A86290FC427805FC0E201FC044008400F00180022ADC74713703300828146031407200FC021003C00600086B1129C332089C16D03AC0940164034007000E0018002 else
  if m = 16 then
    0x4EECC801F304C30B641A803C00820110021003C00600093BB32007CC130C2D906A00F00208044008400F00180024EDCC801F304C30B641A803C00820110021003C00600093AC31F07CC130C2D906A00F00208044008400F00180024E44C711F204C30B641A803C00820110021003C006000935731587BD12FC2D906A00F00208044008400F00180024B94C1E1E884B40B541A803C00820110021003C006000921E2ECC76D126C2CA06900F00208044008400F0018002426CAE11BFC4680ACC19B03B00820110021003C0060008E2425A06290FC427805FC0E201FC044008400F00180022ACC74513703300828146031407200FC021003C00600086AD1294332089C16D03AC0940164034007000E0018002 else
  if m = 17 then
    0x4EE4C801F304C30B641A803C00820110021003C00600093B932007CC130C2D906A00F00208044008400F00180024ED4C801F304C30B641A803C00820110021003C00600093AA31F07CC130C2D906A00F00208044008400F00180024E3CC711F204C30B641A803C00820110021003C006000935531587BD12FC2D906A00F00208044008400F00180024B8CC1E1E884B40B541A803C00820110021003C006000921C2ECC76D126C2CA06900F00208044008400F00180024264AE11BFC4680ACC19B03B00820110021003C0060008E2225A06290FC427805FC0E201FC044008400F00180022AC474513703300828146031407200FC021003C00600086AB1294332089C16D03AC0940164034007000E0018002 else
  0

def rectAt (a m : ℕ) (t : ℤ) : ℤ :=
  ((rectData m >>> (14*(13*(a-2)+t.toNat))) % 16384 : ℕ)

noncomputable def groupR (f : ℕ → ℤ) := addZ (fun i => (q (13*i):ℤ) * f (i+2)) 12
noncomputable def insU (x y d : ℕ) : ℤ :=
  hiR y d fun g e => hiR x e fun h r => groupR fun a => (lowRun a (y+x) (join y g h) r : ℤ)
noncomputable def checkR (m : ℕ) : Bool :=
  ((q 1:ℤ) * hiR (m-1) 11 (fun g d => groupR fun a => startR a (m-1) g d) +
     addZ (fun i => let c := i*(m-3-i)
                    if c ≤ 12 then (q c:ℤ) * insU (i+2) (m-2-i) (12-c) else 0) (m-2)) ==
    groupR fun a => addZ (fun j => (q j:ℤ)*rectAt a m j) 13
end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Group the twelve values of a into a single traversal. -/

lemma groupR_eq (f : ℕ → ℤ) : groupR f = ∑ i ∈ range 12, (q (13*i):ℤ) * f (i+2) :=
  addZ_eq _ _

lemma groupR_mul (f : ℕ → ℤ) (c : ℤ) :
    c * groupR f = groupR (fun a => c * f a) := by
  rw [groupR_eq,groupR_eq,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma groupR_add (f h : ℕ → ℤ) :
    groupR f + groupR h = groupR (fun a => f a + h a) := by
  simp only [groupR_eq,mul_add,sum_add_distrib]

lemma groupR_sum (n : ℕ) (f : ℕ → ℕ → ℤ) :
    addZ (fun i => groupR (f i)) n = groupR (fun a => addZ (fun i => f i a) n) := by
  simp only [addZ_eq,groupR_eq,mul_sum]
  rw [sum_comm]

lemma groupR_ite {p : Prop} [Decidable p] (f : ℕ → ℤ) :
    (if p then groupR f else 0) = groupR (fun a => if p then f a else 0) := by
  by_cases h : p <;> simp [h,groupR_eq]

lemma groupR_hiR (n d : ℕ) (f : ℕ → EvalZ) :
    hiR n d (fun g r => groupR fun a => f a g r) =
      groupR (fun a => hiR n d (f a)) := by
  induction n generalizing f with
  | zero => simp only [hiR]
  | succ n ih =>
    have eq (g : ℕ → ℕ) (e : ℕ) :
        addZ (fun b => bif Nat.beq (g b) 0 then (q b:ℤ) *
          groupR (fun a => f a (highS n b g) (Nat.sub e b)) else 0) (Nat.add (nm n e) 1) =
        groupR (fun a => addZ (fun b => bif Nat.beq (g b) 0 then
          (q b:ℤ) * f a (highS n b g) (Nat.sub e b) else 0) (Nat.add (nm n e) 1)) := by
      simp only [cond_eq_ite,groupR_mul,groupR_ite]
      rw [groupR_sum]
    simp only [hiR,eq]
    rw [ih]

lemma groupR_ins (x y d : ℕ) : insU x y d = groupR (fun a => insC a x y d) := by
  unfold insU insC
  simp_rw [groupR_hiR]

lemma groupR_check (m : ℕ) (h : checkR m = true) :
    groupR (fun a => rectVal a m) = groupR (fun a => wt 12 (rectAt a m)) := by
  unfold checkR at h
  rw [beq_iff_eq,groupR_hiR,groupR_mul] at h
  simp only [groupR_ins,groupR_mul,groupR_ite] at h
  rw [groupR_sum,groupR_add] at h
  simpa only [rectVal,markVal,show ¬(12:ℕ)=0 by decide,if_false,
    show 12-1=11 by decide,insVal,addZ_eq,wt] using h

lemma flat_sum (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range 13, f (13*i+j)) = ∑ j ∈ range (13*n), f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

def flatR (f : ℕ → ℤ → ℤ) (t : ℤ) := f (t.toNat/13+2) (t.toNat%13:ℕ)

lemma groupR_flat (f : ℕ → ℤ → ℤ) :
    groupR (fun a => wt 12 (f a)) = wt 155 (flatR f) := by
  rw [groupR_eq,wt]
  change _ = ∑ k ∈ range (13*12), (q k:ℤ) * flatR f k
  rw [← flat_sum (fun i => (q i:ℤ) * flatR f i) 12]
  refine sum_congr rfl fun i _ => ?_
  rw [wt,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [q_add, Nat.cast_mul,mul_assoc,flatR,Int.toNat_natCast,
    show (13*i+j)/13=i by omega,show (13*i+j)%13=j by omega]

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

variable {n a m : ℕ}

lemma count_bound (hn : n ≤ 30) (P : Word n → Prop) (k : ℤ) :
    count n P k ≤ (Nat.factorial 30 : ℤ) := by
  calc
    _ ≤ ∑ _w : Word n, (1:ℤ) := by
      apply sum_le_sum
      intro w _
      unfold flag
      split <;> decide
    _ = (Nat.factorial n : ℤ) := by simp [Word,Fintype.card_perm]
    _ ≤ _ := by exact_mod_cast Nat.factorial_le hn

lemma rect_bound (ha : a ≤ 13) (hm : m ≤ 17) (hm' : 2 ≤ m) (j : ℕ) :
    (rect a m j - rectAt a m j).natAbs < radix := by
  have eb : 0 ≤ rectAt a m j ∧ rectAt a m j < 16384 := by
    unfold rectAt
    exact ⟨by omega, by exact_mod_cast Nat.mod_lt _ (by decide : 0 < 16384)⟩
  have hu : inside a m j ≤ (15:ℤ)*Nat.factorial 30 := by
    calc
      _ ≤ ∑ _i ∈ range (m-2), (Nat.factorial 30:ℤ) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        apply count_bound
        omega
      _ = ((m-2:ℕ):ℤ)*Nat.factorial 30 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hl : 0 ≤ inside a m j := sum_nonneg fun i _ => count_nonneg _ _
  let d := ((m-1:ℕ):ℤ)-1+j
  have h₁ : 0 ≤ C a 1 (m-1) d := count_nonneg _ _
  have h₂ : C a 1 (m-1) d ≤ (Nat.factorial 30:ℤ) := count_bound (by omega) _ _
  have h₃ : 0 ≤ A (a+(m-1)) a d := count_nonneg _ _
  have h₄ : A (a+(m-1)) a d ≤ (Nat.factorial 30:ℤ) := count_bound (by omega) _ _
  have h : C a 1 (m-1) d = A (a+(m-1)) a d + marker a (m-1) j := C_marker _ _ _
  have hbig : 16*(Nat.factorial 30:ℤ)+16384 < (radix:ℤ) := by decide
  unfold rect
  omega

theorem rectAt_eq (ha : 2 ≤ a) (ha' : a ≤ 13) (hm : 2 ≤ m) (hm' : m ≤ 17)
    (h : checkR m = true) {t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ 12) :
    rectAt a m t = rect a m t := by
  have hw := groupR_check m h
  have e : groupR (fun a => rectVal a m) = groupR (fun a => wt 12 (rect a m)) := by
    rw [groupR_eq,groupR_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [rectVal_eq hm (by omega)]
  let f := fun a => rect a m
  let v := fun a => rectAt a m
  rw [e,groupR_flat,groupR_flat] at hw
  have he : wt 155 (flatR f) = wt 155 (flatR v) := hw
  have hb : ∀ i : ℕ, i ≤ 155 → (flatR f i - flatR v i).natAbs < radix := by
    intro i hi
    unfold flatR f v
    simp only [Int.toNat_natCast]
    exact rect_bound (by omega) hm' hm _
  let i := 13*(a-2) + t.toNat
  have hx := wt_unique hb he i (by unfold i; omega)
  simp only [flatR, f, v, Int.toNat_natCast,show i/13+2=a by unfold i; omega,
    show i%13=t.toNat by unfold i; omega, Int.toNat_of_nonneg ht] at hx
  exact hx.symm

end OMA.MengStrip

namespace OMA.MengStrip

/-! Each equality here verifies 156 individual coefficients. -/

set_option maxHeartbeats 500000 in
theorem checkR_2 : checkR 2 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_3 : checkR 3 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_4 : checkR 4 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_5 : checkR 5 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_6 : checkR 6 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_7 : checkR 7 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_8 : checkR 8 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_9 : checkR 9 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_10 : checkR 10 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_11 : checkR 11 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_12 : checkR 12 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_13 : checkR 13 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_14 : checkR 14 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_15 : checkR 15 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_16 : checkR 16 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checkR_17 : checkR 17 = true := by decide +kernel

theorem verifyR (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 17) : checkR m = true := by
  interval_cases m
  · exact checkR_2
  · exact checkR_3
  · exact checkR_4
  · exact checkR_5
  · exact checkR_6
  · exact checkR_7
  · exact checkR_8
  · exact checkR_9
  · exact checkR_10
  · exact checkR_11
  · exact checkR_12
  · exact checkR_13
  · exact checkR_14
  · exact checkR_15
  · exact checkR_16
  · exact checkR_17


end OMA.MengStrip

namespace OMA.MengStrip

/-!
Finite certificates for the remaining scalar recurrences. In each row
the low bits are the coefficient at zero. The tables merely propose the
values: the lemmas below them verify all initial conditions and every
transition using integer arithmetic. No assumption about the generation
of these tables is used.
-/

def slot (width N i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight N (Nat.mul i width)) (Nat.shiftLeft 1 width)

def catData (n : ℕ) : ℕ :=
  bif Nat.beq n 0 then
    0x1 else
  bif Nat.beq n 1 then
    0x1 else
  bif Nat.beq n 2 then
    0x100001 else
  bif Nat.beq n 3 then
    0x1000020000100001 else
  bif Nat.beq n 4 then
    0x1000030000300003000020000100001 else
  bif Nat.beq n 5 then
    0x100004000060000700007000050000500003000020000100001 else
  bif Nat.beq n 6 then
    0x1000050000A0000E0001100010000100000E0000B00009000070000500003000020000100001 else
  bif Nat.beq n 7 then
    0x1000060000F0001900023000280002B0002C0002800025000200001C00016000120000D0000B000070000500003000020000100001 else
  bif Nat.beq n 8 then
    0x1000070001500029000410005600066000730007600076000710006A0006000055000490003F000350002A000220001A000140000F0000B000070000500003000020000100001 else
  bif Nat.beq n 9 then
    0x1000080001C0003F00070000A7000DB0010C0012F0014600152001520014B0013A001250010C000F5000D7000BE000A20008B00074000610004D0003F00030000260001C000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 10 then
    0x100009000240005C000B60012D001B20023E002C00032D00385003BF003E3003EB003DE003BE003960035E00321002DE002990025600213001D2001950015C00127000F9000CF000AB0008A0006F000570004500034000280001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 11 then
    0x2D000810011A00200003260047D005EB0074F0089B009B600A9D00B4700BB000BDF00BDD00BAE00B5400AE000A4C009B100903008530079B006EA006340058E004E900455003C400345002CA0026300201001AF0016400127000ED000C100098000790005D00049000360002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 12 then
    0x1DF40207B02272023D5024AF024FA024D302435023470220A0209201EEA01D2301B3F01953017620157601394011BF00FFC00E5000CBF00B45009EC008AC007890068000594004BF0040600360002D200256001ED001900014500103000CF000A20007F000610004B000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 13 then
    0x6D3A0694F064D50600505ADC055950501F04AAE0453303FE203A9E0359C030BD02C29027C4023B201FD501C51019020160801346010D300E8F00C9500AC500936007CD00699005850049F003D1003280029200219001AE0015B00111000D9000A800083000630004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 14 then
    0xD5EB0C6A10B7B90A94B09B6C08E2A081880759E06A6505FE30561504D010449803CE7035D502F6B029960245901F9C01B66017A00144C0115800EC600C8000A8D008D70076200620005110042500364002BE00237001C4001690011B000DF000AC00085000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 15 then
    0x14D9912F791131B0F8C80E0270C97B0B4690A12808F6407F4A070840633F0572504C5A04296039F30322A02B590253E01FF101B3B0172D013970108B00DDC00B9A009A2007FE00690005650046100390002DC0024D001D20017300121000E3000AE00087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 16 then
    0x1CA0119ACF16F77147E0123B6102E70E5160CA330B1EB09C260889707730067A2059E004DA8042EB039700312E029EB023A401E2A0197601561011EA00EEB00C6600A3C0086E006E4005A10048D003AE002F20025B001DC0017900125000E5000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 17 then
    0x2429F201D51C7021922416261137B2111490EF2B0D09E0B59F09D9008870075B006558056E804A6403F67035F302DAC0269D0207801B43016C2012FA00FB500D0000AAC008C200720005CD004AB003C40030000265001E20017D00127000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 18 then
    0x2B2422602D216951D4F319A58166581381A10F420EB1D0CB590AF5A096E60817006ECB05E83050730443A039BE030AA028EE0224701CA5017D0013C40104F00D7000B00008FE0074C005EB004C1003D20030A0026B001E60017F00129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 19 then
    0x315EF2B3E825C9220F5F1CAD518E8B1593512A84101630DD8B0BE180A2D908B050767E064A0055500480A03CBF032FD02ABE023A701DB30189A0145E010BF00DC400B3C0092A0076A00601004CF003DC003100026F001E80018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 20 then
    0x36CDA2FC58298D32413C1F40E1B06B1750314132113DD0EC7C0CA2D0AC86092C607CA5069820592304B0D03F13034CB02C1E024B501E7D01934014CE0111300E0000B6800948007800060F004D9003E20031400271001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 21 then
    0x3B71D339FB2CBB826B3A2167A1CCA118BF9153DF122F00F8A90D3E80B451098F20818A06D5705C2704D5F040E10362B02D2C0257F01F17019A4015220114F00E2C00B860095E0078E00619004DF003E60031600273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 22 then
    0x3F5C836DA52F64228E0E232F81E3CA19EC81630A12F2B1026E0DBB80BA8009DD9085600705905E7904F2D042410373902DF60261901F87019F80155E0117B00E4A00B9C0096C007980061F004E3003E80031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 23 then
    0x429FE398973195E2AABF24A431F6B11AE0116F4F138F510A410E1E90BF680A1AD08862072AB060470508D0434F0380302E900268901FDB01A340158A0119900E6000BAA009760079E00623004E5003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 24 then
    0x455383BBE6336312C22225D38205F41BA4B1791C140CA110730E6CF0C33C0A4AF08AB407479061A70519B044190389D02F00026DD0201701A60015A8011AF00E6E00BB40097C007A200625004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 25 then
    0x478A93D8D134DA22D52126C80212411C41A180F2146FA115590EAA30C63E0A70108C82075D9062B505265044B30390D02F54027190204301A7E015BE011BD00E7800BBA00980007A400627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 26 then
    0x495A23F04C360A62E46C278CF21C111CBEE1872214BE01192D0EDA50C8900A8CF08DE2076E70637F052FF045230396102F90027450206101A94015CC011C700E7E00BBE00982007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 27 then
    0x4AD224035336FF32F0BC2829D223E51D21E18C0814FB411C2F0EFF70CA5E0AA2F08EF0077B1064190536F045770399D02FBC027630207701AA2015D6011CD00E8200BC000984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 28 then
    0x4C02B412A137C412FA8A28A7122A151D70418FDC152B611E810F1C50CBBE0AB3D08FBA0784B06489053C3045B3039C902FDA027790208501AAC015DC011D100E8400BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 29 then
    0x4CF7741EEF3860F3025E290A122EFB1DAD8192DE155081204F0F3250CCCC0AC0709054078BB064DD053FF045DF039E702FF0027870208F01AB2015E0011D300E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 30 then
    0x4DBC5428BD38DE33088E29587232CF1DDDA19530156D6121AF0F4330CD960ACA1090C40790F065190542B045FD039FD02FFE027910209501AB6015E2011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 31 then
    0x4E593430913941330D742995B235D11E02C196FE15836122BD0F4FD0CE300AD11091180794B06545054490461303A0B03008027970209901AB8015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 32 then
    0x4ED67436C1398F93114829C5D238231E1FA1985E15944123870F5970CEA00AD650915407977065630545F0462103A150300E0279B0209B01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 33 then
    0x4F39743BA739CCD3144A29EAF239F11E35A1996C15A0E124210F6070CEF40ADA10918007995065790546D0462B03A1B030120279D0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 34 then
    0x4F87D43F7B39FCF3169C2A07D23B511E46819A3615AA8124910F65B0CF300ADCD0919E079AB06587054770463103A1F030140279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 35 then
    0x4FC514427D3A2213186A2A1DD23C5F1E53219AD015B18124E50F6970CF5C0ADEB091B4079B9065910547D0463503A21030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 36 then
    0x4FF53444CF3A3EF319CA2A2EB23D291E5CC19B4015B6C125210F6C30CF7A0AE01091C2079C306597054810463703A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 37 then
    0x501A54469D3A54F31AD82A3B523DC31E63C19B9415BA81254D0F6E10CF900AE0F091CC079C90659B054830463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 38 then
    0x50373447FD3A65D31BA22A44F23E331E69019BD015BD41256B0F6F70CF9E0AE19091D2079CD0659D054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 39 then
    0x504D34490B3A72731C3C2A4BF23E871E6CC19BFC15BF2125810F7050CFA80AE1F091D6079CF0659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 40 then
    0x505E1449D53A7C131CAC2A51323EC31E6F819C1A15C081258F0F70F0CFAE0AE23091D8079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 41 then
    0x506AB44A6F3A83131D002A54F23EEF1E71619C3015C16125990F7150CFB20AE25091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 42 then
    0x5074544ADF3A88531D3C2A57B23F0D1E72C19C3E15C201259F0F7190CFB40AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 43 then
    0x507B544B333A8C131D682A59923F231E73A19C4815C26125A30F71B0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 44 then
    0x5080944B6F3A8ED31D862A5AF23F311E74419C4E15C2A125A50F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 45 then
    0x5084544B9B3A90B31D9C2A5BD23F3B1E74A19C5215C2C125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 46 then
    0x5087144BB93A92131DAA2A5C723F411E74E19C5415C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 47 then
    0x5088F44BCF3A92F31DB42A5CD23F451E75019C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 48 then
    0x508A544BDD3A93931DBA2A5D123F471E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 49 then
    0x508B344BE73A93F31DBE2A5D323F491E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 50 then
    0x508BD44BED3A94331DC02A5D523F491E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 51 then
    0x508C344BF13A94531DC22A5D523F491E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 52 then
    0x508C744BF33A94731DC22A5D523F491E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 53 then
    0x508C944BF53A94731DC22A5D523F491E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  bif Nat.beq n 54 then
    0x508CB44BF53A94731DC22A5D523F491E75219C5615C2E125A70F71D0CFB60AE27091DA079D10659F054850463903A23030160279F0209D01ABA015E4011D500E8600BC200984007A600627004E7003EA0031800273001EA0018100129000E7000B000087000650004D000380002A0001E000160000F0000B000070000500003000020000100001 else
  0

def bulkData (n : ℕ) : ℕ :=
  bif Nat.beq n 0 then
    0x508CB0044BF5003A9470031DC2002A5D50023F49001E7520019C560015C2E00125A7000F71D000CFB6000AE2700091DA00079D1000659F000548500046390003A230003016000279F000209D0001ABA00015E400011D50000E860000BC2000098400007A6000062700004E700003EA0000318000027300001EA0000181000012900000E700000B000000870000065000004D0000038000002A000001E0000016000000F000000B000000700000050000003000000200000010000001 else
  bif Nat.beq n 1 then
    0x20C46A01BBB9F0176FAA013C663010A8A100E02CC00BC383009DC310083FDB006E3AD005BE06004C6E9003F733003490C002B7320023D61001D7C2001833D0013D0400102E1000D2CB000AB2C0008A8F0006FD500059F1000481C00039960002DD400024500001CAA0001683000119C0000DB20000A9A0000827000063D00004BC000039300002AC00001FC0000175000011000000C3000008B00000610000043000002D000001E0000013000000C0000007000000400000020000001 else
  bif Nat.beq n 2 then
    0x6EAD1B05CEFCA04DE8B1041342B036790702D6DC8025D06601F6AFC01A0CE30158ECB011CD0800EAB1E00C0F02009E43500817CF0069B29005609D0045DC800388DB002DA8B0024BD7001D7AA001790C0012C7E000EE7D000BCA9000948C000748D0005AF600046B900036A60002A0F0002023000187300012710000DD90000A4A000079C000058E000040900002E2000020D000016D00000FD00000AA00000720000049000002F000001C00000110000009000000500000020000001 else
  bif Nat.beq n 3 then
    0x1050D9D0D999340B50E25096608207CA96A06725740552C570463063039B7AC02F5BF1026C56701FAAC9019CD26014F85F010FFAB00DBE2400B142A008E7DC00722FB005B38D0048A140039A20002D9020023E3D001C2760015FF600111BF000D3F9000A34D0007D330005F6C0004857000367A00028C60001E48000165700010530000BD7000087E0000609000043B00002F00000200000015900000E30000093000005C000003900000210000013000000A000000500000020000001 else
  bif Nat.beq n 4 then
    0x1E78BE8193AA5114D95E211325E30E27E4B0BA111D09887BD07CC561065D4E1052EBA90435B6603694FE02C1D350238FB801C95FF016EA35012500F00E975900B96540092C110073BE5005AF7D00473590037884002B1D1002155D0019A570013A47000EF5B000B5670008898000664E0004C0E0003834000292C0001DF700015940000F6E0000AE400007A00000541000039700002660000197000010600000A70000066000003E00000230000014000000A000000500000020000001 else
  bif Nat.beq n 5 then
    0x305E06327CE0D320B1B931ACCD8215EC52211E547B0E936820BD85B1099A79F07C46D7064435E050AEC5040C050033D2BE0295B2E020E7F801A19C7014A31B010430600CC52F009FDC3007C9B80060BC2004ACB2003991E002C1DE0021A3B0019869001342E000E74D000AC810007FE40005E2200044D300031E600023E9000199600012140000C9F00008BA00005F2000040200002A600001BB000011A00000B1000006B000004000000240000014000000A000000500000020000001 else
  bif Nat.beq n 6 then
    0x4447C3A37E54162DAA243253ACB51E49A7C189628613E9BD710173430CF86B00A6DF33085D55A06B0E0B0556555043ED92035DF1102A985C02191FC01A5F46014A5050101AD400C83E3009B0640077835005BC2B00461FF00355A50028620001E6AC0016C730010F79000C8E100093C70006BE50004E430003845000282C0001C6000013E30000DC30000970000065F000044300002CA00001CF000012400000B6000006D000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 7 then
    0x587166F48119093A9AD8A2F8E59626818F41F1BDB219130A41429A35102C4F30CF0B470A538E10837E780685B2C05294CD04126F20333E430282C1401F6387018706D012F5D700EA73B00B47E1008A5E70069A180050441003CB68002DB030022358001977D0012DB2000DDED000A24200075C300054E30003CAC0002B0A0001E39000150C0000E7B00009DE00006A0000046700002DE00001D9000012900000B8000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 8 then
    0x6B7883E573AC9D46A716F391AA252E0D23C250DDD71DBEA5317D1EF113071CF0F293940C0C3E5098C48F078B94805F202504AB9AF03A84BC02DACDC023884D01B8B0401546170105E1C00C8B5800992BD007467900580C800424C60031A970025040001B6E10014377000ECD6000AC610007C87000595E0003F940002CE80001F6400015C50000EE90000A1F00006C4000047B00002E800001DE000012B00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 9 then
    0x7C8173364B83AD514E6BB417E5DE34A38572A35F0B21C4C221AF320715742C71108EF50D7D7100AA754C0863BB9069661B052813404061CF0321316026D0F801DFB61017132B011B0BD00D827100A45F6007C785005DD13004663A00348AB002705D001CD1400152A1000F719000B339000810C0005C4B00041740002E14000201D00016330000F2A0000A4300006D8000048500002ED00001E0000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 10 then
    0x8B29CFB704332D5A5EC6548971AA3A2D93E2E855E1251C86E1D889D01771A8A128FF180EA85C80B8AF8009105AA0718BCC058A0E7044F6D60357C4C02957C901FD7C30187023012AEB800E3A3400AC9F100825B10061FB30049507003693600286D1001DC620015CF8000FDFB000B7C300083FB0005E2C00042A00002ECD000208B00016740000F4E0000A5700006E2000048A00002EF00001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 11 then
    0x97675C479DA1E161DC71F4E6C8643EB4FE2320686027D06FA1F9C5721908D3413C68830F945D80C3D8C90996EB4077DABA05D56BA04876A4038127F02B3E8C0213BA201972AA013696B00EC01000B2949008690A0064EEE004B5D30037FCE0029633001E6C300163DF0010287000BAB300085DC0005F5800043590002F3B00020CC00016980000F620000A6100006E7000048C00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 12 then
    0xA16545681A491A67EAD13531DFA1425500D34D0F5829F4813213F4B01A47DA714B88A4104B2E80CC714F09FDE9207CA739060E5F404B173D03A002B02CA6F8022411901A2F3E013F07300F202100B6D1000898860066FDE004CC7F0038F3A002A099001EDAC001686C0010577000BC940008708000601100043C70002F7C00020F000016AC0000F6C0000A6600006E9000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 13 then
    0xA96953187DD6916CBB68956D4B28452FE5D3700E312B9FF1222845A21B3E1D0157255410D6C720D2F7E30A4BA8208040DB0638D7704D097603B6B8702DAE50022FED901AB6FF01450F200F642900B9CB0008B98A0068694004DBF000399A2002A783001F2390016B5C0010758000BDC000087C1000607F00044080002FA0000210400016B60000F710000A6800006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 14 then
    0xAFC17D18CC4D447082A9459BB7F1476856538B25F02CE9430237D97F1BF9F8E15FF59911402790D7DE3C0A85B0E082ECEB06582A004E76B303C740B02E6CC9023870801B17BF014951E00F93DD00BBDBE008D0450069607004E659003A08C002AC10001F5290016D3D0010884000BE79000882F00060C0000442C0002FB4000210E00016BB0000F730000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 15 then
    0xB4B97C190980367371FCD5BF9FDD491E16439FEACC2DE4920243ADFA1C87F471669609118EFBC0DB83550AB0A0E084E3F5066F10904F7FF003D32F202EF539023E7EC01B5BFF014C4DC00FB4F000BD47B008DFB9006A070004ED43003A519002AF00001F70A0016E69001093D000BEE7000887000060E400044400002FBE000211300016BD0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 16 then
    0xB895347938D66775B4C035DB2B9F4A6C7553AFB67A2EA2D0F24C981C1CF26A116B87D911C97C50DE34360AD02440865317067FAB40503F1803DBB8602F56310242C3601B8BC2014E5F100FCBAE00BE3EF008EA22006A75A004F1D0003A809002B0E1001F8360016F2200109AB000BF28000889400060F8000444A0002FC3000211500016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 17 then
    0xBB8EDC795D3262776F8DB5F0284E4B6A2773BBA4D22F31E1B25344031D41B6116F31C311F49D20E02D250AE71D40875D03068BA00050C7C003E1C8802F9A800245BFB01BACD8014FCAF00FDB2200BEE58008F10C006ABE7004F4C0003A9EA002B20D001F8EF0016F9000109EC000BF4C00088A80006102000444F0002FC5000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 18 then
    0xBDD6AD8978F5F878C04FE6000DD94C297B93C49A6B2F9CCF22583AA41D7C677171E489121432F0E19CF60AF7BE40881C6306942B205128C703E60D902FCA460247D1101BC3960150C2300FE58B00BF542008F599006AED7004F6A1003AB16002B2C6001F95D0016FD10010A10000BF6000088B2000610700044510002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 19 then
    0xBF93DE298E0C8479BF17360C07A84CB90423CB4B232FEC4BF25BE6731DA79AB173DE27122B3240E2A71A0B03B4E088A51A069A3BB0516D1903E909F02FEB5C02493CF01BD30A015168C00FEC7500BF9CF008F889006B0B8004F7CD003ABCF002B334001F99E0016FF50010A24000BF6A00088B7000610900044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 20 then
    0xC0E5B5899DFD867A7EE3261502124D242263D043A930270FC25E99E81DC736D1754E30123BD520E366890B0C4070890624069E80D0519CDF03EB1B5030021A024A34301BDD730151D7600FF10200BFCBF008FA6A006B1E4004F886003AC3D002B375001F9C200170090010A2E000BF6F00088B9000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 21 then
    0xC1E4F4A9A9FC267B0E9C861BB4AF4D73B1A3D3F027305249526093BE1DDE38017658631247CC30E3EF430B125110894A7606A17D3051BDF503EC873030118E024ADAC01BE45D015220300FF3F200BFEA0008FB96006B29D004F8F4003AC7E002B399001F9D600170130010A33000BF7100088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 22 then
    0xC2A4F169B2F8757B79CD3620ADE44DAE7BC3D6A3D43071E7526203D61DEEDB517717D5125057D0E4504D0B169630897A3C06A38E9051D4B303ED7E70301BF7024B49601BE8EA01524F300FF5D300BFFCC008FC4F006B30B004F935003ACA2002B3AD001F9E000170180010A35000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 23 then
    0xC334BD39B9ABC17BC962C6245A9A4DD9B733D89DB93088E8F2630E0C1DFAD27177A08F12566870E4949F0B199290899B5206A4FA7051E42703EE25003022E1024B92301BEBDA01526D400FF6FF00C0085008FCBD006B34C004F959003ACB6002B3B7001F9E5001701A0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 24 then
    0xC39FF439BEA52E7C042EC6270E564DF955A3DA0DD430998C5263CD7E1E035E11780199125AAD90E4C4650B1BA3F089B21006A5F1B051EE9003EE93A030276E024BC1301BEDBB015280000FF7B800C00F3008FCFE006B370004F96D003ACC0002B3BC001F9E7001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 25 then
    0xC3EF8BA9C251F37C2F6AA629083E4E105753DB180A30A583726456381E096EB17845EB125DA9F0E4E57B0B1D0FD089C18406A6984051F57A03EEDC70302A5E024BDF401BEEE701528B900FF82600C0134008FD22006B384004F977003ACC5002B3BE001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 26 then
    0xC42A5819C505B27C4F09262A78594E20FAB3DBD77C30AE0F1264B7421E0DB3D17875B1125FBB50E4FC390B1E071089CBED06A706E051FA0703EF0B70302C3F024BF2001BEFA0015292700FF86700C0158008FD36006B38E004F97C003ACC7002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 27 then
    0xC4559409C6FF9A7C660AD62B828F4E2CF1D3DC603630B41FB264FB941E10B0317896C712612730E50BAD0B1EADA089D2D706A74FB051FCF703EF2980302D6B024BFD901BF00E015296800FF88B00C016C008FD40006B393004F97E003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 28 then
    0xC4753289C86FB57C76AE362C42014E357D73DCC14030B864D2652B5A1E12C19178AD8512621E70E516160B1F1C4089D76406A77EB051FED803EF3C40302E24024C04701BF04F015298C00FF89F00C0176008FD45006B395004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 29 then
    0xC48C3439C979EB7C82A5562CCABB4E3B8E13DD059230BB6132654C701E142D7178BCF91262C500E51D000B1F651089DA5406A79CC052000403EF47D0302E92024C08801BF07301529A000FF8A900C017B008FD47006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 30 then
    0xC49CD799CA395D7C8B30F62D2BC54E3FD333DD355830BD729265632E1E1524B178C762126333A0E5218D0B1F941089DC3506A7AF805200BD03EF4EB0302ED3024C0AC01BF08701529AA00FF8AE00C017D008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 31 then
    0xC4A8CEB9CAC2177C9141962D70174E42CF93DD566E30BEDE726572A21E15CB4178CE4C12637C70E5247D0B1FB22089DD6106A7BB1052012B03EF52C0302EF7024C0C001BF09101529AF00FF8B000C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 32 then
    0xC4B15A59CB23217C9586B62D9FDD4E44E0F3DD6D2C30BFD5B2657D0B1E1639E178D2D91263AB70E5265E0B1FC4E089DE1A06A7C1F052016C03EF5500302F0B024C0CA01BF09601529B100FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 33 then
    0xC4B76AF9CB67737C9883162DC0F34E464CD3DD7CA030C07C426583F51E1682B178D5C91263C980E5278A0B1FD07089DE8806A7C60052019003EF5640302F15024C0CF01BF09801529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 34 then
    0xC4BBB019CB97397C9A94762DD7B14E474413DD870930C0EAE26588821E16B1B178D7AA1263DC40E528430B1FD75089DEC906A7C8405201A403EF56E0302F1A024C0D101BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 35 then
    0xC4BEAC79CBB84F7C9C00562DE7254E47EAA3DD8DF330C133B2658B721E16CFC178D8D61263E7D0E528B10B1FDB6089DEED06A7C9805201AE03EF5730302F1C024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 36 then
    0xC4C0BDD9CBCF0D7C9CF7962DF18E4E485943DD928030C162B2658D531E16E28178D98F1263EEB0E528F20B1FDDA089DF0106A7CA205201B303EF5750302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 37 then
    0xC4C229B9CBDE817C9D9E262DF8784E48A213DD957030C180C2658E7F1E16EE1178D9FD1263F2C0E529160B1FDEE089DF0B06A7CA705201B503EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 38 then
    0xC4C320F9CBE8EA7C9E0CC62DFD054E48D113DD975130C19382658F381E16F4F178DA3E1263F500E5292A0B1FDF8089DF1006A7CA905201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 39 then
    0xC4C3C789CBEFD47C9E55962DFFF54E48EF23DD987D30C19F12658FA61E16F90178DA621263F640E529340B1FDFD089DF1206A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 40 then
    0xC4C43629CBF4617C9E84962E01D64E4901E3DD993630C1A5F2658FE71E16FB4178DA761263F6E0E529390B1FDFF089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 41 then
    0xC4C47EF9CBF7517C9EA2A62E03024E490D73DD99A430C1AA0265900B1E16FC8178DA801263F730E5293B0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 42 then
    0xC4C4ADF9CBF9327C9EB5662E03BB4E491453DD99E530C1AC4265901F1E16FD2178DA851263F750E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 43 then
    0xC4C4CC09CBFA5E7C9EC0F62E04294E491863DD9A0930C1AD826590291E16FD7178DA871263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 44 then
    0xC4C4DEC9CBFB177C9EC7D62E046A4E491AA3DD9A1D30C1AE2265902E1E16FD9178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 45 then
    0xC4C4EA59CBFB857C9ECBE62E048E4E491BE3DD9A2730C1AE726590301E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 46 then
    0xC4C4F139CBFBC67C9ECE262E04A24E491C83DD9A2C30C1AE926590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 47 then
    0xC4C4F549CBFBEA7C9ECF662E04AC4E491CD3DD9A2E30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 48 then
    0xC4C4F789CBFBFE7C9ED0062E04B14E491CF3DD9A2F30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 49 then
    0xC4C4F8C9CBFC087C9ED0562E04B34E491D03DD9A2F30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 50 then
    0xC4C4F969CBFC0D7C9ED0762E04B44E491D03DD9A2F30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 51 then
    0xC4C4F9B9CBFC0F7C9ED0862E04B44E491D03DD9A2F30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 52 then
    0xC4C4F9D9CBFC107C9ED0862E04B44E491D03DD9A2F30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  bif Nat.beq n 53 then
    0xC4C4F9E9CBFC107C9ED0862E04B44E491D03DD9A2F30C1AEA26590311E16FDA178DA881263F760E5293C0B1FE00089DF1306A7CAA05201B603EF5760302F1D024C0D201BF09901529B200FF8B100C017E008FD48006B396004F97F003ACC8002B3BF001F9E8001701B0010A36000BF7200088BA000610A00044520002FC6000211600016BE0000F740000A6900006EA000048D00002F000001E1000012C00000B9000006E000004100000240000014000000A000000500000020000001 else
  0

def deltaData (n : ℕ) : ℕ :=
  bif Nat.beq n 1 then
    0x1FE50FF6B7FCDBFEF5FFAAFFE57FF83FFDDFFF8FFFE8000400020000FFC47FEA3FF89FFD4FFF27FFB3FFE9FFF8FFFE7FFFC000200010000 else
  bif Nat.beq n 2 then
    0x3F85DFD76FF2A7FBCBFEB1FF9EFFE47FF9BFFEDFFFF0000800040001FD98FF287FB5BFE6DFF7AFFD57FF2BFFC1FFF0FFFD7FFFC00020000FFAC7FE23FF51FFC4FFEA7FF93FFD9FFF4FFFC7FFFC000200010000 else
  bif Nat.beq n 3 then
    0x7E8A3F86DFD9AFF447FC8BFF09FFC4FFF57FFF400060001000080003F4D5FC2EFEBB7F953FDE5FF58FFD07FF3BFFDDFFFD0001800040001FCA0FECC7F943FDADFF36FFBD7FEABFF99FFE6FFFB7FFFC00020000FF907FD63FF11FFA8FFE27FF53FFC9FFECFFFB7FFFC000600010000 else
  bif Nat.beq n 4 then
    0xFC597ED93FA51FE56FF8C7FE5BFFC200030004800140002000100007DCB3F451FC36FECE7FA43FE69FFA0FFF28000C00120005000080003EFD5FA6AFE177F5DBFCADFEFAFFB47FEE3FFD2000100038000C0001FB50FE507F663FCA1FED6FF9C7FE0BFF71FFDEFFFB8000400060000FF667FC83FEB1FF88FFD47FF13FFADFFECFFFC8000C000A00010000 else
  bif Nat.beq n 5 then
    0x1F7F2FD937F53BFD71FF9500008008C003E000B00028000400020000FA647E33BF73DFD88FF6A7FE7C000A0023000F8002C000A000100007CBC3EE6DFA42FE357F7C3FDF9FFA6FFFF8007400320009000180003E90DF7ECFD3A7F11BFB45FE98FFA57FEEBFFF200110008800140001F992FDA87F28BFB45FE66FF7D7FDA3FF69FFE6FFFF8001C000A0000FF367FB33FE41FF5AFFC97FEF3FFC1FFF7000180014000A00010000 else
  bif Nat.beq n 6 then
    0x3F379FD4CFFAA801240112007500228006C000E00050000800040001F510FD1A7F61BFEE200530046801D4008A001B00038001400020000F80B7D993F591FDB4FFB6800FC00F60065001D80054000A000300007B61BE7B5F878FDE37F80BFECA0019002B8013C005A000D000080003E03DF4FEFC4E7ED6BFA9DFEACFFC17FFEC00520029000D8000BFFFDF766FCE77EEBBFA3DFE34FF7F7FE13FFA9FFFD000580024000A0000FEF87FA2BFDFDFF66FFD47FF73FFEE000100018000C000A00010000 else
  bif Nat.beq n 7 then
    0x8033C041E020700C38039C00EE002700078001C000A0001000080003FB7E0109011580844031600E7003B8009C001E00070002800040001F78EFEDA8033403CA01DD00AF8032C00C6001D00048001400060000F7BF7E063FAE2004700B680614024A00A500238003C0002000100007A90BE675F970FEB67FED4016E00F50063801CC0055FFFEFFFC7FFFBD98DF384FC3D7EF93FC59FF8100128015C009E002F00097FFEBFFF5F5E2FC957EE83FAC9FE98FFAB7FF0BFFE6000500048001C000A0000FF067FB23FE99FF9AFFE87FF9BFFF1FFFCFFFF8000C000A00010000 else
  bif Nat.beq n 8 then
    0x1032D810DC04D6013F0045800D4002E0011000380014000200010000821F40CEE04410137804FC01160035000B80044000E0005000080004108E07B502F180F4404460109003580084001A000B00028000C000203ED036081A540A26034300DF80304007A0004FFFF8000C00020000FD098050408A204B901E9809D40286006F00067FFA3FFE1FFFAFFFF7BFBBF2B5FECD00C28092C04220161005B800CBFFE1FFDCFFF67FFF3DD1DF638FD947F8A3FF72005B003E8014C005E000F00017FFC3FFEDF6B6FD1A7F24BFC29FEFCFFC17FF1BFFD9FFFD00028001C000A0000FF3C7FC23FEC5FF9EFFE57FF8BFFE5FFF8FFFF8000C000A00010000 else
  bif Nat.beq n 9 then
    0x205050148804D4013E004500168007C002200070002800040002000104A98143C052A0135004F80114005A001F00088001C000A00010000837C41076044F01068037C00CA0025000C800540016000500018000425720C1B037180D5C02AE0067000A7FFDBFFFA00070001800040002143307878265C0A3E022900437FF7BFF81FFC6FFF17FFE3FFF5FFFF0646831CC1376063F01988043BFFDDFF86FFC57FEB3FFADFFF4FFFE7F6940562043701E280A540282004CFFE27FE73FF49FFC0FFF27FFF3E965FA78FEDA7FCE3FFC2000300017FFDBFFDDFFF2FFFA7FFA3FFE5F800FD747F36BFC3DFEECFFB77FEE3FFC5FFF900028001C000A0000FF3A7FBCBFEADFF96FFE37FF7BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 10 then
    0x40462014D0066801F400A2003D000F80044000E000500008000400020437011A80534019A007D0028800F4003E001100038001400020001032880BCC02BA00BB00398010C00620029000A8002C000A000300008265C07FE013F001A7FFCBFFE5FFF3000180034000E00030000800041C7A05A3009B7FD23FDC5FF12FFB47FE7BFFA9FFF2FFFC7FFEBFFFE12DB04448078BFD7DFDB6FEF27F9C3FE19FF6CFFDD7FF9BFFE9FFFD08658252406E1FF86FEE67F593FBA9FE70FF897FDF3FF95FFF2FFFE80AF4051E0116FFE57FB23FCE9FE7CFF697FCBBFF01FFB2FFF17FFF3EC29FA16FE437F76BFD75FF24FFBB7FE83FF8DFFDEFFF57FF83FFDDF7CCFD587F2A3FBFDFED8FFB17FEC3FFBDFFF900028001C000A0000FF2E7FBB3FEA5FF96FFE17FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 11 then
    0x8079402C200DF004E801A4007A001F00088001C000A0001000080004053E01E500B08037C013A0069001E8007C00220007000280004000201B500A18040C019600850031801240052001500058001400060000FF8F7FC13FECDFFC8FFFD800140026001B00068001C0006000100007E9BBF535FBE4FEA57F9A3FE31FF7AFFE07FFB3FFE5FFF8FFFD7FFFBE991F4C0FB617E543F731FD5CFF3C7FC8BFF1DFFD2FFF37FFD3FFF9F2D6F8707CA03EAD9F898FD967F49BFCD1FF26FFCD7FF83FFE5FFFCFAD87CC3BE695F532FBE17E953F8DDFDF2FF737FDDBFF91FFF4FFFE7D3B3ECD5F7F4FCAF7EB83F865FD6EFF2F7FC33FEE1FFACFFEF7FFF3E4D1F722FD257F153FB51FE7EFF867FDBBFF51FFCEFFF07FF63FFD5F786FD457F25BFBE5FED0FFAD7FEB3FFBDFFF900028001C000A0000FF2E7FBB3FEA5FF92FFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 12 then
    0x1013280664021E00BD0034800F4003E001100038001400020001000080D7C04CA01990087802F400D2003D000F80044000E000500008000404AA01F900BF8040C016A00830024800A4002A000B00028000C0001FE52FFBE8002C007A0033001A800CC0036000D00038000C00020000FAAD7E5FBF879FDE0FF6D7FD43FF59FFE0FFF67FFCBFFF1FFFAFFFF79ADBDE81F554FCC67F0B3FBA1FEB4FFAA7FEBBFFA5FFE6FFFA7FFF3AB55E276F6497CEBBF125FBAEFECC7FA8BFEA9FFB8FFF07FFCBFFF9CB6CECED79633DDB9F568FCE77F233FC71FF12FFCE7FF8BFFE9FFFCE961775E3CE55EEF6FA8E7E58BF875FDEAFF757FDD3FF91FFF4FFFE78F3BD69DF0DEFAAE7E293F66DFCFEFF1E7FBDBFEC9FFA0FFED7FFF3DDADF4A2FC487EC6BF9C5FDFCFF647FD13FF1DFFBEFFEB7FF43FFCDF776FD417F23BFBD5FEC8FFAB7FEB3FFBDFFF900028001C000A0000FF2E7FBB3FE9DFF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 13 then
    0x202B700EC804DC017A0069001E8007C0022000700028000400020001020F80ADC03B20137005E801A4007A001F00088001C000A0001000080ECC056A01D100A180374010600490014800540016000500018000400D600C9005F8023C00E6005D00198006C001A00070001800040001F822FDBB7F5EBFD25FF2CFFC97FF53FFC1FFECFFF97FFE3FFF5FFFEF4747C71BEE89FAC8FE707F89BFDEDFF7CFFD77FF4BFFCDFFF4FFFE750ABC825EEBEFABF7E743F8C1FDECFF707FDEBFF71FFE0FFF97FFF37E45D65CF3037C14BED7DFAD0FE947F9FBFE91FFBEFFF17FFD3FFF9B536E76C78433DA59F514FCE17F293FC85FF1EFFD07FF9BFFE9FFFCDFFC750F3C645EDC2FA727E603F881FDEAFF6F7FDB3FF89FFF4FFFE76443C8F9ED0EF9957DE93F56DFCCEFF0A7FB7BFE9DFF94FFEB7FFF3D7F5F2A0FB8A7E893F879FDA0FF467FC7BFEE9FFAEFFE67FF23FFC5F772FD3D7F21BFBC5FEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2E7FBA3FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 14 then
    0x4060E0209009B802F400D2003D000F80044000E00050000800040002048D018380824026E00BD0034800F4003E001100038001400020001024F80C8C04420173006E8020C00920029000A8002C000A000300008085C035A012D006F8028C00BA0033000D80034000E0003000080003F5CDFD14FF2E7FC03FEFDFFC2FFEA7FF83FFD9FFF2FFFC7FFEBFFFDED86FA417E383F759FD52FF3C7FC9BFEF9FFAEFFE97FF9BFFE9FFFCED5C7A21BE2EDF71CFD597F343FC75FF0EFFBD7FEE3FFC1FFF2FFFE719E3B819E9DEF9617E0F3F739FD8AFF627FDCBFF7DFFE2FFFA7FFF36E61D2B2F24F7BF13ED65FADCFEA47FA4BFEB5FFC6FFF37FFD3FFF9B1E4E78478773DC15F580FCFF7F2B3FC95FF1CFFD07FF9BFFE9FFFCDD587492BC5A5EDCAFA787E58BF83DFDC4FF647FD83FF81FFF4FFFE7488BC0F1EA94F8FA7DBD3F4C5FC88FEF37FAE3FE71FF88FFE97FFF3D301F0CCFAEE7E53BF781FD4CFF2A7FBE3FEB5FF9EFFE17FF03FFBDF76AFD397F1FBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2C7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 15 then
    0x80CFC04120137005E801A4007A001F00088001C000A000100008000409DA033F0104804DC017A0069001E8007C002200070002800040002052901C18096402E600DD00418012400520015000580014000600010199808DC031A01170051801740066001B00068001C0006000100007F373FC5DFEE6FFB17FEDBFF85FFD4FFF07FFB3FFE5FFF8FFFD7FFFBE19DF676FCFE7F0EBFB69FEB0FF937FDF3FF5DFFD2FFF37FFD3FFF9E04CF5E57CDB3F06DFB3EFE977F9C3FE1DFF7AFFDC7FF83FFE5FFFCE76378513D9FDF498FCA07F06BFBC1FEF6FFB97FEFBFFC5FFF4FFFE70603B2ADE8C2F9287E11BF771FDB4FF6F7FE23FF8DFFE6FFFA7FFF37261D48CF2E37C24BEE31FB20FEB27FA93FEC1FFCAFFF37FFD3FFF9B4C8E85978B2BDC75F57CFCEB7F25BFC71FF14FFCE7FF9BFFE9FFFCDC6C74683C4A9ED64FA3C7E403F7A1FD96FF577FD53FF79FFF4FFFE73583BAC5E8F2F8787D993F3D9FC38FED37FA4BFE45FF7CFFE77FFF3CE6DEF42FA647E29BF699FCFCFF0E7FB4BFE81FF8EFFDC7FEE3FFB5F762FD357F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 16 then
    0x1019F80824026E00BD0034800F4003E0011000380014000200010000814B4067E0209009B802F400D2003D000F80044000E00050000800040B3203C3012C805CC01BA00830024800A4002A000B00028000C000203D9015380734022E00A3002E800CC0036000D00038000C00020000FF177FB53FEB1FFA2FFDB7FF0BFFA9FFE0FFF67FFCBFFF1FFFAFFFF7CCABEF95FAA6FE567F7D3FD61FF26FFBE7FEBBFFA5FFE6FFFA7FFF3C851EE28FA5F7E37BF759FD6CFF387FC3BFEF5FFB8FFF07FFCBFFF9D516F27E7BCF3EBA9F9DAFE407F86BFDEDFF72FFDF7FF8BFFE9FFFCE51B77B7BD821F44CFCAD7F103FC21FF14FFC47FF1BFFCDFFF4FFFE70DABB61DE9E8F9997E323F821FDDAFF7C7FE4BFF95FFE6FFFA7FFF37829D5E2F3387C30BEE55FB1EFEB37FA83FEC1FFCAFFF37FFD3FFF9B4FEE83B7887BDB55F4FEFCC67F1A3FC45FF08FFCC7FF9BFFE9FFFCDB647405BC25DEC60F9DD7E1D3F6F5FD64FF4A7FD23FF71FFF4FFFE72573B62DE76EF8027D69BF2D1FBD2FEB37F9B3FE19FF70FFE57FFF3CA81EDE0F9F37E01BF5B9FCACFEF27FAB3FE4DFF7EFFD77FEC3FFADF75AFD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 17 then
    0x1029680CFC04120137005E801A4007A001F00088001C000A00010000817840786025900B980374010600490014800540016000500018000408B202EF00E68045C0146005D00198006C001A00070001800040001FEF0FFAB7FE83FF45FFB6FFE17FF53FFC1FFECFFF97FFE3FFF5FFFEFA5B7E243F651FCF4FEFA7FAC3FE4DFF7CFFD77FF4BFFCDFFF4FFFE79BBBDF65F582FCAE7EFCBFAD9FE70FF877FDEBFF71FFE0FFF97FFF3B2FDE7A2F8587DA2BF4A1FCC2FF0D7FBDBFEE5FFBEFFF17FFD3FFF9D0FCF16E7B9D3EB31F9FEFE567F93BFE29FF88FFE37FF9BFFE9FFFCE6267830BDACDF54AFCF87F28BFC7DFF32FFC97FF2BFFCDFFF4FFFE71863B8F1EAC6F9CD7E413F84DFDEAFF7E7FE5BFF95FFE6FFFA7FFF377B9D57CF2F87C1B3EDD9FB00FEAA7FA63FEB9FFCAFFF37FFD3FFF9B2E8E74B7831BD959F468FC977F0DBFC11FEFCFFCA7FF9BFFE9FFFCD9DE73763BECDEB18F9677DF83F641FD32FF3D7FCF3FF69FFF4FFFE71873B1B1E5FAF76F7D35BF195FB6CFE937F91BFDEDFF64FFE37FFF3C6EDECB4F9867DDABF4D9FC5CFED67FA1BFE19FF6EFFD27FEA3FFA5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 18 then
    0x102F080F0C04B20173006E8020C00920029000A8002C000A00030000812A405DE01CD008B8028C00BA0033000D80034000E0003000080003FF05FFA6FFD07FE8BFF6DFFC2FFEA7FF83FFD9FFF2FFFC7FFEBFFFDF598FC917EDE3F9E9FDF4FF587FC9BFEF9FFAEFFE97FF9BFFE9FFFCF4587C24BEC21F9AAFDF97F5B3FCE1FF0EFFBD7FEE3FFC1FFF2FFFE77233D29DF182FB887EA6BF985FE1AFF7B7FDCBFF7DFFE2FFFA7FFF3AB55E5A8F7FC7D963F4F5FCF2FF277FC53FF11FFC6FFF37FFD3FFF9D362F2787BF9BED55FA9EFE8B7FA03FE65FF92FFE57FF9BFFE9FFFCE7A978A2BDD01F5DCFD227F31BFCADFF3AFFCB7FF2BFFCDFFF4FFFE7194BB91DEAB0F9C87E3DBF849FDE6FF7E7FE5BFF95FFE6FFFA7FFF373D1D404F2837BF5BED35FAD2FE9F7FA33FEB1FFCAFFF37FFD3FFF9AF62E61177C2BD735F3BEFC667F003FBDDFEF0FFC87FF9BFFE9FFFCD7FC72BCBBAA5E99EF8ED7DD23F58DFD00FF307FCC3FF61FFF4FFFE70B6BAD45E440F6D17CFA3F059FB06FE737F883FDC1FF58FFE17FFF3C3CDEB90F91B7DB3BF3F9FC0CFEBA7F983FDE5FF5EFFCD7FE83FF9DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 19 then
    0x1025480BBC039A01170051801740066001B00068001C0006000100007FF6BFF4DFFA0FFD17FEDBFF85FFD4FFF07FFB3FFE5FFF8FFFD7FFFBEC75F97AFDBC7F3D3FBE9FEB0FF937FDF3FF5DFFD2FFF37FFD3FFF9E9ACF8987D99BF355FBF2FEB67F9C3FE1DFF7AFFDC7FF83FFE5FFFCEF387A8F3E431F762FD4D7F30BFC35FEF6FFB97FEFBFFC5FFF4FFFE7637BCEC9F0D4FB727EB23F9E5FE4EFF8A7FE23FF8DFFE6FFFA7FFF3B081E7D8F8BF7DDD3F645FD60FF407FCCBFF25FFCAFFF37FFD3FFF9D6CAF37A7C4ABEEA9FB00FEA17FA73FE75FF96FFE57FF9BFFE9FFFCE82078C5BDD75F602FD297F34BFCB5FF3EFFCB7FF2BFFCDFFF4FFFE7150BB799EA44F9A57E363F825FDDEFF7C7FE5BFF95FFE6FFFA7FFF36E31D23CF1F37BCC3EC71FAA0FE927FA03FEA9FFCAFFF37FFD3FFF9AB4CE4A5774EBD4E9F310FC337EF2BFBA9FEE4FFC67FF9BFFE9FFFCD5BC71EE3B611E81CF8717DAC3F4D9FCCEFF237FC93FF59FFF4FFFE6FE63A835E26CF6227CBEBEF1DFAA0FE537F7EBFD95FF4CFFDF7FFF3C0BDEA70F8B07D8CBF319FBBCFE9E7F8EBFDB1FF4EFFC87FE63FF95F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 20 then
    0xFFED7FE9BFF41FFA2FFDB7FF0BFFA9FFE0FFF67FFCBFFF1FFFAFFFF7DA6BF2F5FB78FE7A7F7D3FD61FF26FFBE7FEBBFFA5FFE6FFFA7FFF3D4B5F18EFB337E6ABF7E5FD6CFF387FC3BFEF5FFB8FFF07FFCBFFF9DF7AF5717C9CBEEC5FA9AFE617F86BFDEDFF72FFDF7FF8BFFE9FFFCED697A173E2E1F73AFD647F3CBFC9DFF14FFC47FF1BFFCDFFF4FFFE76E43D351F264FC047EDD3FAC1FE80FF997FE4BFF95FFE6FFFA7FFF3B7C9EA06F96D7E0B3F719FD90FF4E7FCEBFF2DFFCAFFF37FFD3FFF9D832F3E87C653EF2DFB1CFEAB7FA93FE7DFF96FFE57FF9BFFE9FFFCE7FE78B7BDD45F5F0FD287F33BFCB5FF3EFFCB7FF2BFFCDFFF4FFFE70E43B595E9A6F97C7E2ABF7F9FDD2FF7A7FE5BFF95FFE6FFFA7FFF36801D042F15B7B9EBEBA5FA6AFE857F9D3FEA1FFCAFFF37FFD3FFF9A6CEE32F76D5BD295F25EFC007EE53FB75FED8FFC47FF9BFFE9FFFCD34E71113B16DE696F7F57D863F425FC9CFF167FC63FF51FFF4FFFE6EFE3A2E9E072F5737C833EDE1FA3AFE337F753FD69FF40FFDD7FFF3BDB5E950F8457D65BF239FB6CFE827F853FD7DFF3EFFC37FE43FF8DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 21 then
    0xFB4D7E5EBF6F1FCF4FEFA7FAC3FE4DFF7CFFD77FF4BFFCDFFF4FFFE7AB03E31DF666FCD57EFCBFAD9FE70FF877FDEBFF71FFE0FFF97FFF3C061EB44F9397DD8BF535FCC2FF0D7FBDBFEE5FFBEFFF17FFD3FFF9DBE6F4847C73BEE75FAC8FE797F93BFE29FF88FFE37FF9BFFE9FFFCEECC7AAABE611F862FDBA7F583FD01FF32FFC97FF2BFFCDFFF4FFFE77D7BD7DDF3CEFC647EF8BFB21FE9CFF9D7FE5BFF95FFE6FFFA7FFF3BB39EB12F9B07E1F3F761FDA8FF527FCFBFF2DFFCAFFF37FFD3FFF9D87CF3F67C6C3EF41FB28FEAD7FAA3FE7DFF96FFE57FF9BFFE9FFFCE793789ABDCB9F5D2FD1F7F31BFCADFF3EFFCB7FF2BFFCDFFF4FFFE7069BB335E8FCF94B7E1E3F7C5FDC6FF787FE5BFF95FFE6FFFA7FFF3616DCE38F0BB7B703EAD1FA34FE787F9A3FE99FFCAFFF37FFD3FFF9A23CE1AF765BBD039F1ACFBCD7ED7BFB41FECCFFC27FF9BFFE9FFFCD0C170323ACC1E510F7797D603F371FC6AFF097FC33FF49FFF4FFFE6E0DB9D49DE78F4C47C47BECA5F9D4FE137F6BBFD3DFF34FFDB7FFF3BAADE830F7DA7D3EBF159FB1CFE667F7BBFD49FF2EFFBE7FE23FF85F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 22 then
    0xF5607C63BECCDF9AAFDF97F5B3FCE1FF0EFFBD7FEE3FFC1FFF2FFFE7826BD689F272FBB17EA6BF985FE1AFF7B7FDCBFF7DFFE2FFFA7FFF3B945E96EF8E77DCEBF591FCF2FF277FC53FF11FFC6FFF37FFD3FFF9DEB6F5AF7CDABF0C5FB74FEB07FA03FE65FF92FFE57FF9BFFE9FFFCF0BF7B3FBE8F5F926FDF17F643FD39FF3AFFCB7FF2BFFCDFFF4FFFE7851BDA2DF462FC907F02BFB51FEA4FF9F7FE5BFF95FFE6FFFA7FFF3BC75EB62F9CC7E253F789FDB0FF547FCFBFF2DFFCAFFF37FFD3FFF9D838F3E87C67BEF3DFB24FEAD7FAA3FE7DFF96FFE57FF9BFFE9FFFCE70E78733DC15F5A4FD147F2EBFCA5FF3EFFCB7FF2BFFCDFFF4FFFE6FE3BB0BDE842F9187E10BF791FDBAFF767FE5BFF95FFE6FFFA7FFF35AB9CC1EF0197B40BE9FDF9FEFE6B7F973FE91FFCAFFF37FFD3FFF99D96E02D75E0BCDDDF0FAFB9A7ECA3FB0DFEC0FFC07FF9BFFE9FFFCCE306F523A815E38AF6FD7D3A3F2BDFC38FEFC7FC03FF41FFF4FFFE6D11B97A9DC7EF4157C0C3EB69F96EFDF37F623FD11FF28FFD97FFF3B7A5E710F76F7D17BF079FACCFE4A7F723FD15FF1EFFB97FE03FF7DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 23 then
    0xF04D7AD13E4E5F762FD4D7F30BFC35FEF6FFB97FEFBFFC5FFF4FFFE77443D2DDF1CEFB9D7EB23F9E5FE4EFF8A7FE23FF8DFFE6FFFA7FFF3BEF5EBC8F9B57E18BF6E9FD60FF407FCCBFF25FFCAFFF37FFD3FFF9E2AAF6DD7D383F24DFBE2FEC87FA73FE75FF96FFE57FF9BFFE9FFFCF1C17B8D3EA2DF982FE057F6A3FD49FF3EFFCB7FF2BFFCDFFF4FFFE78863DB05F4A8FCA07F08BFB61FEA8FF9F7FE5BFF95FFE6FFFA7FFF3BC9DEB7AF9D17E283F791FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D7C4F3C57C603EF19FB1CFEAB7FAA3FE7DFF96FFE57FF9BFFE9FFFCE6747848BDB51F572FD077F2BBFC9DFF3EFFCB7FF2BFFCDFFF4FFFE6F5ABAE25E784F8E37E033F75DFDAEFF747FE5BFF95FFE6FFFA7FFF353E5CA00EF757B113E929F9C8FE5E7F943FE89FFCAFFF37FFD3FFF998ECDEA97565BCB81F048FB677EBCBFAD9FEB4FFBE7FF9BFFE9FFFCCB9D6E723A369E204F6817D143F209FC06FEEF7FBD3FF39FFF4FFFE6C15B9209DA84F3667BD0BEA2DF908FDD37F58BFCE5FF1CFFD77FFF3B49DE5F0F7047CF0BEF99FA7CFE2E7F68BFCE1FF0EFFB47FDE3FF75F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 24 then
    0xEE887A5BBE39DF73AFD647F3CBFC9DFF14FFC47FF1BFFCDFFF4FFFE77FB3D791F36AFC317EDD3FAC1FE80FF997FE4BFF95FFE6FFFA7FFF3C6EDEE28FA707E49BF7C5FD90FF4E7FCEBFF2DFFCAFFF37FFD3FFF9E4BCF77C7D603F305FC0AFED47FA93FE7DFF96FFE57FF9BFFE9FFFCF2387BABBEAC9F9A6FE117F6C3FD51FF3EFFCB7FF2BFFCDFFF4FFFE78983DB6DF4C0FCAA7F0ABFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3BC65EB68F9D07E273F791FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D726F39C7C54BEEEDFB10FEA97FAA3FE7DFF96FFE57FF9BFFE9FFFCE5D4781A3DA85F53CFCFA7F28BFC95FF3EFFCB7FF2BFFCDFFF4FFFE6ECDBAB85E6C2F8AE7DF5BF729FDA2FF727FE5BFF95FFE6FFFA7FFF34D09C7DEEED17AE1BE855F992FE517F913FE81FFCAFFF37FFD3FFF9943EDD2574EABC925EF96FB347EAF3FAA5FEA8FFBC7FF9BFFE9FFFCC90A6D9239EBDE07EF6057CEE3F155FBD4FEE27FBA3FF31FFF4FFFE6B19B8C69D88AF2B77B953E8F1F8A2FDB37F4F3FCB9FF10FFD57FFF3B195E4D0F6997CC9BEEB9FA2CFE127F5F3FCADFEFEFFAF7FDC3FF6DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 25 then
    0xEFF67AF23E6D5F862FDBA7F583FD01FF32FFC97FF2BFFCDFFF4FFFE78FB3DC51F4E0FC937EF8BFB21FE9CFF9D7FE5BFF95FFE6FFFA7FFF3CB21EF6AFAC07E60BF815FDA8FF527FCFBFF2DFFCAFFF37FFD3FFF9E5B8F7BD7D74BF34DFC22FED87FAA3FE7DFF96FFE57FF9BFFE9FFFCF26A7BBC3EB09F9BEFE157F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE789E3DB81F4CCFCAC7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3BBD9EB4AF9C77E253F789FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D67CF36B7C483EEB9FB04FEA77FAA3FE7DFF96FFE57FF9BFFE9FFFCE52C77EABD9B1F506FCED7F25BFC8DFF3EFFCB7FF2BFFCDFFF4FFFE6E3FBA8DDE600F8797DE83F6F5FD96FF707FE5BFF95FFE6FFFA7FFF34625C5BCEE2D7AB23E781F95CFE447F8E3FE79FFCAFFF37FFD3FFF98F90DBA1746FBC6C9EEE4FB017EA1BFA71FE9CFFBA7FF9BFFE9FFFCC6776CB239A11DEF8F5897CC83F0A1FBA2FED57FB73FF29FFF4FFFE6A1DB86C9D690F2087B59BE7B5F83CFD937F45BFC8DFF04FFD37FFF3AE8DE3B0F62E7CA2BEDD9F9DCFDF67F55BFC79FEEEFFAA7FDA3FF65F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 26 then
    0xF1F67B8A3E9C1F926FDF17F643FD39FF3AFFCB7FF2BFFCDFFF4FFFE7982BDED5F580FCC17F02BFB51FEA4FF9F7FE5BFF95FFE6FFFA7FFF3CD29EFF0FAE97E69BF845FDB0FF547FCFBFF2DFFCAFFF37FFD3FFF9E62AF7E27D7DBF37DFC2AFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2847BC23EB31F9C6FE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7899BDB7DF4C8FCAC7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3BB35EB1CF9BC7E223F781FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D5C2F3387C3ABEE85FAF8FEA57FAA3FE7DFF96FFE57FF9BFFE9FFFCE48277BA3D8DDF4D0FCE07F22BFC85FF3EFFCB7FF2BFFCDFFF4FFFE6DB0BA635E53EF8447DDABF6C1FD8AFF6E7FE5BFF95FFE6FFFA7FFF33F41C39AED897A82BE6ADF926FE377F8B3FE71FFCAFFF37FFD3FFF98AE2DA1D73F4BC46DEE32FACE7E943FA3DFE90FFB87FF9BFFE9FFFCC3E46BD239565DD72F50D7CA23EFEDFB70FEC87FB43FF21FFF4FFFE6921B8129D496F1597B1E3E679F7D6FD737F3C3FC61FEF8FFD17FFF3AB85E290F5C37C7BBECF9F98CFDDA7F4C3FC45FEDEFFA57FD83FF5DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 27 then
    0xF3057BDABEB01F982FE057F6A3FD49FF3EFFCB7FF2BFFCDFFF4FFFE79C4BDFE1F5D2FCD37F08BFB61FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CE1DF03EFAFB7E6FBF855FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E66CF7F27D83BF38DFC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2897BC53EB39F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE78923DB59F4C0FCAA7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3BA71EAEAF9AF7E1F3F779FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D504F3037C2D3EE51FAECFEA37FAA3FE7DFF96FFE57FF9BFFE9FFFCE3D67789BD809F49AFCD37F1FBFC7DFF3EFFCB7FF2BFFCDFFF4FFFE6D21BA38DE47CF80F7DCD3F68DFD7EFF6C7FE5BFF95FFE6FFFA7FFF3385DC178ECE57A533E5D9F8F0FE2A7F883FE69FFCAFFF37FFD3FFF98634D8997379BC211ED80FA9B7E86BFA09FE84FFB67FF9BFFE9FFFCC1516AF2390B9DBECF4917C7C3EF39FB3EFEBB7FB13FF19FFF4FFFE6825B7B89D29CF0AA7AE2BE53DF770FD537F32BFC35FEECFFCF7FFF3A87DE170F5587C54BEC19F93CFDBE7F42BFC11FECEFFA07FD63FF55F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 28 then
    0xF3897BFC3EBA5F9A6FE117F6C3FD51FF3EFFCB7FF2BFFCDFFF4FFFE79E43E07DF5F6FCDF7F0ABFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEB1F062FB077E71BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E684F7FC7D85BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2887BC43EB39F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7886BDB2DF4B4FCA87F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B9A5EAB4F9A27E1C3F771FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D442F2CE7C1FBEE1DFAE0FEA17FAA3FE7DFF96FFE57FF9BFFE9FFFCE32A77593D735F464FCC67F1CBFC75FF3EFFCB7FF2BFFCDFFF4FFFE6C92BA0E5E3BAF7DA7DBFBF659FD72FF6A7FE5BFF95FFE6FFFA7FFF33179BF56EC417A23BE505F8BAFE1D7F853FE61FFCAFFF37FFD3FFF98186D71572FEBBFB5ECCEFA687E793F9D5FE78FFB47FF9BFFE9FFFCBEBE6A1238C0DDA66F4157C563EE85FB0CFEAE7FAE3FF11FFF4FFFE6729B75E9D0A2EFFB7AA73E401F70AFD337F293FC09FEE0FFCD7FFF3A575E050F4ED7C2DBEB39F8ECFDA27F393FBDDFEBEFF9B7FD43FF4DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 29 then
    0xF3C87C0FBEBEDF9BEFE157F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE79F7BE0C5F60EFCE37F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEF1F07AFB0B7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E690F7FE7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF27F7BC23EB31F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE787A3DAF9F4A8FCA67F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B8D1EA7EF9957E193F769FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D380F2997C123EDE9FAD4FE9F7FAA3FE7DFF96FFE57FF9BFFE9FFFCE27E7728BD661F42EFCB97F19BFC6DFF3EFFCB7FF2BFFCDFFF4FFFE6C03B9E3DE2F8F7A57DB23F625FD66FF687FE5BFF95FFE6FFFA7FFF32A95BD34EB9D79F43E431F884FE107F823FE59FFCAFFF37FFD3FFF97CD8D5917283BBD59EC1CFA357E6BBF9A1FE6CFFB27FF9BFFE9FFFCBC2B693238761D8E0F3997C303EDD1FADAFEA17FAB3FF09FFF4FFFE662DB7049CEA8EF4C7A6BBE2C5F6A4FD137F1FBFBDDFED4FFCB7FFF3A26DDF30F4827C06BEA59F89CFD867F2FBFBA9FEAEFF967FD23FF45F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 30 then
    0xF3EF7C18BEC1DF9C6FE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A00BE0F5F616FCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF19F082FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E68CF7FE7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2747BBF3EB29F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE786CBDAC5F49CFCA47F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B7FDEA48F9887E163F761FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D2BEF2647C04BEDB5FAC8FE9D7FAA3FE7DFF96FFE57FF9BFFE9FFFCE1D276F83D58DF3F8FCAC7F16BFC65FF3EFFCB7FF2BFFCDFFF4FFFE6B74B9B95E236F7707DA4BF5F1FD5AFF667FE5BFF95FFE6FFFA7FFF323B1BB12EAF979C4BE35DF84EFE037F7F3FE51FFCAFFF37FFD3FFF9782AD40D7208BBAFDEB6AFA027E5E3F96DFE60FFB07FF9BFFE9FFFCB9986852382B5D75AF31D7C0A3ED1DFAA8FE947FA83FF01FFF4FFFE6531B6AA9CCAEEE9D7A303E189F63EFCF37F163FBB1FEC8FFC97FFF39F65DE10F4177BDFBE979F84CFD6A7F263FB75FE9EFF917FD03FF3DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 31 then
    0xF4017C1EBEC2DF9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A06BE105F61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF21F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E684F7FC7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2677BBC3EB21F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE785F3DA91F490FCA27F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B729EA12F97B7E133F759FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D1FCF22F7BF73ED81FABCFE9B7FAA3FE7DFF96FFE57FF9BFFE9FFFCE12676C7BD4B9F3C2FC9F7F13BFC5DFF3EFFCB7FF2BFFCDFFF4FFFE6AE5B98EDE174F73B7D973F5BDFD4EFF647FE5BFF95FFE6FFFA7FFF31CCDB8F0EA5579953E289F818FDF67F7C3FE49FFCAFFF37FFD3FFF9737CD289718DBB8A1EAB8F9CF7E50BF939FE54FFAE7FF9BFFE9FFFCB705677237E09D5D4F2A17BE43EC69FA76FE877FA53FEF9FFF4FFFE6435B6509CAB4EDEE79F4BE04DF5D8FCD37F0CBFB85FEBCFFC77FFF39C5DDCF0F3AC7BB8BE899F7FCFD4E7F1CBFB41FE8EFF8C7FCE3FF35F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 32 then
    0xF40D7C20BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A08BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF21F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E678F7FA7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF25A7BB93EB19F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7851BDA5DF484FCA07F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B655E9DCF96E7E103F751FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D13AF1FA7BE9BED4DFAB0FE997FAA3FE7DFF96FFE57FF9BFFE9FFFCE07A76973D3E5F38CFC927F10BFC55FF3EFFCB7FF2BFFCDFFF4FFFE6A56B9645E0B2F7067D89BF589FD42FF627FE5BFF95FFE6FFFA7FFF315E9B6CEE9B17965BE1B5F7E2FDE97F793FE41FFCAFFF37FFD3FFF96ECED1057112BB645EA06F99C7E433F905FE48FFAC7FF9BFFE9FFFCB47266923795DD44EF2257BBE3EBB5FA44FE7A7FA23FEF1FFF4FFFE6339B5F69C8BAED3F79B93DF11F572FCB37F033FB59FEB0FFC57FFF39955DBD0F3417B91BE7B9F7ACFD327F133FB0DFE7EFF877FCC3FF2DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 33 then
    0xF4117C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF19F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E66CF7F87D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF24D7BB63EB11F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE78443DA29F478FC9E7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B581E9A6F9617E0D3F749FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9D078F1C57BDC3ED19FAA4FE977FAA3FE7DFF96FFE57FF9BFFE9FFFCDFCE7666BD311F356FC857F0DBFC4DFF3EFFCB7FF2BFFCDFFF4FFFE69C7B939DDFF0F6D17D7C3F555FD36FF607FE5BFF95FFE6FFFA7FFF30F05B4ACE90D79363E0E1F7ACFDDC7F763FE39FFCAFFF37FFD3FFF96A20CF817097BB3E9E954F9697E35BF8D1FE3CFFAA7FF9BFFE9FFFCB1DF65B2374B1D2C8F1A97B983EB01FA12FE6D7F9F3FEE9FFF4FFFE623DB59C9C6C0EC90797DBDDD5F50CFC937EF9BFB2DFEA4FFC37FFF3964DDAB0F2D67B6ABE6D9F75CFD167F09BFAD9FE6EFF827FCA3FF25F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 34 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF11F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E660F7F67D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2407BB33EB09F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7836BD9F5F46CFC9C7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B4ADE970F9547E0A3F741FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CFB6F1907BCEBECE5FA98FE957FAA3FE7DFF96FFE57FF9BFFE9FFFCDF2276363D23DF320FC787F0ABFC45FF3EFFCB7FF2BFFCDFFF4FFFE6938B90F5DF2EF69C7D6EBF521FD2AFF5E7FE5BFF95FFE6FFFA7FFF30821B28AE8697906BE00DF776FDCF7F733FE31FFCAFFF37FFD3FFF96572CDFD701CBB18DE8A2F9367E283F89DFE30FFA87FF9BFFE9FFFCAF4C64D237005D142F12D7B723EA4DF9E0FE607F9C3FEE1FFF4FFFE6141B5429C4C6EBE179423DC99F4A6FC737EF03FB01FE98FFC17FFF39345D990F26B7B43BE5F9F70CFCFA7F003FAA5FE5EFF7D7FC83FF1DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 35 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF09F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E654F7F47D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2337BB03EB01F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE78293D9C1F460FC9A7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B3D9E93AF9477E073F739FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CEF4F15B7BC13ECB1FA8CFE937FAA3FE7DFF96FFE57FF9BFFE9FFFCDE767605BD169F2EAFC6B7F07BFC3DFF3EFFCB7FF2BFFCDFFF4FFFE68A9B8E4DDE6CF6677D613F4EDFD1EFF5C7FE5BFF95FFE6FFFA7FFF3013DB068E7C578D73DF39F740FDC27F703FE29FFCAFFF37FFD3FFF960C4CC796FA1BAF31E7F0F9037E1ABF869FE24FFA67FF9BFFE9FFFCACB963F236B59CFBCF0B17B4C3E999F9AEFE537F993FED9FFF4FFFE6045B4E89C2CCEB327906BDB5DF440FC537EE6BFAD5FE8CFFBF7FFF3903DD870F2007B1CBE519F6BCFCDE7EF6BFA71FE4EFF787FC63FF15F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 36 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CF01F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E648F7F27D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2267BAD3EAF9F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE781BBD98DF454FC987F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B305E904F93A7E043F731FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CE32F1267BB3BEC7DFA80FE917FAA3FE7DFF96FFE57FF9BFFE9FFFCDDCA75D53D095F2B4FC5E7F04BFC35FF3EFFCB7FF2BFFCDFFF4FFFE681AB8BA5DDAAF6327D53BF4B9FD12FF5A7FE5BFF95FFE6FFFA7FFF2FA59AE46E72178A7BDE65F70AFDB57F6D3FE21FFCAFFF37FFD3FFF95C16CAF56F26BACD5E73EF8D07E0D3F835FE18FFA47FF9BFFE9FFFCAA266312366ADCE36F0357B263E8E5F97CFE467F963FED1FFF4FFFE5F49B48E9C0D2EA8378CB3DA21F3DAFC337EDD3FAA9FE80FFBD7FFF38D35D750F1957AF5BE439F66CFCC27EED3FA3DFE3EFF737FC43FF0DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 37 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEF9F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E63CF7F07D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF2197BAA3EAF1F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE780E3D959F448FC967F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B231E8CEF92D7E013F729FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CD70F0F17BA63EC49FA74FE8F7FAA3FE7DFF96FFE57FF9BFFE9FFFCDD1E75A4BCFC1F27EFC517F01BFC2DFF3EFFCB7FF2BFFCDFFF4FFFE678BB88FDDCE8F5FD7D463F485FD06FF587FE5BFF95FFE6FFFA7FFF2F375AC24E67D78783DD91F6D4FDA87F6A3FE19FFCAFFF37FFD3FFF95768C9716EABBAA79E68CF89D7DFFBF801FE0CFFA27FF9BFFE9FFFCA793623236201CCB0EFB97B003E831F94AFE397F933FEC9FFF4FFFE5E4DB4349BED8E9D4788FBD8E5F374FC137ED3BFA7DFE74FFBB7FFF38A2DD630F12A7ACEBE359F61CFCA67EE3BFA09FE2EFF6E7FC23FF05F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 38 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEF1F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E630F7EE7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF20C7BA73EAE9F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7800BD925F43CFC947F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B15DE898F9207DFE3F721FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CCAEF0BC7B98BEC15FA68FE8D7FAA3FE7DFF96FFE57FF9BFFE9FFFCDC7275743CEEDF248FC447EFEBFC25FF3EFFCB7FF2BFFCDFFF4FFFE66FCB8655DC26F5C87D38BF451FCFAFF567FE5BFF95FFE6FFFA7FFF2EC91AA02E5D97848BDCBDF69EFD9B7F673FE11FFCAFFF37FFD3FFF952BAC7ED6E30BA81DE5DAF86A7DF23F7CDFE00FFA07FF9BFFE9FFFCA500615235D55CB2AEF3D7ADA3E77DF918FE2C7F903FEC1FFF4FFFE5D51B3DA9BCDEE92578543D7A9F30EFBF37ECA3FA51FE68FFB97FFF38725D510F0BF7AA7BE279F5CCFC8A7EDA3F9D5FE1EFF697FC03FEFDF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 39 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEE9F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E624F7EC7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1FF7BA43EAE1F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77F33D8F1F430FC927F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3B089E862F9137DFB3F719FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CBECF0877B8B3EBE1FA5CFE8B7FAA3FE7DFF96FFE57FF9BFFE9FFFCDBC67543BCE19F212FC377EFBBFC1DFF3EFFCB7FF2BFFCDFFF4FFFE666DB83ADDB64F5937D2B3F41DFCEEFF547FE5BFF95FFE6FFFA7FFF2E5ADA7E0E53578193DBE9F668FD8E7F643FE09FFCAFFF37FFD3FFF94E0CC6696DB5BA5C1E528F8377DE4BF799FDF4FF9E7FF9BFFE9FFFCA26D6072358A9C9A4EEC17AB43E6C9F8E6FE1F7F8D3FEB9FFF4FFFE5C55B3809BAE4E8767818BD66DF2A8FBD37EC0BFA25FE5CFFB77FFF3841DD3F0F0547A80BE199F57CFC6E7ED0BF9A1FE0EFF647FBE3FEF5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 40 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEE1F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E618F7EA7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1F27BA13EAD9F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77E5BD8BDF424FC907F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AFB5E82CF9067DF83F711FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CB2AF0527B7DBEBADFA50FE897FAA3FE7DFF96FFE57FF9BFFE9FFFCDB1A75133CD45F1DCFC2A7EF8BFC15FF3EFFCB7FF2BFFCDFFF4FFFE65DEB8105DAA2F55E7D1DBF3E9FCE2FF527FE5BFF95FFE6FFFA7FFF2DEC9A5BEE49177E9BDB15F632FD817F613FE01FFCAFFF37FFD3FFF9495EC4E56D3ABA365E476F8047DD73F765FDE8FF9C7FF9BFFE9FFFC9FDA5F92353FDC81EEE457A8E3E615F8B4FE127F8A3FEB1FFF4FFFE5B59B3269B8EAE7C777DD3D531F242FBB37EB73F9F9FE50FFB57FFF38115D2D0EFE97A59BE0B9F52CFC527EC73F96DFDFEFF5F7FBC3FEEDF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 41 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CED9F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E60CF7E87D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1E57B9E3EAD1F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77D83D889F418FC8E7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AEE1E7F6F8F97DF53F709FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9CA68F01D7B703EB79FA44FE877FAA3FE7DFF96FFE57FF9BFFE9FFFCDA6E74E2BCC71F1A6FC1D7EF5BFC0DFF3EFFCB7FF2BFFCDFFF4FFFE654FB7E5DD9E0F5297D103F3B5FCD6FF507FE5BFF95FFE6FFFA7FFF2D7E5A39CE3ED77BA3DA41F5FCFD747F5E3FDF9FFCAFFF37FFD3FFF944B0C3616CBFBA109E3C4F7D17DC9BF731FDDCFF9A7FF9BFFE9FFFC9D475EB234F51C698EDC97A683E561F882FE057F873FEA9FFF4FFFE5A5DB2CC9B6F0E71877A1BD3F5F1DCFB937EADBF9CDFE44FFB37FFF37E0DD1B0EF7E7A32BDFD9F4DCFC367EBDBF939FDEEFF5A7FBA3FEE5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 42 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CED1F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E600F7E67D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1D87B9B3EAC9F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77CABD855F40CFC8C7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AE0DE7C0F8EC7DF23F701FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C9A6EFE87B62BEB45FA38FE857FAA3FE7DFF96FFE57FF9BFFE9FFFCD9C274B23CB9DF170FC107EF2BFC05FF3EFFCB7FF2BFFCDFFF4FFFE64C0B7BB5D91EF4F47D02BF381FCCAFF4E7FE5BFF95FFE6FFFA7FFF2D101A17AE349778ABD96DF5C6FD677F5B3FDF1FFCAFFF37FFD3FFF94002C1DD6C44B9EADE312F79E7DBC3F6FDFDD0FF987FF9BFFE9FFFC9AB45DD234AA5C512ED4D7A423E4ADF850FDF87F843FEA1FFF4FFFE5961B2729B4F6E66977663D2B9F176FB737EA43F9A1FE38FFB17FFF37B05D090EF137A0BBDEF9F48CFC1A7EB43F905FDDEFF557FB83FEDDF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 43 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEC9F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5F4F7E47D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1CB7B983EAC1F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77BD3D821F400FC8A7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AD39E78AF8DF7DEF3F6F9FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C8E4EFB37B553EB11FA2CFE837FAA3FE7DFF96FFE57FF9BFFE9FFFCD9167481BCAC9F13AFC037EEFBFBFDFF3EFFCB7FF2BFFCDFFF4FFFE6431B790DD85CF4BF7CF53F34DFCBEFF4C7FE5BFF95FFE6FFFA7FFF2CA1D9F58E2A5775B3D899F590FD5A7F583FDE9FFCAFFF37FFD3FFF93B54C0596BC9B9C51E260F76B7DAEBF6C9FDC4FF967FF9BFFE9FFFC98215CF2345F9C38CECD17A1C3E3F9F81EFDEB7F813FE99FFF4FFFE5865B2189B2FCE5BA772ABD17DF110FB537E9ABF975FE2CFFAF7FFF377FDCF70EEA879E4BDE19F43CFBFE7EAABF8D1FDCEFF507FB63FED5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 44 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEC1F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5E8F7E27D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1BE7B953EAB9F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77AFBD7EDF3F4FC887F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AC65E754F8D27DEC3F6F1FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C822EF7E7B47BEADDFA20FE817FAA3FE7DFF96FFE57FF9BFFE9FFFCD86A74513C9F5F104FBF67EECBFBF5FF3EFFCB7FF2BFFCDFFF4FFFE63A2B7665D79AF48A7CE7BF319FCB2FF4A7FE5BFF95FFE6FFFA7FFF2C3399D36E201772BBD7C5F55AFD4D7F553FDE1FFCAFFF37FFD3FFF936A6BED56B4EB99F5E1AEF7387DA13F695FDB8FF947FF9BFFE9FFFC958E5C123414DC206EC5579F63E345F7ECFDDE7F7E3FE91FFF4FFFE5769B1BE9B102E50B76EF3D041F0AAFB337E913F949FE20FFAD7FFF374F5CE50EE3D79BDBDD39F3ECFBE27EA13F89DFDBEFF4B7FB43FECDF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 45 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEB9F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5DCF7E07D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1B17B923EAB1F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77A23D7B9F3E8FC867F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AB91E71EF8C57DE93F6E9FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C760EF497B3A3EAA9FA14FE7F7FAA3FE7DFF96FFE57FF9BFFE9FFFCD7BE7420BC921F0CEFBE97EE9BFBEDFF3EFFCB7FF2BFFCDFFF4FFFE6313B73BDD6D8F4557CDA3F2E5FCA6FF487FE5BFF95FFE6FFFA7FFF2BC559B14E15D76FC3D6F1F524FD407F523FDD9FFCAFFF37FFD3FFF931F8BD516AD3B9799E0FCF7057D93BF661FDACFF927FF9BFFE9FFFC92FB5B3233CA1C080EBD979D03E291F7BAFDD17F7B3FE89FFF4FFFE566DB1649AF08E45C76B3BCF05F044FB137E87BF91DFE14FFAB7FFF371EDCD30EDD27996BDC59F39CFBC67E97BF869FDAEFF467FB23FEC5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 46 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEB1F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5D0F7DE7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1A47B8F3EAA9F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7794BD785F3DCFC847F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3AABDE6E8F8B87DE63F6E1FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C69EEF147B2CBEA75FA08FE7D7FAA3FE7DFF96FFE57FF9BFFE9FFFCD71273F03C84DF098FBDC7EE6BFBE5FF3EFFCB7FF2BFFCDFFF4FFFE6284B7115D616F4207CCCBF2B1FC9AFF467FE5BFF95FFE6FFFA7FFF2B57198F2E0B976CCBD61DF4EEFD337F4F3FDD1FFCAFFF37FFD3FFF92D4ABBCD6A58B953DE04AF6D27D863F62DFDA0FF907FF9BFFE9FFFC90685A52337F5BEFAEB5D79AA3E1DDF788FDC47F783FE81FFF4FFFE5571B10A9AD0EE3AD76783CDC9EFDEFAF37E7E3F8F1FE08FFA97FFF36EE5CC10ED67796FBDB79F34CFBAA7E8E3F835FD9EFF417FB03FEBDF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 47 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEA9F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5C4F7DC7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1977B8C3EAA1F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77873D751F3D0FC827F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A9E9E6B2F8AB7DE33F6D9FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C5DCEEDF7B1F3EA41F9FCFE7B7FAA3FE7DFF96FFE57FF9BFFE9FFFCD66673BFBC779F062FBCF7EE3BFBDDFF3EFFCB7FF2BFFCDFFF4FFFE61F5B6E6DD554F3EB7CBF3F27DFC8EFF447FE5BFF95FFE6FFFA7FFF2AE8D96D0E015769D3D549F4B8FD267F4C3FDC9FFCAFFF37FFD3FFF9289CBA4969DDB92E1DF98F69F7D78BF5F9FD94FF8E7FF9BFFE9FFFC8DD5597233349BD74EAE179843E129F756FDB77F753FE79FFF4FFFE5475B0B09AB14E2FE763CBCC8DEF78FAD37E74BF8C5FDFCFFA77FFF36BDDCAF0ECFC7948BDA99F2FCFB8E7E84BF801FD8EFF3C7FAE3FEB5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 48 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CEA1F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5B8F7DA7D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF18A7B893EA99F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7779BD71DF3C4FC807F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A915E67CF89E7DE03F6D1FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C51AEEAA7B11BEA0DF9F0FE797FAA3FE7DFF96FFE57FF9BFFE9FFFCD5BA738F3C6A5F02CFBC27EE0BFBD5FF3EFFCB7FF2BFFCDFFF4FFFE6166B6BC5D492F3B67CB1BF249FC82FF427FE5BFF95FFE6FFFA7FFF2A7A994AEDF71766DBD475F482FD197F493FDC1FFCAFFF37FFD3FFF923EEB8C56962B9085DEE6F66C7D6B3F5C5FD88FF8C7FF9BFFE9FFFC8B42589232E9DBBEEEA65795E3E075F724FDAA7F723FE71FFF4FFFE5379B0569A91AE24F76013CB51EF12FAB37E6B3F899FDF0FFA57FFF368D5C9D0EC917921BD9B9F2ACFB727E7B3F7CDFD7EFF377FAC3FEADF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 49 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CE99F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5ACF7D87D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF17D7B863EA91F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE776C3D6E9F3B8FC7E7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A841E646F8917DDD3F6C9FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C458EE757B043E9D9F9E4FE777FAA3FE7DFF96FFE57FF9BFFE9FFFCD50E735EBC5D1EFF6FBB57EDDBFBCDFF3EFFCB7FF2BFFCDFFF4FFFE60D7B691DD3D0F3817CA43F215FC76FF407FE5BFF95FFE6FFFA7FFF2A0C5928CDECD763E3D3A1F44CFD0C7F463FDB9FFCAFFF37FFD3FFF91F40B74168E7B8E29DE34F6397D5DBF591FD7CFF8A7FF9BFFE9FFFC88AF57B2329F1BA68E9E979383DFC1F6F2FD9D7F6F3FE69FFF4FFFE527DAFFC9A720E1A075C5BCA15EEACFA937E61BF86DFDE4FFA37FFF365CDC8B0EC2678FABD8D9F25CFB567E71BF799FD6EFF327FAA3FEA5F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 50 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CE91F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E5A0F7D67D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1707B833EA89F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE775EBD6B5F3ACFC7C7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A76DE610F8847DDA3F6C1FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C396EE407AF6BE9A5F9D8FE757FAA3FE7DFF96FFE57FF9BFFE9FFFCD462732E3C4FDEFC0FBA87EDABFBC5FF3EFFCB7FF2BFFCDFFF4FFFE6048B6675D30EF34C7C96BF1E1FC6AFF3E7FE5BFF95FFE6FFFA7FFF299E1906ADE29760EBD2CDF416FCFF7F433FDB1FFCAFFF37FFD3FFF91A92B5BD686CB8BCDDD82F6067D503F55DFD70FF887FF9BFFE9FFFC861C56D232545B8E2E96D79123DF0DF6C0FD907F6C3FE61FFF4FFFE5181AFA29A526E0F1758A3C8D9EE46FA737E583F841FDD8FFA17FFF362C5C790EBBB78D3BD7F9F20CFB3A7E683F765FD5EFF2D7FA83FE9DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 51 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CE89F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E594F7D47D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1637B803EA81F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77513D681F3A0FC7A7F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A699E5DAF8777DD73F6B9FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C2D4EE0B7AE93E971F9CCFE737FAA3FE7DFF96FFE57FF9BFFE9FFFCD3B672FDBC429EF8AFB9B7ED7BFBBDFF3EFFCB7FF2BFFCDFFF4FFFE5FB9B63CDD24CF3177C893F1ADFC5EFF3C7FE5BFF95FFE6FFFA7FFF292FD8E48DD8575DF3D1F9F3E0FCF27F403FDA9FFCAFFF37FFD3FFF915E4B43967F1B8971DCD0F5D37D42BF529FD64FF867FF9BFFE9FFFC838955F232099B75CE8F178EC3DE59F68EFD837F693FE59FFF4FFFE5085AF489A32CE042754EBC79DEDE0FA537E4EBF815FDCCFF9F7FFF35FBDC670EB5078ACBD719F1BCFB1E7E5EBF731FD4EFF287FA63FE95F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 52 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CE81F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E588F7D27D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1567B7D3EA79F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7743BD64DF394FC787F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A5C5E5A4F86A7DD43F6B1FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C212EDD67ADBBE93DF9C0FE717FAA3FE7DFF96FFE57FF9BFFE9FFFCD30A72CD3C355EF54FB8E7ED4BFBB5FF3EFFCB7FF2BFFCDFFF4FFFE5F2AB6125D18AF2E27C7BBF179FC52FF3A7FE5BFF95FFE6FFFA7FFF28C198C26DCE175AFBD125F3AAFCE57F3D3FDA1FFCAFFF37FFD3FFF91136B2B56776B8715DC1EF5A07D353F4F5FD58FF847FF9BFFE9FFFC80F6551231BEDB5D6E87578C63DDA5F65CFD767F663FE51FFF4FFFE4F89AEEE9A132DF9375133C661ED7AFA337E453F7E9FDC0FF9D7FFF35CB5C550EAE57885BD639F16CFB027E553F6FDFD3EFF237FA43FE8DF756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  bif Nat.beq n 53 then
    0xF4137C21BEC35F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE7A09BE10DF61AFCE57F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3CE79F086FB0D7E72BF85DFDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9E57CF7D07D86BF395FC2EFEDA7FAA3FE7DFF96FFE57FF9BFFE9FFFCF1497B7A3EA71F9CAFE177F6D3FD51FF3EFFCB7FF2BFFCDFFF4FFFE77363D619F388FC767F0BBFB69FEA8FF9F7FE5BFF95FFE6FFFA7FFF3A4F1E56EF85D7DD13F6A9FDB4FF547FCFBFF2DFFCAFFF37FFD3FFF9C150EDA17ACE3E909F9B4FE6F7FAA3FE7DFF96FFE57FF9BFFE9FFFCD25E729CBC281EF1EFB817ED1BFBADFF3EFFCB7FF2BFFCDFFF4FFFE5E9BB5E7DD0C8F2AD7C6E3F145FC46FF387FE5BFF95FFE6FFFA7FFF285358A04DC3D75803D051F374FCD87F3A3FD99FFCAFFF37FFD3FFF90C88B13166FBB84B9DB6CF56D7D27BF4C1FD4CFF827FF9BFFE9FFFC7E63543231741B450E7F978A03DCF1F62AFD697F633FE49FFF4FFFE4E8DAE9499F38DEE474D7BC525ED14FA137E3BBF7BDFDB4FF9B7FFF359ADC430EA7A785EBD559F11CFAE67E4BBF6C9FD2EFF1E7FA23FE85F756FD337F1EBFBBDFEC4FFAB7FEB3FFBDFFF900028001C000A0000FF2A7FB93FE95FF8EFFDF7FF6BFFDDFFF8FFFF8000C000A00010000 else
  0

def cNat (n k : ℕ) := slot 20 (forceN n catData) k

def cAt (n : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then 0 else cNat n k.toNat

def ppAt (a : ℕ) (d : ℤ) : ℤ :=
  if d < 0 then 0 else slot 28 (forceN a bulkData) d.toNat

def pAt (d : ℤ) := ppAt 0 d

/-- Store only up to a = 16. Later entries are read by the diagonal
identity. Each entry has a bias of 65536, removed here. -/
def fAt (n a : ℕ) (t : ℤ) : ℤ :=
  if t < 0 then 0 else
    (slot 17 (forceN (n-(a-16)) deltaData) (13*min a 16+t.toNat) : ℤ) - 65536

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! Check the convolution for the 213-avoiders, in increasing size. -/

noncomputable def catPair (x y d : ℕ) : ℕ :=
  addR (fun i => Nat.mul (cNat y i) (cNat x (Nat.sub d i))) (Nat.add d 1)

noncomputable def catNext (n k : ℕ) : ℕ :=
  Nat.add (cNat n k) (bif Nat.ble n k then
    addR (fun j =>
      let y := n-1-j
      let cost := n+j*y
      bif Nat.ble cost k then catPair (j+1) y (k-cost) else 0) n else 0)

noncomputable def catTest : ℕ → Bool
  | 0 => allN 54 fun k => Nat.beq (cNat 0 k) (bif Nat.beq k 0 then 1 else 0)
  | n+1 => allN 54 fun k => Nat.beq (cNat (n+1) k) (catNext n k)

noncomputable def bulkTest (a : ℕ) : Bool :=
  allN 54 fun i =>
    ppAt a i == if a = 0 then (cNat (i+1) i : ℤ)
      else ppAt (a-1) i + ppAt a ((i:ℤ)-a)

def CatOK := ∀ n : ℕ, n ≤ 54 → catTest n = true
def BulkOK := ∀ n : ℕ, n ≤ 53 → bulkTest n = true

variable {n k a : ℕ} {t d : ℤ}

lemma catPair_eq {x y d : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hd : d ≤ 53)
    (ih : ∀ m ≤ n, ∀ i : ℕ, i ≤ 53 → (cNat m i:ℤ) = cat m i) :
    (catPair x y d:ℤ) = C 0 x y d := by
  rw [C0,upto_nat,catPair,addR_eq,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.mul_eq,Nat.sub_eq, Nat.cast_mul,ih y hy _ (by omega),ih x hx _ (by omega),
    Int.ofNat_sub (by omega : i ≤ d)]

lemma catNext_eq (hk : k ≤ 53) (ih : ∀ m ≤ n, ∀ i : ℕ, i ≤ 53 → (cNat m i:ℤ) = cat m i) :
    (catNext n k:ℤ) = cat (n+1) k := by
  simp only [catNext,Nat.add_eq,cond_eq_ite,Nat.ble_eq,Nat.cast_add,ih n le_rfl k hk]
  split
  next hn =>
    rw [addR_eq,Nat.cast_sum,eq_comm,← sub_eq_iff_eq_add',cat_diff]
    symm
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    split
    next h =>
      rw [catPair_eq (n := n) (by omega) (by omega) (by omega) ih,Int.ofNat_sub h]
      push_cast
      rw [← sub_sub]
    next h =>
      rw [Nat.cast_zero,C_neg _ _ _ (by
        have he : (k : ℤ) < ↑(n+j*(n-1-j):ℕ) := by exact_mod_cast lt_of_not_ge h
        rw [Nat.cast_add,Nat.cast_mul] at he
        omega)]
  next hn => rw [cat_small (by omega), Nat.cast_zero, add_zero]

lemma cNat_eq (hc : CatOK) (hn : n ≤ 54) (hk : k ≤ 53) :
    (cNat n k:ℤ) = cat n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have h := hc n hn
    cases n with
    | zero =>
      rw [catTest,allN_iff] at h
      have e := h k (by omega)
      simp only [Nat.beq_eq,cond_eq_ite] at e
      rw [e,cat_zero]
      simp
    | succ n =>
      rw [catTest,allN_iff] at h
      have e := h k (by omega)
      rw [Nat.beq_eq] at e
      rw [e]
      exact catNext_eq hk fun m hm i hi => ih _ (by omega) (by omega) hi

lemma cAt_eq (hc : CatOK) (hn : n ≤ 54) (hk : d ≤ 53) : cAt n d = cat n d := by
  rw [cAt]
  split
  next h => exact (cat_neg _ h).symm
  next h => rw [cNat_eq hc hn (by omega),Int.toNat_of_nonneg (by omega)]

lemma ppAt_eq (hc : CatOK) (hb : BulkOK) (ha : a ≤ 53) (hd : d ≤ 53) :
    ppAt a d = PP a d := by
  induction hr : a+(d+1).toNat using Nat.strong_induction_on generalizing a d with
  | h r ih =>
    by_cases hz : d < 0
    · rw [ppAt,if_pos hz,PP_neg _ hz]
    have h := hb a ha
    rw [bulkTest,allN_iff] at h
    have e := h d.toNat (by omega)
    rw [beq_iff_eq,Int.toNat_of_nonneg (by omega)] at e
    rw [e]
    by_cases h0 : a = 0
    · rw [if_pos h0,h0,PP0,p,cNat_eq hc (by omega) (by omega),Int.toNat_of_nonneg (by omega)]
    rw [if_neg h0,ih (a-1+(d+1).toNat) (by omega) (by omega) (by omega) rfl,
      ih (a+(d-a+1).toNat) (by omega) (by omega) (by omega) rfl]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    rw [PP_succ b d, Nat.add_sub_cancel]

lemma pAt_eq (hc : CatOK) (hb : BulkOK) (hd : d ≤ 53) :
    pAt d = p d := by rw [pAt,ppAt_eq hc hb (by decide) hd, PP0]

def dAt (a : ℕ) (d : ℤ) :=
  if a = 0 then 2*pAt (d-1)
  else 2*ppAt (a-1) d + ppAt (a-1) (d-1) + 2*ppAt a (d-1)

lemma dAt_eq (hc : CatOK) (hb : BulkOK) (ha : a ≤ 53) (hd : d ≤ 53) :
    dAt a d = D a d := by
  rw [dAt,D,pAt_eq hc hb (by omega),ppAt_eq hc hb (by omega) (by omega),
    ppAt_eq hc hb (by omega) (by omega),ppAt_eq hc hb (by omega) (by omega)]

end OMA.MengStrip

namespace OMA.MengStrip

set_option maxHeartbeats 400000 in
theorem catRows : allN 55 catTest = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem bulkRows : allN 54 bulkTest = true := by decide +kernel

theorem verifiedCat : CatOK := fun n hn => allN_iff.mp catRows n (by omega)

theorem verifiedBulk : BulkOK := fun a ha => allN_iff.mp bulkRows a (by omega)

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! The last table contains differences with the stable part subtracted.
Within a row the calculation may need a longer permutation only at a
strictly smaller t. Each table lookup used in the proof is justified
by induction on that ordering. -/

def score (n : ℕ) (t : ℤ) : ℕ := 54*(t+1).toNat + n

def Known (r : ℕ) : Prop :=
  ∀ {n a : ℕ} {t : ℤ}, 1 ≤ n → n ≤ 53 → a ≤ n → t ≤ 12 →
    score n t < r → fAt n a t = F n a t

noncomputable def missAt (n a : ℕ) (d : ℤ) : ℤ :=
  addZ (fun j => dAt a (d-n+1-j) + fAt (n+j) a (d-2*n-2*j+4+a)) (d-n+1+1).toNat

noncomputable def coreAt (a m : ℕ) (t : ℤ) : ℤ :=
  let d := (m:ℤ)-2+t
  if m = 0 then -(2*ppAt a d)
  else if m = 1 then -missAt (a+m) a d - ppAt a d
  else -missAt (a+m) a d - missAt (a+m-1) a d + rectAt a m t

noncomputable def gAt (a m : ℕ) (t : ℤ) : ℤ :=
  if t < 0 then 0 else forceZ (nm a 13) fun b => forceZ (nm m 17) fun r =>
    forceZ t.toNat fun j => coreAt b r j

noncomputable def smallAt (n a : ℕ) (k : ℤ) : ℤ :=
  if a = 0 then cAt n k else addZ (fun i => cAt (n-1) (k-i)) n

noncomputable def stepAt (n a : ℕ) (t : ℤ) : ℤ :=
  if a = n then fAt n (n-1) (t-1) + dAt (n-1) (t-3) - dAt n (t-3)
  else if a < 2 then
    if 17 < n then fAt 17 a t
    else
      let k := 2*(n:ℤ)-4-a+t
      smallAt (n+1) a k - smallAt n a k - dAt a (k-n+1)
  else
    let m := n-a-1
    (addZ (fun b => fAt (n-1) b (t+2-a)) (a+1)) - gAt a m t + gAt a (m+1) (t-2)

noncomputable def fTest (n : ℕ) : Bool :=
  allN (min n 16 + 1) fun a =>
    allN 13 fun j => fAt n a j == stepAt n a j

def FOK := ∀ n : ℕ, 1 ≤ n → n ≤ 53 → fTest n = true

variable {r n a m : ℕ} {u t d : ℤ}

lemma missAt_eq (hr : Known r) (hn : 1 ≤ n) (ha : a ≤ n) (hd : d ≤ 52)
    (he : ∀ j : ℕ, (j:ℤ) ≤ d-n+1 →
      d-2*n-2*j+4+a ≤ 12 ∧ score (n+j) (d-2*n-2*j+4+a) < r) :
    missAt n a d = miss n a d := by
  rw [missAt,addZ_eq,miss_sum,upto]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h := he j (by omega)
  rw [dAt_eq verifiedCat verifiedBulk (by omega) (by omega),
    hr (by omega) (by omega) (by omega) h.1 h.2]

lemma coreAt_eq (hr : Known (score n t)) (hn : 1 ≤ n)
    (ha : 2 ≤ a) (ha' : a ≤ 13) (hm : m ≤ 17) (ht : t ≤ 12)
    (hu : 0 ≤ u) (hut : u ≤ t) (he : u = t → a+m+1 ≤ n) :
    coreAt a m u = G a m u := by
  match m with
  | 0 =>
    simp only [coreAt,if_true,Nat.cast_zero,show (0:ℤ)-2+u = u-2 by omega]
    rw [G0,ppAt_eq verifiedCat verifiedBulk (by omega) (by omega)]
  | 1 =>
    simp only [coreAt,if_neg (by decide : ¬(1:ℕ)=0),if_true,Nat.cast_one,
      show (1:ℤ)-2+u=u-1 by omega]
    rw [G1,ppAt_eq verifiedCat verifiedBulk (by omega) (by omega),
      missAt_eq hr (by omega) (by omega) (by omega)]
    intro j hj
    unfold score
    omega
  | m+2 =>
    have e : (↑(m+2:ℕ):ℤ)-2+u=m+u := by omega
    simp only [coreAt,if_neg (by omega : ¬m+2=0),if_neg (by omega : ¬m+2=1),e]
    have hm' : 2 ≤ m+2 := by omega
    rw [G2, rectAt_eq ha ha' hm' hm (verifyR _ hm' hm) hu (by omega),
      rect, show a+(m+2)-1=a+(m+1) by omega,show m+2-1=m+1 by omega]
    have h₁ : missAt (a+(m+2)) a (m+u) = miss (a+(m+2)) a (m+u) := by
      refine missAt_eq hr (by omega) (by omega) (by omega) ?_
      intro j hj
      unfold score
      omega
    have h₂ : missAt (a+(m+1)) a (m+u) = miss (a+(m+1)) a (m+u) := by
      refine missAt_eq hr (by omega) (by omega) (by omega) ?_
      intro j hj
      unfold score
      omega
    rw [h₁,h₂,add_assoc]

lemma gAt_eq (hr : Known (score n t)) (hn : 1 ≤ n) (ha : 2 ≤ a) (ht : t ≤ 12)
    (hut : u ≤ t) (he : u = t → a+m+1 ≤ n) : gAt a m u = G a m u := by
  rw [gAt]
  split
  next huv => exact (G_neg ha m huv).symm
  next huv =>
    simp only [forceZ_eq, nm_eq, Int.toNat_of_nonneg (le_of_not_gt huv)]
    rw [G_clip _ _ (hut.trans ht)]
    exact coreAt_eq hr hn (by omega) (by omega) (by omega) ht (by omega) hut (by omega)

lemma smallAt_eq (hn : 1 ≤ n) (hn' : n ≤ 54) (ha : a < 2) (hk : d ≤ 53) :
    smallAt n a d = A n a d := by
  rw [smallAt]
  split
  next h => rw [h,A0,cAt_eq verifiedCat hn' hk]
  next h =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show a=1 by omega,A_one,addZ_eq,Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => cAt_eq verifiedCat (by omega) (by omega)

lemma F_edge17 (hn : 17 < n) (ha : a < 2) (ht : t ≤ 12) : F 17 a t = F n a t := by
  by_cases h0 : a = 0
  · rw [h0,F0_large (by omega) (by omega),F0_large (by omega) (by omega)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [show a=1 by omega,F1_large (n := 16) le_rfl ht,F1_large (n := m) (by omega) ht]

lemma stepAt_eq (hr : Known (score n t)) (hn : 1 ≤ n) (hn' : n ≤ 53)
    (ha : a ≤ n) (ht : 0 ≤ t) (ht' : t ≤ 12) : stepAt n a t = F n a t := by
  rw [stepAt]
  split
  next h =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [h,F_diag,Nat.add_sub_cancel,
      hr (by omega) (by omega) (by omega) (by omega) (by unfold score; omega),
      dAt_eq verifiedCat verifiedBulk (by omega) (by omega),
      dAt_eq verifiedCat verifiedBulk (by omega) (by omega)]
  next h =>
    split
    next hl =>
      split
      next h17 =>
        rw [hr (by omega) (by omega) (by omega) (by omega) (by unfold score; omega),
          F_edge17 h17 hl ht']
      next h17 =>
        dsimp only
        rw [smallAt_eq (by omega) (by omega) hl (by omega),
          smallAt_eq hn (by omega) hl (by omega),
          dAt_eq verifiedCat verifiedBulk (by omega) (by omega)]
        rfl
    next hl =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ n by omega)
      rw [show a+1+m=a+m+1 by omega] at *
      dsimp only
      rw [show a+m+1-a-1=m by omega,Nat.add_sub_cancel,F_rec,addZ_eq,
        gAt_eq hr hn (by omega) ht' le_rfl (by omega),
        gAt_eq hr hn (by omega) ht' (by omega) (by omega)]
      congr 2
      refine sum_congr rfl fun b hb => ?_
      rw [mem_range] at hb
      exact hr (by omega) (by omega) (by omega) (by omega) (by unfold score; omega)

lemma fAt_eq (hf : FOK) (hn : 1 ≤ n) (hn' : n ≤ 53) (ha : a ≤ n) (ht : t ≤ 12) :
    fAt n a t = F n a t := by
  induction eqr : score n t using Nat.strong_induction_on generalizing n a t with
  | h r ih =>
    have hr : Known (score n t) := by
      intro m b v hm hm' hb hv hl
      rw [eqr] at hl
      exact ih _ hl hm hm' hb hv rfl
    by_cases hz : t < 0
    · rw [fAt,if_pos hz,F_neg ha hz]
    by_cases h : a ≤ 16
    · have e := hf n hn hn'
      rw [fTest,allN_iff] at e
      have q := e a (by omega)
      rw [allN_iff] at q
      have hc := q t.toNat (by omega)
      rw [beq_iff_eq, Int.toNat_of_nonneg (by omega)] at hc
      rw [hc,stepAt_eq hr hn hn' ha (by omega) ht]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    rw [F_slant_le (by omega) (by omega) (by omega) ht,
      ←hr (show 1 ≤ m by omega) (by omega) (by omega : b ≤ m) ht (by unfold score; omega)]
    unfold fAt
    rw [show m+1-(b+1-16)=m-(b-16) by omega,show min (b+1) 16=min b 16 by omega]

end OMA.MengStrip

namespace OMA.MengStrip

/-! Check the rows in short intervals to keep the size of each kernel
calculation bounded. -/

set_option maxHeartbeats 400000 in
theorem testsF1 : (allN 9 fun i => fTest (i+1)) = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem testsF10 : (allN 9 fun i => fTest (i+10)) = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem testsF19 : (allN 9 fun i => fTest (i+19)) = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem testsF28 : (allN 9 fun i => fTest (i+28)) = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem testsF37 : (allN 9 fun i => fTest (i+37)) = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem testsF46 : (allN 8 fun i => fTest (i+46)) = true := by decide +kernel

lemma tested_range {b n l : ℕ} (h : (allN l fun i => fTest (i+b)) = true)
    (h₁ : b ≤ n) (h₂ : n < b+l) : fTest n = true := by
  have e := allN_iff.mp h (n-b) (by omega)
  rwa [Nat.sub_add_cancel h₁] at e

theorem verifiedF : FOK := by
  intro n hn hn'
  by_cases h1 : n < 10
  · exact tested_range testsF1 (by omega) (by omega)
  by_cases h2 : n < 19
  · exact tested_range testsF10 (by omega) (by omega)
  by_cases h3 : n < 28
  · exact tested_range testsF19 (by omega) (by omega)
  by_cases h4 : n < 37
  · exact tested_range testsF28 (by omega) (by omega)
  by_cases h5 : n < 46
  · exact tested_range testsF37 (by omega) (by omega)
  exact tested_range testsF46 (by omega) (by omega)

end OMA.MengStrip

namespace OMA.MengStrip
open Finset

/-! The final comparison uses neither a floating point calculation nor
an assumption about unchecked coefficients. -/

noncomputable def totalAt (n : ℕ) (t : ℤ) : ℤ :=
  let d := (n:ℤ)-5+t
  addZ (fun a => fAt (n-1) a t) n + 2*ppAt (n-2) d + 2*ppAt (n-1) d +
    ppAt (n-2) (d-1) + ppAt n (d-1) - missAt n n (d-1)

lemma totalAt_eq {n : ℕ} {t : ℤ} (hn : 2 ≤ n) (hn' : n ≤ 46) (ht : t ≤ 12) :
    totalAt n t = total n t := by
  have hf : Known 800 := fun h₁ h₂ h₃ h₄ _ => fAt_eq verifiedF h₁ h₂ h₃ h₄
  have hm : missAt n n (n-5+t-1) = miss n n (n-5+t-1) := by
    refine missAt_eq hf (by omega) le_rfl (by omega) ?_
    intro j hj
    unfold score
    omega
  have he : addZ (fun a => fAt (n-1) a t) n = rows (n-1) t := by
    rw [addZ_eq,rows, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact sum_congr rfl fun a ha =>
      fAt_eq verifiedF (by omega) (by omega) (by have := mem_range.mp ha; omega) ht
  unfold totalAt total
  dsimp only
  rw [he, hm, ppAt_eq verifiedCat verifiedBulk (by omega) (by omega),
    ppAt_eq verifiedCat verifiedBulk (by omega) (by omega),
    ppAt_eq verifiedCat verifiedBulk (by omega) (by omega),
    ppAt_eq verifiedCat verifiedBulk (by omega) (by omega)]

set_option maxHeartbeats 500000 in
theorem initialTests : (allN 44 fun i => allN 13 fun j =>
    decide (0 ≤ totalAt (i+2) j)) = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem lastTests : (allN 13 fun j =>
    decide (totalAt 45 j ≤ totalAt 46 j)) = true := by decide +kernel

theorem verified : Tests := by
  constructor
  · intro n hn hn' t ht ht'
    have h := allN_iff.mp (allN_iff.mp initialTests (n-2) (by omega)) t.toNat (by omega)
    rw [decide_eq_true_eq,Int.toNat_of_nonneg ht,Nat.sub_add_cancel hn,
      totalAt_eq hn (by omega) ht'] at h
    exact h
  intro t ht ht'
  have h := allN_iff.mp lastTests t.toNat (by omega)
  rw [decide_eq_true_eq,Int.toNat_of_nonneg ht,totalAt_eq (by decide) (by decide) ht',
    totalAt_eq (by decide) (by decide) ht'] at h
  exact h

end OMA.MengStrip

theorem result : OMA.R_arxiv_2609_06717_R1_H1_R1.H2 := by
  intro n k hn _ hk
  exact (OMA.MengStrip.of_tests OMA.MengStrip.verified) n k hn hk

end Child1

theorem OMA.solution : OMA.R_arxiv_2609_06717_R1.H1 := OMA.R_arxiv_2609_06717_R1_H1_R1.main Child0.result Child1.result

import OMAReductions.R_opg_erdos_szekeres_conjecture_R1

/-!
# A covering test for sparse affine dependencies

A point inside a triangle gives a zero-sum vector with one entry equal
to -1 and three positive entries. In general position the space of all
affine relations has minimum support size four. Thus a configuration
without an n-gon gives a linear space in which these particular supports
meet every n-set by inclusion.

The two questions below use only linear spaces and counts of subsets.
At the inductive step it suffices to exhibit a restriction where the
number of sets avoiding the supports falls below a binomial bound.
Indeed, every set at the smaller threshold must contain such a set,
and each can account for only a fixed number of threshold sets.
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R2

open Finset OMA.S_opg_erdos_szekeres_conjecture
open scoped Classical

private def blocked {I : Type} [DecidableEq I] (W : Submodule ℝ (I → ℝ)) (T : Finset I) : Prop :=
  ∃ A ⊆ T, A.card = 4 ∧ ∃ v ∈ W, (∀ i, i ∉ A → v i = 0) ∧
    ∃ p ∈ A, v p = -1 ∧ ∀ i ∈ A, i ≠ p → 0 < v i

private lemma cover_count {I : Type} [DecidableEq I] (X : Finset I) (m k : ℕ)
    (P : Finset I → Prop) [DecidablePred P] (h : ∀ B ⊆ X, B.card = m → ∃ T ⊆ B, T.card = k ∧ P T) :
    X.card.choose m ≤ ((X.powersetCard k).filter P).card * (X.card - k).choose (m - k) := by
  let C := (X.powersetCard k).filter P
  let extend := fun T : Finset I =>
    ((X \ T).powersetCard (m - k)).image fun D => T ∪ D
  have sub : X.powersetCard m ⊆ C.biUnion extend := by
    intro B hB
    obtain ⟨hb, hm⟩ := mem_powersetCard.mp hB
    obtain ⟨T, ht, hk, hp⟩ := h B hb hm
    refine mem_biUnion.mpr ⟨T, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨ht.trans hb, hk⟩, hp⟩, ?_⟩
    exact mem_image.mpr ⟨B \ T, mem_powersetCard.mpr ⟨sdiff_subset_sdiff hb (Subset.refl _),
      by rw [card_sdiff_of_subset ht, hm, hk]⟩, union_sdiff_of_subset ht⟩
  rw [← card_powersetCard]
  refine (card_le_card sub).trans (card_biUnion_le_card_mul C extend _ ?_)
  intro T hT
  obtain ⟨ht, hk⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
  exact card_image_le.trans (by rw [card_powersetCard, card_sdiff_of_subset ht, hk])

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def relations (S : Finset E) : Submodule ℝ (E → ℝ) where
  carrier := {v | (∑ i ∈ S, v i) = 0 ∧ ∑ i ∈ S, v i • i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, sum_add_distrib, hu, hu', hv, hv',
      add_zero, and_self]
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hu, hu',
      smul_zero, and_self]

private lemma weight {S : Finset E} (gp : IsGeneralPosition S) (hs : 3 ≤ S.card)
    (A : Finset E) (ha : A ⊆ S) (v : E → ℝ) (hv : v ∈ relations S)
    (hz : ∀ i, i ∉ A → v i = 0) :
    (∑ i ∈ A, v i) = 0 ∧ (v ≠ 0 → 4 ≤ A.card) := by
  obtain ⟨h, h'⟩ := hv
  refine ⟨(sum_subset ha (fun i _ hi => hz i hi)).trans h, ?_⟩
  intro ne
  by_contra! hlt
  obtain ⟨B, hab, hb, hc⟩ := exists_subsuperset_card_eq ha (by omega : A.card ≤ 3) hs
  have out (i) (hi : i ∉ B) := hz i (fun e => hi (hab e))
  have e : ∑ i ∈ B, v i = 0 :=
    (sum_subset hb (fun i _ hi => out i hi)).trans h
  have e' : ∑ i ∈ B, v i • i = 0 :=
    (sum_subset hb (f := fun i => v i • i) (fun i _ hi => by rw [out i hi, zero_smul])).trans h'
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hc
  have hind := affineIndependent_iff_not_collinear_set.mpr
    (gp a (hb (by simp)) b (hb (by simp)) c (hb (by simp)) ab bc ac)
  simp [ab, ac, bc] at e e'
  have zero := affineIndependent_iff.mp hind univ ![v a, v b, v c]
    (by simpa [Fin.sum_univ_succ] using e) (by simpa [Fin.sum_univ_succ] using e')
  apply ne
  funext i
  by_cases hi : i ∈ ({a,b,c} : Finset E)
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact zero 0 (mem_univ _)
    · exact zero 1 (mem_univ _)
    · exact zero 2 (mem_univ _)
  · exact out i hi

private lemma blocked_of_inside {S T : Finset E} (gp : IsGeneralPosition S)
    (hs : 3 ≤ S.card) (ht : T ⊆ S) {p : E} (hp : p ∈ T)
    (inside : p ∈ convexHull ℝ (↑(T.erase p) : Set E)) :
    blocked (relations S) T := by
  rw [convexHull_eq_union] at inside
  simp only [Set.mem_iUnion, exists_prop] at inside
  obtain ⟨B, hB, hind, hin⟩ := inside
  have hb : B ⊆ T.erase p := hB
  have small : B.card ≤ 3 := by
    have dim := (vectorSpan ℝ (Set.range ((↑) : B → E))).finrank_le
    simpa [E] using hind.card_le_finrank_succ.trans (Nat.succ_le_succ dim)
  have np : p ∉ B := fun h => notMem_erase _ _ (hb h)
  obtain ⟨w, hw, hw1, hwp⟩ := Finset.mem_convexHull.mp hin
  simp only [centerMass, hw1, inv_one, one_smul, id_eq] at hwp
  let A := insert p B
  have hat : A ⊆ T := insert_subset hp (hb.trans (erase_subset _ _))
  have has := hat.trans ht
  let v : E → ℝ := fun i => if i = p then -1 else if i ∈ B then w i else 0
  have vp : v p = -1 := by simp [v]
  have vb (i) (hi : i ∈ B) : v i = w i := by
    have ne : i ≠ p := by rintro rfl; exact np hi
    simp [v, hi, ne]
  have out (i) (hi : i ∉ A) : v i = 0 := by
    simp only [A, mem_insert, not_or] at hi
    simp [v, hi.1, hi.2]
  have hv : v ∈ relations S := by
    constructor
    · rw [← sum_subset has (fun i _ hi => out i hi)]
      unfold A
      rw [sum_insert np, vp, sum_congr (rfl : B = B) vb, hw1, neg_add_cancel]
    · rw [← sum_subset has (f := fun i => v i • i) (fun i _ hi => by rw [out i hi, zero_smul])]
      unfold A
      rw [sum_insert np, vp, sum_congr (rfl : B = B)
        (show ∀ i ∈ B, v i • i = w i • i from fun i hi => by rw [vb i hi]), hwp,
        neg_one_smul, neg_add_cancel]
  have ne : v ≠ 0 := by
    intro e
    simp [e] at vp
  have card : A.card = 4 := by
    have lower := (weight gp hs A has v hv out).2 ne
    have eq : A.card = B.card + 1 := card_insert_of_notMem np
    omega
  refine ⟨A, hat, card, v, hv, out, p, mem_insert_self _ _, vp, ?_⟩
  intro i hi hip
  have hib := (mem_insert.mp hi).resolve_left hip
  refine lt_of_le_of_ne (by rw [vb i hib]; exact hw i hib) ?_
  intro e
  have gone : ∀ j, j ∉ A.erase i → v j = 0 := by
    intro j hj
    by_cases eq : j = i
    · exact eq.symm ▸ e.symm
    · exact out j (fun h => hj (mem_erase.mpr ⟨eq,h⟩))
  have low := (weight gp hs _ ((erase_subset i A).trans has) v hv gone).2 ne
  rw [card_erase_of_mem hi, card] at low
  omega

/-- The covering obstruction on five, nine and seventeen coordinates. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 6 →
  ∀ (I : Type) [DecidableEq I] (S : Finset I), S.card = 2 ^ (n - 2) + 1 →
  ∀ W : Submodule ℝ (I → ℝ),
    (∀ A ⊆ S, ∀ v ∈ W, (∀ i, i ∉ A → v i = 0) →
      (∑ i ∈ A, v i) = 0 ∧ (v ≠ 0 → 4 ≤ A.card)) →
    let blocked := fun T : Finset I =>
      ∃ A ⊆ T, A.card = 4 ∧ ∃ v ∈ W, (∀ i, i ∉ A → v i = 0) ∧
        ∃ p ∈ A, v p = -1 ∧ ∀ i ∈ A, i ≠ p → 0 < v i
    (∀ T ⊆ S, T.card = n → blocked T) → False

/-- A cover at a larger threshold forces a deficit on some restriction. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
  ∀ (I : Type) [DecidableEq I] (S : Finset I), S.card = 2 ^ (n - 2) + 1 →
  ∀ W : Submodule ℝ (I → ℝ),
    (∀ A ⊆ S, ∀ v ∈ W, (∀ i, i ∉ A → v i = 0) →
      (∑ i ∈ A, v i) = 0 ∧ (v ≠ 0 → 4 ≤ A.card)) →
    let blocked := fun T : Finset I =>
      ∃ A ⊆ T, A.card = 4 ∧ ∃ v ∈ W, (∀ i, i ∉ A → v i = 0) ∧
        ∃ p ∈ A, v p = -1 ∧ ∀ i ∈ A, i ≠ p → 0 < v i
    (∀ T ⊆ S, T.card = n → blocked T) →
    ∃ k : ℕ, 4 ≤ k ∧ k < n ∧ ∃ X ⊆ S,
      let m := 2 ^ (k - 2) + 1
      ((X.powersetCard k).filter fun T => ¬ blocked T).card *
        (X.card - k).choose (m - k) < X.card.choose m

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R1.H2 := by
  intro h₁ h₂
  have avoid (n : ℕ) (hn : 4 ≤ n)
      {I : Type} [DecidableEq I] (S : Finset I) (hs : S.card = 2 ^ (n - 2) + 1)
      (W : Submodule ℝ (I → ℝ))
      (hW : ∀ A ⊆ S, ∀ v ∈ W, (∀ i, i ∉ A → v i = 0) →
        (∑ i ∈ A, v i) = 0 ∧ (v ≠ 0 → 4 ≤ A.card)) :
      ∃ T ⊆ S, T.card = n ∧ ¬ blocked W T := by
    induction n using Nat.strong_induction_on generalizing S with
    | _ n ih =>
      by_contra! hall
      by_cases hsmall : n ≤ 6
      · exact h₁ n hn hsmall I S hs W hW hall
      obtain ⟨k, hk, hkn, X, hx, hdef⟩ := h₂ n (by omega) I S hs W hW hall
      have low := cover_count X (2 ^ (k - 2) + 1) k (fun T => ¬ blocked W T)
        (fun B hb hm => ih k hkn hk B hm (fun A ha => hW A (ha.trans (hb.trans hx))))
      apply not_lt_of_ge low
      convert hdef using 1
      · rfl
      apply congrArg (fun a : ℕ => a * (X.card - k).choose (2 ^ (k - 2) + 1 - k))
      apply congrArg Finset.card
      ext T
      exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
  intro n hn S gp hs _
  have hsize : 3 ≤ S.card := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n - 2)
    omega
  obtain ⟨T, ht, hc, hfree⟩ := avoid n hn S hs (relations S) (weight gp hsize)
  exact ⟨T, ht, hc, fun _ hp h => hfree (blocked_of_inside gp hsize ht hp h)⟩

end OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R2

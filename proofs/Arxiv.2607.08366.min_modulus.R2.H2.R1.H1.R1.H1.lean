import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H1_R1

-- Credit: @chaselario

open Finset Arxiv.«2607.08366»

private theorem mm_move (A U V : Finset (ZMod 256))
    (hv : IsValidMod A) (h0 : (0 : ZMod 256) ∈ A)
    (hU : U ⊆ A.erase 0) (hV : V ⊆ A.erase 0)
    (hd : Disjoint U V) (hUn : U.Nonempty) (t : ℕ)
    (hroom : t * V.card ≤ 1 + U.card)
    (hsum : (t : ZMod 256) * (∑ x ∈ V, x) = ∑ x ∈ U, x) : False := by
  let R := A.erase 0 \ (U ∪ V)
  have hB : A.erase 0 = U ∪ V ∪ R := by
    ext x
    simp only [R, mem_union, mem_sdiff]
    constructor
    · intro hx
      by_cases hxu : x ∈ U
      · exact Or.inl (Or.inl hxu)
      by_cases hxv : x ∈ V
      · exact Or.inl (Or.inr hxv)
      · exact Or.inr ⟨hx, fun h => h.elim hxu hxv⟩
    · rintro ((hu | hV') | hr)
      · exact hU hu
      · exact hV hV'
      · exact hr.1
  have hdR : Disjoint (U ∪ V) R := by
    rw [disjoint_left]
    intro x hx hxr
    exact (mem_sdiff.mp hxr).2 hx
  have h0U : (0 : ZMod 256) ∉ U := fun h => (notMem_erase 0 A) (hU h)
  have h0V : (0 : ZMod 256) ∉ V := fun h => (notMem_erase 0 A) (hV h)
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : ZMod 256 → M),
      (∑ x ∈ A, f x) = f 0 + ((∑ x ∈ U, f x) + (∑ x ∈ V, f x) + ∑ x ∈ R, f x) := by
    intro M _ f
    conv_lhs => rw [← insert_erase h0]
    rw [sum_insert (notMem_erase 0 A), hB, sum_union hdR, sum_union hd]
  let m : ZMod 256 → ℕ := fun x =>
    if x ∈ U then 0 else if x ∈ V then t + 1 else if x = 0 then 1 + U.card - t * V.card else 1
  have mu : ∀ x ∈ U, m x = 0 := by intro x hx; simp [m, hx]
  have mv : ∀ x ∈ V, m x = t + 1 := by
    intro x hx
    simp [m, hx, disjoint_right.mp hd hx]
  have mr : ∀ x ∈ R, m x = 1 := by
    intro x hx
    have hr := mem_sdiff.mp hx
    have hxu : x ∉ U := fun h => hr.2 (mem_union_left _ h)
    have hxv : x ∉ V := fun h => hr.2 (mem_union_right _ h)
    have hn := ne_of_mem_erase hr.1
    simp [m, hxu, hxv, hn]
  have mz : m 0 = 1 + U.card - t * V.card := by simp [m, h0U, h0V]
  have hcount : ∑ x ∈ A, m x = A.card := by
    have e := hsplit m
    have e1 := hsplit (fun _ : ZMod 256 => (1 : ℕ))
    beta_reduce at e1
    rw [card_eq_sum_ones, e, e1, sum_congr rfl mu, sum_congr rfl mv, sum_congr rfl mr, mz]
    simp only [sum_const, smul_eq_mul, mul_add, mul_one, mul_zero]
    have hcomm : V.card * t = t * V.card := Nat.mul_comm _ _
    omega
  have hu0 : ∑ x ∈ U, (m x : ZMod 256) * x = 0 := by
    apply sum_eq_zero
    intro x hx
    simp [mu x hx]
  have hv1 : ∑ x ∈ V, (m x : ZMod 256) * x =
      ((t : ZMod 256) + 1) * ∑ x ∈ V, x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [mv x hx, Nat.cast_add, Nat.cast_one]
  have hr1 : ∑ x ∈ R, (m x : ZMod 256) * x = ∑ x ∈ R, x := by
    apply sum_congr rfl
    intro x hx
    simp [mr x hx]
  have hweight : ∑ x ∈ A, (m x : ZMod 256) * x = ∑ x ∈ A, x := by
    have e := hsplit (fun x => (m x : ZMod 256) * x)
    have e1 := hsplit (fun x : ZMod 256 => x)
    beta_reduce at e e1
    rw [e, e1, hu0, hv1, hr1, add_mul, one_mul, hsum]
    simp
  obtain ⟨u, hu⟩ := hUn
  have hm := hv m hcount hweight u (mem_of_mem_erase (hU hu))
  rw [mu u hu] at hm
  exact Nat.zero_ne_one hm

private theorem mm_injective (A : Finset (ZMod 256)) (h0 : 0 ∈ A)
    (hv : IsValidMod A) :
    Set.InjOn (fun S : Finset (ZMod 256) => ∑ x ∈ S, x)
      ((A.erase 0).powerset : Set (Finset (ZMod 256))) := by
  intro S hS T hT heq
  have hs : S ⊆ A.erase 0 := mem_powerset.mp (show S ∈ (A.erase 0).powerset from hS)
  have ht : T ⊆ A.erase 0 := mem_powerset.mp (show T ∈ (A.erase 0).powerset from hT)
  by_contra hne
  have hsum : ∑ x ∈ S \ T, x = ∑ x ∈ T \ S, x :=
    sum_sdiff_eq_sum_sdiff_iff.mpr heq
  have hne' : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra hnom
    rw [not_nonempty_iff_eq_empty, union_eq_empty,
      sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at hnom
    exact hne (Finset.Subset.antisymm hnom.1 hnom.2)
  have hc : 0 < (S \ T).card + (T \ S).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_sdiff]
    exact card_pos.mpr hne'
  have hst : S \ T ⊆ A.erase 0 := sdiff_subset.trans hs
  have hts : T \ S ⊆ A.erase 0 := sdiff_subset.trans ht
  rcases le_total (S \ T).card (T \ S).card with h | h
  · exact mm_move A (T \ S) (S \ T) hv h0 hts hst disjoint_sdiff_sdiff
      (card_pos.mp (by omega)) 1 (by omega) (by simpa using hsum)
  · exact mm_move A (S \ T) (T \ S) hv h0 hst hts disjoint_sdiff_sdiff
      (card_pos.mp (by omega)) 1 (by omega) (by simpa using hsum.symm)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H1_R1.H1 := by
  intro N _ _ hN
  subst N
  intro A ha h0 h1 hv
  have hb : (A.erase 0).card = 8 := by rw [card_erase_of_mem h0, ha]
  have hOne : (1 : ZMod 256) ∈ A.erase 0 :=
    mem_erase.mpr ⟨by decide, h1⟩
  have hinj := mm_injective A h0 hv
  have hcard : (univ : Finset (ZMod 256)).card ≤ (A.erase 0).powerset.card := by
    rw [card_univ, ZMod.card, card_powerset, hb] <;> decide
  have hsurj : Set.SurjOn (fun S : Finset (ZMod 256) => ∑ x ∈ S, x)
      ((A.erase 0).powerset : Set (Finset (ZMod 256)))
      (univ : Finset (ZMod 256)) :=
    surjOn_of_injOn_of_card_le _ (fun _ _ => mem_coe.mpr (mem_univ _)) hinj hcard
  obtain ⟨S, hS, hs⟩ := hsurj (show (2 : ZMod 256) ∈ (↑(univ : Finset (ZMod 256)) : Set _) from by simp)
  have hsub : S ⊆ A.erase 0 := mem_powerset.mp (show S ∈ (A.erase 0).powerset from hS)
  have hs' : ∑ x ∈ S, x = (2 : ZMod 256) := hs
  have hNot : (1 : ZMod 256) ∉ S := by
    intro hh
    have he := sum_erase_add S (fun x => x) hh
    rw [hs'] at he
    have he1 : ∑ x ∈ S.erase 1, x = (1 : ZMod 256) := by
      linear_combination he
    have hs1 : S.erase 1 ∈ (A.erase 0).powerset :=
      mem_powerset.mpr ((erase_subset _ _).trans hsub)
    have hs2 : ({1} : Finset (ZMod 256)) ∈ (A.erase 0).powerset :=
      mem_powerset.mpr (singleton_subset_iff.mpr hOne)
    have heq : S.erase 1 = ({1} : Finset (ZMod 256)) :=
      hinj (mem_coe.mpr hs1) (mem_coe.mpr hs2) (by simpa using he1)
    have hm : (1 : ZMod 256) ∈ S.erase 1 := by rw [heq]; simp
    exact notMem_erase 1 S hm
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs'
    exact (by decide : (0 : ZMod 256) ≠ 2) hs'
  have hd : Disjoint S ({1} : Finset (ZMod 256)) := by
    rw [disjoint_left]
    intro x hx hx'
    have hx1 := mem_singleton.mp hx'
    subst x
    exact hNot hx
  refine mm_move A S {1} hv h0 hsub (singleton_subset_iff.mpr hOne) hd hne 2 ?_ ?_
  · have hh := card_pos.mpr hne
    simp only [card_singleton, mul_one]
    omega
  · simpa using hs'.symm


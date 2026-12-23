import OMAStatements.S_mo_351529
import Mathlib

-- Problem: mo-351529
-- Upstream: https://mathoverflow.net/questions/351529
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_351529
open OMA.S_mo_351529 MvPolynomial Finset
variable {σ K : Type} [Field K] [DecidableEq σ]
  {I : Ideal (MvPolynomial σ K)} {m : TermOrder σ}

lemma uniqueRem {p r s : MvPolynomial σ K} (hr : remainder I m p r)
    (hs : remainder I m p s) : r = s := by
  by_contra h
  have hi : r - s ∈ I := by
    convert I.sub_mem hs.1 hr.1 using 1
    ring
  have hn := sub_ne_zero.mpr h
  have ht := support_sub σ r s (MonomialOrder.degree_mem_support (m := m) hn)
  have st := (mem_union.mp ht).elim (hr.2 _) (hs.2 _)
  exact st _ hi hn le_rfl

lemma construct (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ) :
    ∃! F : NFMap σ K, normal I m F := by
  have ex (p : MvPolynomial σ K) : ∃ r, remainder I m p r := by
    let B : Set (MvPolynomial σ K) := {b | b ∈ I ∧ b ≠ 0}
    obtain ⟨g,r,e,_,hs⟩ := MonomialOrder.div_set (m := m) (B := B)
      (fun b hb => isUnit_iff_ne_zero.mpr (MonomialOrder.leadingCoeff_ne_zero_iff.mpr hb.2)) p
    refine ⟨r, ?_, fun t ht b hb hn => hs t ht b ⟨hb,hn⟩⟩
    rw [e, add_sub_cancel_right, Finsupp.linearCombination_apply, Finsupp.sum]
    exact I.sum_mem fun b _ => I.mul_mem_left _ b.property.1
  choose f hf using ex
  let F : NFMap σ K :=
    { toFun := f
      map_add' := by
        intro p q
        apply uniqueRem (hf _)
        constructor
        · rw [add_sub_add_comm]
          exact I.add_mem (hf p).1 (hf q).1
        · intro t ht
          exact (mem_union.mp (support_add ht)).elim ((hf p).2 t) ((hf q).2 t)
      map_smul' := by
        intro a p
        apply uniqueRem (hf _)
        constructor
        · change a • p - a • f p ∈ I
          rw [← smul_sub, ← C_mul']
          exact I.mul_mem_left _ (hf p).1
        · exact fun t ht => (hf p).2 t (support_smul ht) }
  exact ⟨F, hf, fun G hG => LinearMap.ext fun p => uniqueRem (hG p) (hf p)⟩

lemma table (F : NFMap σ K) (T : Finset (ExpVec σ)) (p : MvPolynomial σ K)
    (hp : p.support ⊆ T) :
    F p = ∑ t ∈ T, coeff t p • row F t ∧ (F p).support ⊆ positions F T := by
  have e : F p = ∑ t ∈ T, coeff t p • row F t := by
    unfold row
    simp only [← map_smul, ← map_sum, smul_eq_mul, mul_one]
    apply congrArg F
    exact p.as_sum.trans (sum_subset hp fun t _ ht => by
      simp [notMem_support_iff.mp ht])
  refine ⟨e, ?_⟩
  rw [e]
  intro u hu
  by_contra h
  apply mem_support_iff.mp hu
  rw [coeff_sum]
  apply sum_eq_zero
  intro t ht
  rw [coeff_smul, notMem_support_iff.mp (show u ∉ (row F t).support from
    fun h' => h (mem_biUnion.mpr ⟨t,ht,h'⟩)), smul_zero]

lemma avoid [Infinite K] {V : Type} [AddCommGroup V] [Module K V]
    {ι : Type*} [Finite ι] (L : ι → V →ₗ[K] K) (h : ∀ i, ∃ v, L i v ≠ 0) :
    ∃ v, ∀ i, L i v ≠ 0 := by
  by_contra! hn
  have hc : (⋃ i, (LinearMap.ker (L i) : Set V)) = Set.univ := by
    exact Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (hn v)
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun i => LinearMap.ker (L i)) hc
  obtain ⟨v,hv⟩ := h i
  exact hv (LinearMap.mem_ker.mp (hi.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule K V))))

lemma attain [Infinite K] (T : Finset (ExpVec σ)) (W : Finset (TermOrder σ))
    (F : TermOrder σ → NFMap σ K) :
    ∃ p : MvPolynomial σ K, p.support = T ∧
      ∀ j ∈ W, (F j p).support = positions (F j) T := by
  classical
  let V : Submodule K (MvPolynomial σ K) :=
    { carrier := {p | p.support ⊆ T}
      zero_mem' := by simp
      add_mem' := fun hp hq => support_add.trans (union_subset hp hq)
      smul_mem' := fun _ _ hp => support_smul.trans hp }
  have mono (t : ExpVec σ) (ht : t ∈ T) : monomial t (1 : K) ∈ V := by
    change (monomial t (1 : K)).support ⊆ T
    simp [support_monomial, ht]
  let L : (↥T ⊕ (Σ j : ↥W, ↥(positions (F j) T))) → V →ₗ[K] K
    | .inl t => (lcoeff K t.val).comp V.subtype
    | .inr ⟨j,u⟩ => (lcoeff K u.val).comp ((F j).comp V.subtype)
  have h (i) : ∃ v, L i v ≠ 0 := by
    rcases i with t | ⟨j,u⟩
    · refine ⟨⟨_, mono t t.property⟩, ?_⟩
      change coeff t.val (monomial t.val (1 : K)) ≠ 0
      simp
    · obtain ⟨t,ht,hu⟩ := mem_biUnion.mp u.property
      exact ⟨⟨_, mono t ht⟩, mem_support_iff.mp hu⟩
  obtain ⟨p,hp⟩ := avoid L h
  have pt : p.val.support ⊆ T := p.property
  refine ⟨p, Subset.antisymm pt (fun t ht => mem_support_iff.mpr (hp (.inl ⟨t,ht⟩))), ?_⟩
  intro j hj
  exact Subset.antisymm (table (F j) T p pt).2 fun u hu =>
    mem_support_iff.mpr (hp (.inr ⟨⟨j,hj⟩,⟨u,hu⟩⟩))

lemma row_zero {F : NFMap σ K} (h : normal I m F) (t : ExpVec σ) :
    (row F t).support.card = 0 ↔ monomial t (1 : K) ∈ I := by
  rw [card_eq_zero, support_eq_empty]
  constructor
  · intro he
    have hi := (h (monomial t 1)).1
    unfold row at he
    rwa [he, sub_zero] at hi
  · intro hi
    exact uniqueRem (h _) ⟨by simpa using hi, by simp⟩

end OMA.Aux_mo_351529

open OMA.S_mo_351529 OMA.Aux_mo_351529 MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_351529.main := by
  intro σ K _ _ I
  refine ⟨construct I, ?_, ?_, ?_⟩
  · intro m G hg F hf p r
    constructor
    · rintro rfl
      exact ⟨(hf p).1, fun t ht g h => (hf p).2 t ht g (hg.1 g h).1 (hg.1 g h).2⟩
    · rintro ⟨hi,hs⟩
      refine uniqueRem (hf p) ⟨hi, ?_⟩
      intro t ht f hfi hn hle
      obtain ⟨g,hg',hle'⟩ := hg.2 f hfi hn
      exact hs t ht g hg' (hle'.trans hle)
  · intro T m F hf
    refine ⟨table F T, card_biUnion_le, ?_⟩
    intro h
    constructor
    · simpa [work] using (sum_le_sum h)
    · intro m' F' hf'
      apply sum_le_sum
      intro t ht
      by_cases hz : (row F' t).support.card = 0
      · rw [(row_zero hf t).mpr ((row_zero hf' t).mp hz)]
        exact Nat.zero_le _
      · exact (h t ht).trans (Nat.one_le_iff_ne_zero.mpr hz)
  · intro T W hw F _
    exact ⟨W.exists_min_image (fun j => work (F j) T) hw,
      W.exists_min_image (fun j => (positions (F j) T).card) hw,
      fun _ => attain T W F⟩

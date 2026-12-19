import OMAStatements.S_mo_371302
import Mathlib

/-!
A proper intermediate field has degree at most n divided by its least prime
factor. All elements of any given degree lie among the roots of one polynomial.
A geometric sum therefore bounds the vectors forbidden at each extension step.
A fixed field of a subgroup of prime order gives the matching upper bound.
-/

open Module Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_371302.main := by
  classical
  intro K L _ _ _ _ hn
  let _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite L
  let n := finrank K L
  let p := n.minFac
  let d := n / p
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hp : p.Prime := Nat.minFac_prime (by unfold n; omega)
  have hdeg (E : IntermediateField K L) (he : E ≠ ⊤) : finrank K E ≤ d := by
    have ht : finrank K E * finrank E L = n := Module.finrank_mul_finrank K E L
    have hne : finrank E L ≠ 1 := mt IntermediateField.finrank_eq_one_iff_eq_top.mp he
    have hpos := Module.finrank_pos (R := E) (M := L)
    have hle : p ≤ finrank E L :=
      Nat.minFac_le_of_dvd (by omega) ⟨_, ht.symm.trans (Nat.mul_comm _ _)⟩
    exact (Nat.le_div_iff_mul_le hp.pos).2 ((Nat.mul_le_mul_left _ hle).trans_eq ht)
  let R (i : ℕ) := (X ^ (q ^ i) - X : L[X]).roots.toFinset
  let S := (Finset.range (d+1)).biUnion R
  have hS (E : IntermediateField K L) (he : E ≠ ⊤) (x : L) (hx : x ∈ E) : x ∈ S := by
    let _ := Fintype.ofFinite E
    refine Finset.mem_biUnion.mpr ⟨finrank K E, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hdeg E he)), ?_⟩
    have hpow : q ^ finrank K E = Fintype.card E := Module.card_eq_pow_finrank.symm
    unfold R
    rw [hpow, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L
      Fintype.one_lt_card), IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact congrArg (fun y : E => (y : L)) (FiniteField.pow_card (⟨x,hx⟩ : E))
  have hs : S.card < q ^ (d+1) := by
    have geom (m : ℕ) : ∑ i ∈ Finset.range m, q ^ i < q ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        exact (Nat.add_lt_add_right ih _).trans_le (by
          rw [← mul_two]
          exact Nat.mul_le_mul_left _ hq)
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans ?_) (geom (d+1))
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 0
    · simp [R, hi]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq L hi hq))
  have build (k : ℕ) (hk : k ≤ n - d) :
      ∃ V : Submodule K L, finrank K V = k ∧
        ∀ E : IntermediateField K L, E ≠ ⊤ → ∀ x ∈ V, x ∈ E → x = 0 := by
    induction k with
    | zero => exact ⟨⊥, finrank_bot K L, fun _ _ _ hx _ => hx⟩
    | succ k ih =>
      obtain ⟨V,hV,hgood⟩ := ih (by omega)
      let _ := Fintype.ofFinite V
      let B := (S ×ˢ (Finset.univ : Finset V)).image (fun z => z.1 - (z.2 : L))
      have hb : B.card < (Finset.univ : Finset L).card := by
        refine lt_of_le_of_lt Finset.card_image_le ?_
        rw [Finset.card_product, Finset.card_univ, Finset.card_univ,
          Module.card_eq_pow_finrank (K := K) (V := V), hV,
          Module.card_eq_pow_finrank (K := K) (V := L)]
        change S.card * q ^ k < q ^ n
        apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs (by positivity : 0 < q ^ k))
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
      have avoid (E : IntermediateField K L) (he : E ≠ ⊤) (w : L) (hw : w ∈ V)
          (h : v + w ∈ E) : False := by
        apply hv
        exact Finset.mem_image.mpr ⟨(v+w, ⟨w, hw⟩), Finset.mem_product.mpr
          ⟨hS E he _ h, Finset.mem_univ _⟩, add_sub_cancel_right _ _⟩
      have hbot : (⊥ : IntermediateField K L) ≠ ⊤ := by
        intro h
        have h' := congrArg (fun E : IntermediateField K L => finrank K E) h
        simp at h'
        omega
      have hv' : v ∉ V := fun h => avoid ⊥ hbot (-v) (V.neg_mem h) (by simp)
      refine ⟨V ⊔ Submodule.span K {v}, (Submodule.finrank_sup_span_singleton hv').trans
        (by rw [hV]), ?_⟩
      intro E he x hx hxe
      obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      by_cases ha : a = 0
      · simp only [ha, zero_smul, add_zero] at hxe ⊢
        exact hgood E he w hw hxe
      exfalso
      apply avoid E he (a⁻¹ • w) (V.smul_mem _ hw)
      have hh := E.toSubalgebra.toSubmodule.smul_mem a⁻¹ hxe
      rw [smul_add, inv_smul_smul₀ ha, add_comm] at hh
      exact hh
  constructor
  · obtain ⟨V,hV,hgood⟩ := build (n-d) le_rfl
    refine ⟨V,hV,fun x hx hne => ?_⟩
    by_contra he
    exact hne (hgood _ he x hx (IntermediateField.subset_adjoin K _ (Set.mem_singleton x)))
  rintro k ⟨V, rfl, hV⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card (L ≃ₐ[K] L) := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Nat.minFac_dvd n
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have he : finrank E L = p := by
    unfold E
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hg]
  have hne : E ≠ ⊤ := by
    intro h
    exact hp.ne_one (he.symm.trans (IntermediateField.finrank_eq_one_iff_eq_top.mpr h))
  have hd : finrank K E = d := by
    have ht := Module.finrank_mul_finrank K E L
    rw [he] at ht
    unfold d n
    rw [← ht, Nat.mul_div_cancel _ hp.pos]
  let W := E.toSubalgebra.toSubmodule
  have hi : V ⊓ W = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra h
    have hh : IntermediateField.adjoin K {x} ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx.2)
    rw [hV x hx.1 h] at hh
    exact hne (top_unique hh)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hi, finrank_bot, add_zero] at hh
  have hu := (V ⊔ W).finrank_le
  rw [hh, show finrank K W = d from hd] at hu
  change finrank K V ≤ n - d
  change finrank K V + d ≤ n at hu
  omega

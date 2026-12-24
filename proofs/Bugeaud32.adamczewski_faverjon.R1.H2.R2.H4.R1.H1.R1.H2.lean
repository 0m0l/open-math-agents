import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1
import Mathlib

open scoped BigOperators

private lemma sum_insert_coe {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a : α} {B : Finset α} (ha : a ∉ B) (f : ↥(insert a B) → M) :
    ∑ y : ↥(insert a B), f y =
      f ⟨a, Finset.mem_insert_self a B⟩ +
        ∑ z : B, f ⟨z.1, Finset.mem_insert_of_mem z.2⟩ := by
  change ∑ y ∈ (insert a B).attach, f y =
    f ⟨a, Finset.mem_insert_self a B⟩ + ∑ z ∈ B.attach, f ⟨z.1, Finset.mem_insert_of_mem z.2⟩
  rw [Finset.attach_insert, Finset.sum_insert]
  · congr 1
    refine Finset.sum_image fun x₁ _ x₂ _ h => ?_
    exact Subtype.ext (congrArg (fun y : ↥(insert a B) => y.1) h)
  · simp [ha]

private lemma exists_finset_q_basis {α : Type*} [DecidableEq α] (g : α → ℝ) (F : Finset α) :
    ∃ B : Finset α,
      LinearIndependent ℚ (fun x : B => g x.1) ∧
      ∀ u ∈ F, ∃ c : B → ℚ, g u = ∑ x : B, c x • g x.1 := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, fun _ h => (Finset.notMem_empty _ h).elim⟩
    rw [linearIndependent_iff']
    intro s _ _ x _
    exact (Finset.notMem_empty x.1 x.2).elim
  | insert a F ha ih =>
    obtain ⟨B, hli, hspan⟩ := ih
    by_cases hex : ∃ c : B → ℚ, g a = ∑ x : B, c x • g x.1
    · refine ⟨B, hli, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huF
      · exact hex
      · exact hspan u huF
    · have haB : a ∉ B := by
        intro ha'
        refine hex ⟨fun x => if x.1 = a then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨a, ha'⟩
          (fun b _ hne => by simp [Subtype.ext_iff.not.mp hne])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      refine ⟨insert a B, ?_, ?_⟩
      · rw [linearIndependent_iff']
        intro s c hs x hx
        let c' : ↥(insert a B) → ℚ := fun y => if y ∈ s then c y else 0
        have hs' : ∑ y : ↥(insert a B), c' y • g y.1 = 0 := by
          rw [← hs]
          calc ∑ y : ↥(insert a B), c' y • g y.1
              = ∑ y ∈ s, c' y • g y.1 :=
                (Finset.sum_subset (Finset.subset_univ s) fun y _ hys => by simp [c', hys]).symm
            _ = ∑ y ∈ s, c y • g y.1 :=
                Finset.sum_congr rfl fun y hy => by simp [c', hy]
        rw [sum_insert_coe haB] at hs'
        let a_el : ↥(insert a B) := ⟨a, Finset.mem_insert_self a B⟩
        have hca : c' a_el = 0 := by
          by_contra h0
          refine hex ⟨fun z => -(c' a_el)⁻¹ * c' ⟨z.1, Finset.mem_insert_of_mem z.2⟩, ?_⟩
          have h1 : c' a_el • g a =
              -(∑ z : B, c' ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • g z.1) :=
            eq_neg_of_add_eq_zero_left hs'
          have h2 := congrArg (fun r : ℝ => (c' a_el)⁻¹ • r) h1
          rw [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_neg, Finset.smul_sum,
            ← Finset.sum_neg_distrib] at h2
          refine h2.trans (Finset.sum_congr rfl fun z _ => ?_)
          simp [Rat.smul_def]
          ring
        change c' a_el = 0 at hca
        have hs'' : ∑ z : B, c' ⟨z.1, Finset.mem_insert_of_mem z.2⟩ • g z.1 = 0 := by
          simpa [a_el, hca] using hs'
        by_cases hxa : x = a_el
        · subst hxa; simpa [c', hx] using hca
        · have hxB : x.1 ∈ B := (Finset.mem_insert.mp x.2).resolve_left
            (fun h => hxa (Subtype.ext h))
          have hz0 := linearIndependent_iff'.mp hli Finset.univ
            (fun z => c' ⟨z.1, Finset.mem_insert_of_mem z.2⟩) hs''
            ⟨x.1, hxB⟩ (Finset.mem_univ _)
          simpa [c', hx] using hz0
      · intro u hu
        rcases Finset.mem_insert.mp hu with h_ua | huF
        · subst h_ua
          refine ⟨fun y => if y.1 = u then 1 else 0, ?_⟩
          rw [sum_insert_coe haB]
          have h0 : ∑ z : B, (if z.1 = u then (1 : ℚ) else 0) • g z.1 = 0 :=
            Finset.sum_eq_zero fun z _ => by
              have hne : z.1 ≠ u := fun h => haB (h ▸ z.2)
              simp [hne]
          rw [h0, add_zero]
          simp
        · obtain ⟨c, hc⟩ := hspan u huF
          refine ⟨fun y => if hy : y.1 ∈ B then c ⟨y.1, hy⟩ else 0, ?_⟩
          rw [sum_insert_coe haB]
          simpa [haB] using hc

private lemma prod_sub_mem_ideal {R : Type*} [CommRing R] {ι : Type*} (I : Ideal R)
    (t : Finset ι) (a b : ι → R) (h : ∀ i ∈ t, a i - b i ∈ I) :
    (∏ i ∈ t, a i) - (∏ i ∈ t, b i) ∈ I := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have h1 : (a j - b j) * (∏ i ∈ s, a i) ∈ I :=
      I.mul_mem_right _ (h j (Finset.mem_insert_self j s))
    have h2 : b j * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) ∈ I :=
      I.mul_mem_left _ (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    convert I.add_mem h1 h2 using 1
    ring

private lemma prod_monomial_one {σ : Type*} {ι : Type*} (s : Finset ι) (f : ι → (σ →₀ ℕ)) :
    (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : ℚ)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (1 : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]

theorem OMA.solution :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1_H1_R1.H2
  intro r q n v hdisj S hS
  let T := Set.range q
  let Φ : T → Type := fun t => Σ i : {i : Fin r // q i = t.1}, Fin (n i.1)
  let incl : ∀ t : T, Φ t → Σ j : Fin r, Fin (n j) := fun _ p => ⟨p.1.1, p.2⟩
  have hincl_inj : ∀ t : T, Function.Injective (incl t) := by
    intro t p₁ p₂ h
    have hi : p₁.1.1 = p₂.1.1 := congrArg Sigma.fst h
    cases p₁ with
    | mk i₁ u₁ =>
      cases p₂ with
      | mk i₂ u₂ =>
        have hi' : i₁ = i₂ := Subtype.ext hi
        subst hi'
        exact congrArg (Sigma.mk i₁) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let I : Ideal (MvPolynomial (Σ i : Fin r, Fin (n i)) ℚ) :=
    Ideal.span {S' | ∃ (t : T) (U : MvPolynomial (Φ t) ℚ),
      S' = MvPolynomial.rename (incl t) U ∧ MvPolynomial.aeval (fun p => v p.1.1 p.2) U = 0}
  let slice : ((Σ i : Fin r, Fin (n i)) →₀ ℕ) → ∀ t : T, (Φ t →₀ ℕ) :=
    fun d t => Finsupp.equivFunOnFinite.symm (fun p => d (incl t p))
  have hmon_fac : ∀ (d : (Σ i : Fin r, Fin (n i)) →₀ ℕ) (c : ℚ),
      MvPolynomial.monomial d c =
        MvPolynomial.C c * ∏ t : T,
          MvPolynomial.rename (incl t) (MvPolynomial.monomial (slice d t) (1 : ℚ)) := by
    intro d c
    simp_rw [MvPolynomial.rename_monomial]
    rw [prod_monomial_one, MvPolynomial.C_mul_monomial, mul_one]
    congr 2
    ext ⟨i, u⟩
    let t₀ : T := ⟨q i, ⟨i, rfl⟩⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t₀]
    · have h1 : (⟨i, u⟩ : Σ j : Fin r, Fin (n j)) = incl t₀ ⟨⟨i, rfl⟩, u⟩ := rfl
      rw [h1, Finsupp.mapDomain_apply (hincl_inj t₀)]
      simp [slice, incl]
    · intro t _ htt₀
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨p, hp⟩
      have hpi : p.1.1 = i := congrArg Sigma.fst hp
      have hqi : q i = t.1 := hpi ▸ p.1.2
      exact htt₀ (Subtype.ext hqi.symm)
    · intro ht₀
      exact (ht₀ (Finset.mem_univ t₀)).elim
  let vf : ∀ t : T, Φ t → ℝ := fun _ p => v p.1.1 p.2
  have hB := fun t : T => exists_finset_q_basis (MvPolynomial.aeval (vf t))
    (S.support.image (fun d => MvPolynomial.monomial (slice d t) (1 : ℚ)))
  choose B hB_li hB_span using hB
  have hα : ∀ (t : T) (d : (Σ j : Fin r, Fin (n j)) →₀ ℕ), d ∈ S.support →
      ∃ c : B t → ℚ, MvPolynomial.aeval (vf t) (MvPolynomial.monomial (slice d t) (1 : ℚ)) =
        ∑ x : B t, c x • MvPolynomial.aeval (vf t) x.1 :=
    fun t d hd => hB_span t _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  choose α hα_eq using hα
  have hdiff_mem : ∀ d (hd : d ∈ S.support),
      MvPolynomial.monomial d (MvPolynomial.coeff d S) -
        ∑ idx : (∀ t : T, B t),
          MvPolynomial.C (MvPolynomial.coeff d S * ∏ t : T, α t d hd (idx t)) *
            ∏ t : T, MvPolynomial.rename (incl t) (idx t).1 ∈ I := by
    intro d hd
    rw [hmon_fac]
    have hblk : ∀ t ∈ (Finset.univ : Finset T),
        MvPolynomial.rename (incl t) (MvPolynomial.monomial (slice d t) (1 : ℚ)) -
          ∑ x : B t, MvPolynomial.C (α t d hd x) * MvPolynomial.rename (incl t) x.1 ∈ I := by
      intro t _
      let U : MvPolynomial (Φ t) ℚ :=
        MvPolynomial.monomial (slice d t) (1 : ℚ) - ∑ x : B t, MvPolynomial.C (α t d hd x) * x.1
      have hU0 : MvPolynomial.aeval (vf t) U = 0 := by
        simp only [U, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, eq_ratCast, hα_eq t d hd,
          Rat.smul_def, sub_self]
      have hmemI : MvPolynomial.rename (incl t) U ∈ I :=
        Ideal.subset_span ⟨t, U, rfl, hU0⟩
      convert hmemI using 1
      simp only [U, map_sub, map_sum, map_mul, MvPolynomial.rename_C]
    have hprodI := I.mul_mem_left (MvPolynomial.C (MvPolynomial.coeff d S))
      (prod_sub_mem_ideal I Finset.univ _ _ hblk)
    convert hprodI using 1
    rw [mul_sub, Fintype.prod_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
  let γ : (∀ t : T, B t) → ℚ := fun idx =>
    ∑ d ∈ S.support.attach, MvPolynomial.coeff d.1 S * ∏ t : T, α t d.1 d.2 (idx t)
  have hS_diff : S - ∑ idx : (∀ t : T, B t),
      MvPolynomial.C (γ idx) * ∏ t : T, MvPolynomial.rename (incl t) (idx t).1 ∈ I := by
    have hsumI := I.sum_mem (t := S.support.attach) fun d _ => hdiff_mem d.1 d.2
    convert hsumI using 1
    rw [Finset.sum_sub_distrib]
    congr 1
    · conv_lhs => rw [MvPolynomial.as_sum S]
      exact (Finset.sum_attach S.support _).symm
    · simp only [γ, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
  have hI_ker : ∀ W ∈ I, MvPolynomial.aeval (fun p : Σ i : Fin r, Fin (n i) => v p.1 p.2) W = 0 := by
    intro W hW
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hW
    rintro _ ⟨t, U, rfl, hU⟩
    rw [MvPolynomial.aeval_rename]
    exact hU
  have hlin0 : ∑ idx : (∀ t : T, B t),
      γ idx • (∏ t : T, MvPolynomial.aeval (vf t) (idx t).1) = 0 := by
    have h0 := hI_ker _ hS_diff
    rw [map_sub, hS, zero_sub, neg_eq_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, Rat.smul_def, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [MvPolynomial.aeval_rename]
    rfl
  let e : ∀ t : T, B t ≃ Fin (B t).card := fun t => (B t).equivFin
  let P : ∀ t : T, Fin (B t).card → MvPolynomial (Φ t) ℚ :=
    fun t k => ((e t).symm k).1
  have hPli : ∀ t : T, LinearIndependent ℚ (fun k : Fin (B t).card =>
      MvPolynomial.aeval (vf t) (P t k)) :=
    fun t => (hB_li t).comp ((e t).symm) (e t).symm.injective
  have hprod_li := hdisj (fun t => (B t).card) P hPli
  let eqv : (∀ t : T, B t) ≃ (∀ t : T, Fin (B t).card) := Equiv.piCongrRight e
  have hli_B : LinearIndependent ℚ (fun idx : (∀ t : T, B t) =>
      ∏ t : T, MvPolynomial.aeval (vf t) (idx t).1) := by
    have hfun : (fun idx : (∀ t : T, B t) => ∏ t : T, MvPolynomial.aeval (vf t) (idx t).1) =
        (fun idx' : (∀ t : T, Fin (B t).card) =>
          ∏ t : T, MvPolynomial.aeval (vf t) (P t (idx' t))) ∘ eqv := by
      funext idx
      dsimp [P, eqv, Equiv.piCongrRight]
      refine Finset.prod_congr rfl fun t _ => by rw [(e t).symm_apply_apply]
    rw [hfun]
    exact hprod_li.comp eqv eqv.injective
  have hγ0 : ∀ idx : (∀ t : T, B t), γ idx = 0 := fun idx =>
    linearIndependent_iff'.mp hli_B Finset.univ γ hlin0 idx (Finset.mem_univ _)
  have hsum0 : (∑ idx : (∀ t : T, B t),
      MvPolynomial.C (γ idx) * ∏ t : T, MvPolynomial.rename (incl t) (idx t).1) = 0 :=
    Finset.sum_eq_zero fun idx _ => by rw [hγ0 idx, map_zero, zero_mul]
  rwa [hsum0, sub_zero] at hS_diff

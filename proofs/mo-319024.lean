import OMAStatements.S_mo_319024
open Algebra renaming smul_def → 𝒰,IsSeparable → 𝒶,Etale → 𝒻,ofId → 𝒾,IsIntegral → 𝓁,IsAlgebraic → 𝓙,FormallyEtale → 𝓥,FinitePresentation → 𝔞,linearMap → 𝕁,toSMul → Ă,algebraMap_self → ă
open Algebra.Etale renaming comp → 𝔄,of_restrictScalars → 𝕢,of_equiv → 𝕣
open Algebra.FormallyEtale renaming iff_of_surjective → 𝓭,iff_exists_algEquiv_prod → 𝕌
open Algebra.IsAlgebraic renaming tower_top → 𝕔,algHom_bijective → 𝕕
open Algebra.IsIntegral renaming isIntegral → 𝓋
open Algebra.IsSeparable renaming isSeparable → 𝓀
open Algebra.TensorProduct renaming lift → 𝒞,lift_tmul → 𝒥,includeRight → 𝒩,lmul' → 𝓜,includeRight_apply → 𝓫,tmul_mul_tmul → 𝓶,quotIdealMapEquivTensorQuot → 𝕂,includeLeft → 𝕃,ext' → 𝕄,congr → 𝕆,comm → 𝕊
open Filter renaming mem_of_superset → 𝔁,comap → 𝕛,mem_iInf_of_finite → Ĥ,mem_iInf_finite → ĥ,biInter_finset_mem → Ħ
open Finite renaming of_equiv → 𝓬,of_surjective → Ģ,of_injective → ģ
open Finset renaming mem_univ → 𝓃,sum_eq_single → 𝓈,mem_erase → 𝓘,univ → 𝓢,mul_prod_erase → 𝓩,sum_congr → 𝓽,mem_image → 𝓾,prod_eq_one → 𝔒,range → 𝔖,mul_sum → 𝔟,mem_biUnion → 𝕀,mem_range → 𝕐,sum_range_succ' → Ē,sum_range_succ → ē,sum_eq_zero → Ĕ,sum_apply → ĕ,smul_sum → Ė,mem_union_right → ė,mem_union_left → Ę,mem_union → ę,mem_coe → Ě,mem_attach → ě,induction_on → Ĝ,finite_toSet → ĝ,eq_of_subset_of_card_le → Ğ,coe_insert → ğ,card_univ → Ġ,card_image_of_injective → ġ
open Fintype renaming ofFinite → 𝓗,sum_equiv → 𝖜,linearIndependent_iff → 𝖝,card_option → 𝖞,card_le_of_injective → 𝖟,card → Ā,bijective_iff_injective_and_card → ā
open Function renaming Injective → 𝒢,Surjective → 𝓂,Bijective → 𝓯,surjective_id → 𝖛
open Matrix renaming GeneralLinearGroup → 𝒜,single → 𝒳,SpecialLinearGroup → 𝒴,single_apply → 𝒷,diagonal → 𝓉,diagonal_apply_ne → 𝓎,diagonal_mul_diagonal → 𝓒,diagonal_apply_eq → 𝓚,det → 𝓠,mul_apply → 𝓪,one_apply_ne → 𝓮,one_mul → 𝓱,mul_one → 𝓲,mul_add → 𝓳,add_mul → 𝓴,diagonal_apply_ne' → 𝓸,add_apply → 𝓼,one_apply_eq → 𝔍,det_diagonal → 𝔎,submatrix_apply → 𝔩,transvection → 𝔴,mul_diagonal → 𝔵,diagonal_mul → 𝔶,ext → 𝔷,submatrix → 𝕍,one_apply → 𝕎,map_apply → 𝕏,of_apply → 𝕓,det_one → 𝕖,zero_apply → ć,transvection_mul_transvection_same → Ĉ,single_neg → ĉ,single_mul_single_same → Ċ,det_zero → ċ,det_unique → Č,det_transvection_of_ne → č,det_succ_row_zero → Ď,det_mul → ď,det_fin_one → Đ,det_eq_zero_of_row_eq_zero → đ
open Matrix.GeneralLinearGroup renaming det → 𝒱,mkOfDetNeZero → 𝓅,coe_mul → 𝔲
open Matrix.SpecialLinearGroup renaming diag2n → 𝓰,mapGL → 𝔯,diagonal_transvection_induction' → 𝔰,coe_mul → 𝔱
open Multiset renaming mem_toFinset → 𝓑,card_singleton → 𝓛,prod_cons → 𝔊,card_add → 𝔑,card_le_card → 𝔧,mem_map → 𝔹,map_map → 𝔾,toFinset_card_le → 𝖑,prod_eq_zero → 𝖒,pmap_eq_map → 𝖓,pmap_congr → 𝖔,mem_filter → 𝖕,map_pmap → 𝖖,induction_on → 𝖗,filter_cons_of_pos → 𝖘,filter_cons_of_neg → 𝖙,card_nsmul → 𝖚
open MvPolynomial renaming X → 𝒬,rename → 𝒯,C → 𝒸,eval → 𝒽,rename_X → 𝓐,optionEquivLeft → 𝓧,eval_X → 𝔀,isEmptyAlgEquiv → 𝔓,ringHom_ext → 𝔘,renameEquiv → 𝔙,rename_C → 𝔜,eval_C → 𝔤,rename_rename → 𝕦,rename_id → 𝕧,optionEquivLeft_X_some → 𝕨,optionEquivLeft_X_none → 𝕩,isUnit_iff_eq_C_of_isReduced → 𝕪,eval_rename → 𝕫
open Nat renaming card_eq_fintype_card → 𝓆,card → 𝓊,sub_add_cancel → 𝓓,card_congr → 𝓨,strong_induction_on → 𝔃,div_add_mod → 𝔢,le_of_dvd → 𝔬,pos_of_ne_zero → 𝕒,mod_eq_of_lt → 𝕙,prime_three → 𝕚,prime_two → 𝕟,le_of_lt → 𝕠,card_pos → 𝕡,Prime → 𝕮
open Polynomial renaming X → 𝒦,C → 𝒪,eval → 𝒲,aeval → 𝒵,eq_C_of_natDegree_eq_zero → 𝒹,monic_X_pow_sub_C → 𝒿,natDegree_X_pow_sub_C → 𝓇,aeval_map_algebraMap → 𝓌,aeval_X → 𝓏,mem_roots → 𝓔,aeval_def → 𝓖,aeval_algHom_apply → 𝓦,natDegree_mul → 𝓵,monic_X_pow → 𝓹,map_ne_zero → 𝓺,coeff_X_pow → 𝓻,derivative → 𝓿,natDegree_eq_zero_of_isUnit → 𝔂,eval_mul → 𝔅,aeval_C → 𝔈,IsRoot → 𝔉,map_X → 𝔏,map_C → 𝔐,degree_X_pow_sub_C → 𝔔,derivative_X_pow → 𝔗,natDegree_map → 𝔚,coeff_C_zero → 𝔛,coeff_C_mul → 𝔡,isUnit_iff → 𝔣,natDegree → 𝔥,coeff_sub → 𝔦,map_sub → 𝔨,eval_X → 𝔭,eval_C → 𝔮,C_1 → 𝔸,splits_iff_exists_multiset → 𝕯,not_isUnit_X → 𝕰,natDegree_le_of_dvd → 𝕱,natDegree_C → 𝕲,monic_X_pow_sub → 𝕳,map_pow → 𝕴,map_multiset_prod → 𝕵,map_mul → 𝕶,map_map → 𝕷,map_injective → 𝕸,mapAlgEquiv → 𝕹,map → 𝕺,leadingCoeff_ne_zero → 𝕻,isUnit_C → 𝕼,irreducible_of_eisenstein_criterion → 𝕽,irreducible_X → 𝕾,eval_sub → 𝕿,eval_pow → 𝖀,eval_multiset_prod → 𝖁,eval_add → 𝖂,eq_of_monic_of_dvd_of_natDegree_le → 𝖃,eq_X_add_C_of_natDegree_le_one → 𝖄,derivative_one → 𝖅,derivative_add → 𝖆,derivative_X → 𝖇,degree_eq_natDegree → 𝖈,coeff_map → 𝖉,coeff_C → 𝖊,card_roots' → 𝖋,aeval_eq_sum_range → 𝖌,X_dvd_iff → 𝖍,C_mul → 𝖎,C_injective → 𝖏
open Polynomial.Monic renaming add_of_left → 𝓣,irreducible_iff_irreducible_map_fraction_map → 𝕜
open Set renaming range → 𝓍,univ → 𝖐
open ZMod renaming natCast_zmod_val → 𝔇,val_add → 𝔳,val_one → 𝕞,card → 𝕬,val_zero → ħ,val_natCast → Ĩ,val_mul → ĩ,val_injective → Ī,val → ī,natCast_eq_zero_iff → Ĭ,intCast_zmod_eq_zero_iff_dvd → ĭ


open scoped TensorProduct Polynomial Matrix IntermediateField
open CategoryTheory ProfiniteGrp

universe u

namespace Mo319024

/-! ### Section 1: Coordinate ring of `GL_n` over a field `K` -/

abbrev Poly (K : Type u) [Field K] (n : ℕ) : Type u :=
  MvPolynomial (Fin n × Fin n) K

noncomputable abbrev detPoly (K : Type u) [Field K] (n : ℕ) : Poly K n :=
  𝓠          (fun i j : Fin n => 𝒬              (R := K) (i, j))

lemma eval_detPoly {K : Type u} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    𝒽                 (fun p : Fin n × Fin n => M p.1 p.2) (detPoly K n) = M.det := by
  refine (RingHom.map_det (𝒽                 fun p : Fin n × Fin n => M p.1 p.2)
    (fun i j : Fin n => 𝒬              (R := K) (i, j))).trans ?_
  congr 1; ext i j
  exact 𝔀                   (i, j)

lemma detPoly_ne_zero (K : Type u) [Field K] (n : ℕ) : detPoly K n ≠ 0 := by
  intro h
  have h1 := eval_detPoly (1 : Matrix (Fin n) (Fin n) K)
  rw [h, map_zero, 𝕖             ] at h1
  exact zero_ne_one h1

lemma not_isUnit_detPoly (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ IsUnit (detPoly K n) := by
  intro hu
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 := eval_detPoly (0 : Matrix (Fin n) (Fin n) K)
  rw [ċ              ] at h0
  have hu' : IsUnit (𝒽                
      (fun p : Fin n × Fin n => (0 : Matrix (Fin n) (Fin n) K) p.1 p.2) (detPoly K n)) :=
    hu.map (𝒽                 _)
  rw [h0] at hu'
  exact not_isUnit_zero hu'

private lemma irreducible_of_ringEquiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) {x : A} (hx : Irreducible (e x)) : Irreducible x := by
  refine ⟨fun hu => hx.not_isUnit (hu.map e.toRingHom), fun a b hab => ?_⟩
  have hmul : e x = e a * e b := by rw [hab, map_mul]
  rcases hx.isUnit_or_isUnit hmul with h | h
  · exact Or.inl (by simpa using h.map e.symm.toRingHom)
  · exact Or.inr (by simpa using h.map e.symm.toRingHom)

private lemma optionSubtypeNe_symm_self {α : Type*} [DecidableEq α] (a : α) :
    (Equiv.optionSubtypeNe a).symm a = none :=
  (Equiv.optionSubtypeNe a).injective (by simp)

private lemma optionSubtypeNe_symm_ne {α : Type*} [DecidableEq α] (a b : α) (h : b ≠ a) :
    (Equiv.optionSubtypeNe a).symm b = some ⟨b, h⟩ :=
  (Equiv.optionSubtypeNe a).injective (by rw [Equiv.apply_symm_apply]; rfl)

private lemma mvPoly_eq_C_of_isUnit {K : Type u} [Field K] {σ : Type*}
    {f : MvPolynomial σ K} (hf : IsUnit f) :
    ∃ c : Kˣ, f = 𝒸              c.val := by
  rcases 𝕪.mp                                         hf with ⟨c, hc, rfl⟩
  exact ⟨hc.unit, rfl⟩

private lemma irreducible_poly_C {S : Type*} [CommRing S] [IsDomain S]
    {q : S} (hq : Irreducible q) : Irreducible (𝒪            q) := by
  refine ⟨fun hu => hq.not_isUnit (𝕼.mp                   hu), fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp [hq.ne_zero] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [hq.ne_zero] at hab
  have hdeg : a.natDegree + b.natDegree = 0 := by
    rw [← 𝓵                        ha0 hb0, ← hab, 𝕲                     ]
  rw [𝒹                                    (show a.natDegree = 0 by omega),
    𝒹                                    (show b.natDegree = 0 by omega)] at hab ⊢
  rw [← 𝖎               ] at hab
  rcases hq.isUnit_or_isUnit (𝖏                      hab) with h | h
  · exact Or.inl (h.map 𝒪           )
  · exact Or.inr (h.map 𝒪           )

private lemma exists_split_var_equiv (K : Type u) [Field K] {α : Type*} [DecidableEq α]
    (a₀ : α) :
    ∃ e : MvPolynomial α K ≃ₐ[K] (MvPolynomial {a : α // a ≠ a₀} K)[X],
      e (𝒬              a₀) = 𝒦            ∧
      ∀ (a : α) (ha : a ≠ a₀), e (𝒬              a) = 𝒪            (𝒬              ⟨a, ha⟩) := by
  let e : MvPolynomial α K ≃ₐ[K] (MvPolynomial {a : α // a ≠ a₀} K)[X] :=
    (𝔙                        K (Equiv.optionSubtypeNe a₀).symm).trans
      (𝓧                            K {a : α // a ≠ a₀})
  refine ⟨e, ?_, ?_⟩
  · change (𝓧                            K _)
      (𝒯                   (Equiv.optionSubtypeNe a₀).symm (𝒬              a₀)) = 𝒦           
    rw [𝓐                    , optionSubtypeNe_symm_self, 𝕩                                  ]
  · intro a ha
    change (𝓧                            K _)
      (𝒯                   (Equiv.optionSubtypeNe a₀).symm (𝒬              a)) = _
    rw [𝓐                    , optionSubtypeNe_symm_ne a₀ a ha,
      𝕨                                  ]

private lemma irreducible_rename_aux {K : Type u} [Field K] {σ : Type*} [Finite σ]
    {p : MvPolynomial σ K} (hp : Irreducible p) :
    ∀ (d : ℕ) {τ : Type*} [Finite τ] (ι : σ → τ), 𝒢                  ι →
      𝓊        {t : τ // t ∉ 𝓍         ι} = d → Irreducible (𝒯                   ι p) := by
  intro d
  induction d with
  | zero =>
      intro τ _ ι hι h0
      have hsurj : 𝓂                   ι := by
        intro t
        by_contra hnt
        haveI : Nonempty {x : τ // x ∉ 𝓍         ι} := ⟨⟨t, hnt⟩⟩
        have : 0 < 𝓊        {x : τ // x ∉ 𝓍         ι} := 𝕡           
        omega
      let bij : σ ≃ τ := Equiv.ofBijective ι ⟨hι, hsurj⟩
      have : ∃ eqv : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K,
          eqv.symm (𝒯                   ι p) = p :=
        ⟨𝔙                        K bij, by
          change 𝒯                   bij.symm (𝒯                   ι p) = p
          rw [𝕦                         ]
          have h1 : (bij.symm ∘ ι) = id := funext fun x => bij.symm_apply_apply x
          rw [h1, 𝕧                     ]; rfl⟩
      rcases this with ⟨eqv, heq⟩
      exact irreducible_of_ringEquiv eqv.symm.toRingEquiv (by
        change Irreducible (eqv.symm (𝒯                   ι p)); rwa [heq])

  | succ d ih =>
      intro τ _ ι hι hsucc
      have hne : Nonempty {x : τ // x ∉ 𝓍         ι} := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have := @Nat.card_of_isEmpty _ hemp
        omega
      rcases hne with ⟨⟨t₀, ht₀⟩⟩
      letI : DecidableEq τ := Classical.decEq τ
      let τ' := {t : τ // t ≠ t₀}
      let ι' : σ → τ' := fun s => ⟨ι s, fun h => ht₀ ⟨s, h⟩⟩
      have hι' : 𝒢                  ι' := fun s₁ s₂ h => hι (congr_arg Subtype.val h)
      have hcard' : 𝓊        {y : τ' // y ∉ 𝓍         ι'} = d := by
        let eqc : Option {y : τ' // y ∉ 𝓍         ι'} ≃ {x : τ // x ∉ 𝓍         ι} :=
          { toFun := fun o => Option.casesOn o ⟨t₀, ht₀⟩ fun y =>
              ⟨y.1.1, fun ⟨s, hs⟩ => y.2 ⟨s, Subtype.ext hs⟩⟩
            invFun := fun x =>
              if h : x.1 = t₀ then none
              else some ⟨⟨x.1, h⟩, fun ⟨s, hs⟩ => x.2 ⟨s, congr_arg Subtype.val hs⟩⟩
            left_inv := fun o => by
              rcases o with _ | ⟨⟨t, ht⟩, hy⟩
              · simp
              · simp [ht]
            right_inv := fun ⟨x, hx⟩ => by by_cases h : x = t₀ <;> simp [h] }
        have hce := 𝓨              eqc
        letI : Fintype {y : τ' // y ∉ 𝓍         ι'} := 𝓗                _
        letI : Fintype {x : τ // x ∉ 𝓍         ι} := 𝓗                _
        rw [hsucc, 𝓆                       , 𝖞                  ] at hce
        rw [𝓆                       ]
        omega
      have ihp : Irreducible (𝒯                   ι' p) := ih ι' hι' hcard'
      rcases exists_split_var_equiv K t₀ with ⟨e, _, hene⟩
      have he : e (𝒯                   ι p) = 𝒪            (𝒯                   ι' p) := by
        have hcomp : e.toRingHom.comp (𝒯                   ι).toRingHom =
            (𝒪            : MvPolynomial τ' K →+* (MvPolynomial τ' K)[X]).comp
              (𝒯                   ι').toRingHom := by
          apply 𝔘                       
          · intro c
            change e (𝒯                   ι (𝒸              c)) =
              𝒪            (𝒯                   ι' (𝒸              c))
            rw [𝔜                    , 𝔜                    ]
            exact e.commutes c
          · intro s
            have hne' : ι s ≠ t₀ := fun h => ht₀ ⟨s, h⟩
            change e (𝒯                   ι (𝒬              s)) =
              𝒪            (𝒯                   ι' (𝒬              s))
            rw [𝓐                    , 𝓐                    , hene (ι s) hne']
        exact RingHom.congr_fun hcomp p
      exact irreducible_of_ringEquiv e.toRingEquiv (by
        change Irreducible (e (𝒯                   ι p)); rw [he]; exact irreducible_poly_C ihp)

private lemma irreducible_rename_of_injective {K : Type u} [Field K] {σ τ : Type*}
    [Finite σ] [Finite τ] (ι : σ → τ) (hι : 𝒢                  ι)
    {p : MvPolynomial σ K} (hp : Irreducible p) :
    Irreducible (𝒯                   ι p) :=
  irreducible_rename_aux hp _ ι hι rfl

private lemma irreducible_linear_over_domain {S : Type*} [CommRing S] [IsDomain S]
    {q r : S} (hq : Irreducible q) (hqr : ¬ q ∣ r) :
    Irreducible (𝒪            q * 𝒦            + 𝒪            r) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hdeg : (𝒪            q * 𝒦            + 𝒪            r).natDegree = 1 := by
    compute_degree!
  refine ⟨fun hu => by have := 𝔂                                      hu; omega, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl; simp at hab
    have := congr_arg 𝔥                    hab; simp [hdeg] at this
  have hb0 : b ≠ 0 := by
    rintro rfl; simp at hab
    have := congr_arg 𝔥                    hab; simp [hdeg] at this
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← 𝓵                        ha0 hb0, ← hab, hdeg]
  have aux : ∀ (x y : S[X]), x.natDegree = 0 →
      𝒪            q * 𝒦            + 𝒪            r = x * y → IsUnit x := by
    intro x y hx hxy
    rw [𝒹                                    hx] at hxy ⊢
    have hlead : x.coeff 0 * y.coeff 1 = q := by
      have := congr_arg (fun p : S[X] => p.coeff 1) hxy
      simpa [𝔡                     ] using this.symm
    have hconst : x.coeff 0 * y.coeff 0 = r := by
      have := congr_arg (fun p : S[X] => p.coeff 0) hxy
      simpa [𝔡                     ] using this.symm
    rcases hq.isUnit_or_isUnit hlead.symm with hux | huy
    · exact hux.map 𝒪           
    · exfalso; apply hqr
      rcases huy with ⟨u, hu⟩
      refine ⟨↑u⁻¹ * y.coeff 0, ?_⟩
      rw [← hlead, ← hu]
      calc r = x.coeff 0 * y.coeff 0 := hconst.symm
        _ = x.coeff 0 * (u.val * ↑u⁻¹) * y.coeff 0 := by simp
        _ = x.coeff 0 * u.val * (↑u⁻¹ * y.coeff 0) := by ring
  by_cases ha : a.natDegree = 0
  · exact Or.inl (aux a b ha hab)
  · exact Or.inr (aux b a (by omega) (by rw [mul_comm b a]; exact hab))

private lemma eval_eq_eval₂_of_split {K : Type u} [Field K] {σ : Type*} [DecidableEq σ]
    (p₀ : σ) (v : σ → K) (hv0 : v p₀ = 0)
    (e : MvPolynomial σ K ≃ₐ[K] (MvPolynomial {p : σ // p ≠ p₀} K)[X])
    (he0 : e (𝒬              p₀) = 𝒦           )
    (hene : ∀ p (hp : p ≠ p₀), e (𝒬              p) = 𝒪            (𝒬              ⟨p, hp⟩))
    (f : MvPolynomial σ K) :
    𝒽                 v f =
      Polynomial.eval₂ (𝒽                 fun q : {p : σ // p ≠ p₀} => v q.1) 0 (e f) := by
  let ev : MvPolynomial {p : σ // p ≠ p₀} K →+* K := 𝒽                 fun q => v q.1
  let evP : (MvPolynomial {p : σ // p ≠ p₀} K)[X] →+* K := Polynomial.eval₂RingHom ev 0
  suffices hcomp : 𝒽                 v = evP.comp e.toRingHom from RingHom.congr_fun hcomp f
  apply 𝔘                       
  · intro c
    have hc : e (𝒸              c) = 𝒪            (𝒸              c) := e.commutes c
    change 𝒽                 v (𝒸              c) = Polynomial.eval₂ ev 0 (e (𝒸              c))
    rw [hc, Polynomial.eval₂_C, 𝔤                  ]
    exact (𝔤                   (R := K) (σ := {q : σ // q ≠ p₀}) (f := fun q => v q.1) c).symm
  · intro p
    change 𝒽                 v (𝒬              p) = Polynomial.eval₂ ev 0 (e (𝒬              p))
    rw [𝔀                  ]
    by_cases hp : p = p₀
    · subst hp; rw [he0, Polynomial.eval₂_X, hv0]
    · rw [hene p hp, Polynomial.eval₂_C]
      exact (𝔀                   (R := K) (f := fun q : {q : σ // q ≠ p₀} => v q.1)
        (⟨p, hp⟩ : {q : σ // q ≠ p₀})).symm

lemma irreducible_detPoly (K : Type u) [Field K] :
    ∀ {n : ℕ}, 0 < n → Irreducible (detPoly K n)
  | 0, hn => absurd hn (lt_irrefl 0)
  | 1, _ => by
      have hd : detPoly K 1 = 𝒬              ((0 : Fin 1), (0 : Fin 1)) :=
        Đ                  (fun i j : Fin 1 => 𝒬              (R := K) (i, j))
      rw [hd]
      have : IsEmpty {b : Fin 1 × Fin 1 // b ≠ (0, 0)} :=
        ⟨fun ⟨⟨a, b⟩, h⟩ => h (by fin_cases a; fin_cases b; rfl)⟩
      rcases exists_split_var_equiv K ((0 : Fin 1), (0 : Fin 1)) with ⟨e₀, he₀, _⟩
      let e : MvPolynomial (Fin 1 × Fin 1) K ≃ₐ[K] K[X] :=
        e₀.trans (𝕹                      (𝔓                            K _))
      have he : e (𝒬              (0, 0)) = 𝒦            := by
        change 𝕺              (𝔓                            K _).toRingHom
          (e₀ (𝒬              (0, 0))) = 𝒦           
        rw [he₀, 𝔏               ]
      exact irreducible_of_ringEquiv e.toRingEquiv (by
        change Irreducible (e (𝒬              (0, 0))); rw [he]; exact 𝕾                       )
  | m + 2, _ => by
      have ih : Irreducible (detPoly K (m + 1)) := irreducible_detPoly K (Nat.succ_pos m)
      let p₀ : Fin (m + 2) × Fin (m + 2) := (0, 0)
      let S := MvPolynomial {p : Fin (m + 2) × Fin (m + 2) // p ≠ p₀} K
      rcases exists_split_var_equiv K p₀ with ⟨e, heX0, heXne⟩
      let ι : Fin (m + 1) × Fin (m + 1) → {p : Fin (m + 2) × Fin (m + 2) // p ≠ p₀} :=
        fun q => ⟨(q.1.succ, q.2.succ), fun h => Fin.succ_ne_zero q.1 (congr_arg Prod.fst h)⟩
      have hι : 𝒢                  ι := by
        intro q₁ q₂ h
        have h' := Subtype.ext_iff.mp h
        exact Prod.ext (Fin.succ_injective _ (congr_arg Prod.fst h'))
          (Fin.succ_injective _ (congr_arg Prod.snd h'))
      let M₀ : S := 𝒯                   ι (detPoly K (m + 1))
      have hM₀_irr : Irreducible M₀ := irreducible_rename_of_injective ι hι ih

      let B : S := ∑ j : Fin (m + 1),
        (-1 : S) ^ (j.succ : ℕ) *
          𝒬              ⟨(0, j.succ), fun h => Fin.succ_ne_zero j (congr_arg Prod.snd h)⟩ *
          𝓠          (fun (a b : Fin (m + 1)) =>
            𝒬              (R := K)
              ⟨(a.succ, Fin.succAbove j.succ b),
                fun h => Fin.succ_ne_zero a (congr_arg Prod.fst h)⟩)
      have hdecomp : e (detPoly K (m + 2)) = 𝒪            M₀ * 𝒦            + 𝒪            B := by
        have hexp := Ď                       
          (fun i j : Fin (m + 2) => 𝒬              (R := K) (i, j))
        refine (congr_arg e hexp).trans ?_
        rw [Fin.sum_univ_succ, map_add]
        congr 1
        · simp only [Fin.val_zero, pow_zero, one_mul, map_mul]
          rw [show (𝒬              ((0 : Fin (m + 2)), (0 : Fin (m + 2))) : Poly K (m + 2)) =
            𝒬              p₀ from rfl, heX0, mul_comm]
          congr 1
          rw [show e (𝓠          _) = e.toRingHom (𝓠          _) from rfl,
            RingHom.map_det e.toRingHom]
          have hmat : e.toRingHom.mapMatrix
              (𝕍                (fun i j : Fin (m + 2) => 𝒬              (R := K) (i, j))
                Fin.succ (Fin.succAbove 0)) =
              (𝒪            : S →+* S[X]).mapMatrix
                (fun a b : Fin (m + 1) => 𝒬              (ι (a, b))) := by
            refine 𝔷          fun a b => ?_
            simp only [RingHom.mapMatrix_apply, 𝕏               , 𝔩                     ,
              Fin.succAbove_zero]
            exact heXne (a.succ, b.succ) (fun h => Fin.succ_ne_zero a (congr_arg Prod.fst h))
          rw [hmat]
          refine ((𝒪            : S →+* S[X]).map_det
            (fun a b : Fin (m + 1) => 𝒬              (ι (a, b)))).symm.trans ?_
          congr 1
          have hren : (fun a b : Fin (m + 1) => 𝒬              (R := K) (ι (a, b))) =
              (𝒯                   ι).toRingHom.mapMatrix
                (fun a b : Fin (m + 1) => 𝒬              (R := K) (a, b)) :=
            𝔷          fun a b => (𝓐                     (R := K) ι (a, b)).symm
          rw [hren]
          exact (RingHom.map_det (𝒯                   (R := K) ι).toRingHom
            (fun a b : Fin (m + 1) => 𝒬              (R := K) (a, b))).symm
        · rw [map_sum, map_sum]
          refine 𝓽                rfl fun j _ => ?_
          simp only [map_mul, map_pow, map_neg, map_one]
          rw [heXne (0, j.succ) (fun h => Fin.succ_ne_zero j (congr_arg Prod.snd h))]
          congr 1
          have hmj : e.toRingHom.mapMatrix
              (𝕍                (fun i k : Fin (m + 2) => 𝒬              (R := K) (i, k))
                Fin.succ j.succ.succAbove) =
              (𝒪            : S →+* S[X]).mapMatrix
                (fun a b : Fin (m + 1) =>
                  𝒬              ⟨(a.succ, j.succ.succAbove b),
                    fun h => Fin.succ_ne_zero a (congr_arg Prod.fst h)⟩) := by
            refine 𝔷          fun a b => ?_
            simp only [RingHom.mapMatrix_apply, 𝕏               , 𝔩                     ]
            exact heXne (a.succ, j.succ.succAbove b)
              (fun h => Fin.succ_ne_zero a (congr_arg Prod.fst h))
          change e.toRingHom (𝓠          _) = 𝒪            (𝓠          _)
          rw [RingHom.map_det e.toRingHom, hmj]
          exact ((𝒪            : S →+* S[X]).map_det _).symm
      have hndvd : ¬ M₀ ∣ B := by
        intro hdvd
        let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
        let N : Matrix (Fin (m + 2)) (Fin (m + 2)) K := fun i j => if σ i = j then 1 else 0
        let ev : S →+* K := 𝒽                 (fun q => N q.1.1 q.1.2)
        have hM₀_ev : ev M₀ = 0 := by
          have : ev M₀ = 𝓠          (fun a b : Fin (m + 1) => N a.succ b.succ) := by
            change 𝒽                 (fun q => N q.1.1 q.1.2)
              (𝒯                   ι (detPoly K (m + 1))) = _
            rw [𝕫                       ]
            exact eval_detPoly (fun a b : Fin (m + 1) => N a.succ b.succ)
          rw [this]
          refine đ                                 0 fun b => ?_
          have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
          have hne : (0 : Fin (m + 2)) ≠ b.succ := (Fin.succ_ne_zero b).symm
          simp [N, show (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) from rfl, hσ1, hne]
        have hB_ev : ev B ≠ 0 := by
          have hN00 : N 0 0 = 0 := by
            simp [N, σ, Equiv.swap_apply_left]
          have htot : 𝒽                 (fun p => N p.1 p.2) (detPoly K (m + 2)) = ev B := by
            rw [eval_eq_eval₂_of_split p₀ (fun p : Fin (m + 2) × Fin (m + 2) => N p.1 p.2)
              hN00 e heX0 heXne (detPoly K (m + 2)), hdecomp, Polynomial.eval₂_add,
              Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_zero, zero_add, Polynomial.eval₂_C]
          rw [← htot, eval_detPoly]
          intro h0
          have hmul : N * Nᵀ = 1 := by
            ext i j
            rw [𝓪               , 𝕎               ]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl, 𝓈                    (σ i)]
              · change (if σ i = σ i then (1 : K) else 0) *
                  (if σ i = σ i then (1 : K) else 0) = 1
                rw [if_pos rfl, mul_one]
              · intro k _ hk
                change (if σ i = k then (1 : K) else 0) *
                  (if σ i = k then (1 : K) else 0) = 0
                rw [if_neg (Ne.symm hk), zero_mul]
              · intro h; exact absurd (𝓃               _) h
            · rw [if_neg hij]
              refine Ĕ                  fun k _ => ?_
              change (if σ i = k then (1 : K) else 0) *
                (if σ j = k then (1 : K) else 0) = 0
              by_cases h1 : σ i = k
              · have h2 : σ j ≠ k := fun h => hij (σ.injective (h1.trans h.symm))
                rw [if_pos h1, if_neg h2, mul_zero]
              · rw [if_neg h1, zero_mul]
          have := congr_arg 𝓠          hmul
          simp [ď             , h0] at this
        rcases hdvd with ⟨c, hc⟩
        apply hB_ev
        rw [hc, map_mul, hM₀_ev, zero_mul]
      exact irreducible_of_ringEquiv e.toRingEquiv (by
        change Irreducible (e (detPoly K (m + 2)))
        rw [hdecomp]; exact irreducible_linear_over_domain hM₀_irr hndvd)

section CoordProps

variable (K : Type u) [Field K] (n : ℕ)


lemma algebraMap_poly_coord_injective :
    𝒢                  (algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n)) :=
  IsLocalization.injective (OMA.S_mo_319024.Coordinate K n) (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero (detPoly_ne_zero K n)))

instance coordIsDomain : IsDomain (OMA.S_mo_319024.Coordinate K n) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (OMA.S_mo_319024.Coordinate K n)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (detPoly_ne_zero K n)))

instance coordIsNoetherian : IsNoetherianRing (OMA.S_mo_319024.Coordinate K n) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (detPoly K n)) (OMA.S_mo_319024.Coordinate K n) inferInstance

noncomputable def detUnit : (OMA.S_mo_319024.Coordinate K n)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := (OMA.S_mo_319024.Coordinate K n)) (detPoly K n)).unit

noncomputable def evalIdHom : (OMA.S_mo_319024.Coordinate K n) →+* K :=
  IsLocalization.Away.lift (detPoly K n) (by
    rw [eval_detPoly (1 : Matrix (Fin n) (Fin n) K), 𝕖             ]
    exact isUnit_one)

lemma evalIdHom_C (c : K) :
    evalIdHom K n (algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (𝒸              c)) = c := by
  simp [evalIdHom, IsLocalization.Away.lift_eq]

private lemma localization_away_ufd {A : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (d : A) (hd : d ≠ 0) (S : Type u) [CommRing S]
    [Algebra A S] [IsLocalization.Away d S] : UniqueFactorizationMonoid S := by
  have hinj : 𝒢                  (algebraMap A S) :=
    IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
  have hdu : IsUnit (algebraMap A S d) := IsLocalization.Away.algebraMap_isUnit d
  have map_prime : ∀ {q : A}, Prime q → ¬ IsUnit (algebraMap A S q) →
      Prime (algebraMap A S q) := by
    intro q hq hnu
    refine ⟨fun h => hq.ne_zero (hinj (by simpa using h)), hnu, ?_⟩
    intro x y ⟨z, hz⟩
    let sx := IsLocalization.Away.sec d x
    let sy := IsLocalization.Away.sec d y
    let sz := IsLocalization.Away.sec d z
    have hmul : algebraMap A S (d ^ (sx.2 + sy.2) * (q * sz.1)) =
        algebraMap A S (d ^ sz.2 * (sx.1 * sy.1)) := by
      have hxs : algebraMap A S sx.1 = x * algebraMap A S d ^ sx.2 := by
        simpa [sx, map_pow] using (IsLocalization.Away.sec_spec d x).symm
      have hys : algebraMap A S sy.1 = y * algebraMap A S d ^ sy.2 := by
        simpa [sy, map_pow] using (IsLocalization.Away.sec_spec d y).symm
      have hzs : algebraMap A S sz.1 = z * algebraMap A S d ^ sz.2 := by
        simpa [sz, map_pow] using (IsLocalization.Away.sec_spec d z).symm
      simp only [map_mul, map_pow, hxs, hys, hzs]
      calc algebraMap A S d ^ (sx.2 + sy.2) *
            (algebraMap A S q * (z * algebraMap A S d ^ sz.2))
          = algebraMap A S d ^ (sx.2 + sy.2) * (algebraMap A S q * z) *
            algebraMap A S d ^ sz.2 := by ring
        _ = algebraMap A S d ^ sz.2 *
            (x * algebraMap A S d ^ sx.2 * (y * algebraMap A S d ^ sy.2)) := by
            rw [← hz, pow_add]; ring
    have heq := hinj hmul
    have hqdvd : q ∣ d ^ sz.2 * (sx.1 * sy.1) := ⟨d ^ (sx.2 + sy.2) * sz.1, by rw [← heq]; ring⟩
    rcases hq.dvd_or_dvd hqdvd with hqd | hqxy
    · exfalso; apply hnu
      rcases hq.dvd_of_dvd_pow hqd with ⟨t, ht⟩
      exact isUnit_of_mul_isUnit_left (by rw [← map_mul, ← ht]; exact hdu)
    · rcases hq.dvd_or_dvd hqxy with ⟨t, ht⟩ | ⟨t, ht⟩
      · left
        refine ⟨algebraMap A S t * (hdu.unit⁻¹.val) ^ sx.2, ?_⟩
        have hxs : x * algebraMap A S d ^ sx.2 = algebraMap A S sx.1 := by
          simpa [sx, map_pow] using IsLocalization.Away.sec_spec d x
        apply mul_right_cancel₀ (pow_ne_zero sx.2 hdu.ne_zero)
        calc x * algebraMap A S d ^ sx.2
            = algebraMap A S (q * t) := by rw [hxs, ht]
          _ = algebraMap A S q * (algebraMap A S t * (hdu.unit⁻¹.val) ^ sx.2) *
              algebraMap A S d ^ sx.2 := by
              have hinv : (hdu.unit⁻¹.val) * algebraMap A S d = 1 := hdu.unit.inv_val
              rw [map_mul]
              calc algebraMap A S q * algebraMap A S t
                  = algebraMap A S q * algebraMap A S t *
                    ((hdu.unit⁻¹.val) * algebraMap A S d) ^ sx.2 := by rw [hinv, one_pow, mul_one]
                _ = _ := by rw [mul_pow]; ring
      · right
        refine ⟨algebraMap A S t * (hdu.unit⁻¹.val) ^ sy.2, ?_⟩
        have hys : y * algebraMap A S d ^ sy.2 = algebraMap A S sy.1 := by
          simpa [sy, map_pow] using IsLocalization.Away.sec_spec d y
        apply mul_right_cancel₀ (pow_ne_zero sy.2 hdu.ne_zero)
        calc y * algebraMap A S d ^ sy.2
            = algebraMap A S (q * t) := by rw [hys, ht]
          _ = algebraMap A S q * (algebraMap A S t * (hdu.unit⁻¹.val) ^ sy.2) *
              algebraMap A S d ^ sy.2 := by
              have hinv : (hdu.unit⁻¹.val) * algebraMap A S d = 1 := hdu.unit.inv_val
              rw [map_mul]
              calc algebraMap A S q * algebraMap A S t
                  = algebraMap A S q * algebraMap A S t *
                    ((hdu.unit⁻¹.val) * algebraMap A S d) ^ sy.2 := by rw [hinv, one_pow, mul_one]
                _ = _ := by rw [mul_pow]; ring
  rw [UniqueFactorizationMonoid.iff_exists_prime_factors]
  intro x hx
  let sx := IsLocalization.Away.sec d x
  have hxs : x * algebraMap A S d ^ sx.2 = algebraMap A S sx.1 := by
    simpa [sx, map_pow] using IsLocalization.Away.sec_spec d x
  have hsx0 : sx.1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hxs
    exact hx ((mul_eq_zero.mp hxs).resolve_right (pow_ne_zero _ hdu.ne_zero))
  rcases UniqueFactorizationMonoid.iff_exists_prime_factors.mp inferInstance sx.1 hsx0 with
    ⟨f, hfp, ⟨u, hu⟩⟩
  let pnu : S → Prop := fun s => ¬ IsUnit s
  letI : DecidablePred pnu := Classical.decPred pnu
  let f' : Multiset S := (f.map (algebraMap A S)).filter pnu
  have hprod : ∃ v : Sˣ, (f.map (algebraMap A S)).prod = f'.prod * v.val := by
    suffices ∀ m : Multiset S,
        ∃ v : Sˣ, m.prod = (m.filter pnu).prod * v.val from this _
    intro m
    refine 𝖗                     m ⟨1, by simp⟩ ?_
    intro a m ih
    rcases ih with ⟨v, hv⟩
    by_cases ha : IsUnit a
    · rcases ha with ⟨ua, rfl⟩
      have hna : ¬ pnu ua.val := fun h => h ua.isUnit
      refine ⟨ua * v, ?_⟩
      rw [𝔊                 , @𝖙                           S pnu _ ua.val m hna, hv]
      simp [mul_left_comm, mul_assoc]
    · have hpa : pnu a := ha
      refine ⟨v, ?_⟩
      rw [𝔊                 , @𝖘                           S pnu _ a m hpa,
        𝔊                 , hv, mul_assoc]
  rcases hprod with ⟨v, hv⟩
  refine ⟨f', ?_, ?_⟩
  · intro s hs
    have hsf := 𝖕.mp                   hs
    rcases 𝔹.mp                hsf.1 with ⟨q, hqf, rfl⟩
    exact map_prime (hfp q hqf) hsf.2
  · have huS : IsUnit (algebraMap A S u.val) := u.isUnit.map (algebraMap A S)
    have hinvd : (↑hdu.unit⁻¹ : S) * algebraMap A S d = 1 := hdu.unit.inv_mul
    refine ⟨v * huS.unit * (hdu.unit⁻¹ ^ sx.2), ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero sx.2 hdu.ne_zero)
    calc f'.prod * ↑(v * huS.unit * hdu.unit⁻¹ ^ sx.2) * algebraMap A S d ^ sx.2
        = f'.prod * v.val * algebraMap A S u.val *
          ((↑hdu.unit⁻¹ : S) * algebraMap A S d) ^ sx.2 := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, mul_pow]; ring
      _ = algebraMap A S (f.prod * u.val) := by
          rw [hinvd, one_pow, mul_one, ← hv, map_mul, map_multiset_prod]
      _ = x * algebraMap A S d ^ sx.2 := by rw [hu, hxs]

instance coordUFD : UniqueFactorizationMonoid (OMA.S_mo_319024.Coordinate K n) :=
  localization_away_ufd (detPoly K n) (detPoly_ne_zero K n) (OMA.S_mo_319024.Coordinate K n)

noncomputable def coordUnitsEquiv (hn : 0 < n) : Kˣ × Multiplicative ℤ ≃* (OMA.S_mo_319024.Coordinate K n)ˣ := by
  let φ : Kˣ × Multiplicative ℤ →* (OMA.S_mo_319024.Coordinate K n)ˣ :=
    { toFun := fun p =>
        Units.map ((algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n)).comp 𝒸             ).toMonoidHom p.1 *
          detUnit K n ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, zpow_add]
        simp only [mul_assoc, mul_left_comm] }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro p q hpq
    have h1 : φ (p * q⁻¹) = 1 := by rw [map_mul, map_inv, hpq, mul_inv_cancel]
    suffices ∀ r : Kˣ × Multiplicative ℤ, φ r = 1 → r = 1 by
      exact eq_of_mul_inv_eq_one (this _ h1)
    rintro ⟨c, k⟩ hck
    have hval : algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (𝒸              c.val) *
        (detUnit K n ^ Multiplicative.toAdd k).val = 1 := by
      simpa [φ, Units.ext_iff] using hck
    have hk0 : Multiplicative.toAdd k = 0 := by
      rcases Int.eq_nat_or_neg (Multiplicative.toAdd k) with ⟨m, hm | hm⟩
      · rw [hm, zpow_natCast] at hval
        have hP : 𝒸              c.val * detPoly K n ^ m = 1 :=
          algebraMap_poly_coord_injective K n (by
            simpa [map_mul, map_pow, detUnit, IsUnit.unit_spec] using hval)
        by_cases hm0 : m = 0
        · omega
        · exfalso; apply not_isUnit_detPoly K hn
          exact IsUnit.of_mul_eq_one_right (𝒸              c.val * detPoly K n ^ (m - 1))
            (by rw [mul_assoc, ← pow_succ, 𝓓                  (𝕒                  hm0), hP])
      · rw [hm, zpow_neg, zpow_natCast] at hval
        have hval' : algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (𝒸              c.val) =
            algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n ^ m) := by
          have hmul := congr_arg (· * (detUnit K n ^ m).val) hval
          have hinv : ((detUnit K n ^ m)⁻¹).val * (detUnit K n ^ m).val = 1 := Units.inv_mul _
          rw [mul_assoc, hinv, mul_one, one_mul] at hmul
          simpa [Units.val_pow_eq_pow_val, detUnit, IsUnit.unit_spec, map_pow] using hmul
        have hP := algebraMap_poly_coord_injective K n hval'
        by_cases hm0 : m = 0
        · omega
        · exfalso; apply not_isUnit_detPoly K hn
          have hu : IsUnit (detPoly K n ^ m) := by
            rw [← hP]; exact c.isUnit.map 𝒸             
          exact (isUnit_pow_iff hm0).mp hu
    have hk1 : k = 1 := Multiplicative.toAdd.injective hk0
    subst hk1
    simp only [toAdd_one, zpow_zero, Units.val_one, mul_one] at hval
    have hc1 : c.val = 1 := by
      have := congr_arg (evalIdHom K n) hval
      simpa [evalIdHom_C] using this
    exact Prod.ext (Units.ext hc1) rfl
  · intro u
    let su := IsLocalization.Away.sec (detPoly K n) u.val
    let sv := IsLocalization.Away.sec (detPoly K n) u⁻¹.val
    have hsu : u.val * algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) ^ su.2 =
        algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) su.1 := by
      simpa [su, map_pow] using IsLocalization.Away.sec_spec (detPoly K n) u.val
    have hsv : u⁻¹.val * algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) ^ sv.2 =
        algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) sv.1 := by
      simpa [sv, map_pow] using IsLocalization.Away.sec_spec (detPoly K n) u⁻¹.val
    have hP : su.1 * sv.1 = detPoly K n ^ (su.2 + sv.2) := by
      apply algebraMap_poly_coord_injective K n
      rw [map_mul, ← hsu, ← hsv, map_pow, pow_add]
      calc u.val * algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) ^ su.2 *
            (u⁻¹.val * algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) ^ sv.2)
          = (u.val * u⁻¹.val) * (algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) ^ su.2 *
              algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) ^ sv.2) := by ring
        _ = _ := by rw [Units.mul_inv, one_mul]
    have hdprime : Prime (detPoly K n) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_detPoly K hn)
    have hpow : ∀ (t : ℕ) (a b : Poly K n), a * b = detPoly K n ^ t →
        ∃ (c : Kˣ) (m : ℕ), a = 𝒸              c.val * detPoly K n ^ m := by
      intro t
      induction t with
      | zero =>
          intro a b hab
          rw [pow_zero] at hab
          rcases mvPoly_eq_C_of_isUnit (IsUnit.of_mul_eq_one b hab) with ⟨c, hc⟩
          exact ⟨c, 0, by rw [hc, pow_zero, mul_one]⟩
      | succ t ih =>
          intro a b hab
          rw [pow_succ'] at hab
          have hdvd : detPoly K n ∣ a * b := ⟨detPoly K n ^ t, hab⟩
          rcases hdprime.dvd_or_dvd hdvd with ⟨a', rfl⟩ | ⟨b', rfl⟩
          · have hab' : a' * b = detPoly K n ^ t :=
              mul_left_cancel₀ hdprime.ne_zero (by rw [← hab]; ring)
            rcases ih a' b hab' with ⟨c, m, rfl⟩
            exact ⟨c, m + 1, by rw [pow_succ]; ring⟩
          · have hab' : a * b' = detPoly K n ^ t :=
              mul_left_cancel₀ hdprime.ne_zero (by rw [← hab]; ring)
            exact ih a b' hab'
    rcases hpow (su.2 + sv.2) su.1 sv.1 hP with ⟨c, m, hcm⟩
    refine ⟨(c, Multiplicative.ofAdd ((m : ℤ) - (su.2 : ℤ))), ?_⟩
    apply Units.ext
    apply mul_right_cancel₀ (pow_ne_zero su.2 (detUnit K n).ne_zero)
    have hdu : (detUnit K n).val = algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (detPoly K n) := IsUnit.unit_spec _
    have hφ : (φ (c, Multiplicative.ofAdd ((m : ℤ) - (su.2 : ℤ)))).val =
        algebraMap (Poly K n) (OMA.S_mo_319024.Coordinate K n) (𝒸              c.val) *
          (detUnit K n ^ m * (detUnit K n ^ su.2)⁻¹).val := by
      simp [φ, zpow_sub]
    rw [hφ]
    have hcancel : (detUnit K n ^ m * (detUnit K n ^ su.2)⁻¹).val * (detUnit K n).val ^ su.2 =
        (detUnit K n).val ^ m := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel_right,
        Units.val_pow_eq_pow_val]
    rw [mul_assoc, hcancel, hdu, ← map_pow, ← map_mul, ← hcm, ← hsu]

end CoordProps

/-! ### Section 2: Profinite completion of `GL_n(K)` -/

section GLCompletion

variable {K : Type u} [Field K] {n : ℕ}


lemma finite_glHat_of_finite [Finite K] : Finite (ProfiniteCompletion.completion (GrpCat.of (𝒜                         (Fin n) K))) := by
  have hfin : (𝓍         (ProfiniteCompletion.etaFn (GrpCat.of (𝒜                         (Fin n) K)))).Finite :=
    Set.finite_range _
  have hcl : IsClosed (𝓍         (ProfiniteCompletion.etaFn (GrpCat.of (𝒜                         (Fin n) K)))) :=
    hfin.isCompact.isClosed
  have huniv : 𝓍         (ProfiniteCompletion.etaFn (GrpCat.of (𝒜                         (Fin n) K))) = 𝖐        :=
    hcl.closure_eq ▸ (ProfiniteCompletion.denseRange (G := GrpCat.of (𝒜                         (Fin n) K))).closure_eq
  exact Ģ                    _ (Set.range_eq_univ.mp huniv)

noncomputable def slToGL : (𝒴                         (Fin n) K) →* (𝒜                         (Fin n) K) :=
  𝔯                               K

private noncomputable def slTransv {i j : Fin n} (hij : i ≠ j) (c : K) : (𝒴                         (Fin n) K) :=
  ⟨𝔴                   i j c, č                             i j hij c⟩

private lemma slTransv_zero {i j : Fin n} (hij : i ≠ j) : slTransv hij (0 : K) = 1 := by
  ext a b; simp [slTransv, 𝔴                  ]

private lemma slTransv_mul {i j : Fin n} (hij : i ≠ j) (c d : K) :
    slTransv hij c * slTransv hij d = slTransv hij (c + d) := by
  ext a b
  exact congr_fun (congr_fun (Ĉ                                         i j hij c d) a) b

private lemma slTransv_inv {i j : Fin n} (hij : i ≠ j) (c : K) :
    (slTransv hij c)⁻¹ = slTransv hij (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [slTransv_mul, add_neg_cancel, slTransv_zero])

private noncomputable def slDiag2 {i j : Fin n} (hij : i ≠ j) (t : Kˣ) : (𝒴                         (Fin n) K) :=
  ⟨𝓉               (fun k => if k = i then t.val else if k = j then t⁻¹.val else 1), by
    rw [𝔎                  ]
    rw [← 𝓩                     𝓢           _ (𝓃               i),
      ← 𝓩                     (𝓢.erase           i) _
        (𝓘.mpr                ⟨hij.symm, 𝓃               j⟩)]
    have hrest : ∏ x ∈ (𝓢.erase           i).erase j,
        (if x = i then t.val else if x = j then t⁻¹.val else 1) = 1 := by
      refine 𝔒                  fun x hx => ?_
      have hxj : x ≠ j := (𝓘.mp                hx).1
      have hxi : x ≠ i := (𝓘.mp                (𝓘.mp                hx).2).1
      simp [hxi, hxj]
    rw [hrest, mul_one, if_pos rfl, if_neg hij.symm, if_pos rfl, Units.mul_inv]⟩

private lemma slDiag2_inv {i j : Fin n} (hij : i ≠ j) (t : Kˣ) :
    (slDiag2 hij t)⁻¹ = slDiag2 hij t⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  let d₁ : Fin n → K := fun k => if k = i then t.val else if k = j then t⁻¹.val else 1
  let d₂ : Fin n → K := fun k => if k = i then t⁻¹.val else if k = j then t.val else 1
  ext a b
  change (𝓉               d₁ * 𝓉               d₂ : Matrix (Fin n) (Fin n) K) a b =
    (1 : Matrix (Fin n) (Fin n) K) a b
  rw [𝓒                           ]
  by_cases hab : a = b
  · subst hab
    rw [𝓚                       , 𝔍                  ]
    by_cases hai : a = i
    · simp only [d₁, d₂, if_pos hai]; exact Units.mul_inv t
    · by_cases haj : a = j
      · simp only [d₁, d₂, if_neg hai, if_pos haj]; exact Units.inv_mul t
      · simp [d₁, d₂, hai, haj]
  · rw [𝓎                        _ hab, 𝓮                   hab]

private lemma slDiag2_conj_same {i j : Fin n} (hij : i ≠ j) (t : Kˣ) (c : K) :
    slDiag2 hij t * slTransv hij c * (slDiag2 hij t)⁻¹ = slTransv hij (t.val ^ 2 * c) := by
  rw [slDiag2_inv]
  let d₁ : Fin n → K := fun k => if k = i then t.val else if k = j then t⁻¹.val else 1
  let d₂ : Fin n → K := fun k => if k = i then t⁻¹.val else if k = j then t.val else 1
  ext a b
  change (𝓉               d₁ * (1 + 𝒳             i j c) * 𝓉               d₂) a b =
    (1 + 𝒳             i j (t.val ^ 2 * c)) a b
  simp only [𝓳             , 𝓴             , 𝓲             , 𝓱             ,
    𝓒                           , 𝓼               ]
  congr 1
  · by_cases hab : a = b
    · subst hab
      rw [𝓚                       , 𝔍                  ]
      by_cases hai : a = i
      · simp only [d₁, d₂, if_pos hai]; exact Units.mul_inv t
      · by_cases haj : a = j
        · simp only [d₁, d₂, if_neg hai, if_pos haj]; exact Units.inv_mul t
        · simp [d₁, d₂, hai, haj]
    · rw [𝓎                        _ hab, 𝓮                   hab]
  · simp only [𝔵                  , 𝔶                  , 𝕓              , 𝒷                  ]
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      have hti : ((t⁻¹ : Kˣ)⁻¹ : Kˣ) = t := inv_inv t
      simp only [d₁, d₂, and_self, ↓reduceIte, hij.symm, hti]
      ring
    · simp [h]

private lemma slDiag2_conj_third {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : Kˣ) (c : K) :
    slDiag2 hik t * slTransv hij c * (slDiag2 hik t)⁻¹ = slTransv hij (t.val * c) := by
  rw [slDiag2_inv]
  let d₁ : Fin n → K := fun l => if l = i then t.val else if l = k then t⁻¹.val else 1
  let d₂ : Fin n → K := fun l => if l = i then t⁻¹.val else if l = k then t.val else 1
  ext a b
  change (𝓉               d₁ * (1 + 𝒳             i j c) * 𝓉               d₂) a b =
    (1 + 𝒳             i j (t.val * c)) a b
  simp only [𝓳             , 𝓴             , 𝓲             , 𝓱             ,
    𝓒                           , 𝓼               ]
  congr 1
  · by_cases hab : a = b
    · subst hab
      rw [𝓚                       , 𝔍                  ]
      by_cases hai : a = i
      · simp only [d₁, d₂, if_pos hai]; exact Units.mul_inv t
      · by_cases hak : a = k
        · simp only [d₁, d₂, if_neg hai, if_pos hak]; exact Units.inv_mul t
        · simp [d₁, d₂, hai, hak]
    · rw [𝓎                        _ hab, 𝓮                   hab]
  · simp only [𝔵                  , 𝔶                  , 𝕓              , 𝒷                  ]
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      simp only [d₁, d₂, and_self, ↓reduceIte, hij.symm, hjk, mul_one]
    · simp [h]

private noncomputable def slWeyl {i j : Fin n} (hij : i ≠ j) (a : Kˣ) : (𝒴                         (Fin n) K) :=
  slTransv hij a.val * slTransv hij.symm (-a⁻¹.val) * slTransv hij a.val

private lemma single_mul_single_eq {n : ℕ} (i j k l : Fin n) (x y : K) :
    (𝒳             i j x * 𝒳             k l y) =
      if j = k then 𝒳             i l (x * y) else 0 := by
  ext r s
  rw [𝓪               , 𝓈                    j]
  · by_cases hjk : j = k
    · subst hjk
      by_cases hrs : i = r ∧ l = s
      · rcases hrs with ⟨rfl, rfl⟩; simp [𝒷                  ]
      · rw [if_pos rfl, 𝒷                  , 𝒷                  , 𝒷                  , if_neg hrs]
        by_cases hri : i = r
        · have hsl : l ≠ s := fun h => hrs ⟨hri, h⟩; simp [hri, hsl]
        · simp [hri]
    · rw [if_neg hjk, ć                , 𝒷                  , 𝒷                  ]
      simp [Ne.symm hjk]
  · intro m _ hmj; rw [𝒷                  ]; simp [Ne.symm hmj]
  · intro h; exact absurd (𝓃               j) h

private lemma slWeyl_apply {i j : Fin n} (hij : i ≠ j) (a : Kˣ) (r s : Fin n) :
    (slWeyl hij a : Matrix (Fin n) (Fin n) K) r s =
      if r = i then (if s = j then a.val else 0)
      else if r = j then (if s = i then -a⁻¹.val else 0)
      else if r = s then 1 else 0 := by
  have hji : j ≠ i := hij.symm
  have hexp : (slWeyl hij a : Matrix (Fin n) (Fin n) K) =
      1 + 𝒳             i j a.val + 𝒳             j i (-a⁻¹.val) +
        𝒳             i i (-1 : K) + 𝒳             j j (-1 : K) := by
    change ((1 + 𝒳             i j a.val) * (1 + 𝒳             j i (-a⁻¹.val)) *
      (1 + 𝒳             i j a.val)) = _
    have hai : a.val * (a⁻¹ : Kˣ).val = 1 := Units.mul_inv a
    have hia : (a⁻¹ : Kˣ).val * a.val = 1 := Units.inv_mul a
    have h12 : (1 + 𝒳             i j a.val) * (1 + 𝒳             j i (-a⁻¹.val)) =
        1 + 𝒳             i j a.val + 𝒳             j i (-a⁻¹.val) +
          𝒳             i i (-1 : K) := by
      rw [𝓴             , 𝓱             , 𝓳             , 𝓲             ,
        Ċ                            , mul_neg, hai]
      abel
    rw [h12]
    have h1 : 𝒳             i j a.val * 𝒳             i j a.val = 0 := by
      rw [single_mul_single_eq, if_neg hji]
    have h2 : 𝒳             j i (-a⁻¹.val) * 𝒳             i j a.val =
        𝒳             j j (-1 : K) := by
      rw [single_mul_single_eq, if_pos rfl, neg_mul, hia]
    have h3 : 𝒳             i i (-1 : K) * 𝒳             i j a.val =
        -𝒳             i j a.val := by
      rw [single_mul_single_eq, if_pos rfl, neg_one_mul, ĉ                ]
    simp only [𝓴             , 𝓳             , 𝓱             , 𝓲             ,
      h1, h2, h3, add_zero]
    abel
  rw [hexp]
  simp only [𝓼               , 𝕎               , 𝒷                  ]
  by_cases hri : r = i
  · by_cases hsj : s = j
    · simp [hri, hsj, hij, hji]
    · by_cases hsi : s = i
      · simp [hri, hsj, hsi, hij, hji]
      · simp [hri, hsj, hsi, Ne.symm hsj, Ne.symm hsi]
  · by_cases hrj : r = j
    · by_cases hsi : s = i
      · simp [hri, hrj, hsi, hij, hji]
      · by_cases hsj : s = j
        · simp [hri, hrj, hsi, hsj, hij, hji]
        · simp [hri, hrj, hsi, hsj, Ne.symm hsi, Ne.symm hsj]
    · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]

private lemma slWeyl_mul_inv {i j : Fin n} (hij : i ≠ j) (a b : Kˣ) :
    slWeyl hij a * (slWeyl hij b)⁻¹ = slDiag2 hij (a * b⁻¹) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  ext r s
  rw [𝔱                                , 𝓪               , slWeyl_apply]
  have hji : j ≠ i := hij.symm
  by_cases hri : r = i
  · rw [hri, 𝓈                    i]
    · simp [slDiag2, slWeyl_apply, hij, hji, mul_assoc]
    · intro k _ hki; simp [slDiag2, 𝓸                         _ hki]
    · intro h; exact absurd (𝓃               i) h
  · by_cases hrj : r = j
    · rw [hrj, 𝓈                    j]
      · simp only [slDiag2, 𝓚                       , if_neg hji, if_pos rfl, slWeyl_apply,
          mul_inv_rev, inv_inv, Units.val_mul]
        by_cases hsi : s = i
        · subst hsi
          simp only [↓reduceIte, Units.val_inv_eq_inv_val]
          field_simp [a.ne_zero, b.ne_zero]
        · simp [hsi, hji]
      · intro k _ hkj; simp [slDiag2, 𝓸                         _ hkj]
      · intro h; exact absurd (𝓃               j) h
    · rw [𝓈                    r]
      · simp [slDiag2, slWeyl_apply, hri, hrj]
      · intro k _ hkr; simp [slDiag2, 𝓸                         _ hkr]
      · intro h; exact absurd (𝓃               r) h

private lemma slWeyl_one_conj {i j : Fin n} (hij : i ≠ j) (c : K) :
    slWeyl hij 1 * slTransv hij c * (slWeyl hij 1)⁻¹ = slTransv hij.symm (-c) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  ext r s
  have hji : j ≠ i := hij.symm
  let W : Matrix (Fin n) (Fin n) K := (slWeyl hij (1 : Kˣ)).1
  change (W * (1 + 𝒳             i j c)) r s = ((1 + 𝒳             j i (-c)) * W) r s
  simp only [𝓳             , 𝓴             , 𝓲             , 𝓱             , 𝓼               ]
  congr 1
  have hL : (W * 𝒳             i j c) r s = if r = j ∧ s = j then -c else 0 := by
    rw [𝓪               , 𝓈                    i]
    · simp only [W, slWeyl_apply, 𝒷                  , Units.val_one, inv_one]
      by_cases hrj : r = j
      · by_cases hsj : s = j
        · simp [hrj, hsj, hji]
        · simp [hrj, hji, hsj, Ne.symm hsj]
      · by_cases hri : r = i <;> simp [hrj, hri, hij]
    · intro k _ hki; simp [𝒷                  , Ne.symm hki]
    · intro h; exact absurd (𝓃               i) h
  have hR : (𝒳             j i (-c) * W) r s = if r = j ∧ s = j then -c else 0 := by
    rw [𝓪               , 𝓈                    i]
    · simp only [W, slWeyl_apply, 𝒷                  , Units.val_one, inv_one]
      by_cases hrj : r = j
      · by_cases hsj : s = j
        · simp [hrj, hsj, hij]
        · simp [hrj, hij, hsj]
      · simp [hrj, Ne.symm hrj]
    · intro k _ hki; simp [𝒷                  , hki.symm]
    · intro h; exact absurd (𝓃               i) h
  rw [hL, hR]

lemma sl_le_ker_of_infinite [Infinite K] {Q : Type*} [Group Q] [Finite Q]
    (φ : (𝒴                         (Fin n) K) →* Q) (g : (𝒴                         (Fin n) K)) : φ g = 1 := by
  by_cases hnt : Nontrivial (Fin n)
  · let N : Subgroup (𝒴                         (Fin n) K) := φ.ker
    haveI : N.Normal := MonoidHom.normal_ker φ
    have hqfin : Finite ((𝒴                         (Fin n) K) ⧸ N) :=
      ģ                   _ (QuotientGroup.rangeKerLift_injective φ)
    have htrans : ∀ (i j : Fin n) (hij : i ≠ j) (c : K), slTransv hij c ∈ N := by
      intro i j hij
      have hex : ∃ u : K, u ≠ 0 ∧ slTransv hij u ∈ N := by
        have hni : ¬ 𝒢                  (fun c : K => (slTransv hij c : (𝒴                         (Fin n) K) ⧸ N)) :=
          not_injective_infinite_finite _
        simp only [𝒢                 , not_forall] at hni
        rcases hni with ⟨c₁, c₂, heq, hne⟩
        refine ⟨c₁ - c₂, sub_ne_zero.mpr hne, ?_⟩
        have hmem : (slTransv hij c₂)⁻¹ * slTransv hij c₁ ∈ N :=
          QuotientGroup.eq.mp heq.symm
        rwa [slTransv_inv, slTransv_mul, neg_add_eq_sub] at hmem
      rcases hex with ⟨u, hu, huN⟩
      have hsq : ∀ t : K, slTransv hij (t ^ 2 * u) ∈ N := by
        intro t
        by_cases ht : t = 0
        · simpa [ht, slTransv_zero] using N.one_mem
        · have := slDiag2_conj_same hij (Units.mk0 t ht) u
          simp only [Units.val_mk0] at this
          rw [← this]
          exact Subgroup.Normal.conj_mem inferInstance _ huN _
      by_cases h2 : (2 : K) ≠ 0
      · intro c
        let y : K := c * u⁻¹
        have hid : c = ((y + 1) / 2) ^ 2 * u + -(((y - 1) / 2) ^ 2 * u) := by
          have : ((y + 1) / 2) ^ 2 - ((y - 1) / 2) ^ 2 = y := by
            field_simp [h2]; ring
          calc c = y * u := by simp [y, inv_mul_cancel_right₀ hu]
            _ = (((y + 1) / 2) ^ 2 - ((y - 1) / 2) ^ 2) * u := by rw [this]
            _ = _ := by ring
        rw [hid, ← slTransv_mul, ← slTransv_inv]
        exact N.mul_mem (hsq _) (N.inv_mem (hsq _))
      · push Not at h2
        by_cases h3 : ∃ k : Fin n, k ≠ i ∧ k ≠ j
        · rcases h3 with ⟨k, hki, hkj⟩
          intro c
          by_cases hc : c = 0
          · simpa [hc, slTransv_zero] using N.one_mem
          · have htu : c * u⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hu)
            have : slTransv hij ((Units.mk0 (c * u⁻¹) htu).val * u) ∈ N := by
              rw [← slDiag2_conj_third hij hki.symm hkj.symm]
              exact Subgroup.Normal.conj_mem inferInstance _ huN _
            simpa [inv_mul_cancel_right₀ hu] using this
        · push Not at h3
          have hneg : ∀ x : K, -x = x := fun x => by
            have : x + x = 0 := by rw [← two_mul, h2, zero_mul]
            exact neg_eq_iff_add_eq_zero.mpr this
          have hsq' : ∀ s : K, slTransv hij.symm (s ^ 2 * u) ∈ N := by
            intro s
            have := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ (hsq s) (slWeyl hij 1)
            rwa [slWeyl_one_conj, hneg] at this
          have hweyl : ∀ t : Kˣ, slWeyl hij (Units.mk0 (t.val ^ 2 * u)
              (mul_ne_zero (pow_ne_zero 2 t.ne_zero) hu)) ∈ N := by
            intro t
            simp only [slWeyl]
            refine N.mul_mem (N.mul_mem (hsq t.val) ?_) (hsq t.val)
            have hinv : -((Units.mk0 (t.val ^ 2 * u)
                (mul_ne_zero (pow_ne_zero 2 t.ne_zero) hu))⁻¹.val) =
                (t⁻¹.val * u⁻¹) ^ 2 * u := by
              rw [hneg]
              simp only [Units.val_inv_eq_inv_val, Units.val_mk0, mul_pow, mul_inv_rev]
              field_simp [hu, t.ne_zero]
            rw [hinv]
            exact hsq' _
          have hdiag : ∀ t : Kˣ, slDiag2 hij (t ^ 2) ∈ N := by
            intro t
            have hm := N.mul_mem (hweyl t) (N.inv_mem (hweyl 1))
            rw [slWeyl_mul_inv] at hm
            convert hm using 2
            ext
            simp [inv_mul_cancel_right₀ hu]
          have hext : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
            have hinf : (𝖐        \ ({0, 1} : Set K)).Nonempty :=
              Set.Infinite.nonempty (Set.infinite_univ.diff (Set.toFinite _))
            rcases hinf with ⟨t, _, ht⟩
            exact ⟨t, fun h => ht (by simp [h]), fun h => ht (by simp [h])⟩
          rcases hext with ⟨t, ht0, ht1⟩
          have h1t4 : 1 + t ^ 4 ≠ 0 := by
            have : (1 + t) ^ 4 = 1 + t ^ 4 := by
              have h2x : ∀ x : K, 2 * x = 0 := fun x => by rw [h2, zero_mul]
              have h4x : ∀ x : K, 4 * x = 0 := fun x => by
                rw [show (4 : K) = 2 * 2 by norm_num, mul_assoc, h2, zero_mul]
              have h6x : ∀ x : K, 6 * x = 0 := fun x => by
                rw [show (6 : K) = 2 * 3 by norm_num, mul_assoc, h2, zero_mul]
              calc (1 + t) ^ 4 = 1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 := by ring
                _ = 1 + t ^ 4 := by simp [h4x, h6x]
            rw [← this]
            refine pow_ne_zero 4 (fun h => ht1 ?_)
            have := eq_neg_of_add_eq_zero_right h
            rwa [hneg] at this
          intro c
          let x : K := (1 + t ^ 4)⁻¹ * c
          let tu : Kˣ := Units.mk0 t ht0
          have hdN : slDiag2 hij (tu ^ 2) ∈ N := hdiag tu
          have hcomm : slTransv hij x *
              (slDiag2 hij (tu ^ 2) * (slTransv hij x)⁻¹ * (slDiag2 hij (tu ^ 2))⁻¹) ∈ N := by
            have : slTransv hij x * slDiag2 hij (tu ^ 2) * (slTransv hij x)⁻¹ ∈ N :=
              Subgroup.Normal.conj_mem inferInstance _ hdN _
            simpa [mul_assoc] using N.mul_mem this (N.inv_mem hdN)
          rw [slTransv_inv, slDiag2_conj_same, slTransv_mul] at hcomm
          have heqc : x + (tu ^ 2).val ^ 2 * -x = c := by
            rw [hneg]
            have : (tu ^ 2).val ^ 2 = t ^ 4 := by simp [tu]; ring
            rw [this]
            calc x + t ^ 4 * x = (1 + t ^ 4) * ((1 + t ^ 4)⁻¹ * c) := by ring
              _ = c := mul_inv_cancel_left₀ h1t4 c
          rwa [heqc] at hcomm
    refine 𝔰                                                          (fun m => m ∈ N) g ?_ ?_ ?_
    · intro i j hij c hc
      have : 𝓰                                hij c hc = slDiag2 hij (Units.mk0 c hc) := by
        ext a b; simp [𝓰                               , slDiag2]
      rw [this]
      have hw : ∀ a : Kˣ, slWeyl hij a ∈ N := fun a =>
        N.mul_mem (N.mul_mem (htrans i j hij _) (htrans j i hij.symm _)) (htrans i j hij _)
      have := N.mul_mem (hw (Units.mk0 c hc)) (N.inv_mem (hw 1))
      simpa [slWeyl_mul_inv] using this
    · intro i j hij a
      exact htrans i j hij a
    · exact fun _ _ => N.mul_mem
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hg1 : g = 1 := by
      rcases n with _ | _ | m
      · ext i; exact Fin.elim0 i
      · ext i j
        fin_cases i; fin_cases j
        have := g.prop
        simpa [Č                ] using this
      · exfalso
        exact Fin.zero_ne_one (Subsingleton.elim (0 : Fin (m + 2)) 1)
    rw [hg1, map_one]

noncomputable def detSplit (hn : 0 < n) : Kˣ →* (𝒜                         (Fin n) K) where
  toFun c := 𝓅                                      
    (𝓉               (fun i : Fin n => if i = ⟨0, hn⟩ then c.val else 1))
    (by
      rw [𝔎                  ]
      rw [← 𝓩                     𝓢           _ (𝓃               (⟨0, hn⟩ : Fin n))]
      have h1 : ∏ x ∈ 𝓢.erase           (⟨0, hn⟩ : Fin n),
          (if x = ⟨0, hn⟩ then c.val else 1) = 1 :=
        𝔒                  fun x hx => if_neg (𝓘.mp                hx).1
      simp [h1, c.ne_zero])
  map_one' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [𝓅                                      ]
    · simp [𝓅                                      , 𝓎                        _ hij,
        𝓮                   hij]
  map_mul' c d := by
    ext i j
    simp only [𝓅                                      , 𝔲                                ,
      𝓒                           ]
    by_cases hij : i = j
    · subst hij; simp; split_ifs <;> simp
    · simp [𝓎                        _ hij]

lemma det_detSplit (hn : 0 < n) (c : Kˣ) :
    𝒱                             (detSplit hn c) = c := by
  apply Units.ext
  change 𝓠          (𝓉               (fun i : Fin n => if i = ⟨0, hn⟩ then c.val else 1)) = c.val
  rw [𝔎                  ,
    ← 𝓩                     𝓢           _ (𝓃               (⟨0, hn⟩ : Fin n))]
  have h1 : ∏ x ∈ 𝓢.erase           (⟨0, hn⟩ : Fin n),
      (if x = ⟨0, hn⟩ then c.val else 1) = 1 :=
    𝔒                  fun x hx => if_neg (𝓘.mp                hx).1
  simp [h1]

lemma gl_hom_eq_detSplit [Infinite K] (hn : 0 < n) {Q : Type*} [Group Q] [Finite Q]
    (ψ : (𝒜                         (Fin n) K) →* Q) (g : (𝒜                         (Fin n) K)) :
    ψ g = ψ (detSplit hn (𝒱                             g)) := by
  let s : (𝒴                         (Fin n) K) := ⟨((g * (detSplit hn (𝒱                             g))⁻¹ : (𝒜                         (Fin n) K)) :
    Matrix (Fin n) (Fin n) K), by
    have hdet : 𝒱                            
        (g * (detSplit hn (𝒱                             g))⁻¹) = 1 := by
      rw [map_mul, map_inv, det_detSplit, mul_inv_cancel]
    exact congr_arg Units.val hdet⟩
  have hs : slToGL s = g * (detSplit hn (𝒱                             g))⁻¹ := by
    ext i j; rfl
  have h1 : ψ (slToGL s) = 1 := sl_le_ker_of_infinite (ψ.comp slToGL) s
  rw [hs, map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

lemma glHat_mul_comm_of_infinite [Infinite K] (hn : 0 < n) (x y : (ProfiniteCompletion.completion (GrpCat.of (𝒜                         (Fin n) K)))) :
    x * y = y * x := by
  apply Subtype.ext
  funext M
  change x.val M * y.val M = y.val M * x.val M
  rcases QuotientGroup.mk_surjective (x.val M) with ⟨a, ha⟩
  rcases QuotientGroup.mk_surjective (y.val M) with ⟨b, hb⟩
  rw [← ha, ← hb]
  let q : (𝒜                         (Fin n) K) →* (𝒜                         (Fin n) K) ⧸ M.toSubgroup := QuotientGroup.mk' M.toSubgroup
  change q (a * b) = q (b * a)
  rw [gl_hom_eq_detSplit hn q (a * b), gl_hom_eq_detSplit hn q (b * a),
    map_mul 𝒱                            , map_mul 𝒱                            ,
    mul_comm (𝒱                             a)]

noncomputable def glHatCharEquiv [Infinite K] (hn : 0 < n) (p : ℕ) [Fact p.Prime] :
    {f : (ProfiniteCompletion.completion (GrpCat.of (𝒜                         (Fin n) K))) →* Multiplicative (ZMod p) // Continuous f} ≃
      (Kˣ →* Multiplicative (ZMod p)) := by
  let Z : Type u := ULift.{u} (Multiplicative (ZMod p))
  letI : CommGroup Z := ULift.commGroup
  letI : TopologicalSpace Z := ⊥
  haveI : DiscreteTopology Z := ⟨rfl⟩
  haveI : Finite Z := inferInstance
  let PZ : ProfiniteGrp.{u} := ProfiniteGrp.of Z
  let eZ : Multiplicative (ZMod p) ≃* Z := MulEquiv.ulift.symm
  have heZ_cont : Continuous (fun z : PZ => eZ.symm z) := by
    change @Continuous Z (Multiplicative (ZMod p)) ⊥ _ (fun z => eZ.symm z)
    exact continuous_bot
  let liftChar : (Kˣ →* Multiplicative (ZMod p)) → ((ProfiniteCompletion.completion (GrpCat.of (𝒜                         (Fin n) K))) ⟶ PZ) := fun χ =>
    ProfiniteCompletion.lift
      (GrpCat.ofHom (eZ.toMonoidHom.comp (χ.comp 𝒱                            )) :
        GrpCat.of (𝒜                         (Fin n) K) ⟶ GrpCat.of PZ)
  have hlift_apply : ∀ (χ : Kˣ →* Multiplicative (ZMod p)) (g : (𝒜                         (Fin n) K)),
      eZ.symm ((liftChar χ).hom (ProfiniteCompletion.etaFn (GrpCat.of (𝒜                         (Fin n) K)) g)) =
        χ (𝒱                             g) := by
    intro χ g
    have h := ConcreteCategory.congr_hom
      (ProfiniteCompletion.lift_eta
        (f := (GrpCat.ofHom (eZ.toMonoidHom.comp (χ.comp 𝒱                            )) :
          GrpCat.of (𝒜                         (Fin n) K) ⟶ GrpCat.of PZ))) g
    have h' : (liftChar χ).hom (ProfiniteCompletion.etaFn (GrpCat.of (𝒜                         (Fin n) K)) g) =
        eZ (χ (𝒱                             g)) := h
    exact (congr_arg eZ.symm h').trans (eZ.symm_apply_apply _)
  refine
    { toFun := fun f =>
        f.1.comp ((ProfiniteCompletion.eta (GrpCat.of (𝒜                         (Fin n) K))).hom.comp (detSplit hn))
      invFun := fun χ =>
        ⟨eZ.symm.toMonoidHom.comp (liftChar χ).hom.toMonoidHom,
          heZ_cont.comp (liftChar χ).hom.continuous_toFun⟩
      left_inv := fun f => by
        let χ := f.1.comp ((ProfiniteCompletion.eta (GrpCat.of (𝒜                         (Fin n) K))).hom.comp (detSplit hn))
        apply Subtype.ext; apply MonoidHom.ext
        refine fun x => congr_fun ((ProfiniteCompletion.denseRange (G := GrpCat.of (𝒜                         (Fin n) K))).equalizer
          (heZ_cont.comp (liftChar χ).hom.continuous_toFun) f.2 ?_) x
        funext g
        change eZ.symm ((liftChar χ).hom (ProfiniteCompletion.etaFn _ g)) =
          f.1 (ProfiniteCompletion.etaFn _ g)
        rw [hlift_apply]
        exact (gl_hom_eq_detSplit hn
          (f.1.comp (ProfiniteCompletion.eta (GrpCat.of (𝒜                         (Fin n) K))).hom) g).symm
      right_inv := fun χ => by
        ext c
        change eZ.symm ((liftChar χ).hom (ProfiniteCompletion.etaFn _ (detSplit hn c))) = χ c
        rw [hlift_apply, det_detSplit] }

end GLCompletion

/-! ### Section 3: Finite étale covers of a Noetherian UFD and comparison with `Aut_R(E)` -/

section EtaleCovers

open OMA.S_mo_319024

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R]


def IsConn (B : Type u) [CommRing B] : Prop :=
  Nontrivial B ∧ ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1

lemma cover_flat (A : Cover R) : Module.Flat R A.val := by
  haveI : 𝒻             R A.val := A.2.2
  infer_instance

lemma cover_finite (A : Cover R) : Module.Finite R A.val := A.2.1
lemma cover_etale (A : Cover R) : 𝒻             R A.val := A.2.2

noncomputable def mkCover (B : Type u) [CommRing B] [Algebra R B]
    [Module.Finite R B] [𝒻             R B] : Cover R :=
  ⟨CommAlgCat.of R B, ⟨inferInstance, inferInstance⟩⟩

noncomputable def selfCover (R : Type u) [CommRing R] : Cover R :=
  ⟨CommAlgCat.of R R, ⟨inferInstance, inferInstance⟩⟩

noncomputable def tensorCover (A B : Cover R) : Cover R := by
  haveI := A.2.1; haveI := A.2.2; haveI := B.2.1; haveI := B.2.2
  haveI : 𝒻             R (A.val ⊗[R] B.val) := 𝔄                  R A.val (A.val ⊗[R] B.val)
  exact ⟨CommAlgCat.of R (A.val ⊗[R] B.val), ⟨inferInstance, inferInstance⟩⟩

lemma cover_algHom_eq_of_comp_eq (A : Cover R) {D Ω : Type u}
    [CommRing D] [IsDomain D] [Algebra R D]
    [CommRing Ω] [Nontrivial Ω] [Algebra R Ω]
    (y : D →ₐ[R] Ω) {j₁ j₂ : A.val →ₐ[R] D} (h : y.comp j₁ = y.comp j₂) :
    j₁ = j₂ := by
  haveI := A.2.1; haveI := A.2.2
  let B := A.val ⊗[R] A.val
  haveI : 𝒻             R B := 𝔄                  R A.val B
  let μ : B →ₐ[R] A.val := 𝓜                           R (S := A.val)
  have hμ_surj : 𝓂                   μ := fun a => ⟨a ⊗ₜ 1, by
    change 𝓜                           R (a ⊗ₜ[R] (1 : A.val)) = a; simp⟩
  letI : Algebra B A.val := μ.toRingHom.toAlgebra
  haveI : IsScalarTower R B A.val := IsScalarTower.of_algebraMap_eq' μ.comp_algebraMap.symm
  haveI : 𝒻             B A.val := 𝕢                                R B A.val
  let I : Ideal B := RingHom.ker (algebraMap B A.val)
  have hI2 : I * I = I :=
    (𝓭                                       (R := B) (S := A.val) hμ_surj).mp inferInstance
  haveI : Module.Finite R B := inferInstance
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have hIfg : I.FG := IsNoetherian.noetherian I
  have hle : (I : Submodule B B) ≤ I • (I : Submodule B B) := by
    rw [Ideal.smul_eq_mul, hI2]
  rcases Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I (I : Submodule B B)
    hIfg hle with ⟨e, heI, he0⟩
  have he : ∀ z ∈ I, e * z = 0 := fun z hz => by simpa only [smul_eq_mul] using he0 z hz
  let φ : B →ₐ[R] D := 𝒞                          j₁ j₂ (fun _ _ => Commute.all _ _)
  have hyφ : y.comp φ = (y.comp j₁).comp μ := by
    apply 𝕄                         
    intro a₁ a₂
    have h2 : y (j₂ a₂) = y (j₁ a₂) := AlgHom.congr_fun h.symm a₂
    change y (j₁ a₁ * j₂ a₂) = y (j₁ (a₁ * a₂))
    simp only [map_mul, h2]
  have hye1 : y (φ (e - 1)) = 0 := by
    have hμe : μ (e - 1) = 0 := heI
    change (y.comp φ) (e - 1) = 0
    rw [hyφ, AlgHom.comp_apply, hμe, map_zero]
  have hφe : φ e ≠ 0 := by
    intro h0
    rw [map_sub, h0, map_one, zero_sub, map_neg, map_one, neg_eq_zero] at hye1
    exact one_ne_zero hye1
  ext a
  have haI : (a ⊗ₜ[R] (1 : A.val) - (1 : A.val) ⊗ₜ[R] a : B) ∈ I := by
    change 𝓜                           R (a ⊗ₜ[R] (1 : A.val) - (1 : A.val) ⊗ₜ[R] a) = 0
    simp
  have hmul : φ e * (j₁ a - j₂ a) = 0 := by
    have h0 := congr_arg φ (he _ haI)
    rw [map_mul, map_sub, map_zero] at h0
    have h1 : φ (a ⊗ₜ[R] (1 : A.val)) = j₁ a := by
      change (𝒞                          j₁ j₂ _) (a ⊗ₜ 1) = j₁ a
      rw [𝒥                              , map_one, mul_one]
    have h2 : φ ((1 : A.val) ⊗ₜ[R] a) = j₂ a := by
      change (𝒞                          j₁ j₂ _) (1 ⊗ₜ a) = j₂ a
      rw [𝒥                              , map_one, one_mul]
    rwa [h1, h2] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hφe)

lemma cover_baseChange_inj (A : Cover R) {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] (hinj : 𝒢                  (algebraMap S T)) :
    𝒢                  (fun x : S ⊗[R] A.val => (1 : T) ⊗ₜ[S] x) := by
  haveI := cover_flat A
  haveI := A.2.2
  haveI : Module.Flat S (S ⊗[R] A.val) := inferInstance
  let f : S →ₗ[S] T := 𝕁                 S T
  let g := LinearMap.rTensor (S ⊗[R] A.val) f
  have hg : 𝒢                  g :=
    Module.Flat.rTensor_preserves_injective_linearMap f hinj
  let eqv : S ⊗[S] (S ⊗[R] A.val) ≃ₗ[S] S ⊗[R] A.val := TensorProduct.lid S (S ⊗[R] A.val)
  intro x y hxy
  apply eqv.symm.injective
  apply hg
  simpa [g, eqv, f] using hxy

lemma cover_toFrac_inj (A : Cover R) :
    𝒢                  (𝒩                                  : A.val →ₐ[R] (FractionRing R) ⊗[R] A.val) := by
  haveI := cover_flat A
  let f : R →ₗ[R] (FractionRing R) := 𝕁                 R (FractionRing R)
  have hg : 𝒢                  (LinearMap.rTensor A.val f) :=
    Module.Flat.rTensor_preserves_injective_linearMap f (IsFractionRing.injective R (FractionRing R))
  intro a b hab
  have : (1 : R) ⊗ₜ[R] a = (1 : R) ⊗ₜ[R] b := hg (by simpa [f] using hab)
  simpa using congr_arg (TensorProduct.lid R A.val) this

lemma cover_dvd_of_dvd_pow (A : Cover R) {π : R} (hπ : Irreducible π) {a : A.val}
    {m : ℕ} (hdvd : ∃ b : A.val, a ^ m = algebraMap R A.val π * b) :
    ∃ c : A.val, a = algebraMap R A.val π * c := by
  haveI := A.2.2
  have hprime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  let I : Ideal R := Ideal.span {π}
  haveI : I.IsPrime := Ideal.span_singleton_prime hπ.ne_zero |>.mpr hprime
  let S := R ⧸ I
  haveI : IsDomain S := Ideal.Quotient.isDomain I
  let κ := FractionRing S
  haveI : 𝒻             S (S ⊗[R] A.val) := inferInstance
  haveI : 𝒻             κ (κ ⊗[S] (S ⊗[R] A.val)) := inferInstance
  haveI : IsReduced (κ ⊗[S] (S ⊗[R] A.val)) :=
    Algebra.FormallyUnramified.isReduced_of_field κ (κ ⊗[S] (S ⊗[R] A.val))
  have hinj : 𝒢                  (fun x : S ⊗[R] A.val => (1 : κ) ⊗ₜ[S] x) :=
    cover_baseChange_inj A (IsFractionRing.injective S κ)
  rcases hdvd with ⟨b, hb⟩
  have hpow0 : ((1 : S) ⊗ₜ[R] a : S ⊗[R] A.val) ^ m = 0 := by
    change (𝒩                                  a : S ⊗[R] A.val) ^ m = 0
    rw [← map_pow, 𝓫                                       , hb,
      ← 𝒰               , TensorProduct.tmul_smul, TensorProduct.smul_tmul', 𝒰               ]
    have hq0 : algebraMap R S π = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp [hq0]
  have hpow0' : ((1 : κ) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a : S ⊗[R] A.val)) ^ m = 0 := by
    change (𝒩                                  ((1 : S) ⊗ₜ[R] a) : κ ⊗[S] (S ⊗[R] A.val)) ^ m = 0
    rw [← map_pow, 𝓫                                       , hpow0, TensorProduct.tmul_zero]
  have hx0 : ((1 : S) ⊗ₜ[R] a : S ⊗[R] A.val) = 0 :=
    hinj (by simpa using IsNilpotent.eq_zero ⟨m, hpow0'⟩)
  let eqv := 𝕂                                                 A.val I
  have hmem : a ∈ Ideal.map (algebraMap R A.val) I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply eqv.injective
    have h1 : eqv (Ideal.Quotient.mk (Ideal.map (algebraMap R A.val) I) a) =
        a ⊗ₜ[R] (1 : S) := rfl
    have h0' : (a ⊗ₜ[R] (1 : S) : A.val ⊗[R] S) = 0 := by
      simpa using congr_arg (𝕊                          R S A.val) hx0
    rw [h1, h0', map_zero]
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
  exact hmem

lemma cover_exists_common_den (A : Cover R) (z : (FractionRing R) ⊗[R] A.val) :
    ∃ (s : R), s ≠ 0 ∧ ∃ a : A.val, z = (algebraMap R (FractionRing R) s)⁻¹ ⊗ₜ[R] a := by
  refine TensorProduct.induction_on z ⟨1, one_ne_zero, 0, by simp⟩ ?_ ?_
  · intro f a
    rcases IsFractionRing.div_surjective (A := R) f with ⟨r, s, hs, rfl⟩
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
    refine ⟨s, hs0, r • a, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', 𝒰               , div_eq_mul_inv]
  · rintro x y ⟨s₁, hs₁, a₁, rfl⟩ ⟨s₂, hs₂, a₂, rfl⟩
    refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, s₂ • a₁ + s₁ • a₂, ?_⟩
    have h1 : algebraMap R (FractionRing R) s₁ ≠ 0 :=
      fun h => hs₁ (IsFractionRing.injective R (FractionRing R) (by simpa using h))
    have h2 : algebraMap R (FractionRing R) s₂ ≠ 0 :=
      fun h => hs₂ (IsFractionRing.injective R (FractionRing R) (by simpa using h))
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    congr 1
    · rw [TensorProduct.smul_tmul', 𝒰               , map_mul, mul_inv_rev]
      congr 1; field_simp [h1, h2]
    · rw [TensorProduct.smul_tmul', 𝒰               , map_mul, mul_inv_rev]
      congr 1; field_simp [h1, h2]

lemma cover_mem_of_isIntegral (A : Cover R) {z : (FractionRing R) ⊗[R] A.val} (hz : IsIntegral R z) :
    ∃ a : A.val, (1 : (FractionRing R)) ⊗ₜ[R] a = z := by
  classical
  letI : NormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid.toNormalizationMonoid
  rcases cover_exists_common_den A z with ⟨s, hs0, a, rfl⟩
  suffices ∀ (k : ℕ) (s : R) (hs : s ≠ 0) (a : A.val),
      (UniqueFactorizationMonoid.normalizedFactors s).card = k →
      IsIntegral R ((algebraMap R (FractionRing R) s)⁻¹ ⊗ₜ[R] a : (FractionRing R) ⊗[R] A.val) →
      ∃ b : A.val, (1 : (FractionRing R)) ⊗ₜ[R] b = (algebraMap R (FractionRing R) s)⁻¹ ⊗ₜ[R] a from
    this _ s hs0 a rfl hz
  intro k
  induction k with
  | zero =>
      intro s hs a hcard _
      have hu : IsUnit s := by
        by_contra hnu
        rcases WfDvdMonoid.exists_irreducible_factor hnu hs with ⟨π, hπ, hdvd⟩
        have hmem := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hπ.ne_zero hs).mp hdvd
        have h1 : (UniqueFactorizationMonoid.normalizedFactors π).card = 1 :=
          by rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hπ]; simp
        have := 𝔧                     hmem
        omega
      rcases hu with ⟨u, rfl⟩
      refine ⟨(↑(u⁻¹) : R) • a, ?_⟩
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', 𝒰               , mul_one]
      congr 1
      have : algebraMap R (FractionRing R) u.val * algebraMap R (FractionRing R) (↑(u⁻¹) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      exact (inv_eq_of_mul_eq_one_right this).symm
  | succ k ih =>
      intro s hs a hcard hint
      have hnu : ¬ IsUnit s := by
        intro hu
        rw [UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu] at hcard
        simp at hcard
      rcases WfDvdMonoid.exists_irreducible_factor hnu hs with ⟨π, hπ, s', rfl⟩
      have hπ0 : π ≠ 0 := left_ne_zero_of_mul hs
      have hs'0 : s' ≠ 0 := right_ne_zero_of_mul hs
      have hint' := hint
      rcases hint' with ⟨f, hfmon, hfev⟩
      let m := f.natDegree
      have htmul_pow : ∀ (x : (FractionRing R)) (y : A.val) (t : ℕ),
          (x ⊗ₜ[R] y : (FractionRing R) ⊗[R] A.val) ^ t = (x ^ t) ⊗ₜ[R] (y ^ t) := by
        intro x y t
        induction t with
        | zero => simp; rfl
        | succ t iht =>
            rw [pow_succ, pow_succ, pow_succ, iht, 𝓶                                  ]
      have hmul0 : (algebraMap R (FractionRing R) (π * s')) ^ m •
          Polynomial.eval₂ (algebraMap R ((FractionRing R) ⊗[R] A.val))
            ((algebraMap R (FractionRing R) (π * s'))⁻¹ ⊗ₜ[R] a) f = 0 := by
        rw [hfev, smul_zero]
      have hsF : algebraMap R (FractionRing R) (π * s') ≠ 0 :=
        fun h => hs (IsFractionRing.injective R (FractionRing R) (by simpa using h))
      have hpoly : (1 : (FractionRing R)) ⊗ₜ[R]
          (a ^ m + ∑ i ∈ 𝔖            m,
            algebraMap R A.val (f.coeff i * (π * s') ^ (m - i)) * a ^ i) = 0 := by
        rw [← hmul0]
        symm
        rw [Polynomial.eval₂_eq_sum_range, ē                    ,
          show f.coeff m = 1 from hfmon.leadingCoeff, map_one, one_mul, add_comm, smul_add,
          Ė              , TensorProduct.tmul_add, TensorProduct.tmul_sum]
        refine congr_arg₂ (· + ·) ?_ (𝓽                rfl fun i hi => ?_)
        · rw [htmul_pow, TensorProduct.smul_tmul', smul_eq_mul, inv_pow,
            mul_inv_cancel₀ (pow_ne_zero m hsF)]
        · have him : i ≤ m := 𝕠            (𝕐.mp                hi)
          rw [htmul_pow, ← 𝒰               , smul_comm, TensorProduct.smul_tmul', smul_eq_mul]
          have hcancel : algebraMap R (FractionRing R) (π * s') ^ m * (algebraMap R (FractionRing R) (π * s'))⁻¹ ^ i =
              algebraMap R (FractionRing R) ((π * s') ^ (m - i)) := by
            rw [map_pow, inv_pow]
            apply mul_right_cancel₀ (pow_ne_zero i hsF)
            rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hsF), mul_one, ← pow_add,
              𝓓                  him]
          rw [hcancel]
          have hstep : f.coeff i • ((algebraMap R (FractionRing R) ((π * s') ^ (m - i))) ⊗ₜ[R] (a ^ i) :
              (FractionRing R) ⊗[R] A.val) =
              (1 : (FractionRing R)) ⊗ₜ[R] (algebraMap R A.val (f.coeff i * (π * s') ^ (m - i)) * a ^ i) := by
            rw [← mul_one (algebraMap R (FractionRing R) ((π * s') ^ (m - i))),
              ← 𝒰               , TensorProduct.smul_tmul, ← TensorProduct.tmul_smul,
              smul_smul, 𝒰               ]
          exact hstep
      have ha0 : a ^ m + ∑ i ∈ 𝔖            m,
          algebraMap R A.val (f.coeff i * (π * s') ^ (m - i)) * a ^ i = 0 :=
        cover_toFrac_inj A (by simpa using hpoly)
      have hdvd : ∃ b : A.val, a ^ m = algebraMap R A.val π * b := by
        refine ⟨-(∑ i ∈ 𝔖            m,
          algebraMap R A.val (f.coeff i * s' * (π * s') ^ (m - i - 1)) * a ^ i), ?_⟩
        rw [eq_neg_of_add_eq_zero_left ha0, mul_neg, 𝔟             ]
        congr 1
        refine 𝓽                rfl fun i hi => ?_
        have hpos : 1 ≤ m - i := by have := 𝕐.mp                hi; omega
        rw [← mul_assoc, ← map_mul]
        congr 2
        calc f.coeff i * (π * s') ^ (m - i)
            = f.coeff i * ((π * s') ^ (m - i - 1) * (π * s')) := by
              rw [← pow_succ, 𝓓                  hpos]
          _ = π * (f.coeff i * s' * (π * s') ^ (m - i - 1)) := by ring
      rcases cover_dvd_of_dvd_pow A hπ hdvd with ⟨a', rfl⟩
      have heq : ((algebraMap R (FractionRing R) (π * s'))⁻¹ ⊗ₜ[R] (algebraMap R A.val π * a') :
          (FractionRing R) ⊗[R] A.val) = (algebraMap R (FractionRing R) s')⁻¹ ⊗ₜ[R] a' := by
        have hπF : algebraMap R (FractionRing R) π ≠ 0 :=
          fun h => hπ0 (IsFractionRing.injective R (FractionRing R) (by simpa using h))
        rw [← 𝒰               , TensorProduct.tmul_smul, TensorProduct.smul_tmul', 𝒰               ,
          map_mul, mul_inv_rev]
        congr 1; field_simp [hπF]
      rw [heq] at hint ⊢
      have hcard' : (UniqueFactorizationMonoid.normalizedFactors s').card = k := by
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hπ0 hs'0, 𝔑                ,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hπ, 𝓛                      ]
          at hcard
        omega
      exact ih s' hs'0 a' hcard' hint

lemma conn_cover_frac_field (A : Cover R) (hA : IsConn A.val) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra (FractionRing R) L) (_ : Module.Finite (FractionRing R) L)
      (_ : 𝒶                   (FractionRing R) L), Nonempty (((FractionRing R) ⊗[R] A.val) ≃ₐ[(FractionRing R)] L) := by
  haveI := A.2.1; haveI := A.2.2; haveI := hA.1
  have hconn : IsConn ((FractionRing R) ⊗[R] A.val) := by
    refine ⟨⟨⟨1, 0, fun h => one_ne_zero (cover_toFrac_inj A (by
      rw [map_one, map_zero]; exact h))⟩⟩, ?_⟩
    intro e he
    have hint : IsIntegral R e :=
      ⟨𝒦            ^ 2 - 𝒦           , 𝕳                          (by norm_num), by
        simp [sq, he.eq]⟩
    rcases cover_mem_of_isIntegral A hint with ⟨a, rfl⟩
    have ha : IsIdempotentElem a :=
      cover_toFrac_inj A (by simpa [𝓶                                  ] using he.eq)
    rcases hA.2 a ha with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr rfl
  haveI : 𝒻             (FractionRing R) ((FractionRing R) ⊗[R] A.val) := inferInstance
  haveI : Module.Finite (FractionRing R) ((FractionRing R) ⊗[R] A.val) := inferInstance
  rcases (𝕌                                             
    (K := (FractionRing R)) (A := (FractionRing R) ⊗[R] A.val)).mp inferInstance with
    ⟨I, hIfin, Ai, hfield, halg, eqv, hsep⟩
  classical
  have hne : Nonempty I := by
    by_contra hemp
    haveI : IsEmpty I := not_nonempty_iff.mp hemp
    haveI := hconn.1
    exact one_ne_zero (eqv.injective (Subsingleton.elim (eqv 1) (eqv 0)))
  rcases hne with ⟨i₀⟩
  have huniq : ∀ i : I, i = i₀ := by
    intro i
    by_contra hii
    let v : ∀ j : I, Ai j := fun j => if j = i₀ then 1 else 0
    have hv : IsIdempotentElem (eqv.symm v) := by
      change eqv.symm v * eqv.symm v = eqv.symm v
      rw [← map_mul]; congr 1; funext j; simp only [Pi.mul_apply, v]; split_ifs <;> simp
    rcases hconn.2 _ hv with h0 | h1
    · have := congr_fun (congr_arg eqv h0) i₀; simp [v] at this
    · have := congr_fun (congr_arg eqv h1) i; simp [v, hii] at this
  let proj : (∀ j : I, Ai j) ≃ₐ[(FractionRing R)] Ai i₀ :=
    { toFun := fun f => f i₀
      invFun := fun x j => huniq j ▸ x
      left_inv := fun f => by funext j; cases huniq j; rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let eL := eqv.trans proj
  haveI : Module.Finite (FractionRing R) (Ai i₀) := Module.Finite.equiv eL.toLinearEquiv
  exact ⟨Ai i₀, hfield i₀, halg i₀, inferInstance, hsep i₀, ⟨eL⟩⟩

lemma conn_cover_isDomain (A : Cover R) (hA : IsConn A.val) : IsDomain A.val := by
  rcases conn_cover_frac_field A hA with ⟨L, _, _, _, _, ⟨eL⟩⟩
  let f : A.val →+* L := eL.toRingHom.comp
    (𝒩                                  : A.val →ₐ[R] (FractionRing R) ⊗[R] A.val).toRingHom
  exact 𝒢.isDomain                  f (eL.injective.comp (cover_toFrac_inj A))

noncomputable def idempQuotCover (A : Cover R) (e : A.val) (he : IsIdempotentElem e) : Cover R := by
  haveI := A.2.1; haveI := A.2.2
  let I : Ideal A.val := Ideal.span {e}
  have hI2 : IsIdempotentElem (RingHom.ker (algebraMap A.val (A.val ⧸ I))) := by
    have hk : RingHom.ker (algebraMap A.val (A.val ⧸ I)) = I := Ideal.mk_ker
    rw [hk]; change I * I = I
    rw [Ideal.span_singleton_mul_span_singleton, he.eq]
  haveI : 𝓥                     A.val (A.val ⧸ I) :=
    (𝓭                                      
      (R := A.val) (S := A.val ⧸ I) Ideal.Quotient.mk_surjective).mpr hI2
  haveI : 𝔞                          A.val (A.val ⧸ I) :=
    𝔞.quotient                          (Submodule.fg_span_singleton e)
  haveI : 𝒻             A.val (A.val ⧸ I) := {}
  haveI : 𝒻             R (A.val ⧸ I) := 𝔄                  R A.val (A.val ⧸ I)
  haveI : Module.Finite R (A.val ⧸ I) :=
    Module.Finite.of_surjective (𝒾            A.val (A.val ⧸ I) |>.restrictScalars R |>.toLinearMap)
      Ideal.Quotient.mk_surjective
  exact ⟨CommAlgCat.of R (A.val ⧸ I), ⟨inferInstance, inferInstance⟩⟩

noncomputable def idempSplitEquiv (A : Cover R) (e : A.val) (he : IsIdempotentElem e) :
    A.val ≃ₐ[R] (idempQuotCover A (1 - e) he.one_sub).val × (idempQuotCover A e he).val := by
  let I₁ : Ideal A.val := Ideal.span {1 - e}
  let I₂ : Ideal A.val := Ideal.span {e}
  have hinf : I₁ ⊓ I₂ = ⊥ := by
    ext x
    rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton, Ideal.mem_bot]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ?_, fun hx => by simp [hx]⟩
    have hxe : x * e = a * ((1 - e) * e) := by rw [ha]; ring
    have hx1 : x * (1 - e) = b * (e * (1 - e)) := by rw [hb]; ring
    calc x = x * e + x * (1 - e) := by ring
      _ = a * ((1 - e) * e) + b * (e * (1 - e)) := by rw [hxe, hx1]
      _ = 0 := by simp [mul_sub, sub_mul, he.eq]
  let f : A.val →ₐ[R] (A.val ⧸ I₁) × (A.val ⧸ I₂) :=
    AlgHom.prod (Ideal.Quotient.mkₐ R I₁) (Ideal.Quotient.mkₐ R I₂)
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero]
    have h1 : x - y ∈ I₁ := Ideal.Quotient.eq.mp (congr_arg Prod.fst hxy)
    have h2 : x - y ∈ I₂ := Ideal.Quotient.eq.mp (congr_arg Prod.snd hxy)
    have : x - y ∈ (⊥ : Ideal A.val) := hinf ▸ ⟨h1, h2⟩
    simpa using this
  · rintro ⟨q₁, q₂⟩
    rcases Ideal.Quotient.mk_surjective q₁ with ⟨a₁, rfl⟩
    rcases Ideal.Quotient.mk_surjective q₂ with ⟨a₂, rfl⟩
    refine ⟨a₁ * e + a₂ * (1 - e), Prod.ext ?_ ?_⟩
    · apply Ideal.Quotient.eq.mpr
      have : a₁ * e + a₂ * (1 - e) - a₁ = (a₂ - a₁) * (1 - e) := by ring
      rw [this]; exact Ideal.mem_span_singleton.mpr ⟨a₂ - a₁, mul_comm _ _⟩
    · apply Ideal.Quotient.eq.mpr
      have : a₁ * e + a₂ * (1 - e) - a₂ = (a₁ - a₂) * e := by ring
      rw [this]; exact Ideal.mem_span_singleton.mpr ⟨a₁ - a₂, mul_comm _ _⟩

noncomputable def prodAlgHomEquiv {B₁ B₂ D : Type u} [CommRing B₁] [CommRing B₂] [CommRing D]
    [IsDomain D] [Algebra R B₁] [Algebra R B₂] [Algebra R D] :
    ((B₁ × B₂) →ₐ[R] D) ≃ (B₁ →ₐ[R] D) ⊕ (B₂ →ₐ[R] D) where
  toFun φ := by
    classical
    exact if h : φ (1, 0) = 1 then
      Sum.inl
        { toFun := fun b => φ (b, 0)
          map_one' := h
          map_mul' := fun x y => by rw [← map_mul]; simp
          map_zero' := map_zero φ
          map_add' := fun x y => by rw [← map_add]; simp
          commutes' := fun r => by
            calc φ (algebraMap R B₁ r, 0)
                = φ (algebraMap R (B₁ × B₂) r * (1, 0)) := by
                  congr 1; exact Prod.ext (mul_one _).symm (mul_zero _).symm
              _ = algebraMap R D r := by rw [map_mul, φ.commutes, h, mul_one] }
    else
      Sum.inr
        { toFun := fun b => φ (0, b)
          map_one' := by
            have hid : IsIdempotentElem (φ (1, 0)) := by
              change φ (1, 0) * φ (1, 0) = φ (1, 0); rw [← map_mul]; simp
            have h0 : φ (1, 0) = 0 := (IsIdempotentElem.iff_eq_zero_or_one.mp hid).resolve_right h
            have hsum : φ (1, 0) + φ (0, 1) = 1 := by
              rw [← map_add]; exact (show φ ((1, 0) + (0, 1)) = φ 1 by congr 1; ext <;> simp).trans φ.map_one
            rwa [h0, zero_add] at hsum
          map_mul' := fun x y => by rw [← map_mul]; simp
          map_zero' := map_zero φ
          map_add' := fun x y => by rw [← map_add]; simp
          commutes' := fun r => by
            have hid : IsIdempotentElem (φ (1, 0)) := by
              change φ (1, 0) * φ (1, 0) = φ (1, 0); rw [← map_mul]; simp
            have h0 : φ (1, 0) = 0 := (IsIdempotentElem.iff_eq_zero_or_one.mp hid).resolve_right h
            have h01 : φ (0, 1) = 1 := by
              have hsum : φ (1, 0) + φ (0, 1) = 1 := by rw [← map_add]; exact (show φ ((1, 0) + (0, 1)) = φ 1 by congr 1; ext <;> simp).trans φ.map_one
              rwa [h0, zero_add] at hsum
            calc φ (0, algebraMap R B₂ r)
                = φ (algebraMap R (B₁ × B₂) r * (0, 1)) := by
                  congr 1; exact Prod.ext (mul_zero _).symm (mul_one _).symm
              _ = algebraMap R D r := by rw [map_mul, φ.commutes, h01, mul_one] }
  invFun s := Sum.elim
    (fun f => f.comp (AlgHom.fst R B₁ B₂))
    (fun g => g.comp (AlgHom.snd R B₁ B₂)) s
  left_inv φ := by
    classical
    have hid : IsIdempotentElem (φ (1, 0)) := by
      change φ (1, 0) * φ (1, 0) = φ (1, 0); rw [← map_mul]; simp
    have hsum : φ (1, 0) + φ (0, 1) = 1 := by rw [← map_add]; exact (show φ ((1, 0) + (0, 1)) = φ 1 by congr 1; ext <;> simp).trans φ.map_one
    by_cases h : φ (1, 0) = 1
    · have h01 : φ (0, 1) = 0 := by
        have := hsum; rw [h] at this; exact add_left_cancel (this.trans (add_zero 1).symm)
      simp only [dif_pos h, Sum.elim_inl]
      ext ⟨b₁, b₂⟩
      have : (b₁, b₂) = (b₁, 0) + (0, b₂) * (0, 1) := by ext <;> simp
      conv_rhs => rw [this, map_add, map_mul, h01, mul_zero, add_zero]
      rfl
    · have h0 : φ (1, 0) = 0 := (IsIdempotentElem.iff_eq_zero_or_one.mp hid).resolve_right h
      simp only [dif_neg h, Sum.elim_inr]
      ext ⟨b₁, b₂⟩
      have : (b₁, b₂) = (b₁, 0) * (1, 0) + (0, b₂) := by ext <;> simp
      conv_rhs => rw [this, map_add, map_mul, h0, mul_zero, zero_add]
      rfl
  right_inv s := by
    classical
    rcases s with f | g
    · simp
    · simp

lemma cover_finrank_split (A : Cover R) (e : A.val) (he : IsIdempotentElem e) :
    Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A.val) =
      Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] (idempQuotCover A (1 - e) he.one_sub).val) +
      Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] (idempQuotCover A e he).val) := by
  let B₁ := (idempQuotCover A (1 - e) he.one_sub).val
  let B₂ := (idempQuotCover A e he).val
  haveI := (idempQuotCover A (1 - e) he.one_sub).2.1
  haveI := (idempQuotCover A e he).2.1
  haveI : Module.Finite (FractionRing R) ((FractionRing R) ⊗[R] B₁) := inferInstance
  haveI : Module.Finite (FractionRing R) ((FractionRing R) ⊗[R] B₂) := inferInstance
  let eqv := idempSplitEquiv A e he
  let l1 : (FractionRing R) ⊗[R] A.val ≃ₗ[(FractionRing R)] (FractionRing R) ⊗[R] (B₁ × B₂) :=
    𝕆                           AlgEquiv.refl eqv |>.toLinearEquiv
  let l2 : (FractionRing R) ⊗[R] (B₁ × B₂) ≃ₗ[(FractionRing R)] ((FractionRing R) ⊗[R] B₁) × ((FractionRing R) ⊗[R] B₂) :=
    TensorProduct.prodRight R (FractionRing R) (FractionRing R) B₁ B₂
  rw [(l1.trans l2).finrank_eq, Module.finrank_prod]

lemma cover_finrank_pos (A : Cover R) [Nontrivial A.val] :
    0 < Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A.val) := by
  haveI := A.2.1
  haveI : Module.Finite (FractionRing R) ((FractionRing R) ⊗[R] A.val) := inferInstance
  haveI : Nontrivial ((FractionRing R) ⊗[R] A.val) :=
    ⟨⟨1, 0, fun h => one_ne_zero (cover_toFrac_inj A (by
      rw [map_one, map_zero]; exact h))⟩⟩
  exact Module.finrank_pos

/-! The sub-`R`-algebra `E ⊆ (AlgebraicClosure (FractionRing R))` swept out by all finite étale `R`-algebras. -/

noncomputable def etaleAlg (R : Type u) [CommRing R] [IsDomain R] :
    Subalgebra R (AlgebraicClosure (FractionRing R)) where
  carrier := {z | ∃ (B : Cover R) (φ : B.val →ₐ[R] AlgebraicClosure (FractionRing R))
    (b : B.val), φ b = z}
  mul_mem' := by
    rintro _ _ ⟨B₁, φ₁, b₁, rfl⟩ ⟨B₂, φ₂, b₂, rfl⟩
    refine ⟨tensorCover B₁ B₂,
      𝒞                          φ₁ φ₂ (fun _ _ => Commute.all _ _), b₁ ⊗ₜ b₂, ?_⟩
    exact 𝒥                               φ₁ φ₂ _ b₁ b₂
  one_mem' := ⟨selfCover R, 𝒾            R _, 1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨B₁, φ₁, b₁, rfl⟩ ⟨B₂, φ₂, b₂, rfl⟩
    refine ⟨tensorCover B₁ B₂,
      𝒞                          φ₁ φ₂ (fun _ _ => Commute.all _ _),
      b₁ ⊗ₜ 1 + 1 ⊗ₜ b₂, ?_⟩
    change (𝒞                          φ₁ φ₂ _) (b₁ ⊗ₜ 1 + 1 ⊗ₜ b₂) = φ₁ b₁ + φ₂ b₂
    simp
  zero_mem' := ⟨selfCover R, 𝒾            R _, 0, map_zero _⟩
  algebraMap_mem' r := ⟨selfCover R, 𝒾            R _, r, rfl⟩

lemma etaleAlg_isIntegral : 𝓁                  R (etaleAlg R) := by
  constructor
  rintro ⟨z, B, φ, b, rfl⟩
  haveI := B.2.1
  have hb : IsIntegral R b := 𝓋                             b
  rcases hb with ⟨f, hfmon, hfev⟩
  refine ⟨f, hfmon, Subtype.ext ?_⟩
  have := congr_arg φ hfev
  simpa [Polynomial.eval₂_eq_sum_range] using this

private lemma exists_domain_integral_hom_to_algClosed {R₀ E₀ Ω : Type u}
    [CommRing R₀] [IsDomain R₀] [CommRing E₀] [IsDomain E₀]
    [Algebra R₀ E₀] [𝓁                  R₀ E₀]
    (hi₀_inj : 𝒢                  (algebraMap R₀ E₀))
    [Field Ω] [IsAlgClosed Ω] (j₀ : R₀ →+* Ω) (hj₀_inj : 𝒢                  j₀) :
    ∃ φ : E₀ →+* Ω, ∀ r : R₀, φ (algebraMap R₀ E₀ r) = j₀ r := by
  letI : Algebra R₀ Ω := j₀.toAlgebra
  haveI : FaithfulSMul R₀ E₀ := (faithfulSMul_iff_algebraMap_injective R₀ E₀).mpr hi₀_inj
  haveI : FaithfulSMul R₀ Ω := (faithfulSMul_iff_algebraMap_injective R₀ Ω).mpr hj₀_inj
  let ψ : E₀ →ₐ[R₀] Ω := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.commutes⟩

private lemma exists_integral_algHom_to_algClosed {A E Ω : Type u} [CommRing A] [CommRing E]
    [Algebra A E] [𝓁                  A E] (hinj : 𝒢                  (algebraMap A E))
    [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] : Nonempty (E →ₐ[A] Ω) := by
  let p : Ideal A := RingHom.ker (algebraMap A Ω)
  haveI : p.IsPrime := RingHom.ker_isPrime (algebraMap A Ω)
  rcases Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal E)
    (fun a ha => by
      rw [Ideal.mem_comap, Ideal.mem_bot] at ha
      rw [hinj (ha.trans (map_zero _).symm)]; exact p.zero_mem)
    with ⟨P, _, hPprime, hPover⟩
  let R₀ := A ⧸ p
  let E₀ := E ⧸ P
  haveI : IsDomain R₀ := Ideal.Quotient.isDomain p
  haveI : IsDomain E₀ := Ideal.Quotient.isDomain P
  let i₀ : R₀ →+* E₀ := Ideal.quotientMap P (algebraMap A E) (by rw [← hPover])
  have hi₀_inj : 𝒢                  i₀ := by
    intro x y hxy
    rcases Ideal.Quotient.mk_surjective x with ⟨r₁, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨r₂, rfl⟩
    apply Ideal.Quotient.eq.mpr
    have : algebraMap A E (r₁ - r₂) ∈ P := by
      rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
    rwa [← hPover]
  letI : Algebra R₀ E₀ := i₀.toAlgebra
  haveI : 𝓁                  R₀ E₀ := by
    refine ⟨fun y => ?_⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
    rcases 𝓋                             (R := A) x with ⟨f, hfm, hfx⟩
    refine ⟨f.map (Ideal.Quotient.mk p), hfm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ f (algebraMap A E) (Ideal.Quotient.mk P) x).symm.trans
      ((congr_arg (Ideal.Quotient.mk P) hfx).trans (map_zero _))
  rcases exists_domain_integral_hom_to_algClosed (R₀ := R₀) (E₀ := E₀) hi₀_inj
    (RingHom.kerLift (algebraMap A Ω)) (RingHom.kerLift_injective (algebraMap A Ω)) with ⟨φ, hφ⟩
  exact ⟨{ toRingHom := φ.comp (Ideal.Quotient.mk P)
           commutes' := fun r => hφ (Ideal.Quotient.mk p r) }⟩

lemma exists_etaleAlg_to_omega (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] :
    Nonempty (etaleAlg R →ₐ[R] Ω) := by
  haveI : 𝓁                  R (etaleAlg R) := etaleAlg_isIntegral
  refine exists_integral_algHom_to_algClosed (fun r₁ r₂ h => ?_)
  apply IsFractionRing.injective R (FractionRing R)
  apply FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R))
  have hv : algebraMap R (AlgebraicClosure (FractionRing R)) r₁ = algebraMap R (AlgebraicClosure (FractionRing R)) r₂ := congr_arg Subtype.val h
  rwa [IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)),
    IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R))] at hv

lemma conn_cover_factor (A : Cover R) (j : A.val →ₐ[R] etaleAlg R) :
    ∃ (A₀ : Cover R), IsConn A₀.val ∧
      ∃ (q : A.val →ₐ[R] A₀.val) (j₀ : A₀.val →ₐ[R] etaleAlg R),
        𝓂                   q ∧ 𝒢                  j₀ ∧ j = j₀.comp q := by
  suffices ∀ (d : ℕ) (A : Cover R), Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A.val) = d →
      ∀ (j : A.val →ₐ[R] etaleAlg R),
      ∃ (A₀ : Cover R), IsConn A₀.val ∧
        ∃ (q : A.val →ₐ[R] A₀.val) (j₀ : A₀.val →ₐ[R] etaleAlg R),
          𝓂                   q ∧ 𝒢                  j₀ ∧ j = j₀.comp q from
    this _ A rfl j
  intro d
  induction d using 𝔃                       with
  | h d ih =>
      intro A hd j
      haveI : Nontrivial A.val := ⟨⟨1, 0, fun h =>
        (one_ne_zero (α := etaleAlg R)) (by rw [← j.map_one, h, map_zero])⟩⟩
      by_cases hconn : IsConn A.val
      · refine ⟨A, hconn, AlgHom.id R A.val, j, 𝖛                     , ?_, rfl⟩
        rcases conn_cover_frac_field A hconn with ⟨L, _, _, _, _, ⟨eL⟩⟩
        let liftF : (FractionRing R) ⊗[R] A.val →ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R)) :=
          { toRingHom := (𝒞                          (𝒾            (FractionRing R) (AlgebraicClosure (FractionRing R)))
              ((etaleAlg R).val.comp j) (fun _ _ => Commute.all _ _)).toRingHom
            commutes' := fun f => by simp }
        have hinjF : 𝒢                  liftF := fun x y hxy => by
          let g : L →+* (AlgebraicClosure (FractionRing R)) := liftF.toRingHom.comp eL.symm.toRingHom
          exact eL.injective (g.injective (by
            change liftF (eL.symm (eL x)) = liftF (eL.symm (eL y))
            simpa only [AlgEquiv.symm_apply_apply] using hxy))
        intro a₁ a₂ ha
        apply cover_toFrac_inj A
        apply hinjF
        simpa [liftF] using congr_arg Subtype.val ha
      · have hex : ∃ e : A.val, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
          simp only [IsConn, not_and, not_forall] at hconn
          rcases hconn inferInstance with ⟨e, he, hne⟩
          push Not at hne
          exact ⟨e, he, hne.1, hne.2⟩
        rcases hex with ⟨e, he, he0, he1⟩
        let A₁ := idempQuotCover A (1 - e) he.one_sub
        let A₂ := idempQuotCover A e he
        haveI : Nontrivial A₁.val := by
          refine Ideal.Quotient.nontrivial_iff.mpr ?_
          rw [ne_eq, Ideal.span_singleton_eq_top]
          intro hu
          rcases hu with ⟨u, hu⟩
          have := congr_arg (· * u⁻¹.val) (show (1 - e) * (1 - e) = 1 - e from he.one_sub.eq)
          have h1e : 1 - e = 1 := by
            have h2 : u * u = u * 1 := Units.ext (by simp [hu, he.one_sub.eq])
            rw [← hu, mul_left_cancel h2, Units.val_one]
          exact he0 (by linear_combination -h1e)
        haveI : Nontrivial A₂.val := by
          refine Ideal.Quotient.nontrivial_iff.mpr ?_
          rw [ne_eq, Ideal.span_singleton_eq_top]
          intro hu
          rcases hu with ⟨u, hu⟩
          have h2 : u * u = u * 1 := Units.ext (by simp [hu, he.eq])
          exact he1 (by rw [← hu, mul_left_cancel h2, Units.val_one])
        have hd1 : 0 < Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₁.val) := cover_finrank_pos A₁
        have hd2 : 0 < Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₂.val) := cover_finrank_pos A₂
        have hsplit : d = Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₁.val) +
            Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₂.val) := hd.symm.trans (cover_finrank_split A e he)
        let eqv := idempSplitEquiv A e he
        let j' := j.comp eqv.symm.toAlgHom
        rcases hs : prodAlgHomEquiv (R := R) j' with j₁ | j₂
        · have hj' : j' = j₁.comp (AlgHom.fst R A₁.val A₂.val) := by
            have := (prodAlgHomEquiv (R := R)).symm_apply_apply j'
            rw [hs] at this; exact this.symm
          rcases ih _ (by omega) A₁ rfl j₁ with ⟨A₀, hA₀, q₁, j₀, hq₁, hj₀, rfl⟩
          refine ⟨A₀, hA₀, q₁.comp ((AlgHom.fst R A₁.val A₂.val).comp eqv.toAlgHom), j₀,
            hq₁.comp (Prod.fst_surjective.comp eqv.surjective), hj₀, ?_⟩
          ext a
          have := AlgHom.congr_fun hj' (eqv a)
          simpa [j'] using this
        · have hj' : j' = j₂.comp (AlgHom.snd R A₁.val A₂.val) := by
            have := (prodAlgHomEquiv (R := R)).symm_apply_apply j'
            rw [hs] at this; exact this.symm
          rcases ih _ (by omega) A₂ rfl j₂ with ⟨A₀, hA₀, q₂, j₀, hq₂, hj₀, rfl⟩
          refine ⟨A₀, hA₀, q₂.comp ((AlgHom.snd R A₁.val A₂.val).comp eqv.toAlgHom), j₀,
            hq₂.comp (Prod.snd_surjective.comp eqv.surjective), hj₀, ?_⟩
          ext a
          have := AlgHom.congr_fun hj' (eqv a)
          simpa [j'] using this

private lemma card_algHom_le_finrank (Ω : Type u) [Field Ω] (B : Type u) [CommRing B]
    [Algebra Ω B] [Module.Finite Ω B] :
    Finite (B →ₐ[Ω] Ω) ∧ 𝓊        (B →ₐ[Ω] Ω) ≤ Module.finrank Ω B := by
  have hli : LinearIndependent Ω (fun f : B →ₐ[Ω] Ω => (f : B → Ω)) := by
    have := linearIndependent_monoidHom B Ω
    exact this.comp (fun f : B →ₐ[Ω] Ω => f.toMonoidHom)
      (fun f₁ f₂ h => AlgHom.ext fun b => DFunLike.congr_fun h b)
  let ι : (B →ₐ[Ω] Ω) → Module.Dual Ω B := fun f => f.toLinearMap
  have hli' : LinearIndependent Ω ι := by
    rw [linearIndependent_iff'] at hli ⊢
    intro s g hg i hi
    refine hli s g ?_ i hi
    funext b
    simpa [ι] using LinearMap.congr_fun hg b
  haveI : Finite (B →ₐ[Ω] Ω) := hli'.finite
  have hle := hli'.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq] at hle
  exact ⟨inferInstance, by simpa [𝓆                       ] using hle⟩

private lemma finrank_baseChange_of_local {A Rp K M : Type u} [CommRing A] [CommRing Rp]
    [Algebra A Rp] [Field K] [Algebra A K] [AddCommGroup M] [Module A M]
    (toK : Rp →+* K) (hcomp : ∀ a : A, toK (algebraMap A Rp a) = algebraMap A K a)
    {ι : Type u} [Fintype ι] (b : Module.Basis ι Rp (Rp ⊗[A] M)) :
    Module.finrank K (K ⊗[A] M) = Ā            ι := by
  letI : Algebra Rp K := toK.toAlgebra
  haveI : IsScalarTower A Rp K := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => (hcomp a).symm)
  let eK : K ⊗[Rp] (Rp ⊗[A] M) ≃ₗ[K] K ⊗[A] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A Rp K K M
  rw [← eK.finrank_eq, Module.finrank_eq_card_basis (b.baseChange K)]

private lemma cover_finrank_omega_eq (A : Cover R) (Ω : Type u) [Field Ω] [Algebra R Ω] :
    Module.finrank Ω (Ω ⊗[R] A.val) = Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A.val) := by
  haveI := A.2.1; haveI := cover_flat A
  let p : Ideal R := RingHom.ker (algebraMap R Ω)
  haveI : p.IsPrime := RingHom.ker_isPrime (algebraMap R Ω)
  let Rp := Localization.AtPrime p
  haveI : Module.Finite Rp (Rp ⊗[R] A.val) := inferInstance
  haveI : Module.Flat Rp (Rp ⊗[R] A.val) := inferInstance
  haveI : Module.Free Rp (Rp ⊗[R] A.val) := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis Rp (Rp ⊗[R] A.val)
  haveI : Finite (Module.Free.ChooseBasisIndex Rp (Rp ⊗[R] A.val)) := Module.Finite.finite_basis b
  letI : Fintype (Module.Free.ChooseBasisIndex Rp (Rp ⊗[R] A.val)) := 𝓗                _
  have hF_unit : ∀ s : p.primeCompl, IsUnit (algebraMap R (FractionRing R) s) := fun s =>
    IsUnit.mk0 _ fun h => s.2 ((IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm)) ▸ p.zero_mem)
  have hΩ_unit : ∀ s : p.primeCompl, IsUnit (algebraMap R Ω s) := fun s =>
    IsUnit.mk0 _ fun h => s.2 h
  rw [finrank_baseChange_of_local (IsLocalization.lift (M := p.primeCompl) hΩ_unit)
        (IsLocalization.lift_eq hΩ_unit) b,
      finrank_baseChange_of_local (IsLocalization.lift (M := p.primeCompl) hF_unit)
        (IsLocalization.lift_eq hF_unit) b]

private noncomputable def baseChangeHomEquiv (R₀ S₀ B₀ : Type u)
    [CommRing R₀] [CommRing S₀] [CommRing B₀] [Algebra R₀ S₀] [Algebra R₀ B₀] :
    (B₀ →ₐ[R₀] S₀) ≃ ((S₀ ⊗[R₀] B₀) →ₐ[S₀] S₀) where
  toFun x :=
    { toRingHom :=
        (𝒞                          (AlgHom.id S₀ S₀) x
          (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun c => by
        change 𝒞                          (AlgHom.id S₀ S₀) x
          (fun _ _ => Commute.all _ _) (c ⊗ₜ[R₀] (1 : B₀)) = c
        rw [𝒥                              , AlgHom.id_apply, map_one, mul_one] }
  invFun ψ := (ψ.restrictScalars R₀).comp 𝒩                                 
  left_inv x := AlgHom.ext fun b => by
    change 𝒞                          (AlgHom.id S₀ S₀) x
      (fun _ _ => Commute.all _ _) ((1 : S₀) ⊗ₜ[R₀] b) = x b
    rw [𝒥                              , AlgHom.id_apply, one_mul]
  right_inv ψ := AlgHom.ext fun z => by
    refine TensorProduct.induction_on z (by rw [map_zero, map_zero]) (fun c b => ?_)
      (fun u v hu hv => by rw [map_add, map_add, hu, hv])
    change 𝒞                          (AlgHom.id S₀ S₀)
      ((ψ.restrictScalars R₀).comp 𝒩                                 )
      (fun _ _ => Commute.all _ _) (c ⊗ₜ[R₀] b) = ψ (c ⊗ₜ[R₀] b)
    rw [𝒥                              , AlgHom.id_apply]
    have hcb : c ⊗ₜ[R₀] b = c • ((1 : S₀) ⊗ₜ[R₀] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    conv_rhs => rw [hcb]
    rw [map_smul, smul_eq_mul]
    rfl

private noncomputable def baseChangeTargetEquiv (R₀ S₀ B₀ T₀ : Type u)
    [CommRing R₀] [CommRing S₀] [CommRing B₀] [CommRing T₀]
    [Algebra R₀ S₀] [Algebra R₀ B₀] [Algebra R₀ T₀] [Algebra S₀ T₀] [IsScalarTower R₀ S₀ T₀] :
    (B₀ →ₐ[R₀] T₀) ≃ ((S₀ ⊗[R₀] B₀) →ₐ[S₀] T₀) where
  toFun φ :=
    { toRingHom :=
        (𝒞                          (𝒾            S₀ T₀) φ
          (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun s => by
        change 𝒞                          (𝒾            S₀ T₀) φ
          (fun _ _ => Commute.all _ _) (s ⊗ₜ[R₀] (1 : B₀)) = algebraMap S₀ T₀ s
        rw [𝒥                              , map_one, mul_one]; rfl }
  invFun ψ := (ψ.restrictScalars R₀).comp 𝒩                                 
  left_inv φ := AlgHom.ext fun b => by
    change 𝒞                          (𝒾            S₀ T₀) φ
      (fun _ _ => Commute.all _ _) ((1 : S₀) ⊗ₜ[R₀] b) = φ b
    rw [𝒥                              , map_one, one_mul]
  right_inv ψ := AlgHom.ext fun z => by
    refine TensorProduct.induction_on z (by rw [map_zero, map_zero]) (fun s b => ?_)
      (fun u v hu hv => by rw [map_add, map_add, hu, hv])
    change 𝒞                          (𝒾            S₀ T₀)
      ((ψ.restrictScalars R₀).comp 𝒩                                 )
      (fun _ _ => Commute.all _ _) (s ⊗ₜ[R₀] b) = ψ (s ⊗ₜ[R₀] b)
    rw [𝒥                              ]
    have hsb : s ⊗ₜ[R₀] b = s • ((1 : S₀) ⊗ₜ[R₀] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    conv_rhs => rw [hsb]
    rw [map_smul, 𝒰               ]
    rfl

private lemma bijective_of_injective_of_natCard {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : 𝒢                  f) (h : 𝓊        β ≤ 𝓊        α) :
    𝓯                  f := by
  letI : Fintype α := 𝓗                α
  letI : Fintype β := 𝓗                β
  refine (ā                                        f).mpr ⟨hf, le_antisymm ?_ ?_⟩
  · exact 𝖟                            f hf
  · have h' := h
    rwa [𝓆                       , 𝓆                       ] at h'

private lemma natCard_algHom_eq_finrank (K₀ L₀ E₀ : Type u) [Field K₀] [Field L₀]
    [Algebra K₀ L₀] [Module.Finite K₀ L₀] [𝒶                   K₀ L₀]
    [Field E₀] [IsAlgClosed E₀] [Algebra K₀ E₀] :
    Finite (L₀ →ₐ[K₀] E₀) ∧ 𝓊        (L₀ →ₐ[K₀] E₀) = Module.finrank K₀ L₀ :=
  ⟨inferInstance, 𝓆.trans                        (AlgHom.card K₀ L₀ E₀)⟩

private lemma algHom_equiv_card {R₀ S₀ B₀ L₀ E₀ : Type u}
    [CommRing R₀] [Field S₀] [CommRing B₀] [Field L₀] [Field E₀] [IsAlgClosed E₀]
    [Algebra R₀ S₀] [Algebra R₀ B₀] [Algebra R₀ E₀] [Algebra S₀ E₀] [IsScalarTower R₀ S₀ E₀]
    [Algebra S₀ L₀] [Module.Finite S₀ L₀] [𝒶                   S₀ L₀]
    (eL : (S₀ ⊗[R₀] B₀) ≃ₐ[S₀] L₀) :
    Finite (B₀ →ₐ[R₀] E₀) ∧ 𝓊        (B₀ →ₐ[R₀] E₀) = Module.finrank S₀ (S₀ ⊗[R₀] B₀) := by
  let eBC : ((S₀ ⊗[R₀] B₀) →ₐ[S₀] E₀) ≃ (L₀ →ₐ[S₀] E₀) :=
    { toFun := fun ψ => ψ.comp eL.symm.toAlgHom
      invFun := fun ψ => ψ.comp eL.toAlgHom
      left_inv := fun ψ => AlgHom.ext fun z => congr_arg ψ (eL.symm_apply_apply z)
      right_inv := fun ψ => AlgHom.ext fun w => congr_arg ψ (eL.apply_symm_apply w) }
  let eqv := (baseChangeTargetEquiv R₀ S₀ B₀ E₀).trans eBC
  rcases natCard_algHom_eq_finrank S₀ L₀ E₀ with ⟨hf, hc⟩
  exact ⟨𝓬               _ eqv.symm,
    (𝓨              eqv).trans (hc.trans eL.toLinearEquiv.finrank_eq.symm)⟩

private lemma algHom_card_le_finrank_baseChange (R₀ B₀ Ω : Type u)
    [CommRing R₀] [CommRing B₀] [Field Ω] [Algebra R₀ B₀] [Module.Finite R₀ B₀] [Algebra R₀ Ω] :
    Finite (B₀ →ₐ[R₀] Ω) ∧ 𝓊        (B₀ →ₐ[R₀] Ω) ≤ Module.finrank Ω (Ω ⊗[R₀] B₀) := by
  let eCod := baseChangeHomEquiv R₀ Ω B₀
  rcases card_algHom_le_finrank Ω (Ω ⊗[R₀] B₀) with ⟨hf, hle⟩
  exact ⟨𝓬               _ eCod.symm, (𝓨              eCod).trans_le hle⟩

private lemma fiber_comp_bijective_conn (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (A : Cover R) (hconn : IsConn A.val) :
    𝓯                  (fun j : A.val →ₐ[R] etaleAlg R => y.comp j) := by
  have hinj : 𝒢                  (fun j : A.val →ₐ[R] etaleAlg R => y.comp j) :=
    fun _ _ h => cover_algHom_eq_of_comp_eq A y h
  rcases conn_cover_frac_field A hconn with ⟨L, hL1, hL2, hL3, hL4, ⟨eL⟩⟩
  let eToFbar : (A.val →ₐ[R] etaleAlg R) ≃ (A.val →ₐ[R] (AlgebraicClosure (FractionRing R))) :=
    { toFun := fun j => (etaleAlg R).val.comp j
      invFun := fun φ =>
        { toFun := fun a => ⟨φ a, ⟨A, φ, a, rfl⟩⟩
          map_one' := Subtype.ext φ.map_one
          map_mul' := fun a b => Subtype.ext (φ.map_mul a b)
          map_zero' := Subtype.ext φ.map_zero
          map_add' := fun a b => Subtype.ext (φ.map_add a b)
          commutes' := fun r => Subtype.ext (φ.commutes r) }
      left_inv := fun _ => AlgHom.ext fun _ => Subtype.ext rfl
      right_inv := fun _ => AlgHom.ext fun _ => rfl }
  rcases algHom_equiv_card (E₀ := (AlgebraicClosure (FractionRing R))) eL with ⟨hfD0, hcD0⟩
  have : Finite (A.val →ₐ[R] etaleAlg R) := 𝓬               _ eToFbar.symm
  have hcardDom : 𝓊        (A.val →ₐ[R] etaleAlg R) =
      Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A.val) := (𝓨              eToFbar).trans hcD0
  have := A.2.1
  rcases algHom_card_le_finrank_baseChange R A.val Ω with ⟨hfC, hcC⟩
  exact bijective_of_injective_of_natCard hinj
    (hcC.trans ((cover_finrank_omega_eq A Ω).trans hcardDom.symm).le)

private lemma nontrivial_idempQuot (A : Cover R) {e : A.val} (he : IsIdempotentElem e)
    (he1 : e ≠ 1) : Nontrivial (idempQuotCover A e he).val := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [ne_eq, Ideal.span_singleton_eq_top]
  rintro ⟨u, hu⟩
  apply he1
  have h1 : u.val * e = u.val * 1 := by rw [hu, he.eq, mul_one]
  exact (Units.mul_right_inj u).mp h1

lemma fiber_comp_bijective (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (A : Cover R) :
    𝓯                  (fun j : A.val →ₐ[R] etaleAlg R => y.comp j) := by
  suffices ∀ (d : ℕ) (A : Cover R), Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A.val) = d →
      𝓯                  (fun j : A.val →ₐ[R] etaleAlg R => y.comp j) from
    this _ A rfl
  intro d
  induction d using 𝔃                       with
  | h d ih =>
      intro A hd
      by_cases hnt : Nontrivial A.val
      · by_cases hconn : IsConn A.val
        · exact fiber_comp_bijective_conn Ω y A hconn
        · have hex : ∃ e : A.val, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
            simp only [IsConn, not_and, not_forall, not_or] at hconn
            rcases hconn hnt with ⟨e, he, h1, h2⟩
            exact ⟨e, he, h1, h2⟩
          rcases hex with ⟨e, he, he0, he1⟩
          let A₁ := idempQuotCover A (1 - e) he.one_sub
          let A₂ := idempQuotCover A e he
          have : Nontrivial A₁.val :=
            nontrivial_idempQuot A he.one_sub (fun h => he0 (sub_eq_self.mp h))
          have : Nontrivial A₂.val := nontrivial_idempQuot A he he1
          have hd1 : 0 < Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₁.val) := cover_finrank_pos A₁
          have hd2 : 0 < Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₂.val) := cover_finrank_pos A₂
          have hsplit : d = Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₁.val) +
              Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] A₂.val) :=
            hd.symm.trans (cover_finrank_split A e he)
          have hb1 := ih _ (by omega) A₁ rfl
          have hb2 := ih _ (by omega) A₂ rfl
          refine ⟨fun _ _ h => cover_algHom_eq_of_comp_eq A y h, fun x => ?_⟩
          let eqv := idempSplitEquiv A e he
          let x' := x.comp eqv.symm.toAlgHom
          rcases hx' : prodAlgHomEquiv (R := R) x' with x₁ | x₂
          · rcases hb1.2 x₁ with ⟨j₁, rfl⟩
            refine ⟨j₁.comp ((AlgHom.fst R A₁.val A₂.val).comp eqv.toAlgHom), ?_⟩
            have hsym := (prodAlgHomEquiv (R := R)).symm_apply_apply x'
            rw [hx'] at hsym
            exact AlgHom.ext fun a =>
              (AlgHom.congr_fun hsym (eqv a)).trans (congr_arg x (eqv.symm_apply_apply a))
          · rcases hb2.2 x₂ with ⟨j₂, rfl⟩
            refine ⟨j₂.comp ((AlgHom.snd R A₁.val A₂.val).comp eqv.toAlgHom), ?_⟩
            have hsym := (prodAlgHomEquiv (R := R)).symm_apply_apply x'
            rw [hx'] at hsym
            exact AlgHom.ext fun a =>
              (AlgHom.congr_fun hsym (eqv a)).trans (congr_arg x (eqv.symm_apply_apply a))
      · rw [not_nontrivial_iff_subsingleton] at hnt
        refine ⟨fun j _ => False.elim ((one_ne_zero (α := etaleAlg R))
          (by rw [← j.map_one, Subsingleton.elim (1 : A.val) 0, map_zero])),
          fun x => False.elim ((one_ne_zero (α := Ω))
            (by rw [← x.map_one, Subsingleton.elim (1 : A.val) 0, map_zero]))⟩

abbrev AutE (R : Type u) [CommRing R] [IsDomain R] : Type u :=
  etaleAlg R ≃ₐ[R] etaleAlg R

noncomputable instance autETop (R : Type u) [CommRing R] [IsDomain R] :
    TopologicalSpace (AutE R) :=
  ⨅ z : etaleAlg R, TopologicalSpace.induced (fun τ : AutE R => τ z) ⊥

private noncomputable def fiberEquiv (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (A : Cover R) : (A.val →ₐ[R] etaleAlg R) ≃ Fiber Ω A :=
  Equiv.ofBijective (fun j => y.comp j) (fiber_comp_bijective Ω y A)

private lemma fiberEquiv_apply {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (A : Cover R) (j : A.val →ₐ[R] etaleAlg R) :
    fiberEquiv Ω y A j = y.comp j := rfl

private noncomputable def etalePerm {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (g : etaleGroup R Ω) (A : Cover R) :
    Equiv.Perm (A.val →ₐ[R] etaleAlg R) :=
  (fiberEquiv Ω y A).trans ((g.1 A).trans (fiberEquiv Ω y A).symm)

private lemma etalePerm_comp {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (g : etaleGroup R Ω) {A B : Cover R}
    (f : A.val →ₐ[R] B.val) (j : B.val →ₐ[R] etaleAlg R) :
    etalePerm y g A (j.comp f) = (etalePerm y g B j).comp f := by
  apply (fiberEquiv Ω y A).injective
  dsimp only [etalePerm, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  change g.1 A ((y.comp j).comp f) = (y.comp ((fiberEquiv Ω y B).symm (g.1 B (y.comp j)))).comp f
  have h1 : y.comp ((fiberEquiv Ω y B).symm (g.1 B (y.comp j))) = g.1 B (y.comp j) :=
    (fiberEquiv Ω y B).apply_symm_apply (g.1 B (y.comp j))
  rw [h1]
  exact g.2 A B f (y.comp j)

private lemma etalePerm_wellDef {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (g : etaleGroup R Ω) {A₁ A₂ : Cover R}
    (j₁ : A₁.val →ₐ[R] etaleAlg R) (j₂ : A₂.val →ₐ[R] etaleAlg R)
    (a₁ : A₁.val) (a₂ : A₂.val) (heq : j₁ a₁ = j₂ a₂) :
    etalePerm y g A₁ j₁ a₁ = etalePerm y g A₂ j₂ a₂ := by
  let B := tensorCover A₁ A₂
  let jB : B.val →ₐ[R] etaleAlg R :=
    𝒞                          j₁ j₂ (fun _ _ => Commute.all _ _)
  let i₁ : A₁.val →ₐ[R] B.val := 𝕃                                
  let i₂ : A₂.val →ₐ[R] B.val := 𝒩                                 
  have hj1 : j₁ = jB.comp i₁ := AlgHom.ext fun a =>
    ((𝒥                               j₁ j₂ (fun _ _ => Commute.all _ _) a 1).trans
      (by rw [map_one, mul_one])).symm
  have hj2 : j₂ = jB.comp i₂ := AlgHom.ext fun a =>
    ((𝒥                               j₁ j₂ (fun _ _ => Commute.all _ _) 1 a).trans
      (by rw [map_one, one_mul])).symm
  rcases conn_cover_factor B jB with ⟨B₀, _, q, j₀, _, hj₀, hjB⟩
  have hqa : q (i₁ a₁) = q (i₂ a₂) := hj₀ (by
    have h1 : j₀ (q (i₁ a₁)) = j₁ a₁ := by rw [hj1, hjB]; rfl
    have h2 : j₀ (q (i₂ a₂)) = j₂ a₂ := by rw [hj2, hjB]; rfl
    rw [h1, h2, heq])
  rw [hj1, hj2, etalePerm_comp, etalePerm_comp, hjB, etalePerm_comp]
  exact congr_arg (etalePerm y g B₀ j₀) hqa

private noncomputable def etaleRepCover (z : etaleAlg R) : Cover R :=
  Classical.choose z.2

private noncomputable def etaleRepHom (z : etaleAlg R) :
    (etaleRepCover z).val →ₐ[R] etaleAlg R :=
  let φ := Classical.choose (Classical.choose_spec z.2)
  { toFun := fun a => ⟨φ a, etaleRepCover z, φ, a, rfl⟩
    map_one' := Subtype.ext φ.map_one
    map_mul' := fun x w => Subtype.ext (φ.map_mul x w)
    map_zero' := Subtype.ext φ.map_zero
    map_add' := fun x w => Subtype.ext (φ.map_add x w)
    commutes' := fun r => Subtype.ext (φ.commutes r) }

private noncomputable def etaleRepElem (z : etaleAlg R) : (etaleRepCover z).val :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec z.2))

private lemma etaleRep_spec (z : etaleAlg R) :
    etaleRepHom z (etaleRepElem z) = z :=
  Subtype.ext (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec z.2)))

private noncomputable def etaleInvAlgHom {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (g : etaleGroup R Ω) : etaleAlg R →ₐ[R] etaleAlg R where
  toFun z := etalePerm y g (etaleRepCover z) (etaleRepHom z) (etaleRepElem z)
  map_one' := by
    rw [etalePerm_wellDef y g _ (𝒾            R (etaleAlg R)) (A₂ := selfCover R) _ 1
      ((etaleRep_spec 1).trans (map_one _).symm)]
    exact (etalePerm y g (selfCover R) (𝒾            R (etaleAlg R))).map_one
  map_zero' := by
    rw [etalePerm_wellDef y g _ (𝒾            R (etaleAlg R)) (A₂ := selfCover R) _ 0
      ((etaleRep_spec 0).trans (map_zero _).symm)]
    exact (etalePerm y g (selfCover R) (𝒾            R (etaleAlg R))).map_zero
  map_add' z₁ z₂ := by
    let B := tensorCover (etaleRepCover z₁) (etaleRepCover z₂)
    let jB : B.val →ₐ[R] etaleAlg R :=
      𝒞                          (etaleRepHom z₁) (etaleRepHom z₂) (fun _ _ => Commute.all _ _)
    have ht1 : jB (etaleRepElem z₁ ⊗ₜ[R] 1) = z₁ := by
      change 𝒞                          (etaleRepHom z₁) (etaleRepHom z₂) _ _ = z₁
      rw [𝒥                              , map_one, mul_one, etaleRep_spec]
    have ht2 : jB (1 ⊗ₜ[R] etaleRepElem z₂) = z₂ := by
      change 𝒞                          (etaleRepHom z₁) (etaleRepHom z₂) _ _ = z₂
      rw [𝒥                              , map_one, one_mul, etaleRep_spec]
    have h12 : jB (etaleRepElem z₁ ⊗ₜ[R] 1 + 1 ⊗ₜ[R] etaleRepElem z₂) = z₁ + z₂ :=
      (map_add jB _ _).trans (congr_arg₂ (· + ·) ht1 ht2)
    exact (etalePerm_wellDef y g _ jB _ _ ((etaleRep_spec _).trans h12.symm)).trans
      ((map_add (etalePerm y g B jB) _ _).trans
        (congr_arg₂ (· + ·)
          (etalePerm_wellDef y g _ jB _ _ ((etaleRep_spec _).trans ht1.symm)).symm
          (etalePerm_wellDef y g _ jB _ _ ((etaleRep_spec _).trans ht2.symm)).symm))
  map_mul' z₁ z₂ := by
    let B := tensorCover (etaleRepCover z₁) (etaleRepCover z₂)
    let jB : B.val →ₐ[R] etaleAlg R :=
      𝒞                          (etaleRepHom z₁) (etaleRepHom z₂) (fun _ _ => Commute.all _ _)
    have ht1 : jB (etaleRepElem z₁ ⊗ₜ[R] 1) = z₁ := by
      change 𝒞                          (etaleRepHom z₁) (etaleRepHom z₂) _ _ = z₁
      rw [𝒥                              , map_one, mul_one, etaleRep_spec]
    have ht2 : jB (1 ⊗ₜ[R] etaleRepElem z₂) = z₂ := by
      change 𝒞                          (etaleRepHom z₁) (etaleRepHom z₂) _ _ = z₂
      rw [𝒥                              , map_one, one_mul, etaleRep_spec]
    have h12 : jB ((etaleRepElem z₁ ⊗ₜ[R] 1) * (1 ⊗ₜ[R] etaleRepElem z₂)) = z₁ * z₂ :=
      (map_mul jB _ _).trans (congr_arg₂ (· * ·) ht1 ht2)
    exact (etalePerm_wellDef y g _ jB _ _ ((etaleRep_spec _).trans h12.symm)).trans
      ((map_mul (etalePerm y g B jB) _ _).trans
        (congr_arg₂ (· * ·)
          (etalePerm_wellDef y g _ jB _ _ ((etaleRep_spec _).trans ht1.symm)).symm
          (etalePerm_wellDef y g _ jB _ _ ((etaleRep_spec _).trans ht2.symm)).symm))
  commutes' r :=
    (etalePerm_wellDef y g _ (𝒾            R (etaleAlg R)) (A₂ := selfCover R) _ r
      (etaleRep_spec (algebraMap R (etaleAlg R) r))).trans
      ((etalePerm y g (selfCover R) (𝒾            R (etaleAlg R))).commutes r)

private lemma etaleInvAlgHom_apply_hom {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) (g : etaleGroup R Ω) (A : Cover R)
    (j : A.val →ₐ[R] etaleAlg R) (a : A.val) :
    etaleInvAlgHom y g (j a) = etalePerm y g A j a :=
  etalePerm_wellDef y g _ j _ a (etaleRep_spec (j a))

private noncomputable def autToEtaleHom {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) : AutE R →* etaleGroup R Ω where
  toFun τ :=
    ⟨fun A =>
      ((fiberEquiv Ω y A).symm.trans
        { toFun := fun j => τ.toAlgHom.comp j
          invFun := fun j => τ.symm.toAlgHom.comp j
          left_inv := fun j => AlgHom.ext fun a => τ.symm_apply_apply (j a)
          right_inv := fun j => AlgHom.ext fun a => τ.apply_symm_apply (j a) }).trans
        (fiberEquiv Ω y A),
     fun A B f x => by
       obtain ⟨j, rfl⟩ := (fiberEquiv Ω y B).surjective x
       have hcomp : (fiberEquiv Ω y B j).comp f = fiberEquiv Ω y A (j.comp f) := rfl
       rw [hcomp]
       dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
       rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
       rfl⟩
  map_one' := by
    apply Subtype.ext; funext A; apply Equiv.ext; intro x
    obtain ⟨j, rfl⟩ := (fiberEquiv Ω y A).surjective x
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_apply]; rfl
  map_mul' τ₁ τ₂ := by
    apply Subtype.ext; funext A; apply Equiv.ext; intro x
    obtain ⟨j, rfl⟩ := (fiberEquiv Ω y A).surjective x
    change fiberEquiv Ω y A _ = fiberEquiv Ω y A _
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl

private noncomputable def autEToEtaleMulEquiv {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (y : etaleAlg R →ₐ[R] Ω) : AutE R ≃* etaleGroup R Ω where
  toFun := autToEtaleHom y
  invFun g :=
    AlgEquiv.ofAlgHom (etaleInvAlgHom y g) (etaleInvAlgHom y g⁻¹)
      (AlgHom.ext fun z => by
        rw [AlgHom.comp_apply,
          show etaleInvAlgHom y g⁻¹ z =
            etalePerm y g⁻¹ (etaleRepCover z) (etaleRepHom z) (etaleRepElem z) from rfl,
          etaleInvAlgHom_apply_hom]
        dsimp only [etalePerm, Equiv.trans_apply]
        rw [Equiv.apply_symm_apply]
        have h1 : g.1 _ (g⁻¹.1 _ (fiberEquiv Ω y _ (etaleRepHom z))) =
            fiberEquiv Ω y _ (etaleRepHom z) := (g.1 _).apply_symm_apply _
        rw [h1, Equiv.symm_apply_apply, etaleRep_spec, AlgHom.id_apply])
      (AlgHom.ext fun z => by
        rw [AlgHom.comp_apply,
          show etaleInvAlgHom y g z =
            etalePerm y g (etaleRepCover z) (etaleRepHom z) (etaleRepElem z) from rfl,
          etaleInvAlgHom_apply_hom]
        dsimp only [etalePerm, Equiv.trans_apply]
        rw [Equiv.apply_symm_apply]
        have h1 : g⁻¹.1 _ (g.1 _ (fiberEquiv Ω y _ (etaleRepHom z))) =
            fiberEquiv Ω y _ (etaleRepHom z) := (g.1 _).symm_apply_apply _
        rw [h1, Equiv.symm_apply_apply, etaleRep_spec, AlgHom.id_apply])
  left_inv τ := AlgEquiv.ext fun z => by
    change etalePerm y (autToEtaleHom y τ) (etaleRepCover z) (etaleRepHom z) (etaleRepElem z) = τ z
    have h1 : (autToEtaleHom y τ).1 (etaleRepCover z)
        (fiberEquiv Ω y (etaleRepCover z) (etaleRepHom z)) =
        fiberEquiv Ω y (etaleRepCover z) (τ.toAlgHom.comp (etaleRepHom z)) := by
      change fiberEquiv Ω y _ (τ.toAlgHom.comp
        ((fiberEquiv Ω y _).symm (fiberEquiv Ω y _ (etaleRepHom z)))) = _
      rw [Equiv.symm_apply_apply]
    have h2 : etalePerm y (autToEtaleHom y τ) (etaleRepCover z) (etaleRepHom z) =
        τ.toAlgHom.comp (etaleRepHom z) := by
      change (fiberEquiv Ω y _).symm ((autToEtaleHom y τ).1 _ (fiberEquiv Ω y _ _)) = _
      rw [h1, Equiv.symm_apply_apply]
    exact (AlgHom.congr_fun h2 (etaleRepElem z)).trans (congr_arg τ (etaleRep_spec z))
  right_inv g := by
    apply Subtype.ext; funext A; apply Equiv.ext; intro x
    obtain ⟨j, rfl⟩ := (fiberEquiv Ω y A).surjective x
    change fiberEquiv Ω y A ((etaleInvAlgHom y g).comp
      ((fiberEquiv Ω y A).symm (fiberEquiv Ω y A j))) = g.1 A (fiberEquiv Ω y A j)
    rw [Equiv.symm_apply_apply, show (etaleInvAlgHom y g).comp j = etalePerm y g A j from
      AlgHom.ext fun a => etaleInvAlgHom_apply_hom y g A j a]
    exact (fiberEquiv Ω y A).apply_symm_apply _
  map_mul' := (autToEtaleHom y).map_mul

noncomputable def autEToEtale (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] :
    AutE R ≃ₜ* etaleGroup R Ω := by
  let y : etaleAlg R →ₐ[R] Ω := Classical.choice (exists_etaleAlg_to_omega (R := R) Ω)
  refine
    { toMulEquiv := autEToEtaleMulEquiv y
      continuous_toFun := by
        rw [continuous_iInf_rng]; intro A
        rw [continuous_iInf_rng]; intro x
        rw [continuous_induced_rng]
        have := A.2.1
        rcases Module.Finite.fg_top (R := R) (M := A.val) with ⟨S, hS⟩
        obtain ⟨j, rfl⟩ := (fiberEquiv Ω y A).surjective x
        rw [continuous_def]; intro U _; rw [isOpen_iff_mem_nhds]; intro τ hτ
        have hact : ∀ ρ : AutE R,
            (autToEtaleHom y ρ).1 A (fiberEquiv Ω y A j) =
              fiberEquiv Ω y A (ρ.toAlgHom.comp j) := fun ρ => by
          change fiberEquiv Ω y A (ρ.toAlgHom.comp
            ((fiberEquiv Ω y A).symm (fiberEquiv Ω y A j))) = _
          rw [Equiv.symm_apply_apply]
        have hsub : (⋂ a ∈ S, {σ : AutE R | σ (j a) = τ (j a)}) ⊆
            (fun σ : AutE R => (autToEtaleHom y σ).1 A (fiberEquiv Ω y A j)) ⁻¹' U := by
          intro σ hσ
          have heq : σ.toAlgHom.comp j = τ.toAlgHom.comp j := AlgHom.ext fun a => by
            have hmem : a ∈ Submodule.span R (S : Set A.val) := by rw [hS]; trivial
            refine Submodule.span_induction (fun s hs => Set.mem_iInter₂.mp hσ s hs)
              (by rw [map_zero, map_zero])
              (fun u v _ _ hu hv => by
                have hu' : σ (j u) = τ (j u) := hu
                have hv' : σ (j v) = τ (j v) := hv
                exact ((σ.toAlgHom.comp j).map_add u v).trans
                  ((congr_arg₂ (· + ·) hu' hv').trans ((τ.toAlgHom.comp j).map_add u v).symm))
              (fun r u _ hu => by
                have hu' : σ (j u) = τ (j u) := hu
                exact (map_smul (σ.toAlgHom.comp j) r u).trans
                  ((congr_arg (r • ·) hu').trans (map_smul (τ.toAlgHom.comp j) r u).symm)) hmem
          change (autToEtaleHom y σ).1 A (fiberEquiv Ω y A j) ∈ U
          rwa [hact σ, heq, ← hact τ]
        refine 𝔁                      ((Ħ                         S).mpr fun a _ => ?_) hsub
        have hop : IsOpen {σ : AutE R | σ (j a) = τ (j a)} :=
          (iInf_le (fun z : etaleAlg R => TopologicalSpace.induced (fun σ : AutE R => σ z) ⊥)
            (j a)) _ ⟨{τ (j a)}, trivial, rfl⟩
        exact hop.mem_nhds rfl
      continuous_invFun := by
        rw [continuous_iInf_rng]; intro z
        rw [continuous_induced_rng, continuous_def]; intro U _; rw [isOpen_iff_mem_nhds]
        intro g hg
        let A := etaleRepCover z
        let j := etaleRepHom z
        have hsub : {g' : etaleGroup R Ω | g'.1 A (fiberEquiv Ω y A j) =
            g.1 A (fiberEquiv Ω y A j)} ⊆ (fun g' => etaleInvAlgHom y g' z) ⁻¹' U := by
          intro g' hg'
          have heq : etaleInvAlgHom y g' z = etaleInvAlgHom y g z := by
            change etalePerm y g' A j (etaleRepElem z) = etalePerm y g A j (etaleRepElem z)
            dsimp only [etalePerm, Equiv.trans_apply]
            rw [hg']
          change etaleInvAlgHom y g' z ∈ U
          rwa [heq]
        refine 𝔁                      ?_ hsub
        have hop : IsOpen {g' : etaleGroup R Ω | g'.1 A (fiberEquiv Ω y A j) =
            g.1 A (fiberEquiv Ω y A j)} :=
          ((iInf_le (fun B : Cover R => ⨅ x : Fiber Ω B,
              TopologicalSpace.induced (fun g' : etaleGroup R Ω => g'.1 B x) ⊥) A).trans
            (iInf_le (fun x : Fiber Ω A =>
              TopologicalSpace.induced (fun g' : etaleGroup R Ω => g'.1 A x) ⊥)
              (fiberEquiv Ω y A j))) _ ⟨{g.1 A (fiberEquiv Ω y A j)}, trivial, rfl⟩
        exact hop.mem_nhds rfl }

/-! ### Section 4: Galois interpretation of `AutE R`, standard covers, and Kummer duality -/

lemma map_mem_etaleAlg (σ : (AlgebraicClosure (FractionRing R)) ≃ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R))) {z : (AlgebraicClosure (FractionRing R))} (hz : z ∈ etaleAlg R) :
    σ z ∈ etaleAlg R := by
  rcases hz with ⟨B, φ, b, rfl⟩
  exact ⟨B, (σ.toAlgHom.restrictScalars R).comp φ, b, rfl⟩

lemma isSeparable_of_mem_etaleAlg {z : (AlgebraicClosure (FractionRing R))} (hz : z ∈ etaleAlg R) :
    IsSeparable (FractionRing R) z := by
  rcases hz with ⟨B, φ, b, rfl⟩
  haveI := B.2.1; haveI := B.2.2
  haveI : 𝒻             (FractionRing R) ((FractionRing R) ⊗[R] B.val) := inferInstance
  let ψ : (FractionRing R) ⊗[R] B.val →ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R)) :=
    { toRingHom := (𝒞                          (𝒾            (FractionRing R) (AlgebraicClosure (FractionRing R))) φ
        (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun f => by simp }
  have hzψ : ψ (1 ⊗ₜ b) = φ b := by simp [ψ]
  rw [← hzψ]
  let p : Ideal ((FractionRing R) ⊗[R] B.val) := RingHom.ker ψ.toRingHom
  haveI : p.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  haveI : 𝒶                   (FractionRing R) (((FractionRing R) ⊗[R] B.val) ⧸ p) := inferInstance
  let bar : (((FractionRing R) ⊗[R] B.val) ⧸ p) →ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R)) := Ideal.Quotient.liftₐ p ψ (fun _ h => h)
  have hsep : IsSeparable (FractionRing R) (Ideal.Quotient.mk p (1 ⊗ₜ b)) :=
    𝓀                               (FractionRing R) _
  have hbar_inj : 𝒢                  bar := by
    intro u v huv
    rcases Ideal.Quotient.mk_surjective u with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective v with ⟨w, rfl⟩
    exact Ideal.Quotient.eq.mpr (show ψ (x - w) = 0 by rw [map_sub, sub_eq_zero]; exact huv)
  have hmp : minpoly (FractionRing R) (bar (Ideal.Quotient.mk p (1 ⊗ₜ b))) =
      minpoly (FractionRing R) (Ideal.Quotient.mk p (1 ⊗ₜ b)) :=
    minpoly.algHom_eq bar hbar_inj _
  change (minpoly (FractionRing R) (bar (Ideal.Quotient.mk p (1 ⊗ₜ b)))).Separable
  rwa [hmp]

noncomputable def ketField (R : Type u) [CommRing R] [IsDomain R] :
    IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R)) :=
  IntermediateField.adjoin (FractionRing R) (etaleAlg R : Set (AlgebraicClosure (FractionRing R)))

lemma mem_ketField_iff (x : (AlgebraicClosure (FractionRing R))) :
    x ∈ ketField R ↔ ∃ (z : etaleAlg R) (s : R), s ≠ 0 ∧
      x = z.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s)⁻¹ := by
  let L : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R)) :=
    { carrier := {x | ∃ (z : etaleAlg R) (s : R), s ≠ 0 ∧ x = z.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s)⁻¹}
      add_mem' := by
        rintro _ _ ⟨z₁, s₁, hs₁, rfl⟩ ⟨z₂, s₂, hs₂, rfl⟩
        have h1 : algebraMap R (AlgebraicClosure (FractionRing R)) s₁ ≠ 0 := fun h => hs₁
          ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
            (IsFractionRing.injective R (FractionRing R)) (by simpa [← IsScalarTower.algebraMap_apply] using h))
        have h2 : algebraMap R (AlgebraicClosure (FractionRing R)) s₂ ≠ 0 := fun h => hs₂
          ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
            (IsFractionRing.injective R (FractionRing R)) (by simpa [← IsScalarTower.algebraMap_apply] using h))
        refine ⟨s₂ • z₁ + s₁ • z₂, s₁ * s₂, mul_ne_zero hs₁ hs₂, ?_⟩
        push_cast [𝒰               , map_mul]
        field_simp [h1, h2]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩

      mul_mem' := by
        rintro _ _ ⟨z₁, s₁, hs₁, rfl⟩ ⟨z₂, s₂, hs₂, rfl⟩
        exact ⟨z₁ * z₂, s₁ * s₂, mul_ne_zero hs₁ hs₂, by
          simp only [Subalgebra.coe_mul, map_mul, mul_inv_rev]; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨z, s, hs, rfl⟩
        by_cases hz : z = 0
        · subst hz; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have hz0 : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
          haveI : 𝓁                  R (etaleAlg R) := etaleAlg_isIntegral
          have hint : IsIntegral R z := 𝓋                             z
          have hizF : IsIntegral (FractionRing R) z.1 := (isSeparable_of_mem_etaleAlg z.2).isIntegral
          have hmf := minpoly.aeval (FractionRing R) z.1
          have hmf0 : (minpoly (FractionRing R) z.1).coeff 0 ≠ 0 := by
            intro hc0
            rcases 𝖍.mpr                    hc0 with ⟨h, hh⟩
            have hev := congr_arg (𝒵                z.1) hh
            simp only [hmf, map_mul, 𝓏                 ] at hev
            rcases (minpoly.irreducible hizF).isUnit_or_isUnit hh with hX | hhU
            · exact 𝕰                       hX
            · have hh0 : 𝒵                z.1 h = 0 := (mul_eq_zero.mp hev.symm).resolve_left hz0
              exact (hhU.map (𝒵                z.1).toRingHom).ne_zero hh0
          have hintF : IsIntegral R z.1 := by
            rcases hint with ⟨p, hpm, hp⟩
            exact ⟨p, hpm, by simpa [Polynomial.eval₂_eq_sum_range] using congr_arg Subtype.val hp⟩
          have hmeq : minpoly (FractionRing R) z.1 = (minpoly R z.1).map (algebraMap R (FractionRing R)) :=
            minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R) hintF
          let g := minpoly R z.1
          let r₀ : R := g.coeff 0
          have hr₀ : (minpoly (FractionRing R) z.1).coeff 0 = algebraMap R (FractionRing R) r₀ := by
            rw [hmeq, 𝖉                   ]
          have hr₀0 : r₀ ≠ 0 := fun h => hmf0 (by simp [hr₀, h])
          let q : etaleAlg R := ∑ i ∈ 𝔖            g.natDegree, g.coeff (i + 1) • z ^ i
          have hrel : z.1 * q.1 = -algebraMap R (AlgebraicClosure (FractionRing R)) r₀ := by
            have hg0 : 𝒵                z.1 g = 0 := by
              have := hmf; rwa [hmeq, 𝓌                              ] at this
            have hexp : algebraMap R (AlgebraicClosure (FractionRing R)) r₀ + z.1 * q.1 = 0 := by
              rw [← hg0, 𝖌                            , Ē                     , add_comm]
              simp only [r₀, pow_zero, 𝒰               , mul_one, q,
                AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul, AlgHom.commutes,
                Subalgebra.coe_pow, 𝔟             ]
              congr 1
              refine 𝓽                rfl fun i _ => by
                change z.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) (g.coeff (i + 1)) * z.1 ^ i) =
                  algebraMap R (AlgebraicClosure (FractionRing R)) (g.coeff (i + 1)) * z.1 ^ (i + 1)
                rw [pow_succ']; ring
            exact eq_neg_of_add_eq_zero_right hexp
          have hr₀F : algebraMap R (AlgebraicClosure (FractionRing R)) r₀ ≠ 0 := fun h => hr₀0
            ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
              (IsFractionRing.injective R (FractionRing R))
              (by simpa [← IsScalarTower.algebraMap_apply] using h))
          refine ⟨-(s • q), r₀, hr₀0, ?_⟩
          have hinvz : z.1⁻¹ = -q.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) r₀)⁻¹ := by
            apply mul_left_cancel₀ hz0
            rw [mul_inv_cancel₀ hz0, ← mul_assoc, mul_neg, hrel, neg_neg,
              mul_inv_cancel₀ hr₀F]
          rw [mul_inv_rev, inv_inv, hinvz]
          have halgs : (algebraMap R (etaleAlg R) s).1 = algebraMap R (AlgebraicClosure (FractionRing R)) s := rfl
          simp only [NegMemClass.coe_neg, 𝒰               , Subalgebra.coe_mul, halgs]
          ring
      algebraMap_mem' := fun f => by
        rcases IsFractionRing.div_surjective (A := R) f with ⟨r, s, hs, rfl⟩
        refine ⟨algebraMap R (etaleAlg R) r, s, mem_nonZeroDivisors_iff_ne_zero.mp hs, ?_⟩
        simp [map_div₀, div_eq_mul_inv, ← IsScalarTower.algebraMap_apply] }
  have heq : ketField R = L := by
    apply le_antisymm
    · rw [ketField, IntermediateField.adjoin_le_iff]
      intro z hz
      exact ⟨⟨z, hz⟩, 1, one_ne_zero, by simp⟩
    · rintro _ ⟨z, s, _, rfl⟩
      refine mul_mem (IntermediateField.subset_adjoin (FractionRing R) _ z.2) (inv_mem ?_)
      rw [IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R))]
      exact (ketField R).algebraMap_mem _
  rw [heq]; rfl

private lemma exists_ringHom_algClosed_ext {L E₁ E₂ : Type u} [Field L] [Field E₁] [Field E₂]
    [IsAlgClosed E₂] [Algebra L E₁] [𝓙                   L E₁] (g : L →+* E₂) :
    ∃ ψ : E₁ →+* E₂, ∀ x : L, ψ (algebraMap L E₁ x) = g x := by
  letI : Algebra L E₂ := g.toAlgebra
  let ψ : E₁ →ₐ[L] E₂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.commutes⟩

private lemma exists_algClosed_equiv_extending {F₀ L E : Type u} [Field F₀] [Field L] [Field E]
    [IsAlgClosed E] [Algebra F₀ L] [Algebra F₀ E] [𝓙                   F₀ E]
    [Algebra L E] [IsScalarTower F₀ L E] (φ : L →ₐ[F₀] E) :
    ∃ σ : E ≃ₐ[F₀] E, ∀ x : L, σ (algebraMap L E x) = φ x := by
  haveI : 𝓙                   L E := 𝕔                             (K := F₀) (L := L) (A := E)
  rcases exists_ringHom_algClosed_ext (E₁ := E) (E₂ := E) φ.toRingHom with ⟨ψ, hψ⟩
  let ψF : E →ₐ[F₀] E :=
    { toRingHom := ψ
      commutes' := fun f => by
        have htf : algebraMap F₀ E f = algebraMap L E (algebraMap F₀ L f) :=
          IsScalarTower.algebraMap_apply F₀ L E f
        exact (congr_arg ψ htf).trans ((hψ (algebraMap F₀ L f)).trans (φ.commutes f)) }
  exact ⟨AlgEquiv.ofBijective ψF (𝕕                                    ψF), hψ⟩

lemma lift_algHom_to_fbar_equiv {L : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R))} (φ : L →ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R))) :
    ∃ σ : (AlgebraicClosure (FractionRing R)) ≃ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R)), ∀ x : L, σ x.1 = φ x :=
  exists_algClosed_equiv_extending (F₀ := (FractionRing R)) (L := L) (E := (AlgebraicClosure (FractionRing R))) φ

instance ketIsGalois : IsGalois (FractionRing R) (ketField R) := by
  haveI : 𝒶                   (FractionRing R) (ketField R) := by
    refine ⟨fun x => ?_⟩
    rcases (mem_ketField_iff x.1).mp x.2 with ⟨z, s, _, hxz⟩
    have hsepz : IsSeparable (FractionRing R) z.1 := isSeparable_of_mem_etaleAlg z.2
    haveI : 𝒶                   (FractionRing R) (FractionRing R)⟮z.1⟯ :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R) (AlgebraicClosure (FractionRing R))).mpr hsepz
    have hxmem : x.1 ∈ (FractionRing R)⟮z.1⟯ := by
      rw [hxz, IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R))]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self (FractionRing R) z.1)
        (inv_mem ((FractionRing R)⟮z.1⟯.algebraMap_mem _))
    have hsepx : IsSeparable (FractionRing R) (⟨x.1, hxmem⟩ : (FractionRing R)⟮z.1⟯) :=
      𝓀                               (FractionRing R) _
    have hsepx1 : IsSeparable (FractionRing R) x.1 := by
      change (minpoly (FractionRing R) ((FractionRing R)⟮z.1⟯.val ⟨x.1, hxmem⟩)).Separable
      rw [minpoly.algHom_eq (FractionRing R)⟮z.1⟯.val (FractionRing R)⟮z.1⟯.val.injective]
      exact hsepx
    change (minpoly (FractionRing R) x).Separable
    rw [← minpoly.algHom_eq (ketField R).val (ketField R).val.injective x]
    exact hsepx1
  haveI : Normal (FractionRing R) (ketField R) := by
    refine ⟨fun x => ?_⟩
    have hsp : ((minpoly (FractionRing R) x).map (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).Splits :=
      IsAlgClosed.splits _
    have hmap : minpoly (FractionRing R) x.1 = minpoly (FractionRing R) x :=
      minpoly.algHom_eq (ketField R).val (ketField R).val.injective x
    rw [𝕯                                    ] at hsp ⊢
    rcases hsp with ⟨ms, hms⟩
    have hmem : ∀ r ∈ ms, r ∈ ketField R := by
      intro r hr
      have hroot : 𝒵                r (minpoly (FractionRing R) x.1) = 0 := by
        rw [hmap, 𝓖                   , Polynomial.eval₂_eq_eval_map, hms,
          𝔅                  , 𝖁                            , 𝔾               ]
        refine mul_eq_zero_of_right _ (𝖒                     ?_)
        refine 𝔹.mpr                ⟨r, hr, ?_⟩
        simp
      have hix1 : IsIntegral (FractionRing R) x.1 :=
        IsIntegral.map (ketField R).val (𝓀                               (FractionRing R) x).isIntegral
      let pb' := IntermediateField.adjoin.powerBasis hix1
      have hmpb' : minpoly (FractionRing R) pb'.gen = minpoly (FractionRing R) x.1 :=
        (minpoly.algHom_eq (FractionRing R)⟮x.1⟯.val (FractionRing R)⟮x.1⟯.val.injective pb'.gen).symm
      let φ₀ : (FractionRing R)⟮x.1⟯ →ₐ[(FractionRing R)] (AlgebraicClosure (FractionRing R)) := pb'.lift r (hmpb'.symm ▸ hroot)
      rcases lift_algHom_to_fbar_equiv φ₀ with ⟨σ, hσ⟩
      have hσx : σ x.1 = r :=
        (hσ pb'.gen).trans (pb'.lift_gen r (hmpb'.symm ▸ hroot))
      rcases (mem_ketField_iff x.1).mp x.2 with ⟨z, s, hs, hxz⟩
      rw [← hσx, hxz, map_mul, map_inv₀]
      have hσs : σ (algebraMap R (AlgebraicClosure (FractionRing R)) s) = algebraMap R (AlgebraicClosure (FractionRing R)) s := by
        rw [IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)), σ.commutes]
      rw [hσs]
      exact (mem_ketField_iff _).mpr ⟨⟨σ z.1, map_mem_etaleAlg σ z.2⟩, s, hs, rfl⟩
    refine ⟨ms.pmap (fun r hr => (⟨r, hr⟩ : ketField R)) hmem, ?_⟩
    apply 𝕸                        (ketField R).val.toRingHom (ketField R).val.injective
    rw [𝕷                 ]
    have hcomp : (ketField R).val.toRingHom.comp (algebraMap (FractionRing R) (ketField R)) =
        algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) := rfl
    have hmon := minpoly.monic (𝓀                               (FractionRing R) x).isIntegral
    rw [hcomp, hms, (hmon.map (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).leadingCoeff,
      (hmon.map (algebraMap (FractionRing R) (ketField R))).leadingCoeff]
    rw [𝔸             , one_mul, 𝕶                 , 𝔐               , map_one,
      𝔸             , one_mul, 𝕵                           ]
    congr 1
    rw [𝔾               , 𝖖                ]
    have hlhs : ms.map (fun x => 𝒦            - 𝒪            x) =
        ms.pmap (fun r _ => 𝒦            - 𝒪            r) hmem :=
      (𝖓                    _ _ _ hmem).symm
    rw [hlhs]
    refine 𝖔                   ms fun r _ hr _ => ?_
    simp [𝔨                 , 𝔏               , 𝔐               ]
  exact {}


noncomputable def galKetEquivAutE : (ketField R ≃ₐ[(FractionRing R)] ketField R) ≃* AutE R := by
  have hpres : ∀ (σ : ketField R ≃ₐ[(FractionRing R)] ketField R) (z : etaleAlg R),
      (σ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩).1 ∈ etaleAlg R := by
    intro σ z
    rcases lift_algHom_to_fbar_equiv ((ketField R).val.comp σ.toAlgHom) with ⟨σ', hσ'⟩
    have := hσ' ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩
    change σ' z.1 = (σ ⟨z.1, _⟩).1 at this
    rw [← this]
    exact map_mem_etaleAlg σ' z.2
  let toAut : (ketField R ≃ₐ[(FractionRing R)] ketField R) →* AutE R :=
    { toFun := fun σ =>
        { toFun := fun z => ⟨(σ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩).1, hpres σ z⟩
          invFun := fun z =>
            ⟨(σ.symm ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩).1, hpres σ.symm z⟩
          left_inv := fun z => Subtype.ext (by
            change (σ.symm (σ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩)).1 = z.1
            rw [σ.symm_apply_apply])
          right_inv := fun z => Subtype.ext (by
            change (σ (σ.symm ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩)).1 = z.1
            rw [σ.apply_symm_apply])
          map_mul' := fun z₁ z₂ => Subtype.ext (by
            change (σ (⟨z₁.1, IntermediateField.subset_adjoin (FractionRing R) _ z₁.2⟩ *
              ⟨z₂.1, IntermediateField.subset_adjoin (FractionRing R) _ z₂.2⟩)).1 = _
            rw [map_mul]; rfl)
          map_add' := fun z₁ z₂ => Subtype.ext (by
            change (σ (⟨z₁.1, IntermediateField.subset_adjoin (FractionRing R) _ z₁.2⟩ +
              ⟨z₂.1, IntermediateField.subset_adjoin (FractionRing R) _ z₂.2⟩)).1 = _
            rw [map_add]; rfl)
          commutes' := fun r => Subtype.ext (by
            have hr : (⟨(algebraMap R (etaleAlg R) r).1,
              IntermediateField.subset_adjoin (FractionRing R) _ (algebraMap R (etaleAlg R) r).2⟩ :
              ketField R) = algebraMap (FractionRing R) (ketField R) (algebraMap R (FractionRing R) r) :=
              Subtype.ext (IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)) r)
            change (σ ⟨(algebraMap R (etaleAlg R) r).1, _⟩).1 = algebraMap R (AlgebraicClosure (FractionRing R)) r
            rw [hr, σ.commutes]
            exact (IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)) r).symm) }
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  refine MulEquiv.ofBijective toAut ⟨?_, ?_⟩
  · intro σ₁ σ₂ h
    ext x
    rcases (mem_ketField_iff x.1).mp x.2 with ⟨z, s, _, hxz⟩
    have hzx : x = ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ *
        (algebraMap (FractionRing R) (ketField R) (algebraMap R (FractionRing R) s))⁻¹ := by
      apply Subtype.ext
      change x.1 = z.1 * (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) (algebraMap R (FractionRing R) s))⁻¹
      rwa [← IsScalarTower.algebraMap_apply]
    have hz12 : (toAut σ₁ z).1 = (toAut σ₂ z).1 := congr_arg (fun τ => (τ z).1) h
    rw [hzx, map_mul, map_mul, map_inv₀, map_inv₀, σ₁.commutes, σ₂.commutes]
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    congr 1
  · intro τ
    have hRinj : 𝒢                  (algebraMap R (AlgebraicClosure (FractionRing R))) := fun a b hab =>
      IsFractionRing.injective R (FractionRing R) ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R)))
        (by simpa [← IsScalarTower.algebraMap_apply] using hab))
    have hwd : ∀ (ρ : AutE R) (z₁ z₂ : etaleAlg R) (s₁ s₂ : R), s₁ ≠ 0 → s₂ ≠ 0 →
        z₁.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ = z₂.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ →
        (ρ z₁).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ = (ρ z₂).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ := by
      intro ρ z₁ z₂ s₁ s₂ hs₁ hs₂ heq
      have h1 : algebraMap R (AlgebraicClosure (FractionRing R)) s₁ ≠ 0 := fun h => hs₁ (hRinj (by simpa using h))
      have h2 : algebraMap R (AlgebraicClosure (FractionRing R)) s₂ ≠ 0 := fun h => hs₂ (hRinj (by simpa using h))
      have hcross : s₂ • z₁ = s₁ • z₂ := by
        ext
        simp only [𝒰               , Subalgebra.coe_mul, AlgHom.commutes]
        calc algebraMap R (AlgebraicClosure (FractionRing R)) s₂ * z₁.1
            = z₁.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ * algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂ := by
                rw [inv_mul_cancel_right₀ h1, mul_comm]
          _ = z₂.1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂ * algebraMap R (AlgebraicClosure (FractionRing R)) s₁ := by
                rw [heq]; ring
          _ = algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * z₂.1 := by rw [inv_mul_cancel_right₀ h2, mul_comm]
      have hτ := congr_arg (fun w : etaleAlg R => w.1) (congr_arg ρ hcross)
      simp only [map_smul, 𝒰               , map_mul, Subalgebra.coe_mul,
        AlgEquiv.commutes, AlgHom.commutes] at hτ
      apply mul_right_cancel₀ (mul_ne_zero h1 h2)
      calc (ρ z₁).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂)
          = (ρ z₁).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ * algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂ := by
              ring
        _ = algebraMap R (AlgebraicClosure (FractionRing R)) s₂ * (ρ z₁).1 := by rw [inv_mul_cancel_right₀ h1, mul_comm]
        _ = algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * (ρ z₂).1 := hτ
        _ = (ρ z₂).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂ * algebraMap R (AlgebraicClosure (FractionRing R)) s₁ := by
              rw [inv_mul_cancel_right₀ h2, mul_comm]
        _ = (ρ z₂).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂) := by
              ring
    let extHom : AutE R → (ketField R →ₐ[(FractionRing R)] ketField R) := fun ρ =>
      { toFun := fun x =>
          let h := (mem_ketField_iff x.1).mp x.2
          let z := Classical.choose h
          let s := Classical.choose (Classical.choose_spec h)
          have hs := (Classical.choose_spec (Classical.choose_spec h)).1
          ⟨(ρ z).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s)⁻¹,
            (mem_ketField_iff _).mpr ⟨ρ z, s, hs, rfl⟩⟩
        map_one' := by
          ext; dsimp
          set h1m := (mem_ketField_iff (1 : (AlgebraicClosure (FractionRing R)))).mp (ketField R).one_mem
          exact (hwd ρ _ 1 _ 1 (Classical.choose_spec (Classical.choose_spec h1m)).1 one_ne_zero (by
            simpa using (Classical.choose_spec (Classical.choose_spec
              ((mem_ketField_iff (1 : (AlgebraicClosure (FractionRing R)))).mp (ketField R).one_mem))).2.symm)).trans (by simp)
        map_zero' := by
          ext; dsimp
          set h0m := (mem_ketField_iff (0 : (AlgebraicClosure (FractionRing R)))).mp (ketField R).zero_mem
          exact (hwd ρ _ 0 _ 1 (Classical.choose_spec (Classical.choose_spec h0m)).1 one_ne_zero (by
            simpa using (Classical.choose_spec (Classical.choose_spec
              ((mem_ketField_iff (0 : (AlgebraicClosure (FractionRing R)))).mp (ketField R).zero_mem))).2.symm)).trans (by simp)
        map_add' := fun x₁ x₂ => by
          ext; dsimp
          set h₁ := (mem_ketField_iff x₁.1).mp x₁.2
          set z₁ := Classical.choose h₁
          set s₁ := Classical.choose (Classical.choose_spec h₁)
          have hs₁ := (Classical.choose_spec (Classical.choose_spec h₁)).1
          have hx₁ := (Classical.choose_spec (Classical.choose_spec h₁)).2
          set h₂ := (mem_ketField_iff x₂.1).mp x₂.2
          set z₂ := Classical.choose h₂
          set s₂ := Classical.choose (Classical.choose_spec h₂)
          have hs₂ := (Classical.choose_spec (Classical.choose_spec h₂)).1
          have hx₂ := (Classical.choose_spec (Classical.choose_spec h₂)).2
          set h₃ := (mem_ketField_iff (x₁ + x₂).1).mp (x₁ + x₂).2
          have hs₃ := (Classical.choose_spec (Classical.choose_spec h₃)).1
          have hx₃ := (Classical.choose_spec (Classical.choose_spec h₃)).2
          have hRinj : 𝒢                  (algebraMap R (AlgebraicClosure (FractionRing R))) := fun a b hab =>
            IsFractionRing.injective R (FractionRing R) ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R)))
              (by simpa [← IsScalarTower.algebraMap_apply] using hab))
          have hs₁F : algebraMap R (AlgebraicClosure (FractionRing R)) s₁ ≠ 0 := fun h => hs₁ (hRinj (by simpa using h))
          have hs₂F : algebraMap R (AlgebraicClosure (FractionRing R)) s₂ ≠ 0 := fun h => hs₂ (hRinj (by simpa using h))
          have hadd_frac : ∀ a b : (AlgebraicClosure (FractionRing R)),
              (algebraMap R (AlgebraicClosure (FractionRing R)) s₂ * a + algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * b) *
                (algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ =
                a * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ + b * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ := fun a b => by
            apply mul_right_cancel₀ (mul_ne_zero hs₁F hs₂F)
            rw [inv_mul_cancel_right₀ (mul_ne_zero hs₁F hs₂F), add_mul]
            have t1 : a * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁)⁻¹ * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂) =
                algebraMap R (AlgebraicClosure (FractionRing R)) s₂ * a := by
              rw [← mul_assoc, inv_mul_cancel_right₀ hs₁F, mul_comm]
            have t2 : b * (algebraMap R (AlgebraicClosure (FractionRing R)) s₂)⁻¹ * (algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * algebraMap R (AlgebraicClosure (FractionRing R)) s₂) =
                algebraMap R (AlgebraicClosure (FractionRing R)) s₁ * b := by
              rw [mul_comm (algebraMap R (AlgebraicClosure (FractionRing R)) s₁), ← mul_assoc, inv_mul_cancel_right₀ hs₂F, mul_comm]
            rw [t1, t2]
          rw [hwd ρ _ (s₂ • z₁ + s₁ • z₂) _ (s₁ * s₂) hs₃ (mul_ne_zero hs₁ hs₂) (by
            rw [← hx₃]; change x₁.1 + x₂.1 = _; rw [hx₁, hx₂]
            simp only [Subalgebra.coe_add, 𝒰               , Subalgebra.coe_mul, AlgHom.commutes,
              map_mul]
            exact (hadd_frac z₁.1 z₂.1).symm)]
          simp only [map_add, map_smul, Subalgebra.coe_add, 𝒰               , map_mul,
            Subalgebra.coe_mul, AlgEquiv.commutes, AlgHom.commutes]
          exact hadd_frac (ρ z₁).1 (ρ z₂).1
        map_mul' := fun x₁ x₂ => by
          ext; dsimp
          set h₁ := (mem_ketField_iff x₁.1).mp x₁.2
          set z₁ := Classical.choose h₁
          set s₁ := Classical.choose (Classical.choose_spec h₁)
          have hs₁ := (Classical.choose_spec (Classical.choose_spec h₁)).1
          have hx₁ := (Classical.choose_spec (Classical.choose_spec h₁)).2
          set h₂ := (mem_ketField_iff x₂.1).mp x₂.2
          set z₂ := Classical.choose h₂
          set s₂ := Classical.choose (Classical.choose_spec h₂)
          have hs₂ := (Classical.choose_spec (Classical.choose_spec h₂)).1
          have hx₂ := (Classical.choose_spec (Classical.choose_spec h₂)).2
          set h₃ := (mem_ketField_iff (x₁ * x₂).1).mp (x₁ * x₂).2
          have hs₃ := (Classical.choose_spec (Classical.choose_spec h₃)).1
          have hx₃ := (Classical.choose_spec (Classical.choose_spec h₃)).2
          rw [hwd ρ _ (z₁ * z₂) _ (s₁ * s₂) hs₃ (mul_ne_zero hs₁ hs₂) (by
            rw [← hx₃]; change x₁.1 * x₂.1 = _; rw [hx₁, hx₂]
            simp only [Subalgebra.coe_mul, map_mul, mul_inv_rev]; ring)]
          simp only [map_mul, Subalgebra.coe_mul, mul_inv_rev]; ring
        commutes' := fun f => by
          ext; dsimp
          rcases IsFractionRing.div_surjective (A := R) f with ⟨r, s, hs, rfl⟩
          have hs0 : (s : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
          set hf := (mem_ketField_iff _).mp (algebraMap (FractionRing R) (ketField R) _).2
          rw [hwd ρ _ (algebraMap R (etaleAlg R) r) _ s
            (Classical.choose_spec (Classical.choose_spec hf)).1 hs0 (by
              rw [← (Classical.choose_spec (Classical.choose_spec hf)).2]
              change algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) (algebraMap R (FractionRing R) r / algebraMap R (FractionRing R) s) =
                algebraMap R (AlgebraicClosure (FractionRing R)) r * (algebraMap R (AlgebraicClosure (FractionRing R)) s)⁻¹
              rw [map_div₀, div_eq_mul_inv, ← IsScalarTower.algebraMap_apply,
                ← IsScalarTower.algebraMap_apply])]
          change (ρ (algebraMap R (etaleAlg R) r)).1 * (algebraMap R (AlgebraicClosure (FractionRing R)) s)⁻¹ =
            algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) (algebraMap R (FractionRing R) r / algebraMap R (FractionRing R) s)
          rw [ρ.commutes, map_div₀, div_eq_mul_inv, ← IsScalarTower.algebraMap_apply,
            ← IsScalarTower.algebraMap_apply]; rfl }
    have hval : ∀ (ρ : AutE R) (z : etaleAlg R),
        (extHom ρ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩).1 = (ρ z).1 := by
      intro ρ z
      dsimp [extHom]
      set h := (mem_ketField_iff z.1).mp (IntermediateField.subset_adjoin (FractionRing R) _ z.2)
      exact (hwd ρ _ z _ 1 (Classical.choose_spec (Classical.choose_spec h)).1 one_ne_zero
        (by simpa using (Classical.choose_spec (Classical.choose_spec h)).2.symm)).trans (by simp)
    have hcomp : ∀ (ρ₁ ρ₂ : AutE R), (extHom ρ₁).comp (extHom ρ₂) = extHom (ρ₁ * ρ₂) := by
      intro ρ₁ ρ₂
      ext x
      rcases (mem_ketField_iff x.1).mp x.2 with ⟨z, s, _, hxz⟩
      have hzx : x = ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ *
          (algebraMap (FractionRing R) (ketField R) (algebraMap R (FractionRing R) s))⁻¹ := by
        apply Subtype.ext
        change x.1 = z.1 * (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) (algebraMap R (FractionRing R) s))⁻¹
        rwa [← IsScalarTower.algebraMap_apply]
      rw [hzx, AlgHom.comp_apply, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, map_inv₀,
        AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
      congr 1
      have h2 : extHom ρ₂ ⟨z.1, _⟩ =
          ⟨(ρ₂ z).1, IntermediateField.subset_adjoin (FractionRing R) _ (ρ₂ z).2⟩ := Subtype.ext (hval ρ₂ z)
      rw [h2, hval ρ₁ (ρ₂ z), hval (ρ₁ * ρ₂) z]; rfl
    have hid : extHom 1 = AlgHom.id (FractionRing R) (ketField R) := by
      ext x
      rcases (mem_ketField_iff x.1).mp x.2 with ⟨z, s, _, hxz⟩
      have hzx : x = ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ *
          (algebraMap (FractionRing R) (ketField R) (algebraMap R (FractionRing R) s))⁻¹ := by
        apply Subtype.ext
        change x.1 = z.1 * (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) (algebraMap R (FractionRing R) s))⁻¹
        rwa [← IsScalarTower.algebraMap_apply]
      rw [hzx, map_mul, map_inv₀, AlgHom.commutes]
      simp only [IntermediateField.coe_mul, IntermediateField.coe_inv, AlgHom.id_apply]
      congr 1
      exact hval 1 z
    refine ⟨AlgEquiv.ofAlgHom (extHom τ) (extHom τ.symm)
      (by rw [hcomp]; convert hid; ext; simp)
      (by rw [hcomp]; convert hid; ext; simp), ?_⟩
    ext z
    exact hval τ z

lemma mem_etaleAlg_of_std {f : R[X]} (hf : f.Monic)
    (hunit : ∃ p₁ p₂ : R[X], 𝓿                     f * p₁ + f * p₂ = 1)
    {z : (AlgebraicClosure (FractionRing R))} (hz : 𝒵                z f = 0) : z ∈ etaleAlg R := by
  rcases hunit with ⟨p₁, p₂, hp⟩
  let P : StandardEtalePair R := ⟨f, hf, 1, ⟨p₁, p₂, 1, by simpa using hp⟩⟩
  have heq : AdjoinRoot.mk f P.g = 1 := map_one _
  let e1 : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk f P.g) := P.equivAwayAdjoinRoot
  have hu : IsUnit (AdjoinRoot.mk f P.g) := by rw [heq]; exact isUnit_one
  let Loc := Localization.Away (AdjoinRoot.mk f P.g)
  let e2 : AdjoinRoot f ≃ₐ[R] Loc :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R (AdjoinRoot f) Loc)
      ⟨IsLocalization.injective Loc (Submonoid.powers_le.mpr hu.mem_nonZeroDivisors),
        fun w => by
          have hw := IsLocalization.Away.sec_spec (AdjoinRoot.mk f P.g) w
          refine ⟨(IsLocalization.Away.sec (AdjoinRoot.mk f P.g) w).1, ?_⟩
          simpa [heq] using hw.symm⟩
  haveI : 𝒻             R (AdjoinRoot f) := 𝕣                      (e1.trans e2.symm)
  haveI : Module.Finite R (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
  let B : Cover R := ⟨CommAlgCat.of R (AdjoinRoot f), ⟨inferInstance, inferInstance⟩⟩
  let φ : AdjoinRoot f →ₐ[R] (AlgebraicClosure (FractionRing R)) := AdjoinRoot.liftAlgHom f (𝒾            R (AlgebraicClosure (FractionRing R))) z hz
  exact ⟨B, φ, AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root f (𝒾            R (AlgebraicClosure (FractionRing R))) z hz⟩

lemma mem_etaleAlg_of_pow_eq_unit {m : ℕ} (hm : IsUnit (m : R)) (u : Rˣ) {z : (AlgebraicClosure (FractionRing R))}
    (hz : z ^ m = algebraMap R (AlgebraicClosure (FractionRing R)) u.val) : z ∈ etaleAlg R := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rcases hm with ⟨vm, hvm⟩
  let f : R[X] := 𝒦            ^ m - 𝒪            u.val
  have hf : f.Monic := 𝒿                            u.val hm0
  let minv : R := (vm⁻¹ : Rˣ).val
  let uinv : R := (u⁻¹ : Rˣ).val
  refine mem_etaleAlg_of_std hf
    ⟨𝒪            (minv * uinv) * 𝒦           , 𝒪            (-uinv), ?_⟩ ?_
  · have hder : 𝓿                     f = 𝒪            (m : R) * 𝒦            ^ (m - 1) := by
      simp [f, 𝔗                          ]
    have hvm' : (m : R) * minv = 1 := by rw [← hvm]; exact Units.mul_inv vm
    have hu' : u.val * uinv = 1 := Units.mul_inv u
    rw [hder]
    calc 𝒪            (m : R) * 𝒦            ^ (m - 1) *
          (𝒪            (minv * uinv) * 𝒦           ) +
          (𝒦            ^ m - 𝒪            u.val) * 𝒪            (-uinv)
        = 𝒪            ((m : R) * minv * uinv) * (𝒦            ^ (m - 1) * 𝒦           ) +
          𝒪            (-uinv) * 𝒦            ^ m +
          𝒪            (u.val * uinv) := by simp only [map_mul, map_neg]; ring
      _ = 1 := by
          rw [hvm', one_mul, ← pow_succ, 𝓓                  (𝕒                  hm0),
            hu', map_one, map_neg]
          ring
  · simp [f, hz]

lemma mem_etaleAlg_of_quad_char2 (h2 : (2 : R) = 0) {z : (AlgebraicClosure (FractionRing R))} (hz : z ^ 2 + z + 1 = 0) :
    z ∈ etaleAlg R := by
  let f : R[X] := 𝒦            ^ 2 + 𝒦            + 1
  have hf : f.Monic := by
    rw [show f = 𝒦            ^ 2 + (𝒦            + (1 : R[X])) by simp [f, add_assoc]]
    apply 𝓣                            (𝓹                      2)
    compute_degree!
  refine mem_etaleAlg_of_std hf ⟨1, 0, ?_⟩ (by simpa [f] using hz)
  have hd : 𝓿                     f = 1 := by
    simp only [f, 𝖆                        , 𝔗                          ,
      𝖇                      , 𝖅                        , add_zero]
    rw [show ((2 : ℕ) : R) = (2 : R) from rfl, h2, map_zero, zero_mul, zero_add]
  rw [hd, mul_one, mul_zero, add_zero]

/-! Kummer bijection `(Rˣ / (Rˣ)^p) ≃ ContHom(AutE R, Multiplicative (ZMod p))`. -/

def powSubgroup (G : Type u) [CommGroup G] (p : ℕ) : Subgroup G where
  carrier := {x | ∃ y : G, y ^ p = x}
  mul_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, mul_pow y₁ y₂ p⟩
  one_mem' := ⟨1, one_pow p⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨y⁻¹, inv_pow y p⟩

lemma exists_finset_cover (S : Finset (etaleAlg R)) :
    ∃ (A : Cover R), IsConn A.val ∧
      ∃ φ : A.val →ₐ[R] etaleAlg R, 𝒢                  φ ∧
        (S : Set (etaleAlg R)) ⊆ 𝓍         φ := by
  classical
  have haux : ∃ (B : Cover R) (φ : B.val →ₐ[R] etaleAlg R),
      (S : Set (etaleAlg R)) ⊆ 𝓍         φ := by
    refine Ĝ                   S ⟨selfCover R, 𝒾            R _, by simp⟩ ?_
    intro z T _ ⟨BT, φT, hT⟩
    rcases z.2 with ⟨Bz, ψz, bz, hbz⟩
    let φz : Bz.val →ₐ[R] etaleAlg R :=
      { toFun := fun a => ⟨ψz a, Bz, ψz, a, rfl⟩
        map_one' := Subtype.ext ψz.map_one
        map_mul' := fun a b => Subtype.ext (ψz.map_mul a b)
        map_zero' := Subtype.ext ψz.map_zero
        map_add' := fun a b => Subtype.ext (ψz.map_add a b)
        commutes' := fun r => Subtype.ext (ψz.commutes r) }
    refine ⟨tensorCover Bz BT, 𝒞                          φz φT (fun _ _ => Commute.all _ _), ?_⟩
    intro w hw
    simp only [ğ                , Set.mem_insert_iff] at hw
    rcases hw with rfl | hwT
    · refine ⟨bz ⊗ₜ 1, ?_⟩
      change (𝒞                          φz φT _) (bz ⊗ₜ 1) = w
      rw [𝒥                              , map_one, mul_one]; exact Subtype.ext hbz
    · rcases hT hwT with ⟨b, rfl⟩
      refine ⟨1 ⊗ₜ b, ?_⟩
      change (𝒞                          φz φT _) (1 ⊗ₜ b) = φT b
      rw [𝒥                              , map_one, one_mul]
  rcases haux with ⟨B, φ, hS⟩
  rcases conn_cover_factor B φ with ⟨A, hA, q, φ₀, hq, hφ₀, rfl⟩
  refine ⟨A, hA, φ₀, hφ₀, hS.trans ?_⟩
  rintro _ ⟨b, rfl⟩
  exact ⟨q b, rfl⟩

lemma unramified_pth_power (A : Cover R) [Nontrivial A.val] {p : ℕ} (hp : p.Prime)
    {w : (FractionRing R)} (hw : w ≠ 0)
    (hroot : ∃ θ : (FractionRing R) ⊗[R] A.val, θ ^ p = algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val) w) :
    ∃ (u : Rˣ) (t : (FractionRing R)), t ≠ 0 ∧ w = algebraMap R (FractionRing R) u.val * t ^ p := by
  classical
  letI : NormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid.toNormalizationMonoid
  have hp0 : 0 < p := hp.pos
  have hmain : ∀ (k : ℕ) (r : R), r ≠ 0 →
      (UniqueFactorizationMonoid.normalizedFactors r).card = k →
      (∃ θ : (FractionRing R) ⊗[R] A.val, θ ^ p = algebraMap R ((FractionRing R) ⊗[R] A.val) r) →
      ∃ (u : Rˣ) (t : (FractionRing R)), t ≠ 0 ∧ algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) u.val * t ^ p := by
    intro k
    induction k using 𝔃                       with
    | h k ih =>
        intro r hr0 hcard ⟨θ, hθ⟩
        by_cases hru : IsUnit r
        · rcases hru with ⟨u, rfl⟩
          exact ⟨u, 1, one_ne_zero, by simp⟩
        · rcases WfDvdMonoid.exists_irreducible_factor hru hr0 with ⟨π, hπ, hdvd⟩
          have hπp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
          -- Extract full power of `π` dividing `r`
          have hsplit : ∀ (m : ℕ) (x : R), x ≠ 0 →
              (UniqueFactorizationMonoid.normalizedFactors x).card = m →
              ∃ (e : ℕ) (r₀ : R), x = π ^ e * r₀ ∧ ¬ π ∣ r₀ := by
            intro m
            induction m with
            | zero =>
                intro x hx h0
                refine ⟨0, x, by simp, fun h => ?_⟩
                have := 𝔧                    
                  ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
                    hπ.ne_zero hx).mp h)
                rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hπ,
                  𝓛                      ] at this
                omega
            | succ m ihm =>
                intro x hx hm
                by_cases hdx : π ∣ x
                · rcases hdx with ⟨x', rfl⟩
                  have hx' : x' ≠ 0 := right_ne_zero_of_mul hx
                  have hm' : (UniqueFactorizationMonoid.normalizedFactors x').card = m := by
                    rw [UniqueFactorizationMonoid.normalizedFactors_mul hπ.ne_zero hx',
                      𝔑                ,
                      UniqueFactorizationMonoid.normalizedFactors_irreducible hπ,
                      𝓛                      ] at hm
                    omega
                  rcases ihm x' hx' hm' with ⟨e, r₀, rfl, hnd⟩
                  exact ⟨e + 1, r₀, by rw [pow_succ']; ring, hnd⟩
                · exact ⟨0, x, by simp, hdx⟩
          rcases hsplit k r hr0 hcard with ⟨e, r₀, hr_eq, hndr₀⟩
          have he1 : 1 ≤ e := by
            by_contra he0
            have : e = 0 := by omega
            subst this; simp at hr_eq; exact hndr₀ (hr_eq ▸ hdvd)
          have hr₀0 : r₀ ≠ 0 := fun h => hr0 (by simp [hr_eq, h])
          have hπF : algebraMap R (FractionRing R) π ≠ 0 :=
            fun h => hπ.ne_zero (IsFractionRing.injective R (FractionRing R) (by simpa using h))
          by_cases hpe : p ≤ e
          · let r' : R := π ^ (e - p) * r₀
            have hrp : r = π ^ p * r' := by
              simp only [r', hr_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hpe]
            have hr'0 : r' ≠ 0 := mul_ne_zero (pow_ne_zero _ hπ.ne_zero) hr₀0
            have hcard' : (UniqueFactorizationMonoid.normalizedFactors r').card < k := by
              rw [← hcard, hrp,
                UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hπ.ne_zero) hr'0,
                𝔑                , UniqueFactorizationMonoid.normalizedFactors_pow,
                𝖚                  ,
                UniqueFactorizationMonoid.normalizedFactors_irreducible hπ,
                𝓛                      ]
              omega
            have hθ' : (algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val) (algebraMap R (FractionRing R) π)⁻¹ * θ) ^ p =
                algebraMap R ((FractionRing R) ⊗[R] A.val) r' := by
              rw [mul_pow, hθ, hrp, map_mul, ← map_pow,
                IsScalarTower.algebraMap_apply R (FractionRing R) ((FractionRing R) ⊗[R] A.val), ← mul_assoc,
                ← map_mul, map_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero p hπF),
                map_one, one_mul]
            rcases ih _ hcard' r' hr'0 rfl ⟨_, hθ'⟩ with ⟨u, t, ht0, hr'u⟩
            refine ⟨u, algebraMap R (FractionRing R) π * t, mul_ne_zero hπF ht0, ?_⟩
            rw [hrp, map_mul, map_pow, hr'u, mul_pow]; ring
          · exfalso
            have hcop : Nat.Coprime e p :=
              (hp.coprime_iff_not_dvd.mpr fun h => hpe (𝔬             (by omega) h)).symm
            have hexm : ∃ m q : ℕ, e * m = p * q + 1 := by
              let a : ZMod p := (e : ZMod p)
              haveI : Fact p.Prime := ⟨hp⟩
              have ha0 : a ≠ 0 := by
                intro h0
                rw [Ĭ                       ] at h0
                exact hpe (𝔬             (by omega) h0)
              let m : ℕ := a⁻¹.val
              have hmod : (e * m) % p = 1 := by
                have hmul : ((e * m : ℕ) : ZMod p) = 1 := by
                  rw [Nat.cast_mul, 𝔇                    ]
                  exact mul_inv_cancel₀ ha0
                have := congr_arg ī        hmul
                rwa [Ĩ               , 𝕞           ] at this
              exact ⟨m, (e * m) / p, by have := 𝔢               (e * m) p; omega⟩
            rcases hexm with ⟨m, q, hmq⟩
            let θ₁ : (FractionRing R) ⊗[R] A.val :=
              algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val) ((algebraMap R (FractionRing R) π) ^ q)⁻¹ * (θ ^ m)
            have hθ₁ : θ₁ ^ p = algebraMap R ((FractionRing R) ⊗[R] A.val) (π * r₀ ^ m) := by
              have htm : (θ ^ m) ^ p = algebraMap R ((FractionRing R) ⊗[R] A.val) (π ^ (p * q + 1) * r₀ ^ m) := by
                rw [← pow_mul, mul_comm m p, pow_mul, hθ, ← map_pow, hr_eq, mul_pow, ← pow_mul, hmq]
              rw [show θ₁ ^ p = _ from mul_pow _ _ _, htm, map_mul (algebraMap R _),
                map_mul (algebraMap R _), ← mul_assoc]
              refine congr_arg (· * algebraMap R ((FractionRing R) ⊗[R] A.val) (r₀ ^ m)) ?_
              rw [IsScalarTower.algebraMap_apply R (FractionRing R) ((FractionRing R) ⊗[R] A.val) (π ^ (p * q + 1)),
                IsScalarTower.algebraMap_apply R (FractionRing R) ((FractionRing R) ⊗[R] A.val) π,
                ← map_pow (algebraMap (FractionRing R) _), ← map_mul (algebraMap (FractionRing R) _)]
              congr 1
              rw [inv_pow, ← pow_mul, mul_comm q p, map_pow, pow_succ,
                inv_mul_cancel_left₀ (pow_ne_zero _ hπF)]
            have hint₁ : IsIntegral R θ₁ :=
              ⟨𝒦            ^ p - 𝒪            (π * r₀ ^ m),
                𝒿                            _ hp.ne_zero, by simp [hθ₁]⟩
            rcases cover_mem_of_isIntegral A hint₁ with ⟨c₀, hc₀⟩
            have hc₀p : c₀ ^ p = algebraMap R A.val (π * r₀ ^ m) := by
              apply cover_toFrac_inj A
              change (𝒩                                  (c₀ ^ p) : (FractionRing R) ⊗[R] A.val) = _
              rw [map_pow]
              change ((1 : (FractionRing R)) ⊗ₜ[R] c₀) ^ p = _
              rw [hc₀, hθ₁]; exact (𝒩.commutes                                  _).symm
            rcases cover_dvd_of_dvd_pow A hπ ⟨algebraMap R A.val (r₀ ^ m), by
              simpa [map_mul] using hc₀p⟩ with ⟨c₁, rfl⟩
            rw [mul_pow, ← map_pow, map_mul] at hc₀p
            have hpc : algebraMap R A.val π ^ (p - 1) * c₁ ^ p = algebraMap R A.val (r₀ ^ m) := by
              have h1 : algebraMap R A.val (π ^ p) =
                  algebraMap R A.val π * algebraMap R A.val π ^ (p - 1) := by
                rw [map_pow, ← pow_succ', 𝓓                  hp.pos]
              rw [h1, mul_assoc] at hc₀p
              apply cover_toFrac_inj A
              have hpull : ∀ y : A.val,
                  (algebraMap R (FractionRing R) π)⁻¹ • ((1 : (FractionRing R)) ⊗ₜ[R] (algebraMap R A.val π * y)) =
                  (1 : (FractionRing R)) ⊗ₜ[R] y := fun y => by
                rw [← 𝒰               , ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
                  𝒰               , 𝒰               , mul_one,
                    ă                      , RingHom.id_apply, inv_mul_cancel₀ hπF]
              have hstep : (algebraMap R (FractionRing R) π)⁻¹ •
                  ((1 : (FractionRing R)) ⊗ₜ[R] (algebraMap R A.val π *
                    (algebraMap R A.val π ^ (p - 1) * c₁ ^ p)) : (FractionRing R) ⊗[R] A.val) =
                  (algebraMap R (FractionRing R) π)⁻¹ •
                    ((1 : (FractionRing R)) ⊗ₜ[R] (algebraMap R A.val π * algebraMap R A.val (r₀ ^ m))) :=
                congr_arg (fun y : A.val =>
                  (algebraMap R (FractionRing R) π)⁻¹ • ((1 : (FractionRing R)) ⊗ₜ[R] y : (FractionRing R) ⊗[R] A.val)) hc₀p
              rwa [hpull, hpull] at hstep
            haveI := A.2.1
            have hc₁_int : IsIntegral R (c₁ ^ p) := 𝓋                             _
            let frac : (FractionRing R) := algebraMap R (FractionRing R) (r₀ ^ m) * (algebraMap R (FractionRing R) π ^ (p - 1))⁻¹
            have hfeq : (1 : (FractionRing R)) ⊗ₜ[R] (c₁ ^ p) =
                algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val) frac := by
              have h1 : (algebraMap R (FractionRing R) π ^ (p - 1)) ⊗ₜ[R] (c₁ ^ p) =
                  (algebraMap R (FractionRing R) (r₀ ^ m)) ⊗ₜ[R] (1 : A.val) := by
                have := congr_arg (fun x : A.val => ((1 : (FractionRing R)) ⊗ₜ[R] x : (FractionRing R) ⊗[R] A.val)) hpc
                rw [← map_pow, ← 𝒰               , ← TensorProduct.smul_tmul,
                  𝒰               , map_pow, mul_one,
                  ← mul_one (algebraMap R A.val (r₀ ^ m)), ← 𝒰               ,
                  ← TensorProduct.smul_tmul, 𝒰               , mul_one] at this
                exact this
              have h2 := congr_arg ((algebraMap R (FractionRing R) π ^ (p - 1))⁻¹ • ·) h1
              simp only [TensorProduct.smul_tmul', smul_eq_mul,
                inv_mul_cancel₀ (pow_ne_zero _ hπF)] at h2
              rw [h2]; change _ = frac ⊗ₜ[R] (1 : A.val); simp only [frac, mul_comm]
            haveI : Nontrivial ((FractionRing R) ⊗[R] A.val) :=
              ⟨⟨1, 0, fun h => one_ne_zero (cover_toFrac_inj A (by
                rw [map_one, map_zero]; exact h))⟩⟩
            have hfrac_int : IsIntegral R frac := by
              rcases hc₁_int with ⟨g, hgm, hge⟩
              refine ⟨g, hgm, ?_⟩
              apply (algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val)).injective
              rw [Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq, map_zero, ← hfeq]
              have hcompR : (𝒩                                  :
                  A.val →ₐ[R] (FractionRing R) ⊗[R] A.val).toRingHom.comp (algebraMap R A.val) =
                  algebraMap R ((FractionRing R) ⊗[R] A.val) :=
                RingHom.ext (𝒩                                  :
                  A.val →ₐ[R] (FractionRing R) ⊗[R] A.val).commutes
              rw [← hcompR]
              exact (Polynomial.hom_eval₂ g (algebraMap R A.val)
                (𝒩                                  : A.val →ₐ[R] (FractionRing R) ⊗[R] A.val).toRingHom
                (c₁ ^ p)).symm.trans
                ((congr_arg (𝒩                                  :
                  A.val →ₐ[R] (FractionRing R) ⊗[R] A.val) hge).trans (map_zero _))
            rcases IsIntegrallyClosed.isIntegral_iff.mp hfrac_int with ⟨s, hs⟩
            have hdvd' : r₀ ^ m = π ^ (p - 1) * s := by
              apply IsFractionRing.injective R (FractionRing R)
              have hmul := congr_arg (· * algebraMap R (FractionRing R) π ^ (p - 1)) hs
              have hmul' : algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) π ^ (p - 1) =
                  algebraMap R (FractionRing R) (r₀ ^ m) := by
                simpa only [frac, map_pow, inv_mul_cancel_right₀ (pow_ne_zero _ hπF)] using hmul
              rw [← hmul', map_mul, map_pow, mul_comm]
            have hp2 : 1 ≤ p - 1 := by have := hp.two_le; omega
            have : π ∣ r₀ ^ m := ⟨π ^ (p - 2) * s, by
              rw [hdvd', ← mul_assoc, ← pow_succ', show p - 2 + 1 = p - 1 by omega]⟩
            exact hndr₀ (hπp.dvd_of_dvd_pow this)
  rcases IsFractionRing.div_surjective (A := R) w with ⟨a, b, hb, rfl⟩
  have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := fun h => hw (by simp [h])
  have hbF : algebraMap R (FractionRing R) b ≠ 0 :=
    fun h => hb0 (IsFractionRing.injective R (FractionRing R) (by simpa using h))
  rcases hroot with ⟨θ, hθ⟩
  have hr : (algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val) (algebraMap R (FractionRing R) b) * θ) ^ p =
      algebraMap R ((FractionRing R) ⊗[R] A.val) (a * (b : R) ^ (p - 1)) := by
    rw [mul_pow, hθ, IsScalarTower.algebraMap_apply R (FractionRing R) ((FractionRing R) ⊗[R] A.val),
      ← map_pow, ← map_mul]
    congr 1; rw [map_mul, map_pow, div_eq_mul_inv]
    have hbp : algebraMap R (FractionRing R) (b : R) ^ p =
        algebraMap R (FractionRing R) (b : R) ^ (p - 1) * algebraMap R (FractionRing R) (b : R) := by
      rw [← pow_succ, 𝓓                  hp0]
    rw [hbp]; field_simp [hbF]
  rcases hmain _ (a * (b : R) ^ (p - 1)) (mul_ne_zero ha0 (pow_ne_zero _ hb0)) rfl ⟨_, hr⟩ with
    ⟨u, t, ht0, htu⟩
  refine ⟨u, t * (algebraMap R (FractionRing R) b)⁻¹, mul_ne_zero ht0 (inv_ne_zero hbF), ?_⟩
  rw [mul_pow, div_eq_mul_inv]
  apply mul_right_cancel₀ (pow_ne_zero p hbF)
  have h1 : algebraMap R (FractionRing R) a * (algebraMap R (FractionRing R) b)⁻¹ * algebraMap R (FractionRing R) b ^ p =
      algebraMap R (FractionRing R) (a * (b : R) ^ (p - 1)) := by
    rw [map_mul, map_pow, mul_assoc]
    congr 1
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm (algebraMap R (FractionRing R) b ^ _),
      ← mul_assoc, inv_mul_cancel₀ hbF, one_mul]
  rw [h1, htu, inv_pow]; field_simp [pow_ne_zero p hbF]

private lemma exists_lagrange_resolvent {K₀ L₀ : Type u} [Field K₀] [Field L₀]
    [Algebra K₀ L₀] [FiniteDimensional K₀ L₀] [IsGalois K₀ L₀]
    {p : ℕ} (hpp : p.Prime) {ζL : L₀} (hζL : ∀ g : L₀ ≃ₐ[K₀] L₀, g ζL = ζL)
    (hζLp : ζL ^ p = 1) (hζL0 : ζL ≠ 0)
    (hval : ∀ a b : ZMod p, ζL ^ (a + b).val = ζL ^ a.val * ζL ^ b.val)
    (χ₀ : (L₀ ≃ₐ[K₀] L₀) →* Multiplicative (ZMod p)) :
    ∃ (β : L₀) (w : K₀), β ≠ 0 ∧ w ≠ 0 ∧ β ^ p = algebraMap K₀ L₀ w ∧
      ∀ h : L₀ ≃ₐ[K₀] L₀, h β = ζL ^ (Multiplicative.toAdd (χ₀ h)).val * β := by
  have hli : LinearIndependent L₀ (fun g : L₀ ≃ₐ[K₀] L₀ => (g : L₀ → L₀)) :=
    LinearIndependent.comp (linearIndependent_monoidHom L₀ L₀)
      (fun g : L₀ ≃ₐ[K₀] L₀ => g.toAlgHom.toRingHom.toMonoidHom)
      (fun g₁ g₂ h => AlgEquiv.ext fun x => MonoidHom.ext_iff.mp h x)
  have hex : ∃ v : L₀,
      ∑ g : L₀ ≃ₐ[K₀] L₀, (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹ * g v ≠ 0 := by
    by_contra hall
    have hall' : ∀ v : L₀,
        ∑ g : L₀ ≃ₐ[K₀] L₀, (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹ * g v = 0 :=
      fun v => Classical.not_not.mp fun hv => hall ⟨v, hv⟩
    have hfun : ∑ g : L₀ ≃ₐ[K₀] L₀,
        (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹ • (g : L₀ → L₀) = 0 :=
      funext fun v => by
        change (∑ g : L₀ ≃ₐ[K₀] L₀,
          (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹ • (g : L₀ → L₀)) v = 0
        rw [ĕ               ]
        exact hall' v
    have h1 := 𝖝.mp                             hli
      (fun g => (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹) hfun 1
    exact inv_ne_zero (pow_ne_zero _ hζL0) h1
  rcases hex with ⟨v, hv⟩
  let β : L₀ := ∑ g : L₀ ≃ₐ[K₀] L₀, (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹ * g v
  have hβ_act : ∀ h : L₀ ≃ₐ[K₀] L₀,
      h β = ζL ^ (Multiplicative.toAdd (χ₀ h)).val * β := fun h => by
    simp only [β, map_sum, map_mul, map_pow, map_inv₀, hζL h, 𝔟             ]
    refine 𝖜                 (Equiv.mulLeft h) _ _ fun g => ?_
    change (ζL ^ (Multiplicative.toAdd (χ₀ g)).val)⁻¹ * h (g v) =
      ζL ^ (Multiplicative.toAdd (χ₀ h)).val *
        ((ζL ^ (Multiplicative.toAdd (χ₀ (h * g))).val)⁻¹ * (h * g) v)
    rw [← mul_assoc]
    refine congr_arg (· * h (g v)) ?_
    have heq := hval (Multiplicative.toAdd (χ₀ h)) (Multiplicative.toAdd (χ₀ g))
    rw [← toAdd_mul, ← map_mul] at heq
    have hg0 : ζL ^ (Multiplicative.toAdd (χ₀ g)).val ≠ 0 := pow_ne_zero _ hζL0
    have hhg0 : ζL ^ (Multiplicative.toAdd (χ₀ (h * g))).val ≠ 0 := pow_ne_zero _ hζL0
    apply mul_right_cancel₀ hhg0
    rw [inv_mul_cancel_right₀ hhg0, heq, mul_comm (ζL ^ (Multiplicative.toAdd (χ₀ h)).val),
        ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
  have hβp_bot : β ^ p ∈ (⊥ : IntermediateField K₀ L₀) := by
    rw [← IsGalois.fixedField_top (F := K₀) (E := L₀)]
    intro h
    change h.1 (β ^ p) = β ^ p
    rw [map_pow, hβ_act, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζLp, one_pow, one_mul]
  rcases IntermediateField.mem_bot.mp hβp_bot with ⟨w, hw⟩
  have hw0 : w ≠ 0 := fun h0 => hv (pow_eq_zero_iff hpp.ne_zero |>.mp
    (by rw [← hw, h0, map_zero]))
  exact ⟨β, w, hv, hw0, hw.symm, hβ_act⟩

private lemma exists_kummer_unit {p : ℕ} [Fact p.Prime] (hp : IsUnit (p : R))
    {ζ : R} (hζ : IsPrimitiveRoot ζ p)
    (χ : AutE R →* Multiplicative (ZMod p)) (hχ : Continuous χ) :
    ∃ (u : Rˣ) (α : etaleAlg R),
      α.1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val ∧
      α.1 ≠ 0 ∧
      ∀ τ : AutE R, (τ α).1 =
        (algebraMap R (AlgebraicClosure (FractionRing R)) ζ) ^
          (Multiplicative.toAdd (χ τ)).val * α.1 := by
  have hpp : p.Prime := Fact.out
  have hRinj : 𝒢                  (algebraMap R (AlgebraicClosure (FractionRing R))) := fun a b hab =>
    IsFractionRing.injective R (FractionRing R)
      ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R)))
        (by simpa [← IsScalarTower.algebraMap_apply] using hab))
  let ζF : (AlgebraicClosure (FractionRing R)) :=
    algebraMap R (AlgebraicClosure (FractionRing R)) ζ
  have hζF : IsPrimitiveRoot ζF p := hζ.map_of_injective hRinj
  have hζ_val : ∀ a b : ZMod p, ζF ^ (a + b).val = ζF ^ a.val * ζF ^ b.val := by
    intro a b
    have hmod : (a + b).val = (a.val + b.val) % p := 𝔳            a b
    have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
      (𝔢               (a.val + b.val) p).symm
    rw [← pow_add, hdiv, pow_add, pow_mul, hζF.pow_eq_one, one_pow, one_mul, hmod]
  classical
  have hopen : IsOpen (χ ⁻¹' ({1} : Set (Multiplicative (ZMod p)))) :=
    (isOpen_discrete _).preimage hχ
  have hnhds : χ ⁻¹' {1} ∈ nhds (1 : AutE R) := hopen.mem_nhds χ.map_one
  letI : TopologicalSpace (etaleAlg R) := ⊥
  have hnhds' : χ ⁻¹' {1} ∈ (⨅ z : etaleAlg R,
      𝕛            (fun σ : AutE R => σ z) (nhds ((1 : AutE R) z))) := by
    have heqnhds : nhds (1 : AutE R) = ⨅ z : etaleAlg R,
        𝕛            (fun σ : AutE R => σ z) (nhds ((1 : AutE R) z)) := by
      rw [autETop, nhds_iInf]
      exact iInf_congr fun z => nhds_induced (fun σ : AutE R => σ z) 1
    rwa [← heqnhds]
  rw [ĥ                     ] at hnhds'
  rcases hnhds' with ⟨S, hS⟩
  have hkerS : ∀ τ : AutE R, (∀ z ∈ S, τ z = z) → χ τ = 1 := by
    intro τ hτ
    haveI : Finite S := ĝ                   S
    rw [iInf_subtype', Ĥ                        ] at hS
    rcases hS with ⟨U, hU, hsub⟩
    have hmemU : τ ∈ ⋂ z : S, U z := Set.mem_iInter.mpr fun z => by
      rcases hU z with ⟨V, hV, hVU⟩
      apply hVU
      change τ z.1 ∈ V
      rw [hτ z.1 z.2]
      exact mem_of_mem_nhds hV
    rw [← hsub] at hmemU
    exact hmemU
  -- Enlarge `S` to a finite set `S'` containing all (AlgebraicClosure (FractionRing R))-roots of `minpoly (FractionRing R) z.1` for `z ∈ S`

  let rootsOf : etaleAlg R → Finset (etaleAlg R) := fun z =>
    ((minpoly (FractionRing R) z.1).map (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).roots.toFinset.attach.image
      fun r => ⟨r.1, by
        have hiz : IsIntegral (FractionRing R) z.1 := (isSeparable_of_mem_etaleAlg z.2).isIntegral
        have hroot : 𝒵                r.1 (minpoly (FractionRing R) z.1) = 0 := by
          have hmr := 𝓑.mp                     r.2
          rw [𝓔                    (𝓺                      (minpoly.ne_zero hiz))] at hmr
          rwa [𝓖                   , Polynomial.eval₂_eq_eval_map]
        let pb := IntermediateField.adjoin.powerBasis hiz
        have hmpb : minpoly (FractionRing R) pb.gen = minpoly (FractionRing R) z.1 :=
          (minpoly.algHom_eq (FractionRing R)⟮z.1⟯.val (FractionRing R)⟮z.1⟯.val.injective pb.gen).symm
        rcases lift_algHom_to_fbar_equiv (pb.lift r.1 (hmpb.symm ▸ hroot)) with ⟨σ, hσ⟩
        have hσz : σ z.1 = r.1 :=
          (hσ pb.gen).trans (pb.lift_gen r.1 (hmpb.symm ▸ hroot))
        rw [← hσz]; exact map_mem_etaleAlg σ z.2⟩
  let S' : Finset (etaleAlg R) := S ∪ S.biUnion rootsOf
  rcases exists_finset_cover S' with ⟨A, hA, φA, _, hS'A⟩
  let L₀ : IntermediateField (FractionRing R) (ketField R) :=
    IntermediateField.adjoin (FractionRing R)
      ((fun z : etaleAlg R => (⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ : ketField R))
        '' (S' : Set (etaleAlg R)))
  haveI : FiniteDimensional (FractionRing R) L₀ := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    exact (𝓀                               (FractionRing R) x).isIntegral
  haveI : Normal (FractionRing R) L₀ := by
    apply IntermediateField.normal_iff_forall_map_le.mpr
    intro ψ
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨z, hzS', rfl⟩, rfl⟩
    have hz0 : z ∈ S ∨ ∃ w ∈ S, z ∈ rootsOf w := by
      simpa [S', ę               , 𝕀                 ] using hzS'
    have hw : ∃ w ∈ S, 𝒵                z.1 (minpoly (FractionRing R) w.1) = 0 := by
      rcases hz0 with hzS | ⟨w, hwS, hzw⟩
      · exact ⟨z, hzS, minpoly.aeval (FractionRing R) z.1⟩
      · refine ⟨w, hwS, ?_⟩
        rcases 𝓾.mp                hzw with ⟨r, _, hr⟩
        have hiz : IsIntegral (FractionRing R) w.1 := (isSeparable_of_mem_etaleAlg w.2).isIntegral
        have hmr := 𝓑.mp                     r.2
        rw [𝓔                    (𝓺                      (minpoly.ne_zero hiz))] at hmr
        have : r.1 = z.1 := congr_arg Subtype.val hr
        rw [← this, 𝓖                   , Polynomial.eval₂_eq_eval_map]; exact hmr
    rcases hw with ⟨w, hwS, hzw⟩
    let zk : ketField R := ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩
    have hψz : 𝒵                (ψ zk).1 (minpoly (FractionRing R) w.1) = 0 := by
      have h1 : 𝒵                zk (minpoly (FractionRing R) w.1) = 0 :=
        (ketField R).val.injective
          ((𝓦                             (ketField R).val zk _).symm.trans
            (hzw.trans (map_zero (ketField R).val).symm))
      have h2 : 𝒵                (ψ zk) (minpoly (FractionRing R) w.1) = 0 :=
        (𝓦                             ψ zk _).trans
          ((congr_arg ψ h1).trans (map_zero ψ))
      exact (𝓦                             (ketField R).val (ψ zk) _).trans
        ((congr_arg (ketField R).val h2).trans (map_zero (ketField R).val))
    have hiw : IsIntegral (FractionRing R) w.1 := (isSeparable_of_mem_etaleAlg w.2).isIntegral
    have hmemr : (ψ zk).1 ∈
        ((minpoly (FractionRing R) w.1).map (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).roots.toFinset := by
      rw [𝓑                    ,
        𝓔                    (𝓺                      (minpoly.ne_zero hiw))]
      rwa [𝓖                   , Polynomial.eval₂_eq_eval_map] at hψz
    have hmemE : (ψ zk).1 ∈ etaleAlg R := by
      let pb := IntermediateField.adjoin.powerBasis hiw
      have hmpbw : minpoly (FractionRing R) pb.gen = minpoly (FractionRing R) w.1 :=
        (minpoly.algHom_eq (FractionRing R)⟮w.1⟯.val (FractionRing R)⟮w.1⟯.val.injective pb.gen).symm
      rcases lift_algHom_to_fbar_equiv (pb.lift (ψ zk).1 (hmpbw.symm ▸ hψz)) with ⟨σ, hσ⟩
      have hσw : σ w.1 = (ψ zk).1 :=
        (hσ pb.gen).trans (pb.lift_gen (ψ zk).1 (hmpbw.symm ▸ hψz))
      rw [← hσw]; exact map_mem_etaleAlg σ w.2
    let z' : etaleAlg R := ⟨(ψ zk).1, hmemE⟩
    have hmemS' : z' ∈ S' :=
      ė                      _ (𝕀.mpr                 
        ⟨w, hwS, 𝓾.mpr               
          ⟨⟨(ψ zk).1, hmemr⟩, ě                 _ _, Subtype.ext rfl⟩⟩)
    have hgen : (⟨z'.1, IntermediateField.subset_adjoin (FractionRing R) _ z'.2⟩ : ketField R) ∈
        (fun u : etaleAlg R => (⟨u.1, IntermediateField.subset_adjoin (FractionRing R) _ u.2⟩ : ketField R))
          '' (S' : Set (etaleAlg R)) :=
      ⟨z', Ě.mpr              hmemS', rfl⟩
    have heqz : ψ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ =
        (⟨z'.1, IntermediateField.subset_adjoin (FractionRing R) _ z'.2⟩ : ketField R) :=
      Subtype.ext rfl
    rw [heqz]
    exact IntermediateField.subset_adjoin (FractionRing R) _ hgen
  haveI : 𝒶                   (FractionRing R) L₀ := inferInstance
  haveI : IsGalois (FractionRing R) L₀ := {}
  let res : (ketField R ≃ₐ[(FractionRing R)] ketField R) →* (L₀ ≃ₐ[(FractionRing R)] L₀) :=
    AlgEquiv.restrictNormalHom L₀
  have hres_surj : 𝓂                   res :=
    AlgEquiv.restrictNormalHom_surjective (ketField R)
  let χK : (ketField R ≃ₐ[(FractionRing R)] ketField R) →* Multiplicative (ZMod p) :=
    χ.comp galKetEquivAutE.toMonoidHom
  have hker_le : res.ker ≤ χK.ker := by
    intro σ hσ
    apply hkerS (galKetEquivAutE σ)
    intro z hzS
    have hzL : (⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ : ketField R) ∈ L₀ :=
      IntermediateField.subset_adjoin (FractionRing R) _ ⟨z, Ę                     _ hzS, rfl⟩
    have h1 : ((res σ) ⟨⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩, hzL⟩).1 =
        ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ :=
      congr_arg Subtype.val (AlgEquiv.ext_iff.mp hσ ⟨⟨z.1, _⟩, hzL⟩)
    have h2 : ((res σ) ⟨⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩, hzL⟩).1 =
        σ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩ :=
      AlgEquiv.restrictNormal_commutes σ L₀ ⟨⟨z.1, _⟩, hzL⟩
    apply Subtype.ext
    change (σ ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩).1 = z.1
    exact congr_arg Subtype.val (h2.symm.trans h1)
  let χ₀ : (L₀ ≃ₐ[(FractionRing R)] L₀) →* Multiplicative (ZMod p) :=
    (QuotientGroup.lift res.ker χK hker_le).comp
      (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).symm.toMonoidHom
  have hχ₀ : ∀ σ : ketField R ≃ₐ[(FractionRing R)] ketField R, χ₀ (res σ) = χK σ := by
    intro σ
    simp only [χ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hq : (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).symm (res σ) =
        QuotientGroup.mk σ :=
      (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).injective
        ((QuotientGroup.quotientKerEquivOfSurjective res hres_surj).apply_symm_apply (res σ))
    rw [hq]; rfl
  let ζL : L₀ := algebraMap (FractionRing R) L₀ (algebraMap R (FractionRing R) ζ)
  have hζL_eq : (ζL : ketField R).1 = ζF := by
    change algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) (algebraMap R (FractionRing R) ζ) = ζF
    exact (IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)) ζ).symm
  have hL₀_inj : 𝒢                  (fun x : L₀ => x.1.1) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hζLp : ζL ^ p = 1 := hL₀_inj (by
    change (ζL : ketField R).1 ^ p = 1
    rw [hζL_eq]; exact hζF.pow_eq_one)
  have hζL0 : ζL ≠ 0 := fun h => by
    rw [h, zero_pow hpp.ne_zero] at hζLp; exact zero_ne_one hζLp
  have hζL_val : ∀ a b : ZMod p, ζL ^ (a + b).val = ζL ^ a.val * ζL ^ b.val := fun a b =>
    hL₀_inj (by
      change (ζL : ketField R).1 ^ (a + b).val =
        (ζL : ketField R).1 ^ a.val * (ζL : ketField R).1 ^ b.val
      rw [hζL_eq]; exact hζ_val a b)
  rcases exists_lagrange_resolvent hpp (fun g => g.commutes _) hζLp hζL0 hζL_val χ₀
    with ⟨β, w, _, hw0, hβp, hβ_act⟩
  have hw : algebraMap (FractionRing R) L₀ w = β ^ p := hβp.symm
  -- Embed `(FractionRing R) ⊗[R] A.val` into `ketField R` to realize `β` in `(FractionRing R) ⊗[R] A.val`
  rcases conn_cover_frac_field A hA with ⟨LA, _, _, _, _, ⟨eLA⟩⟩
  let jAK : A.val →ₐ[R] ketField R :=
    { toFun := fun a => ⟨(φA a).1, IntermediateField.subset_adjoin (FractionRing R) _ (φA a).2⟩
      map_one' := Subtype.ext (show (φA 1).1 = 1 by rw [map_one]; rfl)
      map_mul' := fun a b => Subtype.ext (show (φA (a * b)).1 = (φA a).1 * (φA b).1 by
        rw [map_mul]; rfl)
      map_zero' := Subtype.ext (show (φA 0).1 = 0 by rw [map_zero]; rfl)
      map_add' := fun a b => Subtype.ext (show (φA (a + b)).1 = (φA a).1 + (φA b).1 by
        rw [map_add]; rfl)
      commutes' := fun r => Subtype.ext
        ((show (φA (algebraMap R A.val r)).1 = algebraMap R (AlgebraicClosure (FractionRing R)) r from
            congr_arg Subtype.val (φA.commutes r)).trans
          (IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R)) r)) }
  let ψA : (FractionRing R) ⊗[R] A.val →ₐ[(FractionRing R)] ketField R :=
    baseChangeTargetEquiv R (FractionRing R) A.val (ketField R) jAK
  have hψA_inj : 𝒢                  ψA := fun x y hxy => by
    let g : LA →+* ketField R := ψA.toRingHom.comp eLA.symm.toRingHom
    exact eLA.injective (g.injective (by
      change ψA (eLA.symm (eLA x)) = ψA (eLA.symm (eLA y))
      simpa only [AlgEquiv.symm_apply_apply] using hxy))
  have hL₀_le : L₀ ≤ (ψA.comp eLA.symm.toAlgHom).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, hzS', rfl⟩
    rcases hS'A hzS' with ⟨a, ha⟩
    refine ⟨eLA (1 ⊗ₜ a), ?_⟩
    have hψa : ψA (1 ⊗ₜ[R] a) = jAK a :=
      AlgHom.congr_fun ((baseChangeTargetEquiv R (FractionRing R) A.val (ketField R)).left_inv jAK) a
    change ψA (eLA.symm (eLA (1 ⊗ₜ[R] a))) = ⟨z.1, IntermediateField.subset_adjoin (FractionRing R) _ z.2⟩
    rw [AlgEquiv.symm_apply_apply, hψa]
    apply Subtype.ext
    change (φA a).1 = z.1
    exact congr_arg Subtype.val ha
  rcases hL₀_le β.2 with ⟨la, hla⟩
  let θ : (FractionRing R) ⊗[R] A.val := eLA.symm la
  have hθp : θ ^ p = algebraMap (FractionRing R) ((FractionRing R) ⊗[R] A.val) w := by
    apply hψA_inj
    rw [map_pow, AlgHom.commutes]
    have hψθ : ψA θ = (β : ketField R) := hla
    rw [hψθ]
    exact congr_arg Subtype.val hw.symm
  haveI : Nontrivial A.val := hA.1
  rcases unramified_pth_power A hpp hw0 ⟨θ, hθp⟩ with ⟨u, t, ht0, hwu⟩
  let αF : (AlgebraicClosure (FractionRing R)) := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) t)⁻¹ * (β : ketField R).1
  have hαFp : αF ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val := by
    have htF : algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) t ≠ 0 :=
      fun h => ht0 ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R))) (by simpa using h))
    have hβFp : (β : ketField R).1 ^ p = algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) w :=
      congr_arg (fun x : L₀ => x.1.1) hw.symm
    rw [show αF ^ p = (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) t)⁻¹ ^ p * (β : ketField R).1 ^ p from
      mul_pow _ _ _, hβFp, hwu, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      inv_pow, mul_comm (algebraMap R (AlgebraicClosure (FractionRing R)) u.val), inv_mul_cancel_left₀ (pow_ne_zero p htF)]
  let α : etaleAlg R := ⟨αF, mem_etaleAlg_of_pow_eq_unit hp u hαFp⟩
  have hα0 : α.1 ≠ 0 := fun h0 => by
    change αF = 0 at h0
    rw [h0, zero_pow hpp.ne_zero] at hαFp
    exact u.ne_zero (hRinj
      (hαFp.symm.trans (map_zero (algebraMap R (AlgebraicClosure (FractionRing R)))).symm))
  refine ⟨u, α, hαFp, hα0, fun τ => ?_⟩
  let σ := galKetEquivAutE.symm τ
  have hτσ : galKetEquivAutE σ = τ := galKetEquivAutE.apply_symm_apply τ
  rw [← hτσ]
  change (σ ⟨α.1, IntermediateField.subset_adjoin (FractionRing R) _ α.2⟩).1 = _
  have hαK : (⟨α.1, IntermediateField.subset_adjoin (FractionRing R) _ α.2⟩ : ketField R) =
      (algebraMap (FractionRing R) (ketField R) t)⁻¹ * (β : ketField R) := by ext; rfl
  have hσβ : σ (β : ketField R) = ((res σ) β : ketField R) :=
    (AlgEquiv.restrictNormal_commutes σ L₀ β).symm
  have hact := congr_arg (fun x : L₀ => x.1.1) (hβ_act (res σ))
  rw [hχ₀ σ] at hact
  simp only [χK, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hτσ] at hact
  rw [hαK, map_mul, map_inv₀, σ.commutes, hσβ]
  simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
  have hact' : ((res σ) β : ketField R).1 =
      ζF ^ (Multiplicative.toAdd (χ τ)).val * (β : ketField R).1 := by
    refine hact.trans ?_
    have hm : (ζL ^ (Multiplicative.toAdd (χ τ)).val * β : L₀).1.1 =
        ((ζL : ketField R).1) ^ (Multiplicative.toAdd (χ τ)).val * (β : ketField R).1 := rfl
    exact hm.trans (by rw [hζL_eq])
  change (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) t)⁻¹ *
    ((res σ) β : ketField R).1 = _
  rw [hact', hτσ]
  exact mul_left_comm _ _ _

lemma kummer_equiv {p : ℕ} [Fact p.Prime] (hp : IsUnit (p : R))
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    Nonempty ((Rˣ ⧸ powSubgroup Rˣ p) ≃
      {χ : AutE R →* Multiplicative (ZMod p) // Continuous χ}) := by
  have hpp : p.Prime := Fact.out
  let ζF : (AlgebraicClosure (FractionRing R)) := algebraMap R (AlgebraicClosure (FractionRing R)) ζ
  have hRinj : 𝒢                  (algebraMap R (AlgebraicClosure (FractionRing R))) := fun a b hab =>
    IsFractionRing.injective R (FractionRing R) ((FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R)))
      (by simpa [← IsScalarTower.algebraMap_apply] using hab))
  have hζF : IsPrimitiveRoot ζF p := hζ.map_of_injective hRinj
  have hord : orderOf ζF = p := hζF.eq_orderOf.symm
  have hζfin : IsOfFinOrder ζF := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hpp.pos, hζF.pow_eq_one⟩
  have hζ_val : ∀ a b : ZMod p, ζF ^ (a + b).val = ζF ^ a.val * ζF ^ b.val := by
    intro a b
    rw [𝔳           , ← pow_add, hζfin.pow_eq_pow_iff_modEq, hord]
    exact Nat.mod_modEq _ _
  have hroot_of_pow : ∀ w : (AlgebraicClosure (FractionRing R)), w ^ p = 1 → ∃! c : ZMod p, w = ζF ^ c.val := by
    intro w hw
    classical
    let S : Finset (AlgebraicClosure (FractionRing R)) := 𝓢.image           (fun c : ZMod p => ζF ^ c.val)
    have hinj : 𝒢                  (fun c : ZMod p => ζF ^ c.val) := by
      intro c₁ c₂ hc
      have hmod : c₁.val ≡ c₂.val [MOD orderOf ζF] := hζfin.pow_eq_pow_iff_modEq.mp hc
      rw [hord] at hmod
      apply Ī                 
      rwa [Nat.ModEq, 𝕙                c₁.val_lt, 𝕙                c₂.val_lt] at hmod
    have hcardS : S.card = p := by
      rw [ġ                              _ hinj, Ġ               , 𝕬        ]
    let poly : (AlgebraicClosure (FractionRing R))[X] := 𝒦            ^ p - 𝒪            1
    have hp0 : poly ≠ 0 := (𝒿                            (1 : (AlgebraicClosure (FractionRing R))) hpp.ne_zero).ne_zero
    have hsub : S ⊆ poly.roots.toFinset := by
      intro x hx
      rcases 𝓾.mp                hx with ⟨c, _, rfl⟩
      rw [𝓑                    , 𝓔                    hp0, 𝔉.def                ]
      simp only [poly, 𝕿                  , 𝖀                  , 𝔭                ,
        𝔮                ]
      rw [← pow_mul, mul_comm c.val p, pow_mul, hζF.pow_eq_one, one_pow, sub_self]
    have hle : poly.roots.toFinset.card ≤ p :=
      (𝖑                         _).trans
        ((𝖋                      poly).trans (𝓇                                (n := p) (r := (1 : (AlgebraicClosure (FractionRing R))))).le)
    have heqS : S = poly.roots.toFinset :=
      Ğ                              hsub (by omega)
    have hwS : w ∈ S := by
      rw [heqS, 𝓑                    , 𝓔                    hp0, 𝔉.def                ]
      simp [poly, hw]
    rcases 𝓾.mp                hwS with ⟨c, _, hwc⟩
    exact ⟨c, hwc.symm, fun c' hc' => hinj (hc'.symm.trans hwc.symm)⟩
  let pickRoot : Rˣ → etaleAlg R := fun u =>
    have hex : ∃ z : (AlgebraicClosure (FractionRing R)), z ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val :=
      IsAlgClosed.exists_pow_nat_eq (algebraMap R (AlgebraicClosure (FractionRing R)) u.val) hpp.pos
    ⟨Classical.choose hex,
      mem_etaleAlg_of_pow_eq_unit hp u (Classical.choose_spec hex)⟩
  have hpick : ∀ u : Rˣ, (pickRoot u).1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val :=
    fun u => Classical.choose_spec
      (IsAlgClosed.exists_pow_nat_eq (algebraMap R (AlgebraicClosure (FractionRing R)) u.val) hpp.pos)
  have hpick0 : ∀ u : Rˣ, (pickRoot u).1 ≠ 0 := fun u h0 => by
    have := hpick u; rw [h0, zero_pow hpp.ne_zero] at this
    exact u.ne_zero (hRinj (by simpa using this.symm))
  let charOf : ∀ (u : Rˣ) (α : etaleAlg R), α.1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val →
      {χ : AutE R →* Multiplicative (ZMod p) // Continuous χ} := fun u α hα =>
    have hα0 : α.1 ≠ 0 := fun h0 => by
      rw [h0, zero_pow hpp.ne_zero] at hα
      exact u.ne_zero (hRinj (by simpa using hα.symm))
    have hpow1 : ∀ τ : AutE R, ((τ α).1 * α.1⁻¹) ^ p = 1 := fun τ => by
      have hαp : α ^ p = algebraMap R (etaleAlg R) u.val := Subtype.ext hα
      rw [mul_pow, inv_pow, ← Subalgebra.coe_pow, ← map_pow, hαp, τ.commutes]
      change algebraMap R (AlgebraicClosure (FractionRing R)) u.val * (α.1 ^ p)⁻¹ = 1
      rw [hα, mul_inv_cancel₀ (hα ▸ pow_ne_zero p hα0)]
    let c : AutE R → ZMod p := fun τ => Classical.choose (hroot_of_pow _ (hpow1 τ))
    have hc : ∀ τ : AutE R, (τ α).1 = ζF ^ (c τ).val * α.1 := fun τ => by
      have := (Classical.choose_spec (hroot_of_pow _ (hpow1 τ))).1
      calc (τ α).1 = (τ α).1 * α.1⁻¹ * α.1 := by rw [inv_mul_cancel_right₀ hα0]
        _ = ζF ^ (c τ).val * α.1 := by rw [this]
    have hc_uniq : ∀ (τ : AutE R) (d : ZMod p), (τ α).1 = ζF ^ d.val * α.1 → c τ = d :=
      fun τ d hd => ((Classical.choose_spec (hroot_of_pow _ (hpow1 τ))).2 d
        (by rw [hd, mul_inv_cancel_right₀ hα0])).symm
    ⟨{ toFun := fun τ => Multiplicative.ofAdd (c τ)
       map_one' := by
         change Multiplicative.ofAdd (c 1) = 1
         rw [hc_uniq 1 0 (by simp)]; rfl
       map_mul' := fun τ₁ τ₂ => by
         change Multiplicative.ofAdd (c (τ₁ * τ₂)) =
           Multiplicative.ofAdd (c τ₁ + c τ₂)
         congr 1
         refine hc_uniq (τ₁ * τ₂) (c τ₁ + c τ₂) ?_
         have h2 : τ₂ α = algebraMap R (etaleAlg R) (ζ ^ (c τ₂).val) * α :=
           Subtype.ext (by simpa [ζF] using hc τ₂)
         change (τ₁ (τ₂ α)).1 = _
         rw [h2, map_mul, τ₁.commutes, Subalgebra.coe_mul, hc τ₁, hζ_val]
         change algebraMap R (AlgebraicClosure (FractionRing R)) (ζ ^ (c τ₂).val) * (ζF ^ (c τ₁).val * α.1) =
           (ζF ^ (c τ₁).val * ζF ^ (c τ₂).val) * α.1
         rw [map_pow]; ring },
     by
       rw [continuous_def]
       intro U _
       rw [isOpen_iff_mem_nhds]
       intro τ hτ
       refine 𝔁                     
         (IsOpen.mem_nhds
           ((iInf_le (fun z : etaleAlg R => TopologicalSpace.induced (fun σ : AutE R => σ z) ⊥) α)
             _ ⟨{τ α}, trivial, rfl⟩) rfl) ?_
       intro σ hσ
       have hσα : σ α = τ α := hσ
       have hcs : c σ = c τ := hc_uniq σ (c τ) (by
         rw [hσα, ← hc τ])
       change Multiplicative.ofAdd (c σ) ∈ U
       rwa [hcs]⟩
  have charOf_indep : ∀ (u : Rˣ) (α₁ α₂ : etaleAlg R)
      (h₁ : α₁.1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val) (h₂ : α₂.1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) u.val),
      charOf u α₁ h₁ = charOf u α₂ h₂ := by
    intro u α₁ α₂ h₁ h₂
    have hα₂0 : α₂.1 ≠ 0 := fun h0 => by
      rw [h0, zero_pow hpp.ne_zero] at h₂; exact u.ne_zero (hRinj (by simpa using h₂.symm))
    have hratio : (α₁.1 * α₂.1⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, h₁, ← h₂, mul_inv_cancel₀ (pow_ne_zero p hα₂0)]
    rcases (hroot_of_pow _ hratio) with ⟨d, hd, _⟩
    have hrel : α₁ = algebraMap R (etaleAlg R) (ζ ^ d.val) * α₂ := Subtype.ext (by
      calc α₁.1 = α₁.1 * α₂.1⁻¹ * α₂.1 := by rw [inv_mul_cancel_right₀ hα₂0]
        _ = _ := by simp [hd, ζF])
    apply Subtype.ext; ext τ
    have hτ2 : (τ α₂).1 = ζF ^ (Multiplicative.toAdd ((charOf u α₂ h₂).1 τ)).val * α₂.1 := by
      have := (Classical.choose_spec (hroot_of_pow ((τ α₂).1 * α₂.1⁻¹) (by
        have hα₂p : α₂ ^ p = algebraMap R (etaleAlg R) u.val := Subtype.ext h₂
        rw [mul_pow, inv_pow, ← Subalgebra.coe_pow, ← map_pow, hα₂p, τ.commutes]
        change algebraMap R (AlgebraicClosure (FractionRing R)) u.val * (α₂.1 ^ p)⁻¹ = 1
        rw [← h₂, mul_inv_cancel₀ (pow_ne_zero p hα₂0)]))).1
      calc (τ α₂).1 = (τ α₂).1 * α₂.1⁻¹ * α₂.1 := by rw [inv_mul_cancel_right₀ hα₂0]
        _ = ζF ^ (Multiplicative.toAdd ((charOf u α₂ h₂).1 τ)).val * α₂.1 :=
            congr_arg (· * α₂.1) this
    have hα₁0 : α₁.1 ≠ 0 := fun h0 => by
      rw [h0, zero_pow hpp.ne_zero] at h₁; exact u.ne_zero (hRinj (by simpa using h₁.symm))
    have hτ1 : (τ α₁).1 * α₁.1⁻¹ = ζF ^ (Multiplicative.toAdd ((charOf u α₂ h₂).1 τ)).val := by
      apply mul_right_cancel₀ hα₁0
      rw [inv_mul_cancel_right₀ hα₁0, hrel, map_mul, τ.commutes, Subalgebra.coe_mul, hτ2]
      simp only [Subalgebra.coe_mul, AlgHom.commutes, map_pow, ζF]; ring
    have hspec1 := (Classical.choose_spec (hroot_of_pow ((τ α₁).1 * α₁.1⁻¹)
      (by rw [hτ1, ← pow_mul, mul_comm _ p, pow_mul, hζF.pow_eq_one, one_pow]))).2
    exact congr_arg Multiplicative.ofAdd (hspec1 _ hτ1).symm
  letI : CommGroup {χ : AutE R →* Multiplicative (ZMod p) // Continuous χ} :=
    { mul := fun a b => ⟨a.1 * b.1, by
        change Continuous (fun x => a.1 x * b.1 x); exact a.2.mul b.2⟩
      one := ⟨1, continuous_const⟩
      inv := fun a => ⟨a.1⁻¹, by change Continuous (fun x => (a.1 x)⁻¹); exact a.2.inv⟩
      mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)
      one_mul := fun a => Subtype.ext (one_mul a.1)
      mul_one := fun a => Subtype.ext (mul_one a.1)
      inv_mul_cancel := fun a => Subtype.ext (inv_mul_cancel a.1)
      mul_comm := fun a b => Subtype.ext (mul_comm a.1 b.1) }
  let kHom : Rˣ →* {χ : AutE R →* Multiplicative (ZMod p) // Continuous χ} :=
      { toFun := fun u => charOf u (pickRoot u) (hpick u)
        map_one' := by
          rw [charOf_indep 1 (pickRoot 1) 1 (hpick 1) (by simp)]
          apply Subtype.ext; ext τ
          have hspec := (Classical.choose_spec (hroot_of_pow ((τ 1).1 * (1 : (AlgebraicClosure (FractionRing R)))⁻¹) (by simp))).2
          exact congr_arg Multiplicative.ofAdd (hspec 0 (by simp)).symm
        map_mul' := fun u₁ u₂ => by
          have h12 : (pickRoot u₁ * pickRoot u₂).1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) (u₁ * u₂).val := by
            simp [Subalgebra.coe_mul, mul_pow, hpick, map_mul]
          rw [charOf_indep (u₁ * u₂) (pickRoot (u₁ * u₂)) _ (hpick _) h12]
          apply Subtype.ext; ext τ
          change (charOf (u₁ * u₂) _ h12).1 τ =
            (charOf u₁ _ (hpick u₁)).1 τ * (charOf u₂ _ (hpick u₂)).1 τ
          set c₁ := Multiplicative.toAdd ((charOf u₁ _ (hpick u₁)).1 τ)
          set c₂ := Multiplicative.toAdd ((charOf u₂ _ (hpick u₂)).1 τ)
          have hrat : ∀ u : Rˣ, ((τ (pickRoot u)).1 * (pickRoot u).1⁻¹) ^ p = 1 := fun u => by
            have h0 : (pickRoot u).1 ≠ 0 := fun h0 => by
              have hpu := hpick u
              rw [h0, zero_pow hpp.ne_zero] at hpu
              exact u.ne_zero (hRinj (by simpa using hpu.symm))
            have hup : pickRoot u ^ p = algebraMap R (etaleAlg R) u.val := Subtype.ext (hpick u)
            rw [mul_pow, inv_pow, ← Subalgebra.coe_pow, ← map_pow, hup, τ.commutes]
            change algebraMap R (AlgebraicClosure (FractionRing R)) u.val * ((pickRoot u).1 ^ p)⁻¹ = 1
            rw [← hpick u, mul_inv_cancel₀ (pow_ne_zero p h0)]
          have hτ1 : (τ (pickRoot u₁)).1 * (pickRoot u₁).1⁻¹ = ζF ^ c₁.val :=
            (Classical.choose_spec (hroot_of_pow _ (hrat u₁))).1
          have hτ2 : (τ (pickRoot u₂)).1 * (pickRoot u₂).1⁻¹ = ζF ^ c₂.val :=
            (Classical.choose_spec (hroot_of_pow _ (hrat u₂))).1
          have hτ12 : (τ (pickRoot u₁ * pickRoot u₂)).1 * (pickRoot u₁ * pickRoot u₂).1⁻¹ =
              ζF ^ (c₁ + c₂).val := by
            rw [hζ_val, ← hτ1, ← hτ2, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, mul_inv_rev]
            ring
          have hspec := (Classical.choose_spec (hroot_of_pow
            ((τ (pickRoot u₁ * pickRoot u₂)).1 * (pickRoot u₁ * pickRoot u₂).1⁻¹)
            (by rw [hτ12, ← pow_mul, mul_comm _ p, pow_mul, hζF.pow_eq_one, one_pow]))).2
          exact (congr_arg Multiplicative.ofAdd (hspec (c₁ + c₂) hτ12).symm).trans
            (by rw [ofAdd_add, ofAdd_toAdd, ofAdd_toAdd]) }
  have hker : ∀ u : Rˣ, (kHom u).1 = 1 ↔ u ∈ powSubgroup Rˣ p := by
    intro u
    constructor
    · intro h1
      let α := pickRoot u
      have hfix : ∀ σ : ketField R ≃ₐ[(FractionRing R)] ketField R,
          σ ⟨α.1, IntermediateField.subset_adjoin (FractionRing R) _ α.2⟩ =
          ⟨α.1, IntermediateField.subset_adjoin (FractionRing R) _ α.2⟩ := by
        intro σ
        let τ := galKetEquivAutE σ
        have hχ0 : Multiplicative.toAdd ((charOf u α (hpick u)).1 τ) = 0 := by
          have h1τ : (charOf u α (hpick u)).1 τ = 1 :=
            congr_arg (fun q : AutE R →* Multiplicative (ZMod p) => q τ) h1
          rw [h1τ, toAdd_one]
        have hratα : ((τ α).1 * α.1⁻¹) ^ p = 1 := by
          have hup : α ^ p = algebraMap R (etaleAlg R) u.val := Subtype.ext (hpick u)
          rw [mul_pow, inv_pow, ← Subalgebra.coe_pow, ← map_pow, hup, τ.commutes]
          change algebraMap R (AlgebraicClosure (FractionRing R)) u.val * (α.1 ^ p)⁻¹ = 1
          rw [← hpick u, mul_inv_cancel₀ (pow_ne_zero p (hpick0 u))]
        have hτ : (τ α).1 * α.1⁻¹ = ζF ^ (0 : ZMod p).val := by
          rw [← hχ0]; exact (Classical.choose_spec (hroot_of_pow _ hratα)).1
        simp only [ħ            , pow_zero] at hτ
        ext
        exact mul_inv_eq_one₀ (hpick0 u) |>.mp hτ
      have hmem_bot : (⟨α.1, IntermediateField.subset_adjoin (FractionRing R) _ α.2⟩ : ketField R) ∈
          (⊥ : IntermediateField (FractionRing R) (ketField R)) := by
        exact (InfiniteGalois.mem_bot_iff_fixed _).mpr hfix
      rcases IntermediateField.mem_bot.mp hmem_bot with ⟨f, hf⟩
      have hfα : algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)) f = α.1 := congr_arg Subtype.val hf
      have hfp : f ^ p = algebraMap R (FractionRing R) u.val :=
        (FaithfulSMul.algebraMap_injective (FractionRing R) (AlgebraicClosure (FractionRing R))) (by
          rw [map_pow, hfα, hpick u, IsScalarTower.algebraMap_apply R (FractionRing R) (AlgebraicClosure (FractionRing R))])
      have hf_int : IsIntegral R f :=
        ⟨𝒦            ^ p - 𝒪            u.val, 𝒿                            _ hpp.ne_zero,
          by simp [Polynomial.eval₂_eq_eval_map, hfp]⟩
      rcases IsIntegrallyClosed.isIntegral_iff.mp hf_int with ⟨r, rfl⟩
      have hrp : r ^ p = u.val :=
        IsFractionRing.injective R (FractionRing R) (by simpa [map_pow] using hfp)
      have hru : IsUnit r := (isUnit_pow_iff hpp.ne_zero).mp (hrp ▸ u.isUnit)
      exact ⟨hru.unit, Units.ext (by simpa using hrp)⟩
    · rintro ⟨v, rfl⟩
      have hvp : (algebraMap R (etaleAlg R) v.val).1 ^ p = algebraMap R (AlgebraicClosure (FractionRing R)) (v ^ p).val := by
        simp [map_pow]
      have hind := charOf_indep (v ^ p) (pickRoot (v ^ p))
        (algebraMap R (etaleAlg R) v.val) (hpick (v ^ p)) hvp
      change (charOf (v ^ p) (pickRoot (v ^ p)) (hpick (v ^ p))).1 = 1
      rw [hind]; ext τ
      have hτ : (τ (algebraMap R (etaleAlg R) v.val)).1 *
          (algebraMap R (etaleAlg R) v.val).1⁻¹ = 1 := by
        rw [τ.commutes]
        exact mul_inv_cancel₀ (fun h => v.ne_zero (hRinj (by simpa using h)))
      have hspec := (Classical.choose_spec (hroot_of_pow
        ((τ (algebraMap R (etaleAlg R) v.val)).1 * (algebraMap R (etaleAlg R) v.val).1⁻¹)
        (by rw [hτ, one_pow]))).2
      exact congr_arg Multiplicative.ofAdd (hspec 0 (by simpa using hτ)).symm
  have hsurj : 𝓂                   kHom := by
    rintro ⟨χ, hχ⟩
    rcases exists_kummer_unit hp hζ χ hχ with ⟨u, α, hαFp, hα0, hτα_all⟩
    refine ⟨u, ?_⟩
    change charOf u (pickRoot u) (hpick u) = ⟨χ, hχ⟩
    rw [charOf_indep u (pickRoot u) α (hpick u) hαFp]
    apply Subtype.ext; ext τ
    have hτα : (τ α).1 = ζF ^ (Multiplicative.toAdd (χ τ)).val * α.1 := hτα_all τ
    have hspec := (Classical.choose_spec (hroot_of_pow ((τ α).1 * α.1⁻¹) (by
      rw [hτα, mul_inv_cancel_right₀ hα0, ← pow_mul, mul_comm _ p, pow_mul,
          hζF.pow_eq_one, one_pow]))).2
    exact congr_arg Multiplicative.ofAdd
      (hspec (Multiplicative.toAdd (χ τ)) (by rw [hτα, mul_inv_cancel_right₀ hα0])).symm
  let eqv := (QuotientGroup.quotientKerEquivOfSurjective kHom hsurj).toEquiv
  have hkeq : kHom.ker = powSubgroup Rˣ p := Subgroup.ext (fun u => Subtype.ext_iff.trans (hker u))
  exact ⟨hkeq ▸ eqv⟩

end EtaleCovers

/-! ### Section 5: Cardinality and non-abelian contradictions; main disproof -/

section FinalDisproof

lemma zmod_space_not_equiv_dual (p : ℕ) [Fact p.Prime] (V : Type u) [AddCommGroup V]
    [Module (ZMod p) V] :
    ¬ Nonempty ((V × ZMod p) ≃ (V →ₗ[ZMod p] ZMod p)) := by
  have hpp : p.Prime := Fact.out
  rintro ⟨eqv⟩
  by_cases hfin : Finite V
  · haveI : Fintype V := 𝓗                V
    have hcardD : 𝓊        (V →ₗ[ZMod p] ZMod p) = 𝓊        V := by
      let eD := (Module.Basis.ofVectorSpace (ZMod p) V).equivFun
      have hd : Module.finrank (ZMod p) (V →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) V :=
        Subspace.dual_finrank_eq
      have heqv := LinearEquiv.ofFinrankEq (V →ₗ[ZMod p] ZMod p) V hd
      exact 𝓨              heqv.toEquiv
    have hcardP : 𝓊        (V × ZMod p) = 𝓊        V * p := by
      rw [Nat.card_prod, Nat.card_zmod]
    have heq := 𝓨              eqv
    rw [hcardP, hcardD] at heq
    have hpos : 0 < 𝓊        V := 𝕡           
    have hp2 : 2 ≤ p := hpp.two_le
    nlinarith
  · rw [not_finite_iff_infinite] at hfin
    let I : Type u := Module.Basis.ofVectorSpaceIndex (ZMod p) V
    let b : Module.Basis I (ZMod p) V := Module.Basis.ofVectorSpace (ZMod p) V
    haveI : Infinite I := by
      by_contra hIfin
      rw [not_infinite_iff_finite] at hIfin
      haveI : Finite V := 𝓬               _ b.equivFun.symm.toEquiv
      exact not_finite V
    let Z : Type u := ULift.{u} (ZMod p)
    have hZcard : Cardinal.mk Z = (p : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fintype, 𝕬        ]; simp
    have hVcard : Cardinal.mk V = Cardinal.mk I := by
      have h1 : Cardinal.mk V = Cardinal.mk (I →₀ ZMod p) :=
        Cardinal.mk_congr b.repr.toEquiv
      have h2 : Cardinal.mk (I →₀ ZMod p) = Cardinal.mk (I →₀ Z) :=
        Cardinal.mk_congr
          { toFun := fun f => f.mapRange ULift.up rfl
            invFun := fun g => g.mapRange ULift.down rfl
            left_inv := fun f => by ext i; rfl
            right_inv := fun g => by ext i; rfl }
      rw [h1, h2]
      apply le_antisymm
      · let emb : (I →₀ Z) → Σ s : Finset I, (s → Z) :=
          fun f => ⟨f.support, fun i => f i.1⟩
        have hemb : 𝒢                  emb := by
          intro f₁ f₂ h
          have hs : f₁.support = f₂.support := congr_arg Sigma.fst h
          ext i
          by_cases hi : i ∈ f₁.support
          · have h2 : HEq (fun j : f₁.support => f₁ j.1) (fun j : f₂.support => f₂ j.1) :=
              (Sigma.mk.inj_iff.mp h).2
            have hfn : ∀ (s₁ s₂ : Finset I) (g₁ : s₁ → Z) (g₂ : s₂ → Z) (he : s₁ = s₂),
                HEq g₁ g₂ → ∀ x (hx : x ∈ s₁), g₁ ⟨x, hx⟩ = g₂ ⟨x, he ▸ hx⟩ := by
              rintro s _ g₁ g₂ rfl hg x hx; cases eq_of_heq hg; rfl
            exact congr_arg ULift.down (hfn f₁.support f₂.support _ _ hs h2 i hi)
          · have hi2 : i ∉ f₂.support := hs ▸ hi
            rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi2]
        calc Cardinal.mk (I →₀ Z)
            ≤ Cardinal.mk (Σ s : Finset I, s → Z) := Cardinal.mk_le_of_injective hemb
          _ = Cardinal.sum (fun s : Finset I => Cardinal.mk (s → Z)) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : Finset I => Cardinal.aleph0.{u}) := by
              refine Cardinal.sum_le_sum _ _ fun s => ?_
              haveI : Finite (s → Z) := inferInstance
              exact Cardinal.lt_aleph0_of_finite (s → Z) |>.le
          _ = Cardinal.mk (Finset I) * Cardinal.aleph0.{u} := by
              rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
          _ = Cardinal.mk I * Cardinal.aleph0.{u} := by rw [Cardinal.mk_finset_of_infinite]
          _ = Cardinal.mk I := Cardinal.mul_eq_left (Cardinal.aleph0_le_mk I)
              (Cardinal.aleph0_le_mk I) Cardinal.aleph0_ne_zero
      · refine Cardinal.mk_le_of_injective (f := fun i : I =>
          Finsupp.single i (ULift.up (1 : ZMod p))) fun i₁ i₂ h => ?_
        by_contra hne
        haveI : Fact (1 < p) := ⟨hpp.one_lt⟩
        have h1 : (Finsupp.single i₁ (ULift.up (1 : ZMod p)) i₁).down =
            (Finsupp.single i₂ (ULift.up (1 : ZMod p)) i₁).down :=
          congr_arg ULift.down (Finsupp.ext_iff.mp h i₁)
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
        exact one_ne_zero h1
    have hPcard : Cardinal.mk (V × Z) = Cardinal.mk I := by
      rw [Cardinal.mk_prod, hVcard, hZcard]
      have hleZ : (p : Cardinal.{u}) ≤ Cardinal.mk I := by
        rw [← hZcard]; exact (Cardinal.lt_aleph0_of_finite Z).le.trans (Cardinal.aleph0_le_mk I)
      have hneZ : (p : Cardinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
      rw [Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk I) hleZ hneZ
    have eDual : (V →ₗ[ZMod p] ZMod p) ≃ (I → Z) :=
      { toFun := fun f i => ULift.up (f (b i))
        invFun := fun g => b.constr (ZMod p) (fun i => (g i).down)
        left_inv := fun f => b.ext fun i => by simp [Module.Basis.constr_basis]
        right_inv := fun g => funext fun i => by
          apply ULift.down_injective; simp [Module.Basis.constr_basis] }
    have eProd : (V × Z) ≃ (V × ZMod p) := Equiv.prodCongr (Equiv.refl V) Equiv.ulift
    have hDcard : Cardinal.mk (I → Z) = (p : Cardinal.{u}) ^ Cardinal.mk I := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.lift_id, hZcard]
    have heqC : Cardinal.mk (V × Z) = Cardinal.mk (I → Z) :=
      Cardinal.mk_congr (eProd.trans (eqv.trans eDual))
    rw [hPcard, hDcard] at heqC
    have hlt : Cardinal.mk I < (p : Cardinal.{u}) ^ Cardinal.mk I :=
      lt_of_lt_of_le (Cardinal.cantor (Cardinal.mk I))
        (Cardinal.power_le_power_right (by exact_mod_cast hpp.two_le))
    exact hlt.ne heqC

lemma irreducible_X_pow_sub_det (K : Type u) [Field K] {n : ℕ} (hn : 0 < n)
    {m : ℕ} (hm : 0 < m) :
    Irreducible (𝒦            ^ m -
      𝒪            (algebraMap (OMA.S_mo_319024.Coordinate K n)
        (FractionRing (OMA.S_mo_319024.Coordinate K n)) (detUnit K n).val)) := by
  let P := Poly K n
  let R := OMA.S_mo_319024.Coordinate K n
  let F := FractionRing R
  let D : P := detPoly K n
  have hDirr : Irreducible D := irreducible_detPoly K hn
  have hDp : Prime D := UniqueFactorizationMonoid.irreducible_iff_prime.mp hDirr
  let I : Ideal P := Ideal.span {D}
  haveI : I.IsPrime := (Ideal.span_singleton_prime hDirr.ne_zero).mpr hDp
  let f : P[X] := 𝒦            ^ m - 𝒪            D
  have hfmon : f.Monic := 𝒿                            D hm.ne'
  have hfirr : Irreducible f := by
    refine 𝕽                                              (P := I) inferInstance ?_ ?_ ?_ ?_ ?_
    · rw [hfmon.leadingCoeff]; intro h1
      exact hDirr.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1))
    · intro k hk
      have hdeg : f.degree = (m : WithBot ℕ) := 𝔔                             hm D
      rw [hdeg] at hk
      have hkm : k < m := WithBot.coe_lt_coe.mp hk
      by_cases hk0 : k = 0
      · subst hk0
        simp only [f, 𝔦                   , 𝓻                     , hm.ne, hm.ne', ↓reduceIte,
          𝔛                      , zero_sub, Ideal.neg_mem_iff]
        exact Ideal.subset_span (Set.mem_singleton D)
      · simp [f, 𝓻                     , 𝖊                 , hkm.ne, hk0]
    · rw [𝔔                             hm D]; exact WithBot.coe_pos.mpr hm
    · intro hmem
      simp only [f, 𝔦                   , 𝓻                     , hm.ne, hm.ne', ↓reduceIte,
        𝔛                      , zero_sub, sq, Ideal.neg_mem_iff] at hmem
      rw [show I * I = Ideal.span {D * D} from Ideal.span_singleton_mul_span_singleton D D] at hmem
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      exact hDirr.not_isUnit (IsUnit.of_mul_eq_one q
        (mul_left_cancel₀ hDirr.ne_zero (by linear_combination -hq)))
    · exact hfmon.isPrimitive
  have hiPF_inj : 𝒢                  (algebraMap P F) := fun a b hab =>
    algebraMap_poly_coord_injective K n (IsFractionRing.injective R F (by
      simpa only [IsScalarTower.algebraMap_apply P R F] using hab))
  haveI : IsFractionRing P F :=
    { map_units := fun ⟨s, hs⟩ =>
        IsUnit.mk0 _ fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp hs (hiPF_inj (h.trans (map_zero _).symm))
      surj := fun x => by
        rcases IsFractionRing.div_surjective (A := R) x with ⟨a, b, hb, rfl⟩
        let sa := IsLocalization.Away.sec D a
        let sb := IsLocalization.Away.sec D (b : R)
        have ha : a * algebraMap P R D ^ sa.2 = algebraMap P R sa.1 := by
          simpa [sa, map_pow] using IsLocalization.Away.sec_spec D a
        have hb' : (b : R) * algebraMap P R D ^ sb.2 = algebraMap P R sb.1 := by
          simpa [sb, map_pow] using IsLocalization.Away.sec_spec D (b : R)
        have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
        have hsb0 : sb.1 ≠ 0 := by
          intro h0; rw [h0, map_zero] at hb'
          exact hb0 ((mul_eq_zero.mp hb').resolve_right (pow_ne_zero _ (detUnit K n).ne_zero))
        refine ⟨⟨sa.1 * D ^ sb.2, ⟨sb.1 * D ^ sa.2,
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (mul_ne_zero hsb0 (pow_ne_zero _ hDirr.ne_zero))⟩⟩, ?_⟩
        rw [IsScalarTower.algebraMap_apply P R F, IsScalarTower.algebraMap_apply P R F]
        have hbF : algebraMap R F (b : R) ≠ 0 :=
          fun h => hb0 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
        rw [map_mul (algebraMap P R), map_pow, ← hb',
          map_mul (algebraMap P R), map_pow, ← ha]
        simp only [map_mul, map_pow]
        calc algebraMap R F a / algebraMap R F (b : R) *
              (algebraMap R F (b : R) * algebraMap R F (algebraMap P R D) ^ sb.2 *
                algebraMap R F (algebraMap P R D) ^ sa.2)
            = algebraMap R F a / algebraMap R F (b : R) * algebraMap R F (b : R) *
                (algebraMap R F (algebraMap P R D) ^ sa.2 *
                  algebraMap R F (algebraMap P R D) ^ sb.2) := by ring
          _ = algebraMap R F a * algebraMap R F (algebraMap P R D) ^ sa.2 *
                algebraMap R F (algebraMap P R D) ^ sb.2 := by rw [div_mul_cancel₀ _ hbF, mul_assoc]
      exists_of_eq := fun h => ⟨1, by
        change (1 : P) * _ = (1 : P) * _
        rw [one_mul, one_mul]; exact hiPF_inj h⟩ }
  have hmap : f.map (algebraMap P F) =
      𝒦            ^ m - 𝒪            (algebraMap R F (detUnit K n).val) := by
    rw [𝔨                 , 𝕴                 , 𝔏               , 𝔐               ,
      IsScalarTower.algebraMap_apply P R F]
    rfl
  rw [← hmap]
  exact (𝕜                                                             (K := F) hfmon).mp hfirr

lemma kummer_contradiction (K : Type u) [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (pt : OMA.S_mo_319024.Coordinate K n →+* Ω)
    (p : ℕ) [Fact p.Prime] (hpK : (p : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hcomp : OMA.S_mo_319024.comparison K n Ω pt) : False := by
  have hpp : p.Prime := Fact.out
  letI : Algebra (OMA.S_mo_319024.Coordinate K n) Ω := pt.toAlgebra
  let R := OMA.S_mo_319024.Coordinate K n
  let GLHat := ProfiniteCompletion.completion
    (GrpCat.of (𝒜                         (Fin n) K))
  rcases hcomp with ⟨Φ⟩
  let Ψ : AutE R ≃ₜ* GLHat := (autEToEtale (R := R) Ω).trans Φ
  let iKR : K →+* R := (algebraMap (Poly K n) R).comp 𝒸             
  have hpR : IsUnit (p : R) := by
    have : (p : R) = iKR (p : K) := by simp [iKR]
    rw [this]; exact (IsUnit.mk0 (p : K) hpK).map iKR
  have hζR : IsPrimitiveRoot (iKR ζ) p := hζ.map_of_injective iKR.injective
  rcases kummer_equiv (R := R) hpR hζR with ⟨eKum⟩
  let eTop : {χ : AutE R →* Multiplicative (ZMod p) // Continuous χ} ≃
      {f : GLHat →* Multiplicative (ZMod p) // Continuous f} :=
    { toFun := fun χ => ⟨χ.1.comp Ψ.symm.toMulEquiv.toMonoidHom, χ.2.comp Ψ.continuous_invFun⟩
      invFun := fun f => ⟨f.1.comp Ψ.toMulEquiv.toMonoidHom, f.2.comp Ψ.continuous_toFun⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun x => congr_arg χ.1 (Ψ.symm_apply_apply x))
      right_inv := fun f => Subtype.ext (MonoidHom.ext fun x => congr_arg f.1 (Ψ.apply_symm_apply x)) }
  let eGL := glHatCharEquiv (K := K) hn p
  -- Identify `V = Additive (Kˣ ⧸ powSubgroup Kˣ p)` as a `ZMod p`-module
  let QK := Kˣ ⧸ powSubgroup Kˣ p
  let V := Additive QK
  have hpow1 : ∀ q : QK, q ^ p = 1 := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨c, rfl⟩
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨c, rfl⟩
  have hpV : ∀ v : V, p • v = 0 := fun v => by
    change Additive.ofMul (Additive.toMul v ^ p) = 0
    rw [hpow1]; rfl
  have hmodV : ∀ (k : ℕ) (v : V), (k % p) • v = k • v := fun k v => by
    conv_rhs => rw [← 𝔢               k p, add_nsmul, mul_comm, mul_nsmul, hpV, zero_add]
  haveI : Fact (1 < p) := ⟨hpp.one_lt⟩
  letI : Module (ZMod p) V :=
    { smul := fun r v => r.val • v
      one_smul := fun v => by
        change (1 : ZMod p).val • v = v
        rw [𝕞            p, one_nsmul]
      mul_smul := fun r s v => by
        change (r * s).val • v = r.val • (s.val • v)
        rw [ĩ           , hmodV, mul_comm, mul_nsmul]
      smul_zero := fun r => nsmul_zero r.val
      smul_add := fun r v₁ v₂ => nsmul_add v₁ v₂ r.val
      add_smul := fun r s v => by
        change (r + s).val • v = r.val • v + s.val • v
        rw [𝔳           , hmodV, add_nsmul]
      zero_smul := fun v => by change (0 : ZMod p).val • v = 0; simp }
  -- `(Kˣ →* Multiplicative (ZMod p)) ≃ (V →ₗ[ZMod p] ZMod p)`
  let eHomDual : (Kˣ →* Multiplicative (ZMod p)) ≃ (V →ₗ[ZMod p] ZMod p) :=
    { toFun := fun φ =>
        let qφ : QK →* Multiplicative (ZMod p) :=
          QuotientGroup.lift (powSubgroup Kˣ p) φ (by
            rintro _ ⟨c, rfl⟩
            change φ (c ^ p) = 1; rw [map_pow]
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul])
        { toFun := fun v => Multiplicative.toAdd (qφ (Additive.toMul v))
          map_add' := fun v₁ v₂ => by
            change Multiplicative.toAdd (qφ (Additive.toMul v₁ * Additive.toMul v₂)) = _
            rw [map_mul, toAdd_mul]
          map_smul' := fun r v => by
            simp only [RingHom.id_apply, smul_eq_mul]
            change Multiplicative.toAdd (qφ (Additive.toMul v ^ r.val)) =
              r * Multiplicative.toAdd (qφ (Additive.toMul v))
            rw [map_pow, toAdd_pow, nsmul_eq_mul, 𝔇                    ] }
      invFun := fun l =>
        { toFun := fun c =>
            Multiplicative.ofAdd (l (Additive.ofMul (QuotientGroup.mk c)))
          map_one' := by
            change Multiplicative.ofAdd (l 0) = 1
            rw [map_zero]; rfl
          map_mul' := fun c₁ c₂ => by
            rw [QuotientGroup.mk_mul, ofMul_mul, map_add, ofAdd_add] }
      left_inv := fun φ => by ext c; rfl
      right_inv := fun l => by
        ext v
        rcases QuotientGroup.mk_surjective (Additive.toMul v) with ⟨c, hc⟩
        have hv : v = Additive.ofMul (QuotientGroup.mk c) := Additive.toMul.injective hc.symm
        rw [hv]; rfl }
  -- `(Rˣ ⧸ powSubgroup Rˣ p) ≃ V × ZMod p` via `coordUnitsEquiv`
  let eu := coordUnitsEquiv K n hn
  let eZ : (Multiplicative ℤ ⧸ powSubgroup (Multiplicative ℤ) p) ≃ ZMod p := by
    let toZ : Multiplicative ℤ →* Multiplicative (ZMod p) :=
      { toFun := fun k => Multiplicative.ofAdd ((Multiplicative.toAdd k : ℤ) : ZMod p)
        map_one' := by simp [toAdd_one]
        map_mul' := fun a b => by simp [toAdd_mul, Int.cast_add, ofAdd_add] }
    have hsurj : 𝓂                   toZ := fun c =>
      ⟨Multiplicative.ofAdd (c.toAdd.val : ℤ), by
        simp [toZ, 𝔇                    ]⟩
    have hker : toZ.ker = powSubgroup (Multiplicative ℤ) p := by
      ext k
      simp only [MonoidHom.mem_ker, toZ, MonoidHom.coe_mk, OneHom.coe_mk]
      change Multiplicative.ofAdd ((Multiplicative.toAdd k : ℤ) : ZMod p) =
        Multiplicative.ofAdd 0 ↔ ∃ y : Multiplicative ℤ, y ^ p = k
      rw [Equiv.apply_eq_iff_eq, ĭ                                ]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨Multiplicative.ofAdd m, Multiplicative.toAdd.injective ?_⟩
        rw [toAdd_pow, toAdd_ofAdd, hm, nsmul_eq_mul, mul_comm]
      · rintro ⟨y, rfl⟩
        exact ⟨Multiplicative.toAdd y, by rw [toAdd_pow, nsmul_eq_mul]⟩
    let eq1 : (Multiplicative ℤ ⧸ powSubgroup (Multiplicative ℤ) p) ≃
        Multiplicative (ZMod p) :=
      hker ▸ (QuotientGroup.quotientKerEquivOfSurjective toZ hsurj).toEquiv
    exact eq1.trans Multiplicative.toAdd
  let eRQ : (Rˣ ⧸ powSubgroup Rˣ p) ≃ (V × ZMod p) := by
    let proj : Kˣ × Multiplicative ℤ →*
        QK × (Multiplicative ℤ ⧸ powSubgroup (Multiplicative ℤ) p) :=
      MonoidHom.prod ((QuotientGroup.mk' _).comp (MonoidHom.fst _ _))
        ((QuotientGroup.mk' _).comp (MonoidHom.snd _ _))
    let f : Rˣ →* QK × (Multiplicative ℤ ⧸ powSubgroup (Multiplicative ℤ) p) :=
      proj.comp eu.symm.toMonoidHom
    have hf_surj : 𝓂                   f := by
      rintro ⟨q₁, q₂⟩
      rcases QuotientGroup.mk_surjective q₁ with ⟨c, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨k, rfl⟩
      exact ⟨eu (c, k), by simp [f, proj]⟩
    have hf_ker : f.ker = powSubgroup Rˣ p := by
      ext u
      simp only [MonoidHom.mem_ker, f, proj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MonoidHom.prod_apply, Prod.ext_iff, Prod.fst_one, Prod.snd_one, QuotientGroup.eq_one_iff]
      constructor
      · intro hmem
        rcases (QuotientGroup.eq_one_iff _).mp hmem.1 with ⟨c, hc⟩
        rcases (QuotientGroup.eq_one_iff _).mp hmem.2 with ⟨k, hk⟩
        refine ⟨eu (c, k), ?_⟩
        apply eu.symm.injective
        rw [← map_pow, eu.symm_apply_apply]; exact Prod.ext hc hk
      · rintro ⟨v, rfl⟩
        rw [map_pow]
        exact ⟨(QuotientGroup.eq_one_iff _).mpr ⟨(eu.symm v).1, rfl⟩,
          (QuotientGroup.eq_one_iff _).mpr ⟨(eu.symm v).2, rfl⟩⟩
    let eq1 : (Rˣ ⧸ powSubgroup Rˣ p) ≃
        QK × (Multiplicative ℤ ⧸ powSubgroup (Multiplicative ℤ) p) :=
      hf_ker ▸ (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    exact eq1.trans (Equiv.prodCongr Additive.ofMul eZ)
  exact zmod_space_not_equiv_dual p V
    ⟨eRQ.symm.trans (eKum.trans (eTop.trans (eGL.trans eHomDual)))⟩

private lemma finrank_dvd_of_le {F₀ E₀ : Type u} [Field F₀] [Field E₀] [Algebra F₀ E₀]
    {K₁ K₂ : IntermediateField F₀ E₀} [FiniteDimensional F₀ K₂] (hle : K₁ ≤ K₂) :
    Module.finrank F₀ K₁ ∣ Module.finrank F₀ K₂ := by
  let f : K₁ →ₐ[F₀] K₂ := IntermediateField.inclusion hle
  letI : Algebra K₁ K₂ := f.toRingHom.toAlgebra
  letI : SMul K₁ K₂ := Ă             
  have : IsScalarTower F₀ K₁ K₂ := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact ⟨Module.finrank K₁ K₂, (Module.finrank_mul_finrank F₀ K₁ K₂).symm⟩

private lemma powerBasis_lift_twist (F₀ K₁ K₂ E₁ : Type u) [Field F₀] [Field K₁] [Field K₂]
    [Field E₁] [Algebra F₀ K₁] [Algebra F₀ K₂] [Algebra F₀ E₁] [Algebra K₁ K₂]
    [IsScalarTower F₀ K₁ K₂] (j : K₁ →ₐ[F₀] E₁) (pb : PowerBasis K₁ K₂) (y : E₁)
    (hy : Polynomial.eval₂ j.toRingHom y (minpoly K₁ pb.gen) = 0) :
    ∃ φ : K₂ →ₐ[F₀] E₁, φ pb.gen = y ∧ ∀ x : K₁, φ (algebraMap K₁ K₂ x) = j x := by
  letI : Algebra K₁ E₁ := j.toRingHom.toAlgebra
  let ψ : K₂ →ₐ[K₁] E₁ := pb.lift y hy
  refine ⟨{ toRingHom := ψ.toRingHom
            commutes' := fun f =>
              (congr_arg ψ (IsScalarTower.algebraMap_apply F₀ K₁ K₂ f)).trans
                ((ψ.commutes (algebraMap F₀ K₁ f)).trans (j.commutes f)) },
          pb.lift_gen y hy, ψ.commutes⟩

private lemma exists_noncomm_galKet_of_char2 {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (h2R : (2 : R) = 0) (h3R : IsUnit (3 : R)) (hR_noroot : ∀ r : R, r ^ 2 + r + 1 ≠ 0)
    (u₀ : Rˣ)
    (hcF_irr_in : Irreducible
      (𝒦            ^ 3 - 𝒪            (algebraMap R (FractionRing R) u₀.val)))
    (hcomm : ∀ σ₁ σ₂ : ketField R ≃ₐ[FractionRing R] ketField R, σ₁ * σ₂ = σ₂ * σ₁) :
    False := by
  let F := FractionRing R
  let Fbar := AlgebraicClosure F
  -- Choose `ω ∈ Fbar` with `ω² + ω + 1 = 0` and `α ∈ Fbar` with `α³ = det X`.
  have h2Fbar : (2 : Fbar) = 0 := by
    rw [← map_ofNat (algebraMap R Fbar) 2, h2R, map_zero]
  have hqdeg : (𝒦            ^ 2 + 𝒦            + (1 : Fbar[X])).degree ≠ 0 := by
    have hd : (𝒦            ^ 2 + (𝒦            + (1 : Fbar[X]))).natDegree = 2 := by
      compute_degree!
    rw [add_assoc, 𝖈                              (fun h => by simp [h] at hd), hd]
    norm_num
  rcases IsAlgClosed.exists_root _ hqdeg with ⟨ω, hωroot⟩
  have hωeq : ω ^ 2 + ω + 1 = 0 := by simpa [𝔉.def                ] using hωroot
  have hωE : ω ∈ etaleAlg R := mem_etaleAlg_of_quad_char2 h2R hωeq
  have hω3 : ω ^ 3 = 1 := by
    have : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    exact sub_eq_zero.mp (by rw [this, hωeq, mul_zero])
  have hω1 : ω ≠ 1 := by
    rintro rfl
    have : (2 : Fbar) + 1 = 0 := by linear_combination hωeq
    rw [h2Fbar, zero_add] at this; exact one_ne_zero this
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω3
  rcases IsAlgClosed.exists_pow_nat_eq (algebraMap R Fbar u₀.val)
    (by norm_num : 0 < 3) with ⟨α, hα⟩
  have hαE : α ∈ etaleAlg R := mem_etaleAlg_of_pow_eq_unit h3R u₀ hα
  have hα0 : α ≠ 0 := by
    rintro rfl; simp only [zero_pow (by norm_num : 3 ≠ 0)] at hα
    have hRinj : 𝒢                  (algebraMap R Fbar) := fun a b hab =>
      IsFractionRing.injective R F ((FaithfulSMul.algebraMap_injective F Fbar)
        (by simpa [← IsScalarTower.algebraMap_apply] using hab))
    exact u₀.ne_zero (hRinj (by simpa using hα.symm))
  -- `qF = X² + X + 1` is irreducible over `F`.
  let qF : F[X] := 𝒦            ^ 2 + 𝒦            + 1
  have hqF_mon : qF.Monic := by
    rw [show qF = 𝒦            ^ 2 + (𝒦            + (1 : F[X])) by simp [qF, add_assoc]]
    apply 𝓣                            (𝓹                      2); compute_degree!
  have hqF_deg : qF.natDegree = 2 := by
    rw [show qF = 𝒦            ^ 2 + (𝒦            + (1 : F[X])) by simp [qF, add_assoc]]
    compute_degree!
  have hqF_noroot : ∀ x : F, x ^ 2 + x + 1 ≠ 0 := by
    intro x hx
    have hint : IsIntegral R x :=
      ⟨𝒦            ^ 2 + 𝒦            + 1, by
        rw [add_assoc]
        apply 𝓣                            (𝓹                      2); compute_degree!,
        by simpa [Polynomial.eval₂_eq_eval_map] using hx⟩
    rcases IsIntegrallyClosed.isIntegral_iff.mp hint with ⟨r, rfl⟩
    have hr : r ^ 2 + r + 1 = 0 :=
      IsFractionRing.injective R F (by simpa [map_add, map_pow] using hx)
    exact hR_noroot r hr
  have hqF_irr : Irreducible qF := by
    refine ⟨fun hu => by have := 𝔂                                      hu; omega, ?_⟩
    intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; simp [hab] at hqF_deg
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; simp [hab] at hqF_deg
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← 𝓵                        ha0 hb0, ← hab, hqF_deg]
    by_cases ha : a.natDegree = 0
    · exact Or.inl (𝔣.mpr                     ⟨a.coeff 0,
        by have := 𝒹                                    ha; exact
          IsUnit.mk0 _ (fun h => ha0 (by rw [this, h, map_zero])),
        (𝒹                                    ha).symm⟩)
    · by_cases hb : b.natDegree = 0
      · exact Or.inr (𝔣.mpr                     ⟨b.coeff 0,
          by have := 𝒹                                    hb; exact
            IsUnit.mk0 _ (fun h => hb0 (by rw [this, h, map_zero])),
          (𝒹                                    hb).symm⟩)
      · have ha1 : a.natDegree = 1 := by omega
        exfalso
        let x : F := -a.coeff 0 * (a.coeff 1)⁻¹
        have hc1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact 𝕻.mpr                               ha0
        have hax : 𝒲               x a = 0 := by
          rw [𝖄                                         ha1.le]
          simp only [𝖂                  , 𝔅                  , 𝔮                ,
            𝔭                , x]
          rw [← mul_assoc, mul_neg, mul_comm (a.coeff 1), neg_mul,
              mul_inv_cancel_right₀ hc1, neg_add_cancel]
        have hqx : 𝒲               x qF = 0 := by rw [hab, 𝔅                  , hax, zero_mul]
        exact hqF_noroot x (by simpa [qF] using hqx)
  -- Degree of `F(ω)` is `2`, degree of `F(α)` is `3`, so `X³ - det X` is irreducible over `F(ω)`.
  let Lω : IntermediateField F Fbar := F⟮ω⟯
  let Lα : IntermediateField F Fbar := F⟮α⟯
  have hω_ev : 𝒵                ω qF = 0 := by simpa [qF] using hωeq
  have hω_int : IsIntegral F ω := ⟨qF, hqF_mon, hω_ev⟩
  have hminω : minpoly F ω = qF :=
    (minpoly.eq_of_irreducible_of_monic hqF_irr hω_ev hqF_mon).symm
  have hdegω : Module.finrank F Lω = 2 := by
    rw [IntermediateField.adjoin.finrank hω_int, hminω, hqF_deg]
  let cF : F[X] := 𝒦            ^ 3 - 𝒪            (algebraMap R F u₀.val)
  have hcF_irr : Irreducible cF := hcF_irr_in
  have hcF_mon : cF.Monic := 𝒿                            _ (by norm_num)
  have hα_ev : 𝒵                α cF = 0 := by
    simp only [cF, map_sub, map_pow, 𝓏                 , 𝔈                 ,
      ← IsScalarTower.algebraMap_apply, hα, sub_self]
  have hα_int : IsIntegral F α := ⟨cF, hcF_mon, hα_ev⟩
  have hminα : minpoly F α = cF :=
    (minpoly.eq_of_irreducible_of_monic hcF_irr hα_ev hcF_mon).symm
  have hdegα : Module.finrank F Lα = 3 := by
    rw [IntermediateField.adjoin.finrank hα_int, hminα,
      𝓇                               ]
  haveI : FiniteDimensional F Lω := IntermediateField.adjoin.finiteDimensional hω_int
  haveI : FiniteDimensional F Lα := IntermediateField.adjoin.finiteDimensional hα_int
  let Lωα : IntermediateField Lω Fbar := Lω⟮α⟯
  have hα_int' : IsIntegral Lω α := IsIntegral.tower_top hα_int
  haveI : FiniteDimensional Lω Lωα := IntermediateField.adjoin.finiteDimensional hα_int'
  have hdeg_le : Module.finrank Lω Lωα ≤ 3 := by
    rw [IntermediateField.adjoin.finrank hα_int']
    have hdvd : minpoly Lω α ∣ cF.map (algebraMap F Lω) :=
      minpoly.dvd Lω α (by rw [𝓌                              ]; exact hα_ev)
    exact (𝕱                              hdvd
      ((hcF_mon.map (algebraMap F Lω)).ne_zero)).trans
      (by rw [𝔚                       ,
        𝓇                               ])
  have hdeg_eq : Module.finrank Lω Lωα = 3 := by
    let Ltop : IntermediateField F Fbar := Lωα.restrictScalars F
    have hmul : 2 * Module.finrank Lω Lωα = Module.finrank F Ltop := by
      rw [← hdegω]; exact Module.finrank_mul_finrank F Lω Lωα
    haveI : FiniteDimensional F Ltop := FiniteDimensional.trans F Lω Lωα
    have hLα_le : Lα ≤ Ltop := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self Lω α
    have h3dvd : 3 ∣ Module.finrank F Ltop := by
      rw [← hdegα]; exact finrank_dvd_of_le hLα_le
    rw [← hmul] at h3dvd
    have : 3 ∣ Module.finrank Lω Lωα :=
      (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h3dvd)
    have hpos : 0 < Module.finrank Lω Lωα := Module.finrank_pos
    have := 𝔬             hpos this
    omega
  have hminLω : minpoly Lω α = cF.map (algebraMap F Lω) := by
    have hdvd : minpoly Lω α ∣ cF.map (algebraMap F Lω) :=
      minpoly.dvd Lω α (by rw [𝓌                              ]; exact hα_ev)
    have hdegm : (minpoly Lω α).natDegree = (cF.map (algebraMap F Lω)).natDegree := by
      rw [← IntermediateField.adjoin.finrank hα_int', hdeg_eq, 𝔚                       ,
        𝓇                               ]
    exact (𝖃                                             (minpoly.monic hα_int')
      (hcF_mon.map _) hdvd hdegm.symm.le).symm
  -- Helper: turn any `σF : Fbar ≃ₐ[F] Fbar` into an element of `Gal(ketField R / F)`.
  let restrictKet : (Fbar ≃ₐ[F] Fbar) → (ketField R ≃ₐ[F] ketField R) := fun σF =>
    (galKetEquivAutE (R := R)).symm
      { toFun := fun z => ⟨σF z.1, map_mem_etaleAlg σF z.2⟩
        invFun := fun z => ⟨σF.symm z.1, map_mem_etaleAlg σF.symm z.2⟩
        left_inv := fun z => by ext; simp
        right_inv := fun z => by ext; simp
        map_mul' := fun z₁ z₂ => by ext; exact σF.map_mul z₁.1 z₂.1
        map_add' := fun z₁ z₂ => by ext; exact σF.map_add z₁.1 z₂.1
        commutes' := fun r => by
          ext; change σF (algebraMap R Fbar r) = algebraMap R Fbar r
          rw [IsScalarTower.algebraMap_apply R F Fbar, σF.commutes] }
  have hrest : ∀ (σF : Fbar ≃ₐ[F] Fbar) (z : Fbar) (hz : z ∈ etaleAlg R),
      (restrictKet σF ⟨z, IntermediateField.subset_adjoin F _ hz⟩).1 = σF z := by
    intro σF z hz
    exact congr_arg (fun ρ : AutE R => (ρ ⟨z, hz⟩).1)
      ((galKetEquivAutE (R := R)).apply_symm_apply _)
  -- Build `τF : Fbar ≃ₐ[F] Fbar` fixing `ω` and sending `α ↦ ω * α`.
  let pbα := IntermediateField.adjoin.powerBasis hα_int'
  have hωα_ev : 𝒵                (ω * α) (minpoly Lω α) = 0 := by
    rw [hminLω, 𝓌                              ]
    simp only [cF, map_sub, map_pow, 𝓏                 , 𝔈                 , mul_pow, hω3,
      one_mul, ← IsScalarTower.algebraMap_apply, hα, sub_self]
  have hmpbα : minpoly Lω pbα.gen = minpoly Lω α :=
    (minpoly.algHom_eq Lωα.val Lωα.val.injective pbα.gen).symm
  let φτ : Lωα →ₐ[Lω] Fbar := pbα.lift (ω * α) (hmpbα.symm ▸ hωα_ev)
  let φτF : (Lωα.restrictScalars F) →ₐ[F] Fbar :=
    { toRingHom := φτ.toRingHom
      commutes' := fun f =>
        (φτ.commutes (algebraMap F Lω f)).trans
          (IsScalarTower.algebraMap_apply F Lω Fbar f).symm }
  rcases lift_algHom_to_fbar_equiv φτF with ⟨τF, hτF⟩
  have hτω : τF ω = ω := by
    have hmem : ω ∈ Lωα.restrictScalars F :=
      (algebraMap Lω Lωα ⟨ω, IntermediateField.mem_adjoin_simple_self F ω⟩).2
    have := hτF ⟨ω, hmem⟩
    change τF ω = φτ (algebraMap Lω Lωα ⟨ω, IntermediateField.mem_adjoin_simple_self F ω⟩)
      at this
    rw [this, φτ.commutes]; rfl
  have hτα : τF α = ω * α := by
    have hmem : α ∈ Lωα.restrictScalars F := IntermediateField.mem_adjoin_simple_self Lω α
    exact (hτF ⟨α, hmem⟩).trans (pbα.lift_gen (ω * α) (hmpbα.symm ▸ hωα_ev))
  -- Build `σF : Fbar ≃ₐ[F] Fbar` sending `ω ↦ ω²` and `α ↦ α`.
  have hω2_ev : 𝒵                (ω ^ 2) (minpoly F ω) = 0 := by
    rw [hminω]
    simp only [qF, map_add, map_pow, map_one, 𝓏                 ]
    calc (ω ^ 2) ^ 2 + ω ^ 2 + 1 = ω ^ 3 * ω + ω ^ 2 + 1 := by ring
      _ = ω ^ 2 + ω + 1 := by rw [hω3]; ring
      _ = 0 := hωeq
  let pbω := IntermediateField.adjoin.powerBasis hω_int
  have hω2L : ω ^ 2 ∈ Lω := pow_mem (IntermediateField.mem_adjoin_simple_self F ω) 2
  have hω2L_ev : 𝒵                (⟨ω ^ 2, hω2L⟩ : Lω) (minpoly F pbω.gen) = 0 := by
    have hmpbω : minpoly F pbω.gen = minpoly F ω :=
      (minpoly.algHom_eq Lω.val Lω.val.injective pbω.gen).symm
    apply Lω.val.injective
    rw [map_zero, hmpbω, hminω]
    simp only [qF, map_add, map_pow, map_one, 𝓏                 ]
    change (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0
    calc (ω ^ 2) ^ 2 + ω ^ 2 + 1 = ω ^ 3 * ω + ω ^ 2 + 1 := by ring
      _ = ω ^ 2 + ω + 1 := by rw [hω3]; ring
      _ = 0 := hωeq
  let s₀ : Lω ≃ₐ[F] Lω := by
    let f₀ : Lω →ₐ[F] Lω := pbω.lift ⟨ω ^ 2, hω2L⟩ hω2L_ev
    have hf₀_inj : 𝒢                  f₀.toLinearMap := f₀.injective
    exact AlgEquiv.ofBijective f₀
      ⟨f₀.injective, LinearMap.injective_iff_surjective.mp hf₀_inj⟩
  have hs₀ω : (s₀ ⟨ω, IntermediateField.mem_adjoin_simple_self F ω⟩).1 = ω ^ 2 :=
    congr_arg Subtype.val (pbω.lift_gen (⟨ω ^ 2, hω2L⟩ : Lω) hω2L_ev)
  let jLω : Lω →ₐ[F] Fbar := Lω.val.comp s₀.toAlgHom
  have hα_s : Polynomial.eval₂ jLω.toRingHom α (minpoly Lω pbα.gen) = 0 := by
    rw [hmpbα, hminLω, Polynomial.eval₂_map]
    have hcomp : jLω.toRingHom.comp (algebraMap F Lω) = algebraMap F Fbar :=
      RingHom.ext jLω.commutes
    rw [hcomp, ← 𝓖                   ]; exact hα_ev
  rcases powerBasis_lift_twist F Lω Lωα Fbar jLω pbα α hα_s with ⟨φσ0, hφσ_gen, hφσ_comm⟩
  let φσF : (Lωα.restrictScalars F) →ₐ[F] Fbar := φσ0
  rcases lift_algHom_to_fbar_equiv φσF with ⟨σF, hσF⟩
  have hσω : σF ω = ω ^ 2 := by
    have hmem : ω ∈ Lωα.restrictScalars F :=
      (algebraMap Lω Lωα ⟨ω, IntermediateField.mem_adjoin_simple_self F ω⟩).2
    exact (hσF ⟨ω, hmem⟩).trans
      ((hφσ_comm ⟨ω, IntermediateField.mem_adjoin_simple_self F ω⟩).trans hs₀ω)
  have hσα : σF α = α := by
    have hmem : α ∈ Lωα.restrictScalars F := IntermediateField.mem_adjoin_simple_self Lω α
    exact (hσF ⟨α, hmem⟩).trans hφσ_gen
  -- Compare `(σ * τ)(α) = ω² α` and `(τ * σ)(α) = ω α`.
  let σK := restrictKet σF
  let τK := restrictKet τF
  have hαK : α ∈ ketField R := IntermediateField.subset_adjoin F _ hαE
  have hωαE : ω * α ∈ etaleAlg R := mul_mem hωE hαE
  have hlhs : ((σK * τK) ⟨α, hαK⟩).1 = ω ^ 2 * α := by
    change (σK (τK ⟨α, hαK⟩)).1 = _
    have h1 : τK ⟨α, hαK⟩ = ⟨ω * α, IntermediateField.subset_adjoin F _ hωαE⟩ :=
      Subtype.ext ((hrest τF α hαE).trans hτα)
    rw [h1, hrest σF (ω * α) hωαE, map_mul, hσω, hσα]
  have hrhs : ((τK * σK) ⟨α, hαK⟩).1 = ω * α := by
    change (τK (σK ⟨α, hαK⟩)).1 = _
    have h1 : σK ⟨α, hαK⟩ = ⟨α, hαK⟩ := Subtype.ext ((hrest σF α hαE).trans hσα)
    rw [h1, hrest τF α hαE, hτα]
  have heq : ω ^ 2 * α = ω * α := by rw [← hlhs, hcomm σK τK, hrhs]
  have hω21 : ω * ω = ω * 1 := by simpa [sq] using mul_right_cancel₀ hα0 heq
  exact hω1 (mul_left_cancel₀ hω0 hω21)

theorem not_comparison (K : Type u) [Field K] {n : ℕ} (hn : 0 < n)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (pt : OMA.S_mo_319024.Coordinate K n →+* Ω) :
    ¬ OMA.S_mo_319024.comparison K n Ω pt := by
  intro hcomp
  let R := OMA.S_mo_319024.Coordinate K n
  let F := FractionRing R
  let Fbar := AlgebraicClosure F
  let GLHat := ProfiniteCompletion.completion
    (GrpCat.of (𝒜                         (Fin n) K))
  let iKR : K →+* R := (algebraMap (Poly K n) R).comp 𝒸             
  by_cases hfin : Finite K
  · -- Case 1: `K` finite — `GLHat` is finite, whereas `AutE R` has arbitrarily large finite orbits.
    letI : Algebra R Ω := pt.toAlgebra
    rcases hcomp with ⟨Φ⟩
    haveI : Finite GLHat := finite_glHat_of_finite
    let Ψ : (ketField R ≃ₐ[F] ketField R) ≃* GLHat :=
      galKetEquivAutE.trans ((autEToEtale (R := R) Ω).toMulEquiv.trans Φ.toMulEquiv)
    haveI : Finite (ketField R ≃ₐ[F] ketField R) := 𝓬               GLHat Ψ.symm.toEquiv
    have hexp : ∃ p : ℕ, p.Prime ∧ (p : K) ≠ 0 := by
      by_cases h2 : (2 : K) ≠ 0
      · exact ⟨2, 𝕟            , h2⟩
      · push Not at h2
        refine ⟨3, 𝕚              , ?_⟩
        rw [show ((3 : ℕ) : K) = (2 : K) + 1 by norm_num, h2, zero_add]
        exact one_ne_zero
    rcases hexp with ⟨p, hpp, hpK⟩
    let M : ℕ := 𝓊        (ketField R ≃ₐ[F] ketField R)
    let m : ℕ := p ^ (M + 1)
    have hm_gt : M < m :=
      lt_of_lt_of_le (Nat.lt_succ_self M) (𝕠            (Nat.lt_pow_self hpp.one_lt))
    have hm_pos : 0 < m := pow_pos hpp.pos _
    have hmK : (m : K) ≠ 0 := by
      simpa [m] using pow_ne_zero (M + 1) hpK
    have hmR : IsUnit (m : R) := by
      have : (m : R) = iKR (m : K) := by simp [iKR]
      rw [this]; exact (IsUnit.mk0 (m : K) hmK).map iKR
    have hmF : (m : F) ≠ 0 := by
      intro h0
      have : IsUnit (algebraMap R F (m : R)) := hmR.map (algebraMap R F)
      rw [map_natCast, h0] at this
      exact not_isUnit_zero this
    rcases IsAlgClosed.exists_pow_nat_eq (algebraMap R Fbar (detUnit K n).val) hm_pos with
      ⟨α, hα⟩
    have hαK : α ∈ ketField R :=
      IntermediateField.subset_adjoin F _ (mem_etaleAlg_of_pow_eq_unit hmR (detUnit K n) hα)
    let αK : ketField R := ⟨α, hαK⟩
    let g : F[X] := 𝒦            ^ m - 𝒪            (algebraMap R F (detUnit K n).val)
    have hg_irr : Irreducible g := irreducible_X_pow_sub_det K hn hm_pos
    have hg_mon : g.Monic := 𝒿                            _ hm_pos.ne'
    have hg_ev : 𝒵                αK g = 0 := by
      apply (ketField R).val.injective
      rw [map_zero]
      simp only [g, map_sub, map_pow, 𝓏                 , 𝔈                 ]
      change α ^ m - algebraMap F Fbar (algebraMap R F (detUnit K n).val) = 0
      rw [← IsScalarTower.algebraMap_apply, hα, sub_self]
    have hmin : minpoly F αK = g :=
      (minpoly.eq_of_irreducible_of_monic hg_irr hg_ev hg_mon).symm
    let L : IntermediateField F (ketField R) := F⟮αK⟯
    have hfinL : Module.finrank F L = m := by
      rw [IntermediateField.adjoin.finrank ⟨g, hg_mon, hg_ev⟩, hmin,
        𝓇                               ]
    haveI : FiniteDimensional F L :=
      IntermediateField.adjoin.finiteDimensional ⟨g, hg_mon, hg_ev⟩
    haveI : 𝒶                   F L := inferInstance
    have hcardEmb : 𝓊        (L →ₐ[F] ketField R) = m := by
      have hsp : ((minpoly F αK).map (algebraMap F (ketField R))).Splits :=
        Normal.splits inferInstance αK
      let pb := IntermediateField.adjoin.powerBasis (⟨g, hg_mon, hg_ev⟩ : IsIntegral F αK)
      have hsep : IsSeparable F pb.gen := 𝓀                               F pb.gen
      have hsp' : ((minpoly F pb.gen).map (algebraMap F (ketField R))).Splits := by
        have : minpoly F pb.gen = minpoly F αK :=
          (minpoly.algHom_eq L.val L.val.injective pb.gen).symm
        rwa [this]
      exact (@𝓆                        _ (PowerBasis.AlgHom.fintype pb)).trans
        ((AlgHom.card_of_powerBasis pb hsep hsp').trans (pb.finrank.symm.trans hfinL))
    -- Every `φ : L →ₐ[F] ketField R` extends to `σ : ketField R ≃ₐ[F] ketField R`
    have hsurj : 𝓂                  
        (fun σ : ketField R ≃ₐ[F] ketField R => σ.toAlgHom.comp L.val) := by
      intro φ
      let jLF : L →ₐ[F] Fbar := (ketField R).val.comp L.val
      letI : Algebra L Fbar := jLF.toRingHom.toAlgebra
      haveI : IsScalarTower F L Fbar :=
        IsScalarTower.of_algebraMap_eq' (RingHom.ext fun f => (jLF.commutes f).symm)
      rcases exists_algClosed_equiv_extending (F₀ := F) (L := L) (E := Fbar)
        ((ketField R).val.comp φ) with ⟨σF, hσF⟩
      let τ : AutE R :=
        { toFun := fun z => ⟨σF z.1, map_mem_etaleAlg σF z.2⟩
          invFun := fun z => ⟨σF.symm z.1, map_mem_etaleAlg σF.symm z.2⟩
          left_inv := fun z => by ext; simp
          right_inv := fun z => by ext; simp
          map_mul' := fun z₁ z₂ => by ext; exact σF.map_mul z₁.1 z₂.1
          map_add' := fun z₁ z₂ => by ext; exact σF.map_add z₁.1 z₂.1
          commutes' := fun r => by
            ext; change σF (algebraMap R Fbar r) = algebraMap R Fbar r
            rw [IsScalarTower.algebraMap_apply R F Fbar, σF.commutes] }
      let σ := (galKetEquivAutE (R := R)).symm τ
      have hστ : ∀ z : etaleAlg R,
          (σ ⟨z.1, IntermediateField.subset_adjoin F _ z.2⟩).1 = σF z.1 := fun z => by
        have := congr_arg (fun ρ : AutE R => (ρ z).1)
          ((galKetEquivAutE (R := R)).apply_symm_apply τ)
        exact this
      refine ⟨σ, ?_⟩
      let pb := IntermediateField.adjoin.powerBasis (⟨g, hg_mon, hg_ev⟩ : IsIntegral F αK)
      apply pb.algHom_ext
      apply (ketField R).val.injective
      have h1 := hστ ⟨α, mem_etaleAlg_of_pow_eq_unit hmR (detUnit K n) hα⟩
      have h2 := hσF pb.gen
      exact h1.trans h2
    have hle : m ≤ M := by
      rw [← hcardEmb]
      exact Nat.card_le_card_of_surjective _ hsurj
    omega
  · -- `K` is infinite.
    rw [not_finite_iff_infinite] at hfin
    by_cases h2 : (2 : K) ≠ 0
    · -- Case 2: `char K ≠ 2` — Kummer contradiction at `p = 2` with `ζ = -1`.
      haveI : Fact (𝕮         2) := ⟨𝕟            ⟩
      have hζ : IsPrimitiveRoot (-1 : K) 2 := by
        refine IsPrimitiveRoot.mk_of_lt (-1 : K) (by norm_num) (by norm_num) ?_
        intro k hk0 hk2
        have hk1 : k = 1 := by omega
        subst hk1; simp
        intro h
        exact h2 (by linear_combination -h)
      exact kummer_contradiction K hn Ω pt 2 h2 hζ hcomp
    · push Not at h2
      have hneg : ∀ x : K, -x = x := fun x =>
        neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
      have h3 : (3 : K) ≠ 0 := by
        rw [show (3 : K) = (2 : K) + 1 by norm_num, h2, zero_add]; exact one_ne_zero
      by_cases hω : ∃ ω : K, ω ^ 2 + ω + 1 = 0
      · -- Case 3: `char K = 2` and `μ₃ ⊆ K` — Kummer contradiction at `p = 3`.
        rcases hω with ⟨ω, hω0⟩
        haveI : Fact (𝕮         3) := ⟨𝕚              ⟩
        have hω3 : ω ^ 3 = 1 := by
          have : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
          exact sub_eq_zero.mp (by rw [this, hω0, mul_zero])
        have hω1 : ω ≠ 1 := by
          rintro rfl
          have : (2 : K) + 1 = 0 := by linear_combination hω0
          rw [h2, zero_add] at this; exact one_ne_zero this
        have hζ : IsPrimitiveRoot ω 3 := by
          refine IsPrimitiveRoot.mk_of_lt ω (by norm_num) hω3 ?_
          intro k hk0 hk3
          interval_cases k
          · simpa using hω1
          · intro hω2
            apply hω1
            calc ω = ω ^ 3 * (ω ^ 2)⁻¹ := by
                  have hωne : ω ≠ 0 := fun h => by simp [h] at hω3
                  field_simp [hωne]
              _ = 1 := by simp [hω3, hω2]
        exact kummer_contradiction K hn Ω pt 3 h3 hζ hcomp
      · -- Case 4: `char K = 2` and `X² + X + 1` has no root in `K` — `S₃` cover is non-abelian.
        push Not at hω
        letI : Algebra R Ω := pt.toAlgebra
        rcases hcomp with ⟨Φ⟩
        let Ψ : (ketField R ≃ₐ[F] ketField R) ≃* GLHat :=
          galKetEquivAutE.trans ((autEToEtale (R := R) Ω).toMulEquiv.trans Φ.toMulEquiv)
        have hmul_comm : ∀ {G₁ G₂ : Type u} [Group G₁] [Group G₂] (e : G₁ ≃* G₂),
            (∀ a b : G₂, a * b = b * a) → ∀ x y : G₁, x * y = y * x :=
          fun e hc x y => e.injective (by rw [map_mul, map_mul, hc])
        have hcomm : ∀ σ₁ σ₂ : ketField R ≃ₐ[F] ketField R, σ₁ * σ₂ = σ₂ * σ₁ :=
          hmul_comm Ψ (glHat_mul_comm_of_infinite hn)
        have h2R : (2 : R) = 0 := by
          rw [← map_ofNat iKR 2, h2, map_zero]
        have h3R : IsUnit (3 : R) := by
          rw [← map_ofNat iKR 3]; exact (IsUnit.mk0 (3 : K) h3).map iKR
        have hR_noroot : ∀ r : R, r ^ 2 + r + 1 ≠ 0 := fun r hr => by
          have hk := congr_arg (evalIdHom K n) hr
          rw [map_add, map_add, map_pow, map_one, map_zero] at hk
          exact hω (evalIdHom K n r) hk
        exact exists_noncomm_galKet_of_char2 (R := R) h2R h3R hR_noroot (detUnit K n)
          (irreducible_X_pow_sub_det K hn (by norm_num)) hcomm
end FinalDisproof

end Mo319024

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319024.main) := by
  rintro ⟨K, hK, n, hn, Ω, hΩ, halg, pt, hcomp⟩
  exact @Mo319024.not_comparison K hK n hn Ω hΩ halg pt hcomp

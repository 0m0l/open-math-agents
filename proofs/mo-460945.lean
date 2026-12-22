import OMAStatements.S_mo_460945
open Algebra renaming smul_def → 𝒯
open Finset renaming mem_range → 𝒦,range → 𝒪,sum_eq_zero → 𝒴,sum_congr → 𝒵,mem_antidiagonal → 𝒶,antidiagonal → 𝒸,mem_Ioo → 𝓁,mem_filter → 𝓂,Ioo → 𝓇,sum_range_succ → 𝓌,mem_product → 𝓍,sum_ite_eq → 𝓒,mul_sum → 𝓔,mem_Ico → 𝓖,exists_ne_zero_of_sum_ne_zero → 𝓙,sum_insert → 𝓜,mem_erase → 𝓪,Ico → 𝓬,smul_sum → 𝓮,sum_mul → 𝓱,sum_eq_single → 𝓳,prod_eq_zero → 𝓴,sum_filter_add_sum_filter_not → 𝓵,mem_insert → 𝓹,sum_fiberwise_of_maps_to → 𝓻,mem_insert_of_mem → 𝔊,sum_range_succ' → 𝔑,sum_add_distrib → 𝔒,prod_range_succ → 𝔓,mem_insert_self → 𝔔,sum_product' → 𝔜,induction → 𝔣,mem_univ → 𝔥,sum_bij → 𝔧,univ → 𝕗,sum_sub_distrib → 𝕘,sum_smul → 𝕙,sum_range_add → 𝕚,sum_neg_distrib → 𝕛,prod_neg → 𝕜,prod_dvd_of_coprime → 𝕝,prod_congr → 𝕞,prod_bij → 𝕟,prod_Ico_succ_top → 𝕠,mul_prod_erase → 𝕡,card_univ → 𝕢,card_erase_of_mem → 𝕣,add_sum_erase → 𝕤
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → 𝓏
open Int renaming castRingHom → 𝓃,natCast_ne_zero → 𝔢
open MvPolynomial renaming coeff → 𝒢,C → 𝒬,X → 𝒰,X_pow_eq_monomial → 𝒲,coeff_monomial → 𝒷,coeff_C_mul → 𝒾,coeff_sum → 𝓊,monomial_mul → 𝓋,coeff_mul → 𝓓,coeff_add → 𝓚,rename → 𝓢,algebraMap_eq → 𝓣,coeff_sub → 𝓨,mem_vars_iff_mem_support → 𝓫,constantCoeff_eq → 𝓶,mem_support_iff → 𝓷,coeff_neg → 𝔁,rename_X → 𝔂,monomial → 𝔃,rename_C → 𝔫,constantCoeff → 𝔬,coeff_zero → 𝔭,aeval_def → 𝔮,C_eq_zero → 𝔯
open Nat renaming factorial → 𝒜,choose → 𝒩,choose_mul_factorial_mul_factorial → 𝒽,Prime → 𝓀,add_sub_of_le → 𝓆,factorial_succ → 𝓑,le_of_dvd → 𝓘,add_sub_cancel → 𝓛,succ_pos → 𝓠,le_add_left → 𝓦,le_of_lt → 𝓧,lt_of_succ_lt → 𝓩,succ_ne_zero → 𝓭,cast_one → 𝓰,choose_eq_zero_of_lt → 𝔘,sub_zero → 𝔚,sub_self → 𝔛,choose_zero_right → 𝔞,choose_one_right → 𝔟,mul_div_cancel' → 𝔡,sub_add_cancel → 𝔤,le_of_lt_succ → 𝔦,cast_zero → 𝔨,succ_mul → 𝔩,zero_le → 𝔪,sub_lt → 𝔰,sub_le → 𝔱
open Polynomial renaming aeval → 𝒥,X → 𝒱,derivative → 𝒳,coeff_C_mul_X_pow → 𝒹,C → 𝒻,coeff_zero_eq_eval_zero → 𝒿,finsetSum_coeff → 𝓅,aeval_X → 𝓈,coeff_sub → 𝓉,coeff_derivative → 𝓎,coeff_add → 𝓐,coeff_one → 𝓗,coeff_X → 𝓥,mul_comp → 𝓯,aeval_C → 𝓲,eval → 𝓸,coeff_X_mul_zero → 𝓺,derivative_comp → 𝓼,monic_X_sub_C → 𝓽,coeff_C_mul_X → 𝓾,algebraMap_eq → 𝓿,X_pow_dvd_iff → 𝔀,coeff_X_mul → 𝔄,aeval_comp → 𝔅,X_pow_comp → 𝔇,eval_comp → 𝔈,aeval_def → 𝔉,sub_comp → 𝔍,eval_sub → 𝔎,eval_pow → 𝔏,eval_one → 𝔐,eval_X → 𝔖,C_comp → 𝔗,one_comp → 𝔲,natDegree_prod_of_monic → 𝔳,natDegree_mul → 𝔴,natDegree_X_pow_sub_C → 𝔵,natDegree → 𝔶,monic_prod_of_monic → 𝔷,monic_X_pow_sub_C → 𝔸,leadingCoeff_mul → 𝔹,leadingCoeff → 𝔾,isCoprime_X_sub_C_of_isUnit_sub → 𝕀,eval_prod → 𝕁,eval_C → 𝕂,eq_C_of_natDegree_eq_zero → 𝕃,dvd_iff_isRoot → 𝕄,coeff_one_zero → 𝕆,coeff_mul → 𝕊,coeff_X_pow_mul' → 𝕌,aeval_algHom_apply → 𝕍,add_comp → 𝕎,X_dvd_iff → 𝕏,IsRoot → 𝕐
open ZMod renaming val_natCast_of_lt → 𝔙,val_eq_zero → 𝕥,val → 𝕦,pow_card_sub_one_eq_one → 𝕧,natCast_zmod_val → 𝕨,natCast_eq_zero_iff → 𝕩,castHom → 𝕪,card → 𝕫


namespace OMA.P_mo_460945

open OMA.S_mo_460945

universe u

/-! ## Section 1: Elementary arithmetic and Witt addition stabilization -/

private lemma prime_not_dvd_factorial {p n : ℕ} (hp : 𝓀         p) (hn : n < p) :
    ¬ p ∣ 𝒜             n := by
  induction n with
  | zero =>
    simpa using hp.not_dvd_one
  | succ k ih =>
    rw [𝓑                 ]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact absurd (𝓘             (𝓠            k) h1) (not_le_of_gt hn)
    · exact ih (𝓩                 hn) h2

private lemma prime_dvd_choose_self {p i : ℕ} (hp : 𝓀         p) (hi0 : 0 < i) (hip : i < p) :
    p ∣ 𝒩          p i := by
  have hfact : 𝒩          p i * (𝒜             i * 𝒜             (p - i)) = 𝒜             p := by
    have h1 := 𝒽                                      (𝓧            hip)
    linarith
  have hdvd : p ∣ 𝒩          p i * (𝒜             i * 𝒜             (p - i)) := by
    rw [hfact]
    exact Nat.dvd_factorial hp.pos (le_refl p)
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact h1
  · exfalso
    rcases hp.dvd_mul.mp h2 with h3 | h4
    · exact prime_not_dvd_factorial hp hip h3
    · exact prime_not_dvd_factorial hp (𝔰          hp.pos hi0) h4

private lemma factorial_mul_choose_div_prime {p i : ℕ} (hp : 𝓀         p)
    (hi0 : 0 < i) (hip : i < p) :
    𝒜             i * 𝒜             (p - i) * (𝒩          p i / p) = 𝒜             (p - 1) := by
  have hmul : p * (𝒜             i * 𝒜             (p - i) * (𝒩          p i / p)) =
      p * 𝒜             (p - 1) := by
    have hd := 𝔡                   (prime_dvd_choose_self hp hi0 hip)
    have hfact := 𝒽                                      (𝓧            hip)
    have hp_fact : p * 𝒜             (p - 1) = 𝒜             p := by
      cases p with
      | zero => exact absurd hp (Nat.not_prime_zero)
      | succ q => simp [𝓑                 ]
    calc
      p * (𝒜             i * 𝒜             (p - i) * (𝒩          p i / p))
          = (p * (𝒩          p i / p)) * 𝒜             i * 𝒜             (p - i) := by ring
      _ = 𝒩          p i * 𝒜             i * 𝒜             (p - i) := by rw [hd]
      _ = 𝒜             p := hfact
      _ = p * 𝒜             (p - 1) := hp_fact.symm
  exact Nat.eq_of_mul_eq_mul_left hp.pos hmul

private lemma choose_add_prime_mod {p t : ℕ} (hp : 𝓀         p) (ht : t < p)
    {k : Type*} [Field k] [CharP k p] :
    ((𝒩          (p + t) p : ℕ) : k) = 1 := by
  have h1 : 𝒩          (p + t) p * 𝒜             p * 𝒜             t = 𝒜             (p + t) := by
    have h := 𝒽                                      (Nat.le_add_right p t)
    simpa [Nat.add_sub_cancel_left] using h
  have hprod : ∀ m : ℕ, (∏ j ∈ 𝒪            m, (p + 1 + j)) * 𝒜             p =
      𝒜             (p + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [𝔓                     , ← Nat.add_assoc, 𝓑                 ]
      calc
        (∏ j ∈ 𝒪            m, (p + 1 + j)) * (p + 1 + m) * 𝒜             p
            = (p + m + 1) * ((∏ j ∈ 𝒪            m, (p + 1 + j)) * 𝒜             p) := by ring
        _ = (p + m + 1) * 𝒜             (p + m) := by rw [ih]
  have h2 : 𝒩          (p + t) p * 𝒜             t = ∏ j ∈ 𝒪            t, (p + 1 + j) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
    calc
      𝒩          (p + t) p * 𝒜             t * 𝒜             p
          = 𝒩          (p + t) p * 𝒜             p * 𝒜             t := by ring
      _ = 𝒜             (p + t) := h1
      _ = (∏ j ∈ 𝒪            t, (p + 1 + j)) * 𝒜             p := (hprod t).symm
  have hcast : ((𝒩          (p + t) p : ℕ) : k) * ((𝒜             t : ℕ) : k) =
      ((𝒜             t : ℕ) : k) := by
    have h2k := congrArg (fun n : ℕ => (n : k)) h2
    push_cast at h2k
    have hprod_k : (∏ j ∈ 𝒪            t, ((p : k) + 1 + (j : k))) =
        ((𝒜             t : ℕ) : k) := by
      have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
      simp only [hp0, zero_add]
      clear h1 h2 h2k hprod ht
      induction t with
      | zero => simp
      | succ m ih =>
        rw [𝔓                     , ih, 𝓑                 ]
        push_cast
        ring
    rw [h2k, hprod_k]
  have htf_ne : ((𝒜             t : ℕ) : k) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial hp ht ((CharP.cast_eq_zero_iff k p _).mp h0)
  exact mul_right_cancel₀ htf_ne (by simpa using hcast)

/-- Universal index type for proving `wittAdd` stabilization at `m = 1` for
principal `p`-nilpotent covectors. -/
private abbrev UnivIdx := Fin 2 ⊕ (Fin 2 × ℕ)

private abbrev UnivPoly := MvPolynomial UnivIdx ℤ

private def InJ (p : ℕ) (P : UnivPoly) : Prop :=
  ∀ d : UnivIdx →₀ ℕ, d (Sum.inl 0) < p → d (Sum.inl 1) < p → 𝒢                  d P = 0

private def uvDeg (d : UnivIdx →₀ ℕ) : ℕ :=
  d (Sum.inl 0) + d (Sum.inl 1)

private def HasUVDeg (k : ℕ) (P : UnivPoly) : Prop :=
  ∀ d : UnivIdx →₀ ℕ, 𝒢                  d P ≠ 0 → k ≤ uvDeg d

private lemma InJ_zero (p : ℕ) : InJ p 0 := by
  intro d _ _; simp

private lemma InJ_add {p : ℕ} {P Q : UnivPoly} (hP : InJ p P) (hQ : InJ p Q) :
    InJ p (P + Q) := by
  intro d h0 h1
  rw [𝓚                     , hP d h0 h1, hQ d h0 h1, add_zero]

private lemma InJ_neg {p : ℕ} {P : UnivPoly} (hP : InJ p P) : InJ p (-P) := by
  intro d h0 h1
  rw [𝔁                     , hP d h0 h1, neg_zero]

private lemma InJ_sub {p : ℕ} {P Q : UnivPoly} (hP : InJ p P) (hQ : InJ p Q) :
    InJ p (P - Q) := by
  rw [sub_eq_add_neg]
  exact InJ_add hP (InJ_neg hQ)

private lemma InJ_mul_right {p : ℕ} {P Q : UnivPoly} (hQ : InJ p Q) : InJ p (P * Q) := by
  intro d h0 h1
  rw [𝓓                     ]
  apply 𝒴                 
  intro x hx
  rw [𝒶                      ] at hx
  have hx0 : x.2 (Sum.inl 0) < p := by
    have hle : x.2 (Sum.inl 0) ≤ d (Sum.inl 0) := by
      rw [← hx, Finsupp.coe_add, Pi.add_apply]
      exact 𝓦               _ _
    exact lt_of_le_of_lt hle h0
  have hx1 : x.2 (Sum.inl 1) < p := by
    have hle : x.2 (Sum.inl 1) ≤ d (Sum.inl 1) := by
      rw [← hx, Finsupp.coe_add, Pi.add_apply]
      exact 𝓦               _ _
    exact lt_of_le_of_lt hle h1
  rw [hQ x.2 hx0 hx1, mul_zero]

private lemma InJ_mul_left {p : ℕ} {P Q : UnivPoly} (hP : InJ p P) : InJ p (P * Q) := by
  rw [mul_comm]
  exact InJ_mul_right hP

private lemma InJ_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → UnivPoly)
    (hf : ∀ i ∈ s, InJ p (f i)) : InJ p (∑ i ∈ s, f i) := by
  classical
  induction s using 𝔣                with
  | empty => simpa using InJ_zero p
  | insert a s ha ih =>
    rw [𝓜                 ha]
    exact InJ_add (hf a (𝔔                      a s))
      (ih (fun i hi => hf i (𝔊                        hi)))

private lemma InJ_of_hasUVDeg {p : ℕ} {P : UnivPoly} (hP : HasUVDeg (2 * p - 1) P) :
    InJ p P := by
  intro d h0 h1
  by_contra hne
  have hdeg := hP d hne
  unfold uvDeg at hdeg
  omega

private lemma hasUVDeg_of_InJ {p : ℕ} {P : UnivPoly} (hP : InJ p P) : HasUVDeg p P := by
  intro d hne
  by_contra hlt
  have h0 : d (Sum.inl 0) < p := by unfold uvDeg at hlt; omega
  have h1 : d (Sum.inl 1) < p := by unfold uvDeg at hlt; omega
  exact hne (hP d h0 h1)

private lemma InJ_of_pow_prime_mul {p m : ℕ} (hp : 𝓀         p) {P : UnivPoly}
    (h : InJ p ((p : UnivPoly) ^ m * P)) : InJ p P := by
  intro d h0 h1
  have hd := h d h0 h1
  have hcast : (p : UnivPoly) ^ m = 𝒬              ((p : ℤ) ^ m) := by
    simp
  rw [hcast, 𝒾                       ] at hd
  have hne : ((p : ℤ) ^ m) ≠ 0 := pow_ne_zero m (𝔢.mpr                   hp.ne_zero)
  exact (mul_eq_zero.mp hd).resolve_left hne

private lemma InJ_X_inl_pow (p : ℕ) (i : Fin 2) :
    InJ p ((𝒰              (Sum.inl i) : UnivPoly) ^ p) := by
  intro d h0 h1
  rw [𝒲                             , 𝒷                          ]
  split_ifs with heq
  · exfalso
    have hi : d (Sum.inl i) = p := by
      rw [← heq, Finsupp.single_eq_same]
    fin_cases i <;> simp at hi <;> omega
  · rfl

private lemma hasUVDeg_zero (k : ℕ) : HasUVDeg k 0 := by
  intro d hne
  simp at hne

private lemma hasUVDeg_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {P : UnivPoly}
    (hP : HasUVDeg k₂ P) : HasUVDeg k₁ P :=
  fun d hne => le_trans hk (hP d hne)

private lemma hasUVDeg_add {k : ℕ} {P Q : UnivPoly}
    (hP : HasUVDeg k P) (hQ : HasUVDeg k Q) : HasUVDeg k (P + Q) := by
  intro d hne
  rw [𝓚                     ] at hne
  by_cases h1 : 𝒢                  d P = 0
  · rw [h1, zero_add] at hne
    exact hQ d hne
  · exact hP d h1

private lemma hasUVDeg_neg {k : ℕ} {P : UnivPoly} (hP : HasUVDeg k P) : HasUVDeg k (-P) := by
  intro d hne
  rw [𝔁                     ] at hne
  exact hP d (neg_ne_zero.mp hne)

private lemma hasUVDeg_sub {k : ℕ} {P Q : UnivPoly}
    (hP : HasUVDeg k P) (hQ : HasUVDeg k Q) : HasUVDeg k (P - Q) := by
  rw [sub_eq_add_neg]
  exact hasUVDeg_add hP (hasUVDeg_neg hQ)

private lemma hasUVDeg_mul {k₁ k₂ : ℕ} {P Q : UnivPoly}
    (hP : HasUVDeg k₁ P) (hQ : HasUVDeg k₂ Q) : HasUVDeg (k₁ + k₂) (P * Q) := by
  intro d hne
  rw [𝓓                     ] at hne
  obtain ⟨x, hx, hterm⟩ := 𝓙                                    hne
  rw [𝒶                      ] at hx
  have h1 : 𝒢                  x.1 P ≠ 0 := left_ne_zero_of_mul hterm
  have h2 : 𝒢                  x.2 Q ≠ 0 := right_ne_zero_of_mul hterm
  have hd1 := hP x.1 h1
  have hd2 := hQ x.2 h2
  have hadd : uvDeg d = uvDeg x.1 + uvDeg x.2 := by
    unfold uvDeg
    rw [← hx, Finsupp.coe_add, Pi.add_apply, Pi.add_apply]
    omega
  omega

private lemma hasUVDeg_pow {k : ℕ} {P : UnivPoly} (hP : HasUVDeg k P) (n : ℕ) :
    HasUVDeg (n * k) (P ^ n) := by
  induction n with
  | zero =>
    intro d _
    simp
  | succ m ih =>
    rw [pow_succ, 𝔩           ]
    exact hasUVDeg_mul ih hP

private lemma hasUVDeg_C_mul {k : ℕ} (c : ℤ) {P : UnivPoly} (hP : HasUVDeg k P) :
    HasUVDeg k (𝒬              c * P) := by
  intro d hne
  rw [𝒾                       ] at hne
  exact hP d (right_ne_zero_of_mul hne)

private lemma hasUVDeg_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → UnivPoly)
    (hf : ∀ i ∈ s, HasUVDeg k (f i)) : HasUVDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using 𝔣                with
  | empty => simpa using hasUVDeg_zero k
  | insert a s ha ih =>
    rw [𝓜                 ha]
    exact hasUVDeg_add (hf a (𝔔                      a s))
      (ih (fun i hi => hf i (𝔊                        hi)))

private noncomputable def univSub (v : Fin 2 × ℕ) : UnivPoly :=
  𝒰              (Sum.inr v) * 𝒰              (Sum.inl v.1)

private lemma hasUVDeg_univSub (v : Fin 2 × ℕ) : HasUVDeg 1 (univSub v) := by
  intro d hne
  unfold univSub at hne
  rw [𝒰             , 𝒰             , 𝓋                        , 𝒷                          ] at hne
  split_ifs at hne with heq
  · unfold uvDeg
    rw [← heq]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    rcases v with ⟨i, j⟩
    fin_cases i <;> simp
  · exact absurd rfl hne

private noncomputable def evalUniv : MvPolynomial (Fin 2 × ℕ) ℤ →+* UnivPoly :=
  MvPolynomial.eval₂Hom (𝒬             ) univSub

private lemma hasUVDeg_evalUniv_of_constantCoeff_zero (Q : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hQ : 𝔬                          Q = 0) : HasUVDeg 1 (evalUniv Q) := by
  rw [evalUniv, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply hasUVDeg_sum
  intro d hd
  have hd_ne : d ≠ 0 := by
    intro h0
    subst h0
    have hc : 𝒢                  0 Q = 0 := by
      simpa [𝓶                            ] using hQ
    exact (𝓷.mp                            hd) hc
  obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd_ne (Finsupp.ext hall)
  have hprod : HasUVDeg 1 (∏ i ∈ d.support, univSub i ^ d i) := by
    have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr hv
    rw [← 𝕡                     _ _ hv_mem]
    have h1 : HasUVDeg (d v * 1) (univSub v ^ d v) := hasUVDeg_pow (hasUVDeg_univSub v) (d v)
    have h1' : HasUVDeg 1 (univSub v ^ d v) := by
      apply hasUVDeg_mono _ h1
      omega
    have h2 : HasUVDeg 0 (∏ x ∈ d.support.erase v, univSub x ^ d x) := fun _ _ => 𝔪           _
    simpa using hasUVDeg_mul h1' h2
  exact hasUVDeg_C_mul (𝒢                  d Q) (by simpa [Finsupp.prod] using hprod)

private lemma evalUniv_InJ_eval_zero' {p : ℕ} (hp : 0 < p) {R : Type*} [CommRing R]
    (P : UnivPoly) (hP : InJ p P) (φ : UnivIdx → R)
    (h0 : φ (Sum.inl 0) ^ p = 0) (h1 : φ (Sum.inl 1) ^ p = 0) :
    MvPolynomial.eval₂ (𝓃               R) φ P = 0 := by
  rw [MvPolynomial.eval₂_eq]
  apply 𝒴                 
  intro d hd
  have hcoeff : 𝒢                  d P ≠ 0 := 𝓷.mp                            hd
  have hge : p ≤ d (Sum.inl 0) ∨ p ≤ d (Sum.inl 1) := by
    by_contra hlt
    push Not at hlt
    exact hcoeff (hP d hlt.1 hlt.2)
  have hprod0 : (∏ i ∈ d.support, φ i ^ d i) = 0 := by
    rcases hge with hge0 | hge1
    · have hmem : Sum.inl 0 ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      apply 𝓴                   hmem
      rw [← 𝓆                 hge0, pow_add, h0, zero_mul]
    · have hmem : Sum.inl 1 ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      apply 𝓴                   hmem
      rw [← 𝓆                 hge1, pow_add, h1, zero_mul]
  change (𝓃               R) (𝒢                  d P) * (∏ i ∈ d.support, φ i ^ d i) = 0
  rw [hprod0, mul_zero]

private lemma wittAdd_univ_identity (p : ℕ) [hp : Fact (𝓀         p)] :
    ∀ m : ℕ, 1 ≤ m →
      InJ p (evalUniv (WittVector.wittAdd p m) -
        (univSub (0, m) + univSub (1, m) -
          ∑ i ∈ 𝓇          0 p,
            ((𝒩          p i / p : ℕ) : UnivPoly) *
              univSub (0, m - 1) ^ i * univSub (1, m - 1) ^ (p - i))) := by
  have hprime : 𝓀         p := hp.out
  have hp2 : 2 ≤ p := hprime.two_le
  -- Prove by strong induction on m that `evalUniv (wittAdd p m) - (univSub (0, m) + univSub (1, m))`
  -- has `HasUVDeg p`, and for `1 ≤ m` the `InJ p` congruence holds.
  suffices hmain : ∀ m : ℕ,
      HasUVDeg p (evalUniv (WittVector.wittAdd p m) - (univSub (0, m) + univSub (1, m))) ∧
      (1 ≤ m →
        InJ p (evalUniv (WittVector.wittAdd p m) -
          (univSub (0, m) + univSub (1, m) -
            ∑ i ∈ 𝓇          0 p,
              ((𝒩          p i / p : ℕ) : UnivPoly) *
                univSub (0, m - 1) ^ i * univSub (1, m - 1) ^ (p - i)))) by
    exact fun m hm => (hmain m).2 hm
  intro m
  induction m with
  | zero =>
    constructor
    · have h0 : evalUniv (WittVector.wittAdd p 0) = univSub (0, 0) + univSub (1, 0) := by
        rw [WittVector.wittAdd_zero, map_add]
        simp [evalUniv]
      rw [h0, sub_self]
      exact hasUVDeg_zero p
    · intro hm; omega
  | succ k ih =>
    -- Let `m = k + 1`. Apply `wittStructureInt_prop p (X 0 + X 1) (k + 1)`.
    have hprop := wittStructureInt_prop p (𝒰              (0 : Fin 2) + 𝒰              1) (k + 1)
    have hmap := congrArg evalUniv hprop
    -- Compute LHS and RHS after applying `evalUniv`.
    have hlhs : evalUniv ((MvPolynomial.bind₁ (WittVector.wittAdd p)) (wittPolynomial p ℤ (k + 1))) =
        ∑ j ∈ 𝒪            (k + 2),
          (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)) := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum]
      apply 𝒵                rfl
      intro j _
      rw [map_mul, map_pow, map_mul, map_pow]
      simp [WittVector.wittAdd, evalUniv]
    have hrhs : evalUniv ((MvPolynomial.bind₁ fun i : Fin 2 =>
        (𝓢                   (Prod.mk i)) (wittPolynomial p ℤ (k + 1)))
          (𝒰              0 + 𝒰              1)) =
        ∑ j ∈ 𝒪            (k + 2),
          (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
            univSub (1, j) ^ (p ^ (k + 1 - j))) := by
      rw [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right,
        wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, map_add, map_sum, map_sum,
        ← 𝔒                     ]
      apply 𝒵                rfl
      intro j _
      simp only [map_mul, map_pow, 𝔂                    , evalUniv,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, map_natCast]
      ring
    have heq : ∑ j ∈ 𝒪            (k + 2),
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)) =
      ∑ j ∈ 𝒪            (k + 2),
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j))) := by
      rw [← hlhs, ← hrhs]
      exact hmap
    -- Split both sums into `j ∈ range k`, `j = k`, and `j = k + 1`.
    have hsplit_lhs : ∑ j ∈ 𝒪            (k + 2),
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)) =
      (∑ j ∈ 𝒪            k,
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j))) +
      (p : UnivPoly) ^ k * (evalUniv (WittVector.wittAdd p k)) ^ p +
      (p : UnivPoly) ^ (k + 1) * evalUniv (WittVector.wittAdd p (k + 1)) := by
      rw [𝓌                    , 𝓌                    ]
      simp
    have hsplit_rhs : ∑ j ∈ 𝒪            (k + 2),
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j))) =
      (∑ j ∈ 𝒪            k,
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j)))) +
      (p : UnivPoly) ^ k * (univSub (0, k) ^ p + univSub (1, k) ^ p) +
      (p : UnivPoly) ^ (k + 1) * (univSub (0, k + 1) + univSub (1, k + 1)) := by
      rw [𝓌                    , 𝓌                    ]
      simp
    -- 1. Terms with `j < k` are in `InJ p` because `p ^ (k + 1 - j) ≥ p ^ 2 ≥ 2 * p - 1`.
    have hpow_ge : ∀ j ∈ 𝒪            k, 2 * p - 1 ≤ p ^ (k + 1 - j) := by
      intro j hj
      rw [𝒦               ] at hj
      have h2le : 2 ≤ k + 1 - j := by omega
      have h1 : p ^ 2 ≤ p ^ (k + 1 - j) := Nat.pow_le_pow_right hprime.pos h2le
      have h2 : 2 * p - 1 ≤ p ^ 2 := by
        rw [sq]
        have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
        omega
      exact le_trans h2 h1
    have htail_lhs : InJ p (∑ j ∈ 𝒪            k,
        (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j))) := by
      apply InJ_sum
      intro j hj
      apply InJ_mul_right
      apply InJ_of_hasUVDeg
      have hdeg1 := hasUVDeg_evalUniv_of_constantCoeff_zero (WittVector.wittAdd p j)
        (WittVector.constantCoeff_wittAdd p j)
      have hdegp : HasUVDeg (p ^ (k + 1 - j)) (evalUniv (WittVector.wittAdd p j) ^ p ^ (k + 1 - j)) := by
        simpa using hasUVDeg_pow hdeg1 (p ^ (k + 1 - j))
      exact hasUVDeg_mono (hpow_ge j hj) hdegp
    have htail_rhs : InJ p (∑ j ∈ 𝒪            k,
        (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
          univSub (1, j) ^ (p ^ (k + 1 - j)))) := by
      apply InJ_sum
      intro j hj
      apply InJ_mul_right
      apply InJ_add
      · apply InJ_of_hasUVDeg
        have hdegp : HasUVDeg (p ^ (k + 1 - j)) (univSub (0, j) ^ p ^ (k + 1 - j)) := by
          simpa using hasUVDeg_pow (hasUVDeg_univSub (0, j)) (p ^ (k + 1 - j))
        exact hasUVDeg_mono (hpow_ge j hj) hdegp
      · apply InJ_of_hasUVDeg
        have hdegp : HasUVDeg (p ^ (k + 1 - j)) (univSub (1, j) ^ p ^ (k + 1 - j)) := by
          simpa using hasUVDeg_pow (hasUVDeg_univSub (1, j)) (p ^ (k + 1 - j))
        exact hasUVDeg_mono (hpow_ge j hj) hdegp
    -- 2. At `j = k`: write `evalUniv (wittAdd p k) = A₁ + T` with `HasUVDeg 1 A₁` and `HasUVDeg p T`.
    set A₁ : UnivPoly := univSub (0, k) + univSub (1, k)
    set T : UnivPoly := evalUniv (WittVector.wittAdd p k) - A₁
    have hA₁_deg : HasUVDeg 1 A₁ := hasUVDeg_add (hasUVDeg_univSub (0, k)) (hasUVDeg_univSub (1, k))
    have hT_deg : HasUVDeg p T := ih.1
    have heval_k : evalUniv (WittVector.wittAdd p k) = A₁ + T := by ring
    have hpow_AT' : InJ p ((A₁ + T) ^ p - A₁ ^ p) := by
      rw [add_comm A₁ T, add_pow, 𝔑                     , 𝔞                    , pow_zero, one_mul,
        𝔚           , 𝓰           , mul_one, add_sub_cancel_right]
      apply InJ_sum
      intro r hr
      rw [𝒦               ] at hr
      apply InJ_of_hasUVDeg
      have hdeg_T : HasUVDeg ((r + 1) * p) (T ^ (r + 1)) := hasUVDeg_pow hT_deg (r + 1)
      have hdeg_A : HasUVDeg (p - (r + 1)) (A₁ ^ (p - (r + 1))) := by
        simpa using hasUVDeg_pow hA₁_deg (p - (r + 1))
      have hdeg_mul : HasUVDeg ((r + 1) * p + (p - (r + 1))) (T ^ (r + 1) * A₁ ^ (p - (r + 1))) :=
        hasUVDeg_mul hdeg_T hdeg_A
      have hbound : 2 * p - 1 ≤ (r + 1) * p + (p - (r + 1)) := by
        have hstep : (r + 1) * p = r * p + p := 𝔩            r p
        have hge : r ≤ r * p := Nat.le_mul_of_pos_right r hprime.pos
        omega
      have hcast : ((p.choose (r + 1) : ℕ) : UnivPoly) = 𝒬              (p.choose (r + 1) : ℤ) := by
        simp
      rw [mul_comm _ ((p.choose (r + 1) : ℕ) : UnivPoly), hcast]
      exact hasUVDeg_C_mul _ (hasUVDeg_mono hbound hdeg_mul)
    -- Expand `A₁ ^ p - (univSub (0, k) ^ p + univSub (1, k) ^ p)`:
    set Hk : UnivPoly := ∑ i ∈ 𝓇          0 p,
      ((𝒩          p i / p : ℕ) : UnivPoly) * univSub (0, k) ^ i * univSub (1, k) ^ (p - i)
    have hA₁_pow : A₁ ^ p - (univSub (0, k) ^ p + univSub (1, k) ^ p) = (p : UnivPoly) * Hk := by
      have hexp : A₁ ^ p = univSub (0, k) ^ p + univSub (1, k) ^ p +
          ∑ i ∈ 𝓇          0 p,
            univSub (0, k) ^ i * univSub (1, k) ^ (p - i) * ((𝒩          p i : ℕ) : UnivPoly) := by
        change (univSub (0, k) + univSub (1, k)) ^ p = _
        rw [add_pow, 𝓌                    , Nat.choose_self, 𝔛           , pow_zero, mul_one,
          𝓰           , mul_one]
        have hsplit0 : ∑ i ∈ 𝒪            p,
            univSub (0, k) ^ i * univSub (1, k) ^ (p - i) * ((𝒩          p i : ℕ) : UnivPoly) =
          univSub (1, k) ^ p +
          ∑ i ∈ 𝓇          0 p,
            univSub (0, k) ^ i * univSub (1, k) ^ (p - i) * ((𝒩          p i : ℕ) : UnivPoly) := by
          have h0mem : (0 : ℕ) ∈ 𝒪            p := 𝒦.mpr                hprime.pos
          rw [← 𝕤                    _ _ h0mem]
          simp only [pow_zero, one_mul, 𝔚           , 𝔞                    , 𝓰           , mul_one]
          congr 1
          apply 𝒵                _ (fun _ _ => rfl)
          ext i
          simp only [𝓪               , 𝒦               , 𝓁             ]
          omega
        rw [hsplit0]
        ring
      rw [hexp, add_sub_cancel_left]
      rw [𝓔             ]
      apply 𝒵                rfl
      intro i hi
      rw [𝓁             ] at hi
      have hdvd := 𝔡                   (prime_dvd_choose_self hprime hi.1 hi.2)
      have hcast : ((𝒩          p i : ℕ) : UnivPoly) =
          (p : UnivPoly) * ((𝒩          p i / p : ℕ) : UnivPoly) := by
        exact_mod_cast hdvd.symm
      rw [hcast]
      ring
    -- Combine everything to show `(p ^ (k + 1)) * (evalUniv (wittAdd p (k + 1)) - (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) ∈ InJ p`.
    have hmul_inJ : InJ p ((p : UnivPoly) ^ (k + 1) *
        (evalUniv (WittVector.wittAdd p (k + 1)) -
          (univSub (0, k + 1) + univSub (1, k + 1) - Hk))) := by
      have hid : (p : UnivPoly) ^ (k + 1) *
          (evalUniv (WittVector.wittAdd p (k + 1)) -
            (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) =
        ((∑ j ∈ 𝒪            k,
            (p : UnivPoly) ^ j * (univSub (0, j) ^ (p ^ (k + 1 - j)) +
              univSub (1, j) ^ (p ^ (k + 1 - j)))) -
          (∑ j ∈ 𝒪            k,
            (p : UnivPoly) ^ j * (evalUniv (WittVector.wittAdd p j)) ^ (p ^ (k + 1 - j)))) -
        (p : UnivPoly) ^ k * ((A₁ + T) ^ p - A₁ ^ p) := by
        have hstep : (p : UnivPoly) ^ (k + 1) * Hk =
            (p : UnivPoly) ^ k * (A₁ ^ p - (univSub (0, k) ^ p + univSub (1, k) ^ p)) := by
          rw [hA₁_pow, pow_succ]
          ring
        rw [hsplit_lhs, hsplit_rhs, heval_k] at heq
        linear_combination heq + hstep
      rw [hid]
      exact InJ_sub (InJ_sub htail_rhs htail_lhs) (InJ_mul_right hpow_AT')
    have hInJ_res : InJ p (evalUniv (WittVector.wittAdd p (k + 1)) -
        (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) :=
      InJ_of_pow_prime_mul hprime hmul_inJ
    have hHk_deg : HasUVDeg p Hk := by
      apply hasUVDeg_sum
      intro i hi
      rw [𝓁             ] at hi
      have h1 : HasUVDeg i (univSub (0, k) ^ i) := by
        simpa using hasUVDeg_pow (hasUVDeg_univSub (0, k)) i
      have h2 : HasUVDeg (p - i) (univSub (1, k) ^ (p - i)) := by
        simpa using hasUVDeg_pow (hasUVDeg_univSub (1, k)) (p - i)
      have h12 : HasUVDeg p (univSub (0, k) ^ i * univSub (1, k) ^ (p - i)) := by
        have hsum : i + (p - i) = p := 𝓆                 (𝓧            hi.2)
        have h12' := hasUVDeg_mul h1 h2
        rwa [hsum] at h12'
      have hcast : ((𝒩          p i / p : ℕ) : UnivPoly) =
          𝒬              ((𝒩          p i / p : ℕ) : ℤ) :=
        (map_natCast 𝒬              (𝒩          p i / p)).symm
      rw [mul_assoc, hcast]
      exact hasUVDeg_C_mul _ h12
    constructor
    · have hrew : evalUniv (WittVector.wittAdd p (k + 1)) -
          (univSub (0, k + 1) + univSub (1, k + 1)) =
        (evalUniv (WittVector.wittAdd p (k + 1)) -
          (univSub (0, k + 1) + univSub (1, k + 1) - Hk)) - Hk := by ring
      rw [hrew]
      exact hasUVDeg_sub (hasUVDeg_of_InJ hInJ_res) hHk_deg
    · intro _
      simpa [Hk] using hInJ_res

/-- **Pillar 1**: Exact stabilization of `WittVector.wittAdd p m` at `m = 1` for
principal `p`-nilpotent covectors. -/
private theorem peval_wittAdd_of_principal_p_nilpotent
    (p : ℕ) [hp : Fact (𝓀         p)] {R : Type*} [CommRing R]
    (a b α β : ℕ → R) (x y : R)
    (hx : x ^ p = 0) (hy : y ^ p = 0)
    (ha : ∀ n, a n = α n * x) (hb : ∀ n, b n = β n * y)
    (n m : ℕ) (hm : 1 ≤ m) :
    WittVector.peval (WittVector.wittAdd p m)
      ![fun j => a (n + m - j), fun j => b (n + m - j)] =
    a n + b n - ∑ i ∈ 𝓇          0 p,
      ((𝒩          p i / p : ℕ) : R) * a (n + 1) ^ i * b (n + 1) ^ (p - i) := by
  let φ : UnivIdx → R := fun v =>
    match v with
    | Sum.inl 0 => x
    | Sum.inl 1 => y
    | Sum.inr (0, j) => α (n + m - j)
    | Sum.inr (1, j) => β (n + m - j)
  have hInJ := wittAdd_univ_identity p m hm
  have h0 := evalUniv_InJ_eval_zero' hp.out.pos _ hInJ φ hx hy
  have hcomp : ∀ Q : MvPolynomial (Fin 2 × ℕ) ℤ,
      MvPolynomial.eval₂ (𝓃               R) φ (evalUniv Q) =
      WittVector.peval Q ![fun j => a (n + m - j), fun j => b (n + m - j)] := by
    intro Q
    rw [WittVector.peval, evalUniv, MvPolynomial.coe_eval₂Hom]
    have hcomp_eval : MvPolynomial.eval₂ (𝓃               R) φ (MvPolynomial.eval₂ 𝒬              univSub Q) =
        MvPolynomial.eval₂ ((MvPolynomial.eval₂Hom (𝓃               R) φ).comp 𝒬             )
          (fun v => MvPolynomial.eval₂ (𝓃               R) φ (univSub v)) Q := by
      rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    rw [hcomp_eval]
    have hring : (MvPolynomial.eval₂Hom (𝓃               R) φ).comp 𝒬              =
        𝓃               R := by
      ext z
      simp
    rw [hring]
    congr 1
    funext ⟨i, j⟩
    fin_cases i
    · simp [univSub, φ, ha]
    · simp [univSub, φ, hb]
  have heval_sub : ∀ i j, MvPolynomial.eval₂ (𝓃               R) φ (univSub (i, j)) =
      ![fun j => a (n + m - j), fun j => b (n + m - j)] i j := by
    intro i j
    fin_cases i
    · simp [univSub, φ, ha]
    · simp [univSub, φ, hb]
  rw [MvPolynomial.eval₂_sub, hcomp, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    heval_sub 0 m, heval_sub 1 m, MvPolynomial.eval₂_sum] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, 𝓛                 ] at h0
  have hsum_eq :
      (∑ i ∈ 𝓇          0 p, MvPolynomial.eval₂ (𝓃               R) φ
        (((𝒩          p i / p : ℕ) : UnivPoly) *
          univSub (0, m - 1) ^ i * univSub (1, m - 1) ^ (p - i))) =
      ∑ i ∈ 𝓇          0 p,
        ((𝒩          p i / p : ℕ) : R) * a (n + 1) ^ i * b (n + 1) ^ (p - i) := by
    apply 𝒵                rfl
    intro i _
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_pow, heval_sub 0 (m - 1), heval_sub 1 (m - 1)]
    have hm1 : n + m - (m - 1) = n + 1 := by omega
    simp [hm1]
  rw [hsum_eq] at h0
  exact sub_eq_zero.mp h0

/-- If `a j = 0` and `b j = 0` for all `j < m`, then `wittAdd p m` evaluates to `a m + b m`. -/
private lemma peval_wittAdd_of_prefix_zero (p : ℕ) [hp : Fact (𝓀         p)]
    {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ)
    (ha : ∀ j < m, a j = 0) (hb : ∀ j < m, b j = 0) :
    WittVector.peval (WittVector.wittAdd p m) ![a, b] = a m + b m := by
  -- Evaluate `wittAdd p m` at `(X 0, X 1)` in `MvPolynomial (Fin 2) ℤ` by sending `(i, j)` to `0` for `j < m` and `X i` for `j = m`.
  let ψ : Fin 2 × ℕ → MvPolynomial (Fin 2) ℤ := fun ⟨i, j⟩ =>
    if j = m then 𝒰              i else 0
  have hzero : ∀ j < m, MvPolynomial.eval₂ 𝒬              ψ (WittVector.wittAdd p j) = 0 := by
    intro j hj
    -- All variables in `wittAdd p j` have index `≤ j < m`, so `ψ` maps them all to `0`.
    have hvars : ∀ v ∈ (WittVector.wittAdd p j).vars, ψ v = 0 := by
      intro ⟨i, l⟩ hv
      have hv' := WittVector.wittAdd_vars p j hv
      have hl : l < j + 1 := by simpa using hv'
      have hne : l ≠ m := by omega
      simp [ψ, hne]
    rw [MvPolynomial.eval₂_eq]
    apply 𝒴                 
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0
      have hc : 𝒢                  0 (WittVector.wittAdd p j) = 0 := by
        rw [← 𝓶                            , WittVector.constantCoeff_wittAdd]
      rw [hc, map_zero, zero_mul]
    · obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd0 (Finsupp.ext hall)
      have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr hv
      have hv_vars : v ∈ (WittVector.wittAdd p j).vars :=
        (𝓫                                     v).mpr ⟨d, hd, hv_mem⟩
      have hprod0 : (∏ i ∈ d.support, ψ i ^ d i) = 0 := by
        apply 𝓴                   hv_mem
        rw [hvars v hv_vars, zero_pow hv]
      change 𝒬              (𝒢                  d (WittVector.wittAdd p j)) *
        (∏ i ∈ d.support, ψ i ^ d i) = 0
      rw [hprod0, mul_zero]
  have hprop := wittStructureInt_prop p (𝒰              (0 : Fin 2) + 𝒰              1) m
  have hmap := congrArg (MvPolynomial.eval₂Hom 𝒬              ψ) hprop
  have hlhs : MvPolynomial.eval₂Hom 𝒬              ψ
      ((MvPolynomial.bind₁ (WittVector.wittAdd p)) (wittPolynomial p ℤ m)) =
      (p : MvPolynomial (Fin 2) ℤ) ^ m *
        MvPolynomial.eval₂ 𝒬              ψ (WittVector.wittAdd p m) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, 𝓌                    ]
    have hsum0 : ∑ j ∈ 𝒪            m,
        MvPolynomial.eval₂Hom 𝒬              ψ
          ((MvPolynomial.bind₁ (WittVector.wittAdd p))
            (𝒬              ((p : ℤ) ^ j) * 𝒰              j ^ p ^ (m - j))) = 0 := by
      apply 𝒴                 
      intro j hj
      rw [𝒦               ] at hj
      simp only [map_mul, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.coe_eval₂Hom]
      rw [hzero j hj, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    rw [hsum0, zero_add]
    simp only [𝔛           , pow_zero, pow_one, map_mul, map_pow,
      MvPolynomial.bind₁_X_right, MvPolynomial.coe_eval₂Hom, map_natCast]
  have hrhs : MvPolynomial.eval₂Hom 𝒬              ψ
      ((MvPolynomial.bind₁ fun i : Fin 2 =>
        (𝓢                   (Prod.mk i)) (wittPolynomial p ℤ m))
          (𝒰              0 + 𝒰              1)) =
      (p : MvPolynomial (Fin 2) ℤ) ^ m * (𝒰              0 + 𝒰              1) := by
    rw [map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right,
      wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, map_add, map_sum, map_sum,
      ← 𝔒                     , 𝓌                    ]
    have hsum0 : ∑ j ∈ 𝒪            m,
        (MvPolynomial.eval₂Hom 𝒬              ψ
          ((𝓢                   (Prod.mk 0)) (𝒬              ((p : ℤ) ^ j) * 𝒰              j ^ p ^ (m - j))) +
         MvPolynomial.eval₂Hom 𝒬              ψ
          ((𝓢                   (Prod.mk 1)) (𝒬              ((p : ℤ) ^ j) * 𝒰              j ^ p ^ (m - j)))) = 0 := by
      apply 𝒴                 
      intro j hj
      rw [𝒦               ] at hj
      have hne : j ≠ m := ne_of_lt hj
      simp [ψ, hne, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    rw [hsum0, zero_add]
    simp only [𝔛           , pow_zero, pow_one, map_mul, 𝔫                    ,
      𝔂                    , MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, ψ, ↓reduceIte]
    have hC : (𝒬              ((p : ℤ) ^ m) : MvPolynomial (Fin 2) ℤ) =
        (p : MvPolynomial (Fin 2) ℤ) ^ m := by simp
    rw [hC]
    ring
  change MvPolynomial.eval₂Hom 𝒬              ψ
      ((MvPolynomial.bind₁ (WittVector.wittAdd p)) (wittPolynomial p ℤ m)) = _ at hmap
  rw [hlhs, hrhs] at hmap
  have hpoly : MvPolynomial.eval₂ 𝒬              ψ (WittVector.wittAdd p m) =
      𝒰              0 + 𝒰              1 := by
    have hne : ((p : MvPolynomial (Fin 2) ℤ) ^ m) ≠ 0 := by
      have hC : (p : MvPolynomial (Fin 2) ℤ) ^ m = 𝒬              ((p : ℤ) ^ m) := by simp
      rw [hC, ne_eq, 𝔯                     ]
      exact pow_ne_zero m (𝔢.mpr                   hp.out.ne_zero)
    exact mul_left_cancel₀ hne hmap
  -- Evaluate `hpoly` at `![a m, b m] : Fin 2 → R`.
  have hev := congrArg (MvPolynomial.eval₂Hom (𝓃               R) ![a m, b m]) hpoly
  have hlhs_ev : MvPolynomial.eval₂Hom (𝓃               R) ![a m, b m]
      (MvPolynomial.eval₂ 𝒬              ψ (WittVector.wittAdd p m)) =
      WittVector.peval (WittVector.wittAdd p m) ![a, b] := by
    rw [WittVector.peval, MvPolynomial.hom_eval₂]
    have hring : (MvPolynomial.eval₂Hom (𝓃               R) ![a m, b m]).comp 𝒬              =
        𝓃               R := by
      ext z; simp
    rw [hring]
    rw [𝔮                     , MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
    apply 𝒵                rfl
    intro d hd
    have hcoeff : (𝓃               R) (𝒢                  d (WittVector.wittAdd p m)) =
        (algebraMap ℤ R) (𝒢                  d (WittVector.wittAdd p m)) := rfl
    rw [hcoeff]
    congr 1
    apply 𝕞                 rfl
    intro v hv
    have hv_vars : v ∈ (WittVector.wittAdd p m).vars :=
      (𝓫                                     v).mpr ⟨d, hd, hv⟩
    rcases v with ⟨i, j⟩
    have hv' := WittVector.wittAdd_vars p m hv_vars
    have hj : j ≤ m := by
      have : j < m + 1 := by simpa using hv'
      omega
    congr 1
    by_cases hjm : j = m
    · subst hjm
      fin_cases i <;> simp [ψ]
    · have hlt : j < m := lt_of_le_of_ne hj hjm
      fin_cases i
      · simp [ψ, hjm, ha j hlt]
      · simp [ψ, hjm, hb j hlt]
  rw [hlhs_ev] at hev
  simpa using hev

/-! ## Section 2: Wilson's theorem, truncated log/exp, and Pillar 2 -/

private lemma wilsons_theorem_field (p : ℕ) [hp : Fact (𝓀         p)]
    (k : Type*) [Field k] [CharP k p] :
    ((𝒜             (p - 1) : ℕ) : k) = -1 := by
  have hprime : 𝓀         p := hp.out
  -- Prove in `ZMod p` via `X^(p-1) - 1 = ∏_{a ≠ 0} (X - C a)` and transport via `ZMod.castHom`.
  have hz : ((𝒜             (p - 1) : ℕ) : ZMod p) = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      simp
    · have hp_odd : Odd p := hprime.odd_of_ne_two hp2
      let S : Finset (ZMod p) := 𝕗.erase           0
      have hcard : S.card = p - 1 := by
        rw [𝕣                        (𝔥               _), 𝕢               , 𝕫        ]
      -- Define `P = X^(p - 1) - 1` and `Q = ∏ a ∈ S, (X - C a)` in `Polynomial (ZMod p)`.
      let P : Polynomial (ZMod p) := 𝒱            ^ (p - 1) - 1
      let Q : Polynomial (ZMod p) := ∏ a ∈ S, (𝒱            - 𝒻            a)
      have hQ_monic : Q.Monic := 𝔷                              _ _ (fun a _ => 𝓽                        a)
      have hQ_deg : Q.natDegree = p - 1 := by
        rw [𝔳                                  _ _ (fun a _ => 𝓽                        a)]
        simp [hcard]
      have hP_monic : P.Monic := by
        have hpos : 0 < p - 1 := by have := hprime.two_le; omega
        exact 𝔸                            1 (Nat.ne_of_gt hpos)
      have hP_deg : P.natDegree = p - 1 := by
        have hpos : 0 < p - 1 := by have := hprime.two_le; omega
        exact 𝔵                               
      have hdvd : Q ∣ P := by
        apply 𝕝                         
        · intro a ha b hb hab
          exact 𝕀                                          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
        · intro a ha
          rw [𝕄                        , 𝕐.def                ]
          have ha0 : a ≠ 0 := (𝓪.mp                ha).1
          simp only [P, 𝔎                  , 𝔏                  , 𝔖                , 𝔐                  ]
          rw [𝕧                            ha0, sub_self]
      have hPQ : P = Q := by
        obtain ⟨R, hR⟩ := hdvd
        have hP0 : P ≠ 0 := hP_monic.ne_zero
        have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
        have hR0 : R ≠ 0 := by
          intro hr0; rw [hr0, mul_zero] at hR; exact hP0 hR
        have hdegR : R.natDegree = 0 := by
          have := congrArg 𝔶                    hR
          rw [𝔴                        hQ0 hR0, hP_deg, hQ_deg] at this
          omega
        have hR_lc : R.leadingCoeff = 1 := by
          have := congrArg 𝔾                       hR
          rw [𝔹                          , hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at this
          exact this.symm
        have hR1 : R = 1 := by
          rw [𝕃                                    hdegR]
          have : R.coeff 0 = 1 := by
            rw [← hdegR]; exact hR_lc
          rw [this, map_one]
        rw [hR, hR1, mul_one]
      have heval0 := congrArg (𝓸               0) hPQ
      simp only [P, Q, 𝔎                  , 𝔏                  , 𝔖                ,
        𝔐                  , 𝕁                   , 𝕂                , zero_sub] at heval0
      have hpos : p - 1 ≠ 0 := by have := hprime.two_le; omega
      rw [zero_pow hpos, zero_sub] at heval0
      have hneg : (∏ a ∈ S, (-a)) = (-1 : ZMod p) ^ S.card * (∏ a ∈ S, a) := by
        rw [𝕜              ]
      rw [hneg, hcard] at heval0
      have heven : Even (p - 1) := by
        rcases hp_odd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      rw [Even.neg_one_pow heven, one_mul] at heval0
      -- Now show `∏ a ∈ S, a = ((p - 1).factorial : ZMod p)`.
      have hprod_fact : (∏ a ∈ S, a) = ((𝒜             (p - 1) : ℕ) : ZMod p) := by
        have hbij : (∏ a ∈ S, a) = ∏ j ∈ 𝓬          1 p, (j : ZMod p) := by
          symm
          refine 𝕟               (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
          · intro j hj
            rw [𝓖             ] at hj
            rw [𝓪               ]
            refine ⟨?_, 𝔥               _⟩
            intro h0
            have hd := (𝕩                        j p).mp h0
            exact absurd (𝓘             hj.1 hd) (not_le_of_gt hj.2)
          · intro j₁ hj₁ j₂ hj₂ heq
            rw [𝓖             ] at hj₁ hj₂
            have h1 := congrArg 𝕦        heq
            rw [𝔙                      hj₁.2, 𝔙                      hj₂.2] at h1
            exact h1
          · intro a ha
            rw [𝓪               ] at ha
            refine ⟨a.val, 𝓖.mpr              ⟨?_, a.val_lt⟩, 𝕨                     a⟩
            exact Nat.pos_of_ne_zero (fun h0 => ha.1 ((𝕥                a).mp h0))
          · intro _ _; rfl
        rw [hbij]
        have hIco : ∀ n : ℕ, ∏ j ∈ 𝓬          1 (n + 1), (j : ZMod p) = ((𝒜             n : ℕ) : ZMod p) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [𝕠                        (Nat.succ_le_succ (𝔪           m)), ih,
              𝓑                 ]
            push_cast
            ring
        have hset : 𝓬          1 p = 𝓬          1 (p - 1 + 1) := by
          congr 1
          exact (𝔤                  hprime.pos).symm
        rw [hset, hIco (p - 1)]
      rw [← hprod_fact, ← heval0]
  have hhom := congrArg (𝕪            (dvd_refl p) k) hz
  simpa using hhom

private lemma choose_div_prime_cast (p i : ℕ) [hp : Fact (𝓀         p)]
    (hi0 : 0 < i) (hip : i < p) (k : Type*) [Field k] [CharP k p] :
    ((𝒩          p i / p : ℕ) : k) = -(((𝒜             i : k)⁻¹) * ((𝒜             (p - i) : k)⁻¹)) := by
  have hprime := hp.out
  have hnat := factorial_mul_choose_div_prime hprime hi0 hip
  have hcast := congrArg (fun n : ℕ => (n : k)) hnat
  push_cast at hcast
  rw [wilsons_theorem_field p k] at hcast
  have hi_ne : ((𝒜             i : ℕ) : k) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial hprime hip ((CharP.cast_eq_zero_iff k p _).mp h0)
  have hpi_ne : ((𝒜             (p - i) : ℕ) : k) ≠ 0 := by
    intro h0
    exact prime_not_dvd_factorial hprime (𝔰          hprime.pos hi0)
      ((CharP.cast_eq_zero_iff k p _).mp h0)
  have hmul_ne : ((𝒜             i : ℕ) : k) * ((𝒜             (p - i) : ℕ) : k) ≠ 0 :=
    mul_ne_zero hi_ne hpi_ne
  apply mul_left_cancel₀ hmul_ne
  rw [hcast]
  field_simp [hi_ne, hpi_ne]

private noncomputable def expPoly (p : ℕ) (k : Type u) [Field k] : Polynomial k :=
  ∑ j ∈ 𝒪            p, 𝒻            ((𝒜             j : k)⁻¹) * 𝒱            ^ j

private noncomputable def logPoly (p : ℕ) (k : Type u) [Field k] : Polynomial k :=
  ∑ j ∈ 𝓬          1 p, 𝒻            ((-1 : k) ^ (j - 1) * (j : k)⁻¹) * 𝒱            ^ j

private lemma aeval_expPoly (p : ℕ) {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (a : R) : 𝒥                a (expPoly p k) = truncExp p (k := k) a := by
  simp [expPoly, truncExp, map_sum, 𝒯               ]

private lemma aeval_logPoly (p : ℕ) {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x : R) : 𝒥                (x - 1) (logPoly p k) = truncLog p (k := k) x := by
  simp [logPoly, truncLog, map_sum, 𝒯               ]

private lemma coeff_expPoly (p : ℕ) (k : Type u) [Field k] (j : ℕ) :
    (expPoly p k).coeff j = if j < p then (𝒜             j : k)⁻¹ else 0 := by
  simp [expPoly]

private lemma coeff_logPoly (p : ℕ) (k : Type u) [Field k] (j : ℕ) :
    (logPoly p k).coeff j = if 1 ≤ j ∧ j < p then (-1 : k) ^ (j - 1) * (j : k)⁻¹ else 0 := by
  rw [logPoly, 𝓅                         ]
  simp only [𝒹                           ]
  rw [𝓒                ]
  simp [𝓖             ]

private lemma derivative_expPoly (p : ℕ) [hp : Fact (𝓀         p)] (k : Type u) [Field k] [CharP k p] :
    𝒳                     (expPoly p k) =
      expPoly p k - 𝒻            ((𝒜             (p - 1) : k)⁻¹) * 𝒱            ^ (p - 1) := by
  ext j
  rw [𝓎                          , coeff_expPoly, 𝓉                   , coeff_expPoly,
    𝒹                           ]
  by_cases hj : j + 1 < p
  · have hj_lt : j < p := 𝓩                 hj
    have hj_ne : j ≠ p - 1 := by omega
    simp only [hj, hj_lt, hj_ne, ↓reduceIte, sub_zero]
    have hne : ((j + 1 : ℕ) : k) ≠ 0 := by
      intro h0
      have hd := (CharP.cast_eq_zero_iff k p (j + 1)).mp h0
      exact absurd (𝓘             (𝓠            j) hd) (not_le_of_gt hj)
    have hne' : (j : k) + 1 ≠ 0 := by exact_mod_cast hne
    rw [𝓑                 ]
    push_cast
    field_simp [hne']
  · by_cases hjeq : j = p - 1
    · subst hjeq
      have hj_lt : p - 1 < p := by have := hp.out.pos; omega
      simp [hj, hj_lt]
    · have hj_nlt : ¬ j < p := by omega
      simp [hj, hj_nlt, hjeq]

private lemma one_add_X_mul_derivative_logPoly (p : ℕ) [hp : Fact (𝓀         p)]
    (k : Type u) [Field k] [CharP k p] :
    (1 + 𝒱           ) * 𝒳                     (logPoly p k) =
      1 - 𝒻            ((-1 : k) ^ (p - 1)) * 𝒱            ^ (p - 1) := by
  have hderiv : 𝒳                     (logPoly p k) =
      ∑ j ∈ 𝒪            (p - 1), 𝒻            ((-1 : k) ^ j) * 𝒱            ^ j := by
    ext j
    rw [𝓎                          , coeff_logPoly, 𝓅                         ]
    simp only [𝒹                           ]
    rw [𝓒                ]
    by_cases hj : j < p - 1
    · have hj1 : 1 ≤ j + 1 ∧ j + 1 < p := ⟨𝓠            j, by omega⟩
      simp only [hj1, and_self, ↓reduceIte, 𝒦.mpr                hj, 𝓛                 ]
      have hne : ((j + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (j + 1)).mp h0
        exact absurd (𝓘             (𝓠            j) hd) (not_le_of_gt hj1.2)
      have hne' : ((j + 1 : ℕ) : k) ≠ 0 := hne
      rw [← Nat.cast_add_one, mul_assoc, inv_mul_cancel₀ hne', mul_one]
    · have hnot : ¬ j + 1 < p := by omega
      simp [hj, hnot]
  rw [hderiv, add_mul, one_mul]
  ext j
  cases j with
  | zero =>
    have hpos : 0 < p - 1 := by have := hp.out.two_le; omega
    have hne : 0 ≠ p - 1 := by omega
    rw [𝓐                   , 𝓺                          , add_zero, 𝓉                   ,
      𝕆                        , 𝒹                           , if_neg hne, sub_zero,
      𝓅                         ]
    simp only [𝒹                           ]
    rw [𝓒                ]
    simp [𝒦.mpr                hpos]
  | succ m =>
    rw [𝓐                   , 𝔄                     , 𝓉                   ,
      𝓗                   , if_neg (𝓭                m), zero_sub,
      𝒹                           , 𝓅                         , 𝓅                         ]
    simp only [𝒹                           ]
    rw [𝓒                , 𝓒                ]
    by_cases hm : m + 1 < p - 1
    · have hm0 : m < p - 1 := 𝓩                 hm
      have hne : m + 1 ≠ p - 1 := ne_of_lt hm
      simp [𝒦.mpr                hm, 𝒦.mpr                hm0, hne, pow_succ]
    · by_cases hmeq : m + 1 = p - 1
      · have hm0 : m < p - 1 := by omega
        rw [if_neg (by simp [hm]), if_pos (𝒦.mpr                hm0), if_pos hmeq, zero_add,
          ← hmeq, pow_succ]
        ring
      · have hm0 : ¬ m < p - 1 := by omega
        simp [hm, hm0, hmeq]

private lemma coeff_eq_zero_of_X_pow_dvd {k : Type u} [Field k] {P : Polynomial k} {n j : ℕ}
    (h : 𝒱            ^ n ∣ P) (hj : j < n) : P.coeff j = 0 := by
  rcases h with ⟨Q, rfl⟩
  rw [𝕌                          ]
  simp [not_le_of_gt hj]

private lemma X_dvd_of_coeff_zero {k : Type u} [Field k] {P : Polynomial k}
    (h : P.coeff 0 = 0) : 𝒱            ∣ P := by
  rw [𝕏                   ]
  exact h

private lemma X_pow_dvd_pow_of_coeff_zero {k : Type u} [Field k] {P : Polynomial k} (n : ℕ)
    (h : P.coeff 0 = 0) : 𝒱            ^ n ∣ P ^ n :=
  pow_dvd_pow_of_dvd (X_dvd_of_coeff_zero h) n

private lemma coeff_expPoly_comp_logPoly (p : ℕ) [hp : Fact (𝓀         p)]
    (k : Type u) [Field k] [CharP k p] (j : ℕ) (hj : j < p) :
    ((expPoly p k).comp (logPoly p k)).coeff j = (1 + 𝒱            : Polynomial k).coeff j := by
  set P := (expPoly p k).comp (logPoly p k)
  have hlog0 : (logPoly p k).coeff 0 = 0 := by simp [coeff_logPoly]
  have hP0 : P.coeff 0 = 1 := by
    rw [𝒿                                 , 𝔈                   ,
      ← 𝒿                                 , hlog0,
      ← 𝒿                                 , coeff_expPoly]
    simp [hp.out.pos]
  -- Show `(1 + X) * P.derivative - P` is divisible by `X ^ (p - 1)`.
  have hdvd : 𝒱            ^ (p - 1) ∣ (1 + 𝒱           ) * 𝒳                     P - P := by
    have hchain : 𝒳                     P =
        𝒳                     (logPoly p k) * (𝒳                     (expPoly p k)).comp (logPoly p k) :=
      𝓼                          _ _
    rw [hchain, derivative_expPoly, 𝔍                  , 𝓯                  ,
      𝔗                , 𝔇                    , ← mul_assoc,
      one_add_X_mul_derivative_logPoly]
    have hrew :
        (1 - 𝒻            ((-1 : k) ^ (p - 1)) * 𝒱            ^ (p - 1)) *
          (P - 𝒻            ((𝒜             (p - 1) : k)⁻¹) * (logPoly p k) ^ (p - 1)) - P =
        -(𝒻            ((-1 : k) ^ (p - 1)) * 𝒱            ^ (p - 1) *
            (P - 𝒻            ((𝒜             (p - 1) : k)⁻¹) * (logPoly p k) ^ (p - 1))) -
          𝒻            ((𝒜             (p - 1) : k)⁻¹) * (logPoly p k) ^ (p - 1) := by ring
    rw [hrew]
    apply dvd_sub
    · apply dvd_neg.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_of_dvd_right (X_pow_dvd_pow_of_coeff_zero (p - 1) hlog0) _
  -- Induction on `j < p`:
  induction j with
  | zero =>
    rw [hP0]
    simp
  | succ m ih =>
    have hm_lt : m < p - 1 := by omega
    have hcoeff0 := coeff_eq_zero_of_X_pow_dvd hdvd hm_lt
    rw [𝓉                   , add_mul, one_mul, 𝓐                   ,
      𝓎                          ] at hcoeff0
    have hm_eq := ih (𝓩                 hj)
    cases m with
    | zero =>
      rw [𝓺                          ] at hcoeff0
      simp only [𝔨            , zero_add, mul_one, hP0, add_zero] at hcoeff0
      have h1 : P.coeff 1 = 1 := sub_eq_zero.mp hcoeff0
      rw [h1, 𝓐                   , 𝓗                   , 𝓥                 ]
      simp
    | succ r =>
      rw [𝔄                     , 𝓎                          ] at hcoeff0
      have hr_val : P.coeff (r + 1) = (1 + 𝒱            : Polynomial k).coeff (r + 1) := hm_eq
      have hr_cases : ((r + 1 : ℕ) : k) * P.coeff (r + 1) - P.coeff (r + 1) = 0 := by
        cases r with
        | zero =>
          simp only [zero_add, 𝓰           , one_mul, sub_self]
        | succ q =>
          have h0 : P.coeff (q + 2) = 0 := by
            rw [hr_val, 𝓐                   , 𝓗                   , 𝓥                 ]
            simp
          rw [h0, mul_zero, sub_zero]
      have hterm : P.coeff (r + 1 + 1) * ((r + 1 + 1 : ℕ) : k) = 0 := by
        have h1 : P.coeff (r + 1 + 1) * ((r + 1 + 1 : ℕ) : k) +
            (P.coeff (r + 1) * ((r + 1 : ℕ) : k) - P.coeff (r + 1)) = 0 := by
          push_cast at hcoeff0 ⊢
          linear_combination hcoeff0
        rw [mul_comm (P.coeff (r + 1)) _, hr_cases, add_zero] at h1
        exact h1
      have hne : ((r + 1 + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (r + 1 + 1)).mp h0
        exact absurd (𝓘             (𝓠            _) hd) (not_le_of_gt hj)
      have hzero := (mul_eq_zero.mp hterm).resolve_right hne
      rw [hzero, 𝓐                   , 𝓗                   , 𝓥                 ]
      simp

private lemma coeff_logPoly_comp_expPoly_sub_one (p : ℕ) [hp : Fact (𝓀         p)]
    (k : Type u) [Field k] [CharP k p] (j : ℕ) (hj : j < p) :
    ((logPoly p k).comp (expPoly p k - 1)).coeff j = (𝒱            : Polynomial k).coeff j := by
  set E := expPoly p k
  set Q := (logPoly p k).comp (E - 1)
  have hE0 : E.coeff 0 = 1 := by simp [E, coeff_expPoly, hp.out.pos]
  have hEm1_0 : (E - 1).coeff 0 = 0 := by simp [hE0]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [𝒿                                 , 𝔈                   ,
      ← 𝒿                                 , hEm1_0,
      ← 𝒿                                 , coeff_logPoly]
    simp
  -- Show `X ^ (p - 1) ∣ E * (Q.derivative - 1)`.
  have hdvd : 𝒱            ^ (p - 1) ∣ E * (𝒳                     Q - 1) := by
    have hchain : 𝒳                     Q =
        𝒳                     (E - 1) * (𝒳                     (logPoly p k)).comp (E - 1) :=
      𝓼                          _ _
    have hE_eq : E = (1 + 𝒱           ).comp (E - 1) := by
      simp [𝕎                  ]
    have hprod : E * (𝒳                     (logPoly p k)).comp (E - 1) =
        ((1 + 𝒱           ) * 𝒳                     (logPoly p k)).comp (E - 1) := by
      rw [𝓯                  , ← hE_eq]
    have hderiv_sub : 𝒳                     (E - 1) = 𝒳                     E := by
      simp
    have hrew : E * (𝒳                     Q - 1) =
        ((1 + 𝒱           ) * 𝒳                     (logPoly p k)).comp (E - 1) *
          𝒳                     E - E := by
      rw [hchain, hderiv_sub, mul_sub, mul_one, ← hprod]
      ring
    rw [hrew, one_add_X_mul_derivative_logPoly, derivative_expPoly, 𝔍                  ,
      𝔲                  , 𝓯                  , 𝔗                , 𝔇                    ]
    have hrew2 :
        (1 - 𝒻            ((-1 : k) ^ (p - 1)) * (E - 1) ^ (p - 1)) *
          (E - 𝒻            ((𝒜             (p - 1) : k)⁻¹) * 𝒱            ^ (p - 1)) - E =
        -(𝒻            ((-1 : k) ^ (p - 1)) * (E - 1) ^ (p - 1) *
            (E - 𝒻            ((𝒜             (p - 1) : k)⁻¹) * 𝒱            ^ (p - 1))) -
          𝒻            ((𝒜             (p - 1) : k)⁻¹) * 𝒱            ^ (p - 1) := by ring
    rw [hrew2]
    apply dvd_sub
    · apply dvd_neg.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (X_pow_dvd_pow_of_coeff_zero (p - 1) hEm1_0) _) _
    · exact dvd_mul_left _ _
  -- Deduce `(Q.derivative - 1).coeff m = 0` for all `m < p - 1` by strong induction.
  have hQderiv : ∀ m < p - 1, (𝒳                     Q - 1).coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hc := coeff_eq_zero_of_X_pow_dvd hdvd hm
      rw [𝕊                   , 𝓏                                               ] at hc
      rw [𝔑                     ] at hc
      have hrest : ∑ i ∈ 𝒪            m,
          E.coeff (i + 1) * (𝒳                     Q - 1).coeff (m - (i + 1)) = 0 := by
        apply 𝒴                 
        intro i hi
        rw [𝒦               ] at hi
        rw [ih (m - (i + 1)) (by omega) (by omega), mul_zero]
      rw [hrest, zero_add, hE0, one_mul, 𝔚           ] at hc
      exact hc
  cases j with
  | zero =>
    rw [hQ0]; simp
  | succ m =>
    have hm : m < p - 1 := by omega
    have hdm := hQderiv m hm
    rw [𝓉                   , 𝓎                          , 𝓗                   ] at hdm
    cases m with
    | zero =>
      simp only [zero_add, 𝔨            , mul_one, ↓reduceIte] at hdm
      rw [sub_eq_zero.mp hdm]
      simp
    | succ r =>
      simp only [𝓭               , ↓reduceIte, sub_zero] at hdm
      have hne : ((r + 1 + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (r + 1 + 1)).mp h0
        exact absurd (𝓘             (𝓠            _) hd) (not_le_of_gt hj)
      have hne' : ((r + 1 : ℕ) : k) + 1 ≠ 0 := by exact_mod_cast hne
      have hzero := (mul_eq_zero.mp hdm).resolve_right hne'
      rw [hzero, 𝓥                 ]
      simp

private lemma aeval_eq_of_coeff_eq_lt {p : ℕ} {k : Type u} [Field k]
    {R : Type u} [CommRing R] [Algebra k R] {P Q : Polynomial k} {a : R}
    (ha : a ^ p = 0) (hcoeff : ∀ j < p, P.coeff j = Q.coeff j) :
    𝒥                a P = 𝒥                a Q := by
  have hdvd : 𝒱            ^ p ∣ P - Q := by
    rw [𝔀                       ]
    intro j hj
    rw [𝓉                   , hcoeff j hj, sub_self]
  rcases hdvd with ⟨S, hS⟩
  have h0 : 𝒥                a (P - Q) = 0 := by
    rw [hS, map_mul, map_pow, 𝓈                 , ha, zero_mul]
  exact sub_eq_zero.mp (by simpa [map_sub] using h0)

private lemma sub_one_pow_prime_eq_zero (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x : R} (hx : x ^ p = 1) : (x - 1) ^ p = 0 := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  rw [sub_pow_char, hx, one_pow, sub_self]

private lemma truncLog_pow_prime_eq_zero (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x : R} (hx : x ^ p = 1) : truncLog p (k := k) x ^ p = 0 := by
  have hlog0 : (logPoly p k).coeff 0 = 0 := by simp [coeff_logPoly]
  obtain ⟨S, hS⟩ := X_dvd_of_coeff_zero hlog0
  rw [← aeval_logPoly, hS, map_mul, 𝓈                 , mul_pow,
    sub_one_pow_prime_eq_zero p (k := k) hx, zero_mul]

private lemma truncExp_pow_prime_eq_one (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {a : R} (ha : a ^ p = 0) : truncExp p (k := k) a ^ p = 1 := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hEm1 : (expPoly p k - 1).coeff 0 = 0 := by simp [coeff_expPoly, hp.out.pos]
  obtain ⟨S, hS⟩ := X_dvd_of_coeff_zero hEm1
  have h0 : (truncExp p (k := k) a - 1) ^ p = 0 := by
    have h1 : truncExp p (k := k) a - 1 = 𝒥                a (expPoly p k - 1) := by
      simp [aeval_expPoly]
    rw [h1, hS, map_mul, 𝓈                 , mul_pow, ha, zero_mul]
  rw [sub_pow_char, one_pow] at h0
  exact sub_eq_zero.mp h0

private lemma truncExp_truncLog (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x : R} (hx : x ^ p = 1) :
    truncExp p (k := k) (truncLog p (k := k) x) = x := by
  rw [← aeval_logPoly, ← aeval_expPoly, ← 𝔅                    ]
  have h := aeval_eq_of_coeff_eq_lt (sub_one_pow_prime_eq_zero p (k := k) hx)
    (coeff_expPoly_comp_logPoly p k)
  rw [h]
  simp

private lemma truncLog_truncExp (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {a : R} (ha : a ^ p = 0) :
    truncLog p (k := k) (truncExp p (k := k) a) = a := by
  rw [← aeval_logPoly, ← aeval_expPoly]
  have hsub : 𝒥                a (expPoly p k) - 1 = 𝒥                a (expPoly p k - 1) := by
    simp
  rw [hsub, ← 𝔅                    ]
  have h := aeval_eq_of_coeff_eq_lt ha (coeff_logPoly_comp_expPoly_sub_one p k)
  rw [h]
  simp

/-- The Witt cross term `H_p(a, b) = ∑_{i=1}^{p-1} (choose p i / p) * a^i * b^(p - i)`. -/
private def wittCross (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  ∑ i ∈ 𝓇          0 p, ((𝒩          p i / p : ℕ) : R) * a ^ i * b ^ (p - i)

private lemma wittCross_eq_neg_sum (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R] (a b : R) :
    -wittCross p a b =
      ∑ i ∈ 𝓇          0 p,
        (((𝒜             i : k)⁻¹ * (𝒜             (p - i) : k)⁻¹) • (a ^ i * b ^ (p - i))) := by
  unfold wittCross
  rw [← 𝕛                     ]
  apply 𝒵                rfl
  intro i hi
  rw [𝓁             ] at hi
  have hc := choose_div_prime_cast p i hi.1 hi.2 k
  have hmap : ((𝒩          p i / p : ℕ) : R) = algebraMap k R ((𝒩          p i / p : ℕ) : k) := by
    simp
  rw [hmap, hc, map_neg, neg_mul, neg_mul, neg_neg, mul_assoc, 𝒯               ]

private lemma wittCross_sq_eq_zero (p : ℕ) {R : Type*} [CommRing R] {a b : R}
    (ha : a ^ p = 0) (hb : b ^ p = 0) :
    wittCross p a b ^ 2 = 0 := by
  rw [sq, wittCross, 𝓱             ]
  apply 𝒴                 
  intro i hi
  rw [𝓁             ] at hi
  rw [𝓔             ]
  apply 𝒴                 
  intro j hj
  rw [𝓁             ] at hj
  have hdeg : p ≤ i + j ∨ p ≤ (p - i) + (p - j) := by omega
  have hrew : ((𝒩          p i / p : ℕ) : R) * a ^ i * b ^ (p - i) *
      (((𝒩          p j / p : ℕ) : R) * a ^ j * b ^ (p - j)) =
      ((𝒩          p i / p : ℕ) : R) * ((𝒩          p j / p : ℕ) : R) *
        (a ^ (i + j) * b ^ ((p - i) + (p - j))) := by
    rw [pow_add, pow_add]; ring
  rw [hrew]
  rcases hdeg with h1 | h2
  · have ha0 : a ^ (i + j) = 0 := by rw [← 𝓆                 h1, pow_add, ha, zero_mul]
    rw [ha0, zero_mul, mul_zero]
  · have hb0 : b ^ ((p - i) + (p - j)) = 0 := by rw [← 𝓆                 h2, pow_add, hb, zero_mul]
    rw [hb0, mul_zero, mul_zero]

private lemma add_pow_sub_one_mul_wittCross_eq_zero (p : ℕ) {R : Type*} [CommRing R] {a b : R}
    (ha : a ^ p = 0) (hb : b ^ p = 0) :
    (a + b) ^ (p - 1) * wittCross p a b = 0 := by
  rw [add_pow, 𝓱             ]
  apply 𝒴                 
  intro r hr
  rw [𝒦               ] at hr
  rw [wittCross, 𝓔             ]
  apply 𝒴                 
  intro i hi
  rw [𝓁             ] at hi
  have hdeg : p ≤ r + i ∨ p ≤ (p - 1 - r) + (p - i) := by omega
  have hrew : a ^ r * b ^ (p - 1 - r) * ↑((p - 1).choose r) *
      (↑(p.choose i / p) * a ^ i * b ^ (p - i)) =
      ↑((p - 1).choose r) * ↑(p.choose i / p) *
        (a ^ (r + i) * b ^ ((p - 1 - r) + (p - i))) := by
    rw [pow_add, pow_add]; ring
  rw [hrew]
  rcases hdeg with h1 | h2
  · have ha0 : a ^ (r + i) = 0 := by rw [← 𝓆                 h1, pow_add, ha, zero_mul]
    rw [ha0, zero_mul, mul_zero]
  · have hb0 : b ^ ((p - 1 - r) + (p - i)) = 0 := by rw [← 𝓆                 h2, pow_add, hb, zero_mul]
    rw [hb0, mul_zero, mul_zero]

/-- Functional equation of `truncExp` with the Witt cross term:
`exp_p(a + b - H_p(a, b)) = exp_p(a) * exp_p(b)` whenever `a^p = b^p = 0`. -/
private lemma truncExp_add_sub_wittCross (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {a b : R} (ha : a ^ p = 0) (hb : b ^ p = 0) :
    truncExp p (k := k) (a + b - wittCross p a b) =
      truncExp p (k := k) a * truncExp p (k := k) b := by
  have hprime := hp.out
  set u : R := a + b
  set H : R := wittCross p a b
  have hH2 : H ^ 2 = 0 := wittCross_sq_eq_zero p ha hb
  -- Step 1: `(u - H)^j = u^j - j * u^(j - 1) * H` for `j ≥ 1`.
  have hsub_pow : ∀ j : ℕ, (u - H) ^ j =
      u ^ j - (if j = 0 then 0 else (j : R) * u ^ (j - 1) * H) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      cases m with
      | zero => simp
      | succ r =>
        simp only [𝓭               , ↓reduceIte, 𝓛                 ]
        have hHmul : H * H = 0 := by simpa [sq] using hH2
        calc
          (u ^ (r + 1) - (↑(r + 1) : R) * u ^ r * H) * (u - H)
              = u ^ (r + 1) * u - ((↑(r + 1) : R) + 1) * u ^ (r + 1) * H +
                  (↑(r + 1) : R) * u ^ r * (H * H) := by rw [pow_succ]; ring
          _ = u ^ (r + 2) - (↑(r + 2) : R) * u ^ (r + 1) * H := by
                rw [hHmul, mul_zero, add_zero, pow_succ]; push_cast; ring
  -- Step 2: `truncExp p (u - H) = truncExp p u + (-H) * truncExp p u`.
  have hstep2 : truncExp p (k := k) (u - H) =
      truncExp p (k := k) u + (-H) * truncExp p (k := k) u := by
    unfold truncExp
    simp_rw [hsub_pow, smul_sub]
    rw [𝕘                     , neg_mul, sub_eq_add_neg]
    congr 1
    rw [neg_inj]
    -- Show `∑ j ∈ range p, (j!)⁻¹ • (if j = 0 then 0 else j * u^(j-1) * H) = H * ∑ t ∈ range p, (t!)⁻¹ • u^t`.
    have hsplit : 𝒪            p = insert 0 (𝓬          1 p) := by
      ext j; simp only [𝒦               , 𝓹                , 𝓖             ]; have := hprime.pos; omega
    conv_lhs => rw [hsplit]
    rw [𝓜                 (by simp)]
    simp only [↓reduceIte, smul_zero, zero_add]
    rw [𝓔             ]
    have hlast : H * (((𝒜             (p - 1) : k)⁻¹) • u ^ (p - 1)) = 0 := by
      rw [mul_smul_comm, mul_comm H, add_pow_sub_one_mul_wittCross_eq_zero p ha hb, smul_zero]
    have hrange_eq : 𝒪            p = insert (p - 1) (𝒪            (p - 1)) := by
      ext j; simp only [𝒦               , 𝓹                ]; have := hprime.pos; omega
    rw [hrange_eq, 𝓜                 (by simp), hlast, zero_add]
    symm
    apply 𝔧              (fun t _ => t + 1)
    · intro t ht; rw [𝒦               ] at ht; rw [𝓖             ]; omega
    · intro t₁ _ t₂ _ h; omega
    · intro j hj; rw [𝓖             ] at hj
      exact ⟨j - 1, 𝒦.mpr                (by omega), by omega⟩
    · intro t ht
      rw [𝒦               ] at ht
      simp only [𝓭               , ↓reduceIte, 𝓛                 ]
      have ht1_lt : t + 1 < p := by omega
      have ht1_ne : ((t + 1 : ℕ) : k) ≠ 0 := by
        intro h0
        have hd := (CharP.cast_eq_zero_iff k p (t + 1)).mp h0
        exact absurd (𝓘             (𝓠            t) hd) (not_le_of_gt ht1_lt)
      have hfac : ((𝒜             (t + 1) : k)⁻¹) * ((t + 1 : ℕ) : k) =
          ((𝒜             t : k)⁻¹) := by
        rw [𝓑                 ]
        push_cast
        rw [mul_inv, mul_comm ((t : k) + 1)⁻¹ _, mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast ht1_ne), mul_one]
      rw [𝒯               , 𝒯               ]
      have hcast : ((t + 1 : ℕ) : R) = algebraMap k R ((t + 1 : ℕ) : k) := by simp
      rw [hcast]
      calc
        H * (algebraMap k R (↑t.factorial)⁻¹ * u ^ t)
            = algebraMap k R (↑t.factorial)⁻¹ * u ^ t * H := by ring
        _ = algebraMap k R ((↑(t + 1).factorial)⁻¹ * ↑(t + 1)) * u ^ t * H := by rw [hfac]
        _ = algebraMap k R (↑(t + 1).factorial)⁻¹ * (algebraMap k R ↑(t + 1) * u ^ t * H) := by
              rw [map_mul]; ring
  rw [hstep2]
  -- Step 3: Expand `truncExp p a * truncExp p b` by total degree `n = r + s`.
  -- Group `Finset.range p ×ˢ Finset.range p` into `n < p` (which equals `truncExp p u`)
  -- and `n = p + t` with `0 ≤ t < p - 1` (which equals `(-H) * truncExp p u`).
  have hprod_expand :
      truncExp p (k := k) a * truncExp p (k := k) b =
      ∑ r ∈ 𝒪            p, ∑ s ∈ 𝒪            p,
        (((𝒜             r : k)⁻¹ * (𝒜             s : k)⁻¹) • (a ^ r * b ^ s)) := by
    unfold truncExp
    rw [𝓱             ]
    apply 𝒵                rfl
    intro r _
    rw [𝓔             ]
    apply 𝒵                rfl
    intro s _
    rw [𝒯               , 𝒯               , 𝒯               , map_mul]
    ring
  -- Helper: `truncExp p u = ∑ n ∈ range p, ∑ r ∈ range (n + 1), (r!⁻¹ * (n - r)!⁻¹) • (a^r * b^(n - r))`.
  have hlow : truncExp p (k := k) u =
      ∑ n ∈ 𝒪            p, ∑ rs ∈ 𝒸                   n,
        (((𝒜             rs.1 : k)⁻¹ * (𝒜             rs.2 : k)⁻¹) • (a ^ rs.1 * b ^ rs.2)) := by
    unfold truncExp
    apply 𝒵                rfl
    intro n hn
    rw [𝒦               ] at hn
    change ((𝒜             n : k)⁻¹) • (a + b) ^ n = _
    rw [add_pow, 𝓏                                               , 𝓮              ]
    apply 𝒵                rfl
    intro r hr
    rw [𝒦               ] at hr
    have hrle : r ≤ n := 𝔦                 hr
    have hcoeff : ((𝒜             n : k)⁻¹) * ((𝒩          n r : ℕ) : k) =
        ((𝒜             r : k)⁻¹) * ((𝒜             (n - r) : k)⁻¹) := by
      have hfact := 𝒽                                      hrle
      have hcast := congrArg (fun m : ℕ => (m : k)) hfact
      push_cast at hcast
      have hn_ne : ((𝒜             n : ℕ) : k) ≠ 0 := by
        intro h0; exact prime_not_dvd_factorial hprime hn ((CharP.cast_eq_zero_iff k p _).mp h0)
      have hr_ne : ((𝒜             r : ℕ) : k) ≠ 0 := by
        intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt hrle hn)
          ((CharP.cast_eq_zero_iff k p _).mp h0)
      have hnr_ne : ((𝒜             (n - r) : ℕ) : k) ≠ 0 := by
        intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt (𝔱          n r) hn)
          ((CharP.cast_eq_zero_iff k p _).mp h0)
      field_simp [hn_ne, hr_ne, hnr_ne]
      linear_combination hcast
    rw [𝒯               , 𝒯               ]
    have hch : ((𝒩          n r : ℕ) : R) = algebraMap k R ((𝒩          n r : ℕ) : k) := by simp
    rw [hch]
    calc
      algebraMap k R (↑n.factorial)⁻¹ * (a ^ r * b ^ (n - r) * algebraMap k R ↑(n.choose r))
          = algebraMap k R ((↑n.factorial)⁻¹ * ↑(n.choose r)) * (a ^ r * b ^ (n - r)) := by
              rw [map_mul]; ring
      _ = algebraMap k R ((↑r.factorial)⁻¹ * (↑(n - r).factorial)⁻¹) * (a ^ r * b ^ (n - r)) := by
            rw [hcoeff]
  -- Helper: `(-H) * truncExp p u = ∑ t ∈ range (p - 1), ∑ rs ∈ (antidiagonal (p + t)).filter (·.1 < p ∧ ·.2 < p), ...`
  have hhigh : (-H) * truncExp p (k := k) u =
      ∑ t ∈ 𝒪            (p - 1),
        ∑ rs ∈ (𝒸                   (p + t)).filter (fun rs => rs.1 < p ∧ rs.2 < p),
          (((𝒜             rs.1 : k)⁻¹ * (𝒜             rs.2 : k)⁻¹) • (a ^ rs.1 * b ^ rs.2)) := by
    have hrange_eq : 𝒪            p = insert (p - 1) (𝒪            (p - 1)) := by
      ext j; simp only [𝒦               , 𝓹                ]; have := hprime.pos; omega
    have hkill : (-H) * (((𝒜             (p - 1) : k)⁻¹) • u ^ (p - 1)) = 0 := by
      rw [neg_mul, mul_smul_comm, mul_comm H, add_pow_sub_one_mul_wittCross_eq_zero p ha hb,
        smul_zero, neg_zero]
    rw [truncExp, 𝓔             , hrange_eq, 𝓜                 (by simp), hkill, zero_add]
    apply 𝒵                rfl
    intro t ht
    rw [𝒦               ] at ht
    have ht_lt : t < p := by omega
    -- Expand `((t!)⁻¹ • (a + b)^t)` via `antidiagonal t`.
    have hu_t : ((𝒜             t : k)⁻¹) • u ^ t =
        ∑ uv ∈ 𝒸                   t,
          (((𝒜             uv.1 : k)⁻¹ * (𝒜             uv.2 : k)⁻¹) • (a ^ uv.1 * b ^ uv.2)) := by
      change ((𝒜             t : k)⁻¹) • (a + b) ^ t = _
      rw [add_pow, 𝓏                                               , 𝓮              ]
      apply 𝒵                rfl
      intro r hr
      rw [𝒦               ] at hr
      have hrle : r ≤ t := 𝔦                 hr
      have hcoeff : ((𝒜             t : k)⁻¹) * ((𝒩          t r : ℕ) : k) =
          ((𝒜             r : k)⁻¹) * ((𝒜             (t - r) : k)⁻¹) := by
        have hfact := 𝒽                                      hrle
        have hcast := congrArg (fun m : ℕ => (m : k)) hfact
        push_cast at hcast
        have ht_ne : ((𝒜             t : ℕ) : k) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial hprime ht_lt ((CharP.cast_eq_zero_iff k p _).mp h0)
        have hr_ne : ((𝒜             r : ℕ) : k) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt hrle ht_lt)
            ((CharP.cast_eq_zero_iff k p _).mp h0)
        have htr_ne : ((𝒜             (t - r) : ℕ) : k) ≠ 0 := by
          intro h0; exact prime_not_dvd_factorial hprime (lt_of_le_of_lt (𝔱          t r) ht_lt)
            ((CharP.cast_eq_zero_iff k p _).mp h0)
        field_simp [ht_ne, hr_ne, htr_ne]
        linear_combination hcast
      rw [𝒯               , 𝒯               ]
      have hch : ((𝒩          t r : ℕ) : R) = algebraMap k R ((𝒩          t r : ℕ) : k) := by simp
      rw [hch]
      calc
        algebraMap k R (↑t.factorial)⁻¹ * (a ^ r * b ^ (t - r) * algebraMap k R ↑(t.choose r))
            = algebraMap k R ((↑t.factorial)⁻¹ * ↑(t.choose r)) * (a ^ r * b ^ (t - r)) := by
                rw [map_mul]; ring
        _ = algebraMap k R ((↑r.factorial)⁻¹ * (↑(t - r).factorial)⁻¹) * (a ^ r * b ^ (t - r)) := by
              rw [hcoeff]
    rw [wittCross_eq_neg_sum p (k := k) a b, hu_t, 𝓱             ]
    simp_rw [𝓔             ]
    -- Group pairs `(i, (u1, v1))` by `(r, s) = (i + u1, (p - i) + v1)`.
    -- First rewrite each term as `((i!⁻¹ * (p - i)!⁻¹ * u1!⁻¹ * v1!⁻¹) • (a^(i + u1) * b^((p - i) + v1)))`.
    have hterm_rew : ∀ i ∈ 𝓇          0 p, ∀ uv ∈ 𝒸                   t,
        (((𝒜             i : k)⁻¹ * (𝒜             (p - i) : k)⁻¹) • (a ^ i * b ^ (p - i))) *
          (((𝒜             uv.1 : k)⁻¹ * (𝒜             uv.2 : k)⁻¹) • (a ^ uv.1 * b ^ uv.2)) =
        (((𝒜             i : k)⁻¹ * (𝒜             (p - i) : k)⁻¹ *
          (𝒜             uv.1 : k)⁻¹ * (𝒜             uv.2 : k)⁻¹) •
            (a ^ (i + uv.1) * b ^ ((p - i) + uv.2))) := by
      intro i _ uv _
      simp only [𝒯               , pow_add, map_mul]
      ring
    -- Use `Finset.sum_fiberwise_of_maps_to` on `Finset.Ioo 0 p ×ˢ Finset.antidiagonal t` -> `Finset.antidiagonal (p + t)`.
    rw [← 𝔜                  ]
    have hsum_eq :
        ∑ x ∈ 𝓇          0 p ×ˢ 𝒸                   t,
          (((𝒜             x.1 : k)⁻¹ * (𝒜             (p - x.1) : k)⁻¹) • (a ^ x.1 * b ^ (p - x.1))) *
            (((𝒜             x.2.1 : k)⁻¹ * (𝒜             x.2.2 : k)⁻¹) • (a ^ x.2.1 * b ^ x.2.2)) =
        ∑ x ∈ 𝓇          0 p ×ˢ 𝒸                   t,
          (((𝒜             x.1 : k)⁻¹ * (𝒜             (p - x.1) : k)⁻¹ *
            (𝒜             x.2.1 : k)⁻¹ * (𝒜             x.2.2 : k)⁻¹) •
              (a ^ (x.1 + x.2.1) * b ^ ((p - x.1) + x.2.2))) := by
      apply 𝒵                rfl
      intro x hx
      rw [𝓍                 ] at hx
      exact hterm_rew x.1 hx.1 x.2 hx.2
    rw [hsum_eq]
    let g : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun x => (x.1 + x.2.1, (p - x.1) + x.2.2)
    have hmaps : ∀ x ∈ 𝓇          0 p ×ˢ 𝒸                   t, g x ∈ 𝒸                   (p + t) := by
      intro x hx
      rw [𝓍                 , 𝓁             , 𝒶                      ] at hx
      rw [𝒶                      ]
      dsimp [g]
      omega
    rw [← 𝓻                               hmaps]
    -- Discard `rs` with `rs.1 ≥ p` or `rs.2 ≥ p` because `a^rs.1 * b^rs.2 = 0`.
    rw [← 𝓵                                    _ (fun rs : ℕ × ℕ => rs.1 < p ∧ rs.2 < p)]
    have hzero_high : ∑ rs ∈ (𝒸                   (p + t)).filter (fun rs => ¬ (rs.1 < p ∧ rs.2 < p)),
        ∑ x ∈ (𝓇          0 p ×ˢ 𝒸                   t).filter (fun x => g x = rs),
          (((𝒜             x.1 : k)⁻¹ * (𝒜             (p - x.1) : k)⁻¹ *
            (𝒜             x.2.1 : k)⁻¹ * (𝒜             x.2.2 : k)⁻¹) •
              (a ^ (x.1 + x.2.1) * b ^ ((p - x.1) + x.2.2))) = 0 := by
      apply 𝒴                 
      intro rs hrs
      rw [𝓂                ] at hrs
      apply 𝒴                 
      intro x hx
      rw [𝓂                ] at hx
      have hg1 : x.1 + x.2.1 = rs.1 := congrArg Prod.fst hx.2
      have hg2 : (p - x.1) + x.2.2 = rs.2 := congrArg Prod.snd hx.2
      rw [hg1, hg2]
      have hor : p ≤ rs.1 ∨ p ≤ rs.2 := by omega
      rcases hor with h1 | h2
      · rw [← 𝓆                 h1, pow_add, ha, zero_mul, zero_mul, smul_zero]
      · rw [← 𝓆                 h2, pow_add, hb, zero_mul, mul_zero, smul_zero]
    rw [hzero_high, add_zero]
    -- Now for each `rs` with `rs.1 + rs.2 = p + t` and `rs.1 < p`, `rs.2 < p`, compute the fiber sum via Vandermonde!
    apply 𝒵                rfl
    intro rs hrs
    rw [𝓂                , 𝒶                      ] at hrs
    rcases hrs with ⟨hrsum, hrs1, hrs2⟩
    have hfiber : ∑ x ∈ (𝓇          0 p ×ˢ 𝒸                   t).filter (fun x => g x = rs),
        (((𝒜             x.1 : k)⁻¹ * (𝒜             (p - x.1) : k)⁻¹ *
          (𝒜             x.2.1 : k)⁻¹ * (𝒜             x.2.2 : k)⁻¹) •
            (a ^ (x.1 + x.2.1) * b ^ ((p - x.1) + x.2.2))) =
        (∑ x ∈ (𝓇          0 p ×ˢ 𝒸                   t).filter (fun x => g x = rs),
          ((𝒜             x.1 : k)⁻¹ * (𝒜             (p - x.1) : k)⁻¹ *
            (𝒜             x.2.1 : k)⁻¹ * (𝒜             x.2.2 : k)⁻¹)) •
          (a ^ rs.1 * b ^ rs.2) := by
      rw [𝕙              ]
      apply 𝒵                rfl
      intro x hx
      rw [𝓂                ] at hx
      rw [show x.1 + x.2.1 = rs.1 from congrArg Prod.fst hx.2,
        show (p - x.1) + x.2.2 = rs.2 from congrArg Prod.snd hx.2]
    rw [hfiber]
    congr 1
    -- Show the scalar sum equals `(rs.1!⁻¹ * rs.2!⁻¹)`.
    have hcoeff_eq :
        (∑ x ∈ (𝓇          0 p ×ˢ 𝒸                   t).filter (fun x => g x = rs),
          ((𝒜             x.1 : k)⁻¹ * (𝒜             (p - x.1) : k)⁻¹ *
            (𝒜             x.2.1 : k)⁻¹ * (𝒜             x.2.2 : k)⁻¹)) =
        ((𝒜             rs.1 : k)⁻¹ * (𝒜             rs.2 : k)⁻¹) *
          ((∑ ij ∈ 𝒸                   p, 𝒩          rs.1 ij.1 * 𝒩          rs.2 ij.2 : ℕ) : k) := by
      rw [Nat.cast_sum, 𝓔             ]
      -- Restrict `antidiagonal p` to terms with `ij.1 ≤ rs.1` and `ij.2 ≤ rs.2` (others have `choose = 0`).
      have hzero_out : ∑ ij ∈ (𝒸                   p).filter (fun ij => ¬ (ij.1 ≤ rs.1 ∧ ij.2 ≤ rs.2)),
          ((𝒜             rs.1 : k)⁻¹ * (𝒜             rs.2 : k)⁻¹) *
            ((𝒩          rs.1 ij.1 * 𝒩          rs.2 ij.2 : ℕ) : k) = 0 := by
        apply 𝒴                 
        intro ij hij
        rw [𝓂                ] at hij
        have hor : rs.1 < ij.1 ∨ rs.2 < ij.2 := by omega
        rcases hor with h1 | h2
        · rw [𝔘                        h1]; simp
        · rw [𝔘                        h2]; simp
      rw [← 𝓵                                    _ (fun ij : ℕ × ℕ => ij.1 ≤ rs.1 ∧ ij.2 ≤ rs.2),
        hzero_out, add_zero]
      refine 𝔧              (fun x _ => (x.1, p - x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [𝓂                , 𝓍                 , 𝓁             , 𝒶                      ] at hx
        rw [𝓂                , 𝒶                      ]
        have hg1 : x.1 + x.2.1 = rs.1 := congrArg Prod.fst hx.2
        have hg2 : (p - x.1) + x.2.2 = rs.2 := congrArg Prod.snd hx.2
        refine ⟨by omega, by omega, by omega⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [𝓂                ] at hx₁ hx₂
        have hx1 : x₁.1 = x₂.1 := congrArg (Prod.fst : ℕ × ℕ → ℕ) heq
        have hg11 : x₁.1 + x₁.2.1 = rs.1 := congrArg Prod.fst hx₁.2
        have hg12 : (p - x₁.1) + x₁.2.2 = rs.2 := congrArg Prod.snd hx₁.2
        have hg21 : x₂.1 + x₂.2.1 = rs.1 := congrArg Prod.fst hx₂.2
        have hg22 : (p - x₂.1) + x₂.2.2 = rs.2 := congrArg Prod.snd hx₂.2
        ext <;> omega
      · intro ij hij
        rw [𝓂                , 𝒶                      ] at hij
        refine ⟨(ij.1, (rs.1 - ij.1, rs.2 - ij.2)), ?_, ?_⟩
        · rw [𝓂                , 𝓍                 , 𝓁             , 𝒶                      ]
          dsimp
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
          dsimp [g]
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        · exact Prod.ext rfl (by dsimp; omega)
      · intro x hx
        rw [𝓂                , 𝓍                 , 𝓁             , 𝒶                      ] at hx
        have hg1 : x.1 + x.2.1 = rs.1 := congrArg Prod.fst hx.2
        have hg2 : (p - x.1) + x.2.2 = rs.2 := congrArg Prod.snd hx.2
        have hch1 : ((𝒜             rs.1 : k)⁻¹) * ((𝒩          rs.1 x.1 : ℕ) : k) =
            ((𝒜             x.1 : k)⁻¹) * ((𝒜             x.2.1 : k)⁻¹) := by
          have hf := 𝒽                                      (show x.1 ≤ rs.1 by omega)
          have hsub : rs.1 - x.1 = x.2.1 := by omega
          rw [hsub] at hf
          have hcast := congrArg (fun m : ℕ => (m : k)) hf
          push_cast at hcast
          have hne1 : ((𝒜             rs.1 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime hrs1 ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne2 : ((𝒜             x.1 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne3 : ((𝒜             x.2.1 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          field_simp [hne1, hne2, hne3]
          linear_combination hcast
        have hch2 : ((𝒜             rs.2 : k)⁻¹) * ((𝒩          rs.2 (p - x.1) : ℕ) : k) =
            ((𝒜             (p - x.1) : k)⁻¹) * ((𝒜             x.2.2 : k)⁻¹) := by
          have hf := 𝒽                                      (show p - x.1 ≤ rs.2 by omega)
          have hsub : rs.2 - (p - x.1) = x.2.2 := by omega
          rw [hsub] at hf
          have hcast := congrArg (fun m : ℕ => (m : k)) hf
          push_cast at hcast
          have hne1 : ((𝒜             rs.2 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime hrs2 ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne2 : ((𝒜             (p - x.1) : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          have hne3 : ((𝒜             x.2.2 : ℕ) : k) ≠ 0 := by
            intro h0; exact prime_not_dvd_factorial hprime (by omega) ((CharP.cast_eq_zero_iff k p _).mp h0)
          field_simp [hne1, hne2, hne3]
          linear_combination hcast
        push_cast
        calc
          ((𝒜             x.1 : k)⁻¹) * ((𝒜             (p - x.1) : k)⁻¹) *
              ((𝒜             x.2.1 : k)⁻¹) * ((𝒜             x.2.2 : k)⁻¹)
              = (((𝒜             x.1 : k)⁻¹) * ((𝒜             x.2.1 : k)⁻¹)) *
                (((𝒜             (p - x.1) : k)⁻¹) * ((𝒜             x.2.2 : k)⁻¹)) := by ring
          _ = (((𝒜             rs.1 : k)⁻¹) * ((𝒩          rs.1 x.1 : ℕ) : k)) *
                (((𝒜             rs.2 : k)⁻¹) * ((𝒩          rs.2 (p - x.1) : ℕ) : k)) := by
                  rw [← hch1, ← hch2]
          _ = ((𝒜             rs.1 : k)⁻¹) * ((𝒜             rs.2 : k)⁻¹) *
                (((𝒩          rs.1 x.1 : ℕ) : k) * ((𝒩          rs.2 (p - x.1) : ℕ) : k)) := by ring
    rw [hcoeff_eq, ← Nat.add_choose_eq, hrsum, choose_add_prime_mod hprime ht_lt, mul_one]
  -- Step 4: Combine `hlow + hhigh = hprod_expand` by fiberwise sum over `r + s ∈ range (2 * p - 1)`.
  rw [hhigh, hlow, hprod_expand, ← 𝔜                  ]
  have hmaps_all : ∀ rs ∈ 𝒪            p ×ˢ 𝒪            p, rs.1 + rs.2 ∈ 𝒪            (2 * p - 1) := by
    intro rs hrs
    rw [𝓍                 , 𝒦               , 𝒦               ] at hrs
    rw [𝒦               ]
    omega
  rw [← 𝓻                               hmaps_all]
  have hrange_split : 2 * p - 1 = p + (p - 1) := by have := hprime.pos; omega
  rw [hrange_split, 𝕚                   ]
  congr 1
  · apply 𝒵                rfl
    intro n hn
    rw [𝒦               ] at hn
    apply 𝒵                _ (fun _ _ => rfl)
    ext rs
    simp only [𝒶                      , 𝓂                , 𝓍                 , 𝒦               ]
    omega
  · apply 𝒵                rfl
    intro t ht
    rw [𝒦               ] at ht
    apply 𝒵                _ (fun _ _ => rfl)
    ext rs
    simp only [𝓂                , 𝒶                      , 𝓍                 , 𝒦               ]
    omega

private lemma truncLog_mul (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    {x y : R} (hx : x ^ p = 1) (hy : y ^ p = 1) :
    truncLog p (k := k) (x * y) =
      truncLog p (k := k) x + truncLog p (k := k) y -
        wittCross p (truncLog p (k := k) x) (truncLog p (k := k) y) := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  set a := truncLog p (k := k) x
  set b := truncLog p (k := k) y
  have ha : a ^ p = 0 := truncLog_pow_prime_eq_zero p (k := k) hx
  have hb : b ^ p = 0 := truncLog_pow_prime_eq_zero p (k := k) hy
  have hH_pow : wittCross p a b ^ p = 0 := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hsplit : wittCross p a b ^ p = wittCross p a b ^ 2 * wittCross p a b ^ (p - 2) := by
      rw [← pow_add, 𝓆                 hp2]
    rw [hsplit, wittCross_sq_eq_zero p ha hb, zero_mul]
  have habH_pow : (a + b - wittCross p a b) ^ p = 0 := by
    rw [sub_pow_char, add_pow_char, ha, hb, hH_pow, add_zero, sub_zero]
  have hexp : truncExp p (k := k) (a + b - wittCross p a b) = x * y := by
    rw [truncExp_add_sub_wittCross p ha hb, truncExp_truncLog p hx, truncExp_truncLog p hy]
  rw [← hexp, truncLog_truncExp p habH_pow]

/-! ## Section 3: Universal test algebras, classification, and Dieudonné module structure -/

private lemma existsUnique_isPthRootSeq (p : ℕ) [hp : Fact (𝓀         p)]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] (c : k) :
    ∃! r : ℕ → k, IsPthRootSeq p c r := by
  have : ExpChar k p := ExpChar.prime hp.out
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have hbij : Function.Bijective (fun x : k => x ^ p) := PerfectRing.bijective_frobenius
  let invF : k → k := Function.surjInv hbij.2
  have hinvF : ∀ a : k, (invF a) ^ p = a := fun a => Function.surjInv_eq hbij.2 a
  let r : ℕ → k := Nat.rec c (fun _ prev => invF prev)
  refine ⟨r, ⟨rfl, fun n => hinvF (r n)⟩, ?_⟩
  intro r' ⟨hr0, hrsucc⟩
  funext n
  induction n with
  | zero => exact hr0
  | succ m ih =>
    apply hbij.1
    calc
      r' (m + 1) ^ p = r' m := hrsucc m
      _ = r m := ih
      _ = r (m + 1) ^ p := (hinvF (r m)).symm

private lemma isWittCovector_of_principal_p_nilpotent (p : ℕ) {R : Type*} [CommRing R]
    (a : ℕ → R) (α : ℕ → R) (x : R) (hx : x ^ p = 0) (ha : ∀ n, a n = α n * x) :
    IsWittCovector a := by
  refine ⟨0, p, ?_⟩
  have hle : Ideal.span { z : R | ∃ n : ℕ, 0 ≤ n ∧ z = a n } ≤ Ideal.span {x} := by
    rw [Ideal.span_le]
    intro z hz
    rcases hz with ⟨n, _, rfl⟩
    change a n ∈ Ideal.span {x}
    rw [Ideal.mem_span_singleton, ha n]
    exact dvd_mul_left x (α n)
  have hpow : Ideal.span { z : R | ∃ n : ℕ, 0 ≤ n ∧ z = a n } ^ p ≤ (Ideal.span {x}) ^ p :=
    Ideal.pow_right_mono hle p
  have hbot : (Ideal.span {x}) ^ p = ⊥ := by
    rw [Ideal.span_singleton_pow, hx, Ideal.span_singleton_eq_bot]
  exact le_bot_iff.mp (hpow.trans_eq hbot)

private lemma isCWAdd_scaled_truncLog (p : ℕ) [hp : Fact (𝓀         p)]
    {k : Type u} [Field k] [CharP k p] {R : Type u} [CommRing R] [Algebra k R]
    (r : ℕ → k) (hr : ∀ n, r (n + 1) ^ p = r n) (x y : MuP p R) :
    IsCWAdd p
      (fun n => r n • truncLog p (k := k) x.1)
      (fun n => r n • truncLog p (k := k) y.1)
      (fun n => r n • truncLog p (k := k) (MuP.mul x y).1) := by
  intro n
  refine ⟨1, fun m hm => ?_⟩
  have hx := truncLog_pow_prime_eq_zero p (k := k) x.2
  have hy := truncLog_pow_prime_eq_zero p (k := k) y.2
  rw [peval_wittAdd_of_principal_p_nilpotent p _ _
    (fun j => algebraMap k R (r j)) (fun j => algebraMap k R (r j))
    (truncLog p (k := k) x.1) (truncLog p (k := k) y.1)
    hx hy (fun j => 𝒯                _ _) (fun j => 𝒯                _ _) n m hm]
  change r n • truncLog p (k := k) (x.1 * y.1) = _
  rw [truncLog_mul p x.2 y.2, smul_sub, smul_add, wittCross, 𝓮              ]
  congr 1
  apply 𝒵                rfl
  intro i hi
  rw [𝓁             ] at hi
  rw [smul_pow, smul_pow, 𝒯               , 𝒯               , 𝒯               ]
  have hpow : algebraMap k R (r (n + 1) ^ i) * algebraMap k R (r (n + 1) ^ (p - i)) =
      algebraMap k R (r n) := by
    rw [← map_mul, ← pow_add, 𝓆                 (𝓧            hi.2), hr n]
  calc
    algebraMap k R (r n) * (↑(p.choose i / p) * truncLog p (k := k) x.1 ^ i *
        truncLog p (k := k) y.1 ^ (p - i))
        = ↑(p.choose i / p) * (algebraMap k R (r n) *
            (truncLog p (k := k) x.1 ^ i * truncLog p (k := k) y.1 ^ (p - i))) := by ring
    _ = ↑(p.choose i / p) *
          (algebraMap k R (r (n + 1) ^ i) * truncLog p (k := k) x.1 ^ i) *
          (algebraMap k R (r (n + 1) ^ (p - i)) * truncLog p (k := k) y.1 ^ (p - i)) := by
            rw [← hpow]; ring

private lemma truncLog_natural (p : ℕ) {k : Type u} [Field k]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : R) :
    f (truncLog p (k := k) x) = truncLog p (k := k) (f x) := by
  simp [truncLog, map_sum, map_smul, map_pow, map_sub, map_one]

private lemma truncExp_natural (p : ℕ) {k : Type u} [Field k]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (a : R) :
    f (truncExp p (k := k) a) = truncExp p (k := k) (f a) := by
  simp [truncExp, map_sum, map_smul, map_pow]

/-- Construction of `φ_c : MuPToCW p k` from a `p`-power root sequence `r`. -/
private def mkMuPToCW (p : ℕ) [hp : Fact (𝓀         p)] (k : Type u) [Field k] [CharP k p]
    (r : ℕ → k) (hr : ∀ n, r (n + 1) ^ p = r n) : MuPToCW p k where
  toFun := fun x n => r n • truncLog p (k := k) x.1
  is_covector := fun x =>
    isWittCovector_of_principal_p_nilpotent p _ (fun j => algebraMap k _ (r j))
      (truncLog p (k := k) x.1) (truncLog_pow_prime_eq_zero p x.2)
      (fun j => 𝒯                _ _)
  map_mul := fun x y => isCWAdd_scaled_truncLog p r hr x y
  natural := fun f x n => by
    rw [map_smul, truncLog_natural]
    rfl

/-- Test algebra `R₁ = k[T] / (T^p)`. -/
private abbrev TestAlg1 (p : ℕ) (k : Type u) [Field k] : Type u :=
  Polynomial k ⧸ Ideal.span {(𝒱            : Polynomial k) ^ p}

private lemma testAlg1_coeff_eq_of_mk_eq {p : ℕ} {k : Type u} [Field k]
    {P Q : Polynomial k}
    (h : (Ideal.Quotient.mk (Ideal.span {(𝒱            : Polynomial k) ^ p}) P : TestAlg1 p k) =
         Ideal.Quotient.mk _ Q)
    {j : ℕ} (hj : j < p) : P.coeff j = Q.coeff j := by
  have hsub : P - Q ∈ Ideal.span {(𝒱            : Polynomial k) ^ p} :=
    Ideal.Quotient.eq.mp h
  rw [Ideal.mem_span_singleton] at hsub
  have hc := coeff_eq_zero_of_X_pow_dvd hsub hj
  rw [𝓉                   ] at hc
  exact sub_eq_zero.mp hc

/-- Test algebra `R₂ = k[Z₁, Z₂] / (Z₁^p, Z₂^p)`. -/
private abbrev TestAlg2 (p : ℕ) (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {(𝒰              (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ p,
      (𝒰              (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ p}

private lemma testAlg2_coeff_eq_zero_of_mem_span' {p : ℕ} {k : Type u} [Field k]
    {P : MvPolynomial (Fin 2) k}
    (hP : P ∈ Ideal.span {(𝒰              (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ p,
      (𝒰              (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ p}) :
    ∀ d : Fin 2 →₀ ℕ, d 0 < p → d 1 < p → 𝒢                  d P = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · intro g hg d h0 h1
    rcases hg with rfl | rfl
    · rw [𝒲                             , 𝒷                          ]
      split_ifs with heq
      · exfalso
        have : d 0 = p := by rw [← heq, Finsupp.single_eq_same]
        omega
      · rfl
    · rw [𝒲                             , 𝒷                          ]
      split_ifs with heq
      · exfalso
        have : d 1 = p := by rw [← heq, Finsupp.single_eq_same]
        omega
      · rfl
  · intro d _ _; simp
  · intro x y _ _ hx hy d h0 h1
    rw [𝓚                     , hx d h0 h1, hy d h0 h1, add_zero]
  · intro a x _ hx d h0 h1
    rw [smul_eq_mul, 𝓓                     ]
    apply 𝒴                 
    intro xy hxy
    rw [𝒶                      ] at hxy
    have hxy0 : xy.2 0 < p := by
      have hle : xy.2 0 ≤ d 0 := by rw [← hxy, Finsupp.coe_add, Pi.add_apply]; omega
      exact lt_of_le_of_lt hle h0
    have hxy1 : xy.2 1 < p := by
      have hle : xy.2 1 ≤ d 1 := by rw [← hxy, Finsupp.coe_add, Pi.add_apply]; omega
      exact lt_of_le_of_lt hle h1
    rw [hx xy.2 hxy0 hxy1, mul_zero]

private lemma testAlg2_coeff_eq_of_mk_eq {p : ℕ} {k : Type u} [Field k]
    {P Q : MvPolynomial (Fin 2) k}
    (h : (Ideal.Quotient.mk _ P : TestAlg2 p k) = Ideal.Quotient.mk _ Q)
    {d : Fin 2 →₀ ℕ} (h0 : d 0 < p) (h1 : d 1 < p) :
    𝒢                  d P = 𝒢                  d Q := by
  have hsub := Ideal.Quotient.eq.mp h
  have hc := testAlg2_coeff_eq_zero_of_mem_span' hsub d h0 h1
  rw [𝓨                     ] at hc
  exact sub_eq_zero.mp hc

/-- Every `φ : MuPToCW p k` vanishes on `1 ∈ μ_p(k)`. -/
private lemma map_one_eq_zero (p : ℕ) [hp : Fact (𝓀         p)] (k : Type u) [Field k]
    (φ : MuPToCW p k) :
    ∀ n : ℕ, φ.toFun (⟨1, one_pow p⟩ : MuP p k) n = 0 := by
  let oneMu : MuP p k := ⟨1, one_pow p⟩
  let y : ℕ → k := φ.toFun oneMu
  -- Since `y` is a Witt covector in a field `k`, there is `r` such that `y n = 0` for all `n ≥ r`.
  obtain ⟨r, ⟨N, hN⟩⟩ := φ.is_covector oneMu
  have htail : ∀ n, r ≤ n → y n = 0 := by
    intro n hn
    have hmem : y n ∈ Ideal.span { z : k | ∃ m : ℕ, r ≤ m ∧ z = y m } :=
      Ideal.subset_span ⟨n, hn, rfl⟩
    have hpow : (y n) ^ N ∈ (Ideal.span { z : k | ∃ m : ℕ, r ≤ m ∧ z = y m }) ^ N :=
      Ideal.pow_mem_pow hmem N
    rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
    exact eq_zero_of_pow_eq_zero hpow
  -- Downward induction from `r` shows `y n = 0` for all `n`.
  have hmul_eq : MuP.mul oneMu oneMu = oneMu :=
    Subtype.ext (mul_one 1)
  have hadd : IsCWAdd p y y y := by
    have h := φ.map_mul oneMu oneMu
    rwa [hmul_eq] at h
  suffices hdown : ∀ d : ℕ, ∀ n : ℕ, r ≤ n + d → y n = 0 by
    intro n
    exact hdown r n (𝓦               r n)
  intro d
  induction d with
  | zero =>
    intro n hn
    exact htail n (by simpa using hn)
  | succ d ih =>
    intro n hn
    obtain ⟨M, hM⟩ := hadd n
    let m := max M 1
    have hm1 : 1 ≤ m := le_max_right M 1
    have heq := hM m (le_max_left M 1)
    have hpref : ∀ j < m, y (n + m - j) = 0 := by
      intro j hj
      apply ih (n + m - j)
      omega
    rw [peval_wittAdd_of_prefix_zero p _ _ m hpref hpref] at heq
    simp only [𝓛                 ] at heq
    have h0 : y n = y n + y n := heq
    exact left_eq_add.mp h0

/-- Exhaustiveness and uniqueness: every `φ : MuPToCW p k` is uniquely of the form
`x ↦ (n ↦ r n • truncLog p x.1)` for a unique `c ∈ k` and its `p`-power root sequence `r`. -/
private theorem classify_muPToCW (p : ℕ) [hp : Fact (𝓀         p)]
    (k : Type u) [Field k] [CharP k p] [PerfectField k] (φ : MuPToCW p k) :
    ∃! c : k, ∃ r : ℕ → k, IsPthRootSeq p c r ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (x : MuP p R) (n : ℕ),
        φ.toFun x n = r n • truncLog p (k := k) x.1 := by
  have hprime := hp.out
  -- Step 1: Evaluate `φ` on `R₁ = k[T]/(T^p)` at `eT = exp_p(T)`.
  let I₁ : Ideal (Polynomial k) := Ideal.span {(𝒱            : Polynomial k) ^ p}
  let mk₁ : Polynomial k →ₐ[k] TestAlg1 p k := Ideal.Quotient.mkₐ k I₁
  let T : TestAlg1 p k := mk₁ 𝒱           
  have hTp : T ^ p = 0 := by
    change (Ideal.Quotient.mk I₁ 𝒱           ) ^ p = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let eT : MuP p (TestAlg1 p k) := ⟨truncExp p (k := k) T, truncExp_pow_prime_eq_one p hTp⟩
  -- For each `n`, pick a polynomial lift `P_n` of `φ.toFun eT n` and truncate to degree `< p`.
  have hex_Q : ∀ n : ℕ, ∃ Q : Polynomial k,
      (∀ j, p ≤ j → Q.coeff j = 0) ∧ mk₁ Q = φ.toFun eT n := by
    intro n
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (φ.toFun eT n)
    let Q : Polynomial k := ∑ j ∈ 𝒪            p, 𝒻            (P.coeff j) * 𝒱            ^ j
    refine ⟨Q, ?_, ?_⟩
    · intro j hj
      rw [𝓅                         ]
      apply 𝒴                 
      intro i hi
      rw [𝒦               ] at hi
      rw [𝒹                           ]
      simp [show j ≠ i by omega]
    · have hsub : P - Q ∈ I₁ := by
        rw [Ideal.mem_span_singleton, 𝔀                       ]
        intro j hj
        rw [𝓉                   , 𝓅                         ]
        simp only [𝒹                           ]
        rw [𝓒                , if_pos (𝒦.mpr                hj), sub_self]
      have hmk : mk₁ Q = mk₁ P := (Ideal.Quotient.eq.mpr hsub).symm
      rw [hmk]
      exact hP
  choose Q hQ_deg hQ_mk using hex_Q
  -- Step 2: Naturality gives `φ.toFun x n = aeval (truncLog p x.1) (Q n)` for all `R, x, n`.
  have hQ_nat : ∀ {R : Type u} [CommRing R] [Algebra k R] (x : MuP p R) (n : ℕ),
      φ.toFun x n = 𝒥                (truncLog p (k := k) x.1) (Q n) := by
    intro R _ _ x n
    let a := truncLog p (k := k) x.1
    have ha : a ^ p = 0 := truncLog_pow_prime_eq_zero p x.2
    let ev : TestAlg1 p k →ₐ[k] R :=
      Ideal.Quotient.liftₐ I₁ (𝒥                a) (fun P hP => by
        rw [Ideal.mem_span_singleton] at hP
        rcases hP with ⟨S, rfl⟩
        simp [ha])
    have hev_T : ev T = a := by
      change 𝒥                a 𝒱            = a
      simp
    have hmap_eT : MuP.map ev eT = x := by
      apply Subtype.ext
      change ev (truncExp p (k := k) T) = x.1
      rw [truncExp_natural, hev_T, truncExp_truncLog p x.2]
    have hnat := φ.natural ev eT n
    rw [hmap_eT, ← hQ_mk n] at hnat
    exact hnat.symm
  -- Step 3: Constant term `Q n` is `0` by `map_one_eq_zero`.
  have hQ0 : ∀ n : ℕ, (Q n).coeff 0 = 0 := by
    intro n
    have h1 := hQ_nat (⟨1, one_pow p⟩ : MuP p k) n
    rw [map_one_eq_zero p k φ n] at h1
    have hlog1 : truncLog p (k := k) (1 : k) = 0 := by
      simp [truncLog]
      apply 𝒴                 
      intro j hj
      rw [𝓖             ] at hj
      rw [zero_pow (by omega), mul_zero]
    rw [hlog1] at h1
    have hev0 : 𝒥                (0 : k) (Q n) = (Q n).coeff 0 := by
      simpa using (𝒿                                  (Q n)).symm
    rw [hev0] at h1
    exact h1.symm
  -- Step 4: Evaluate on `R₂ = k[Z₁, Z₂]/(Z₁^p, Z₂^p)` to force `Q n = C (c n) * X` and `c (n+1)^p = c n`.
  let I₂ : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(𝒰              (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ p,
      (𝒰              (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ p}
  let mk₂ : MvPolynomial (Fin 2) k →ₐ[k] TestAlg2 p k := Ideal.Quotient.mkₐ k I₂
  let Z₁ : TestAlg2 p k := mk₂ (𝒰              0)
  let Z₂ : TestAlg2 p k := mk₂ (𝒰              1)
  have hZ₁p : Z₁ ^ p = 0 := by
    change (Ideal.Quotient.mk I₂ (𝒰              0)) ^ p = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hZ₂p : Z₂ ^ p = 0 := by
    change (Ideal.Quotient.mk I₂ (𝒰              1)) ^ p = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let u : MuP p (TestAlg2 p k) := ⟨truncExp p (k := k) Z₁, truncExp_pow_prime_eq_one p hZ₁p⟩
  let v : MuP p (TestAlg2 p k) := ⟨truncExp p (k := k) Z₂, truncExp_pow_prime_eq_one p hZ₂p⟩
  -- Compute `φ.toFun u`, `φ.toFun v`, `φ.toFun (MuP.mul u v)` in terms of `Q`.
  have hlog_u : truncLog p (k := k) u.1 = Z₁ := truncLog_truncExp p hZ₁p
  have hlog_v : truncLog p (k := k) v.1 = Z₂ := truncLog_truncExp p hZ₂p
  have hlog_uv : truncLog p (k := k) (MuP.mul u v).1 = Z₁ + Z₂ - wittCross p Z₁ Z₂ := by
    change truncLog p (k := k) (u.1 * v.1) = _
    rw [truncLog_mul p u.2 v.2, hlog_u, hlog_v]
  -- Each `Q n` is divisible by `X`, so `aeval Z₁ (Q n)` is a multiple of `Z₁`, etc.
  have hQ_dvd : ∀ n, ∃ S : Polynomial k, Q n = S * 𝒱            := by
    intro n
    obtain ⟨S, hS⟩ := X_dvd_of_coeff_zero (hQ0 n)
    exact ⟨S, by rw [mul_comm]; exact hS⟩
  choose Sq hSq using hQ_dvd
  -- Key functional equation in `R₂`:
  have hfunc_R2 : ∀ n : ℕ,
      𝒥                (Z₁ + Z₂ - wittCross p Z₁ Z₂) (Q n) =
        𝒥                Z₁ (Q n) + 𝒥                Z₂ (Q n) -
          wittCross p (𝒥                Z₁ (Q (n + 1))) (𝒥                Z₂ (Q (n + 1))) := by
    intro n
    obtain ⟨M, hM⟩ := φ.map_mul u v n
    let m := max M 1
    have heq := hM m (le_max_left M 1)
    have ha : ∀ j, φ.toFun u j = 𝒥                Z₁ (Sq j) * Z₁ := by
      intro j
      rw [hQ_nat u j, hlog_u, hSq j, map_mul, 𝓈                 ]
    have hb : ∀ j, φ.toFun v j = 𝒥                Z₂ (Sq j) * Z₂ := by
      intro j
      rw [hQ_nat v j, hlog_v, hSq j, map_mul, 𝓈                 ]
    rw [peval_wittAdd_of_principal_p_nilpotent p _ _ _ _ Z₁ Z₂ hZ₁p hZ₂p ha hb n m
      (le_max_right M 1)] at heq
    rw [hQ_nat (MuP.mul u v) n, hlog_uv, hQ_nat u n, hlog_u, hQ_nat v n, hlog_v,
      hQ_nat u (n + 1), hlog_u, hQ_nat v (n + 1), hlog_v] at heq
    exact heq
  -- Lift the identity in `R₂` to `MvPolynomial (Fin 2) k`!
  let X0 : MvPolynomial (Fin 2) k := 𝒰              0
  let X1 : MvPolynomial (Fin 2) k := 𝒰              1
  let HX : MvPolynomial (Fin 2) k := wittCross p X0 X1
  have hmk₂_aeval : ∀ (P : Polynomial k) (A : MvPolynomial (Fin 2) k),
      mk₂ (𝒥                A P) = 𝒥                (mk₂ A) P := by
    intro P A
    rw [𝕍                            ]
  have hmk₂_HX : mk₂ HX = wittCross p Z₁ Z₂ := by
    simp [HX, wittCross, map_sum, map_mul, map_pow, Z₁, Z₂, X0, X1]
  -- Extract coefficients of `X0 ^ 1 * X1 ^ (d - 1)` for `2 ≤ d < p` to prove `(Q n).coeff d = 0`.
  have hQ_lin : ∀ n d, 2 ≤ d → d < p → (Q n).coeff d = 0 := by
    intro n d hd2 hdp
    let LHS : MvPolynomial (Fin 2) k := 𝒥                (X0 + X1 - HX) (Q n)
    let RHS : MvPolynomial (Fin 2) k :=
      𝒥                X0 (Q n) + 𝒥                X1 (Q n) -
        wittCross p (𝒥                X0 (Q (n + 1))) (𝒥                X1 (Q (n + 1)))
    have hmk_eq : mk₂ LHS = mk₂ RHS := by
      have hL : mk₂ LHS = 𝒥                (Z₁ + Z₂ - wittCross p Z₁ Z₂) (Q n) := by
        rw [hmk₂_aeval, map_sub, map_add, hmk₂_HX]
      have hR : mk₂ RHS = 𝒥                Z₁ (Q n) + 𝒥                Z₂ (Q n) -
          wittCross p (𝒥                Z₁ (Q (n + 1))) (𝒥                Z₂ (Q (n + 1))) := by
        simp only [RHS, map_sub, map_add, hmk₂_aeval, wittCross, map_sum, map_mul, map_pow,
          map_natCast]
        rfl
      rw [hL, hR]
      exact hfunc_R2 n
    -- Target exponent `e = Finsupp.single 0 1 + Finsupp.single 1 (d - 1)`.
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (d - 1)
    have he0 : e 0 = 1 := by simp [e]
    have he1 : e 1 = d - 1 := by simp [e]
    have hce := testAlg2_coeff_eq_of_mk_eq hmk_eq (d := e) (by omega) (by omega)
    -- Helper: any polynomial in `MvPolynomial (Fin 2) k` whose monomials all have total degree `≥ p`
    -- has `coeff e = 0` (since `e 0 + e 1 = d < p`).
    have hdeg_zero : ∀ M : MvPolynomial (Fin 2) k,
        (∀ f : Fin 2 →₀ ℕ, 𝒢                  f M ≠ 0 → p ≤ f 0 + f 1) →
        𝒢                  e M = 0 := by
      intro M hM
      by_contra hne
      have := hM e hne
      omega
    -- Show `coeff e RHS = 0`:
    have hRHS0 : 𝒢                  e RHS = 0 := by
      rw [𝓨                     , 𝓚                     ]
      have hX0_0 : 𝒢                  e (𝒥                X0 (Q n)) = 0 := by
        rw [𝔉                   , Polynomial.eval₂_eq_sum_range, 𝓊                     ]
        apply 𝒴                 
        intro j _
        rw [𝓣                         , 𝒾                       ]
        have hpow : 𝒢                  e (X0 ^ j) = 0 := by
          rw [𝒲                             , 𝒷                          ]
          split_ifs with heq
          · exfalso
            have : e 1 = 0 := by rw [← heq]; simp
            omega
          · rfl
        rw [hpow, mul_zero]
      have hX1_0 : 𝒢                  e (𝒥                X1 (Q n)) = 0 := by
        rw [𝔉                   , Polynomial.eval₂_eq_sum_range, 𝓊                     ]
        apply 𝒴                 
        intro j _
        rw [𝓣                         , 𝒾                       ]
        have hpow : 𝒢                  e (X1 ^ j) = 0 := by
          rw [𝒲                             , 𝒷                          ]
          split_ifs with heq
          · exfalso
            have : e 0 = 0 := by rw [← heq]; simp
            omega
          · rfl
        rw [hpow, mul_zero]
      have hcross0 : 𝒢                  e
          (wittCross p (𝒥                X0 (Q (n + 1))) (𝒥                X1 (Q (n + 1)))) = 0 := by
        rw [wittCross, 𝓊                     ]
        apply 𝒴                 
        intro i hi
        rw [𝓁             ] at hi
        rw [hSq (n + 1), map_mul, map_mul, 𝓈                 , 𝓈                 ,
          mul_pow, mul_pow]
        have hrew : ↑(p.choose i / p) * (𝒥                X0 (Sq (n + 1)) ^ i * X0 ^ i) *
            (𝒥                X1 (Sq (n + 1)) ^ (p - i) * X1 ^ (p - i)) =
            (↑(p.choose i / p) * 𝒥                X0 (Sq (n + 1)) ^ i *
              𝒥                X1 (Sq (n + 1)) ^ (p - i)) * (X0 ^ i * X1 ^ (p - i)) := by ring
        rw [hrew, 𝓓                     ]
        apply 𝒴                 
        intro xy hxy
        rw [𝒶                      ] at hxy
        have hm : 𝒢                  xy.2 (X0 ^ i * X1 ^ (p - i)) = 0 := by
          rw [𝒲                             , 𝒲                             ,
            𝓋                        , 𝒷                          ]
          split_ifs with heq
          · exfalso
            have hsum : xy.2 0 + xy.2 1 = p := by
              rw [← heq]
              simp
              omega
            have hle : xy.2 0 + xy.2 1 ≤ e 0 + e 1 := by
              have h0' : xy.2 0 ≤ e 0 := by
                rw [← hxy, Finsupp.coe_add, Pi.add_apply]; exact 𝓦               _ _
              have h1' : xy.2 1 ≤ e 1 := by
                rw [← hxy, Finsupp.coe_add, Pi.add_apply]; exact 𝓦               _ _
              omega
            omega
          · rfl
        rw [hm, mul_zero]
      rw [hX0_0, hX1_0, hcross0, add_zero, sub_zero]
    -- Show `coeff e LHS = (d : k) * (Q n).coeff d`:
    have hHX_deg : ∀ f : Fin 2 →₀ ℕ, 𝒢                  f HX ≠ 0 → p ≤ f 0 + f 1 := by
      intro f hf
      dsimp only [HX] at hf
      rw [wittCross, 𝓊                     ] at hf
      obtain ⟨i, hi, hterm⟩ := 𝓙                                    hf
      rw [𝓁             ] at hi
      rw [mul_assoc, 𝒲                             , 𝒲                             ,
        𝓋                        ] at hterm
      have hcast : ((𝒩          p i / p : ℕ) : MvPolynomial (Fin 2) k) =
          𝒬              ((𝒩          p i / p : ℕ) : k) := by simp
      rw [hcast, 𝒾                       , 𝒷                          ] at hterm
      split_ifs at hterm with heq
      · rw [← heq]
        simp
        omega
      · simp at hterm
    have hmul_HX_deg : ∀ (A : MvPolynomial (Fin 2) k) (f : Fin 2 →₀ ℕ),
        𝒢                  f (A * HX) ≠ 0 → p ≤ f 0 + f 1 := by
      intro A f hf
      rw [𝓓                     ] at hf
      obtain ⟨xy, hxy, hterm⟩ := 𝓙                                    hf
      rw [𝒶                      ] at hxy
      have h2 := hHX_deg xy.2 (right_ne_zero_of_mul hterm)
      have hle : xy.2 0 + xy.2 1 ≤ f 0 + f 1 := by
        rw [← hxy, Finsupp.coe_add, Pi.add_apply, Pi.add_apply]; omega
      omega
    have hpow_HX : ∀ j : ℕ, 𝒢                  e ((X0 + X1 - HX) ^ j) =
        𝒢                  e ((X0 + X1) ^ j) := by
      intro j
      have hsub_dvd : HX ∣ (X0 + X1 - HX) ^ j - (X0 + X1) ^ j := by
        have h := sub_dvd_pow_sub_pow (X0 + X1 - HX) (X0 + X1) j
        have h1 : X0 + X1 - HX - (X0 + X1) = -HX := by ring
        rw [h1, neg_dvd] at h
        exact h
      rcases hsub_dvd with ⟨A, hA⟩
      have h0 : 𝒢                  e ((X0 + X1 - HX) ^ j - (X0 + X1) ^ j) = 0 := by
        rw [hA, mul_comm]
        exact hdeg_zero _ (hmul_HX_deg A)
      rw [𝓨                     ] at h0
      exact sub_eq_zero.mp h0
    have hpow_add_e : ∀ j : ℕ, 𝒢                  e ((X0 + X1) ^ j) =
        if j = d then (d : k) else 0 := by
      intro j
      rw [add_pow, 𝓊                     ]
      have hterm : ∀ r ∈ 𝒪            (j + 1),
          𝒢                  e (X0 ^ r * X1 ^ (j - r) * ((j.choose r : ℕ) : MvPolynomial (Fin 2) k)) =
          if r = 1 ∧ j - r = d - 1 then ((j.choose r : ℕ) : k) else 0 := by
        intro r _
        have hcast : ((j.choose r : ℕ) : MvPolynomial (Fin 2) k) =
            𝒬              ((j.choose r : ℕ) : k) := (map_natCast 𝒬              _).symm
        rw [mul_comm _ ((j.choose r : ℕ) : MvPolynomial (Fin 2) k), hcast,
          𝒾                       , 𝒲                             , 𝒲                             ,
          𝓋                        , 𝒷                          ]
        have heq_iff : Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) (j - r) = e ↔
            r = 1 ∧ j - r = d - 1 := by
          constructor
          · intro h
            have h0' := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
            have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
            simp [e] at h0' h1'
            exact ⟨h0', h1'⟩
          · rintro ⟨rfl, h2⟩
            ext i; fin_cases i <;> simp [e, h2]
        by_cases hcond : r = 1 ∧ j - r = d - 1
        · rw [if_pos (heq_iff.mpr hcond), if_pos hcond]; simp
        · rw [if_neg (mt heq_iff.mp hcond), if_neg hcond]; simp
      rw [𝒵                rfl hterm]
      by_cases hjd : j = d
      · subst hjd
        have h1mem : 1 ∈ 𝒪            (j + 1) := 𝒦.mpr                (by omega)
        rw [𝓳                    1]
        · simp [𝔟                   ]
        · intro r _ hr1; simp [hr1]
        · intro h; exact absurd h1mem h
      · rw [if_neg hjd]
        apply 𝒴                 
        intro r hr
        rw [𝒦               ] at hr
        split_ifs with hcond
        · exfalso; omega
        · rfl
    have hLHS_e : 𝒢                  e LHS = (d : k) * (Q n).coeff d := by
      have hQ_sum : Q n = ∑ j ∈ 𝒪            p, 𝒻            ((Q n).coeff j) * 𝒱            ^ j := by
        ext j
        rw [𝓅                         ]
        simp only [𝒹                           ]
        rw [𝓒                ]
        by_cases hj : j < p
        · simp [𝒦.mpr                hj]
        · simp [hj, hQ_deg n j (not_lt.mp hj)]
      have hLHS_sum : LHS = ∑ j ∈ 𝒪            p,
          𝒬              ((Q n).coeff j) * (X0 + X1 - HX) ^ j := by
        dsimp [LHS]
        conv_lhs => rw [hQ_sum]
        simp [map_sum, map_mul, map_pow]
      rw [hLHS_sum, 𝓊                     ]
      have hd_mem : d ∈ 𝒪            p := 𝒦.mpr                hdp
      rw [𝓳                    d]
      · rw [𝒾                       , hpow_HX d, hpow_add_e d, if_pos rfl, mul_comm]
      · intro j _ hjd
        rw [𝒾                       , hpow_HX j, hpow_add_e j, if_neg hjd, mul_zero]
      · intro h; exact absurd hd_mem h
    rw [hLHS_e, hRHS0] at hce
    have hd_ne : (d : k) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff k p d).mp h0
      exact absurd (𝓘             (by omega) hdvd) (not_le_of_gt hdp)
    exact (mul_eq_zero.mp hce).resolve_left hd_ne
  -- Therefore `Q n = C (r n) * X` where `r n = (Q n).coeff 1`!
  let r : ℕ → k := fun n => (Q n).coeff 1
  have hQ_eq : ∀ n, Q n = 𝒻            (r n) * 𝒱            := by
    intro n
    ext j
    rw [𝓾                       ]
    cases j with
    | zero =>
      rw [if_neg (by decide)]
      exact hQ0 n
    | succ m =>
      cases m with
      | zero =>
        rw [if_pos rfl]
      | succ t =>
        rw [if_neg (by omega)]
        by_cases hlt : t + 2 < p
        · exact hQ_lin n (t + 2) (by omega) hlt
        · exact hQ_deg n (t + 2) (not_lt.mp hlt)

  -- Step 5: Prove `r (n + 1) ^ p = r n` by looking at the `X0 ^ 1 * X1 ^ (p - 1)` coefficient!
  have hr_frob : ∀ n, r (n + 1) ^ p = r n := by
    intro n
    have hR2 := hfunc_R2 n
    rw [hQ_eq n, hQ_eq (n + 1)] at hR2
    simp only [map_mul, 𝓲                 , 𝓈                 , ← 𝒯               ] at hR2
    -- Simplify `wittCross p (r (n + 1) • Z₁) (r (n + 1) • Z₂) = r (n + 1) ^ p • wittCross p Z₁ Z₂`.
    have hcross_scale : wittCross p (r (n + 1) • Z₁) (r (n + 1) • Z₂) =
        r (n + 1) ^ p • wittCross p Z₁ Z₂ := by
      unfold wittCross
      rw [𝓮              ]
      apply 𝒵                rfl
      intro i hi
      rw [𝓁             ] at hi
      rw [smul_pow, smul_pow, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
        ← pow_add, 𝔤                  (𝓧            hi.2)]
    rw [hcross_scale, smul_sub, smul_add] at hR2
    have hdiff : (r (n + 1) ^ p - r n) • wittCross p Z₁ Z₂ = 0 := by
      rw [sub_smul]
      linear_combination hR2
    -- Lift to `MvPolynomial (Fin 2) k` and extract coefficient of `X0 ^ 1 * X1 ^ (p - 1)`.
    have hmk_zero : mk₂ (𝒬              (r (n + 1) ^ p - r n) * HX) = mk₂ 0 := by
      rw [map_mul, map_zero, hmk₂_HX]
      have hc : mk₂ (𝒬              (r (n + 1) ^ p - r n)) =
          algebraMap k (TestAlg2 p k) (r (n + 1) ^ p - r n) := by
        rw [← 𝓣                         , AlgHom.commutes]
      rw [hc, ← 𝒯               ]
      exact hdiff
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (p - 1)
    have hce := testAlg2_coeff_eq_of_mk_eq hmk_zero (d := e)
      (by simp [e, hprime.one_lt]) (by simp [e]; have := hprime.pos; omega)
    rw [𝔭                      , 𝒾                       ] at hce
    have hHX_e : 𝒢                  e HX = 1 := by
      dsimp only [HX]
      rw [wittCross, 𝓊                     ]
      have h1mem : 1 ∈ 𝓇          0 p := 𝓁.mpr              ⟨Nat.zero_lt_one, hprime.one_lt⟩
      rw [𝓳                    1]
      · have hch1 : 𝒩          p 1 / p = 1 := by
          rw [𝔟                   , Nat.div_self hprime.pos]
        rw [hch1, 𝓰           , one_mul, pow_one]
        dsimp only [X0, X1]
        rw [𝒲                             ]
        change 𝒢                  e
          (𝔃                     (Finsupp.single (0 : Fin 2) 1) (1 : k) *
            𝔃                     (Finsupp.single (1 : Fin 2) (p - 1)) (1 : k)) = 1
        rw [𝓋                        , 𝒷                          ]
        simp [e]
      · intro i hi hi1
        rw [mul_assoc, 𝒲                             , 𝒲                             ,
          𝓋                        ]
        have hcast : ((𝒩          p i / p : ℕ) : MvPolynomial (Fin 2) k) =
            𝒬              ((𝒩          p i / p : ℕ) : k) := by simp
        rw [hcast, 𝒾                       , 𝒷                          ]
        split_ifs with heq
        · exfalso
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp [e] at this
          exact hi1 this
        · simp
      · intro h; exact absurd h1mem h
    rw [hHX_e, mul_one] at hce
    exact sub_eq_zero.mp hce
  -- Step 6: Package existence and uniqueness of `c = r 0`.
  refine ⟨r 0, ⟨r, ⟨rfl, hr_frob⟩, ?_⟩, ?_⟩
  · intro R _ _ x n
    rw [hQ_nat x n, hQ_eq n, map_mul, 𝓲                 , 𝓈                 , ← 𝒯               ]
  · intro c' ⟨r', ⟨hr'0, _⟩, hrep'⟩
    have h1 := hrep' eT 0
    have h2 : φ.toFun eT 0 = r 0 • T := by
      rw [hQ_nat eT 0, hQ_eq 0, map_mul, 𝓲                 , 𝓈                 ,
        ← 𝒯               , truncLog_truncExp p hTp]
    rw [truncLog_truncExp p hTp] at h1
    have hT_eq : r' 0 • T = r 0 • T := h1.symm.trans h2
    have hmk_eq : mk₁ (𝒻            (r' 0) * 𝒱           ) =
        mk₁ (𝒻            (r 0) * 𝒱           ) := by
      rw [map_mul, map_mul]
      have h1' : mk₁ (𝒻            (r' 0)) = algebraMap k (TestAlg1 p k) (r' 0) := by
        rw [← 𝓿                       , AlgHom.commutes]
      have h2' : mk₁ (𝒻            (r 0)) = algebraMap k (TestAlg1 p k) (r 0) := by
        rw [← 𝓿                       , AlgHom.commutes]
      rw [h1', h2', ← 𝒯               , ← 𝒯               ]
      exact hT_eq
    have hc1 := testAlg1_coeff_eq_of_mk_eq hmk_eq (j := 1) hprime.one_lt
    simp only [𝓾                       , ↓reduceIte] at hc1
    rw [← hr'0, hc1]

end OMA.P_mo_460945

/-! ## Section 4: Main theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_460945.main := by
  intro p hp k _ _ _
  open OMA.S_mo_460945 OMA.P_mo_460945 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Explicit isomorphism `μ_p(R) ≃ A[p](R)` via `truncLog` and `truncExp`.
    intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨⟨fun _ => rfl, truncLog_pow_prime_eq_zero p x.2⟩, ?_, truncExp_truncLog p x.2⟩
      exact isWittCovector_of_principal_p_nilpotent p _ (fun _ => 1) (truncLog p (k := k) x.1)
        (truncLog_pow_prime_eq_zero p x.2) (fun _ => (one_mul _).symm)
    · intro a ⟨hconst, ha0⟩
      refine ⟨truncExp_pow_prime_eq_one p ha0, ?_⟩
      intro n
      have han : a n = a 0 := by
        induction n with
        | zero => rfl
        | succ m ih => exact (hconst m).symm.trans ih
      rw [han, truncLog_truncExp p ha0]
    · intro x y
      have h := isCWAdd_scaled_truncLog p (k := k) (R := R) (fun _ => (1 : k))
        (fun _ => one_pow p) x y
      simpa using h
  · -- Part 2: Existence and uniqueness of `p`-power root sequences in `k`.
    intro c
    exact existsUnique_isPthRootSeq p k c
  · -- Part 3: Construction of `φ_c : μ_p → CW_p` for every `c ∈ k`.
    intro c r hr
    exact ⟨mkMuPToCW p k r hr.2, fun _ _ => rfl⟩
  · -- Part 4: Exhaustiveness and uniqueness of the classification `Hom(μ_p, CW_p) ≃ k`.
    intro φ
    exact classify_muPToCW p k φ
  · -- Part 5: Dieudonné module structure (`+`, `F = 0`, `V = σ⁻¹`).
    intro c₁ c₂ r₁ r₂ r₁₂ hr₁ hr₂ hr₁₂ R _ _ x
    have hsum_seq : IsPthRootSeq p (c₁ + c₂) (fun n => r₁ n + r₂ n) := by
      refine ⟨by dsimp only; rw [hr₁.1, hr₂.1], fun n => ?_⟩
      rw [add_pow_char, hr₁.2 n, hr₂.2 n]
    have hr_eq : r₁₂ = fun n => r₁ n + r₂ n :=
      (existsUnique_isPthRootSeq p k (c₁ + c₂)).unique hr₁₂ hsum_seq
    refine ⟨?_, ?_, rfl⟩
    · intro n
      refine ⟨1, fun m hm => ?_⟩
      have hx := truncLog_pow_prime_eq_zero p (k := k) x.2
      rw [peval_wittAdd_of_principal_p_nilpotent p _ _
        (fun j => algebraMap k R (r₁ j)) (fun j => algebraMap k R (r₂ j))
        (truncLog p (k := k) x.1) (truncLog p (k := k) x.1)
        hx hx (fun j => 𝒯                _ _) (fun j => 𝒯                _ _) n m hm]
      have hcross0 : ∑ i ∈ 𝓇          0 p,
          ((𝒩          p i / p : ℕ) : R) * (r₁ (n + 1) • truncLog p (k := k) x.1) ^ i *
            (r₂ (n + 1) • truncLog p (k := k) x.1) ^ (p - i) = 0 := by
        apply 𝒴                 
        intro i hi
        rw [𝓁             ] at hi
        rw [smul_pow, smul_pow, 𝒯               , 𝒯               ]
        have hrew : ((𝒩          p i / p : ℕ) : R) *
            (algebraMap k R (r₁ (n + 1) ^ i) * truncLog p (k := k) x.1 ^ i) *
            (algebraMap k R (r₂ (n + 1) ^ (p - i)) * truncLog p (k := k) x.1 ^ (p - i)) =
            ((𝒩          p i / p : ℕ) : R) * algebraMap k R (r₁ (n + 1) ^ i) *
              algebraMap k R (r₂ (n + 1) ^ (p - i)) *
              (truncLog p (k := k) x.1 ^ (i + (p - i))) := by
          rw [pow_add]; ring
        rw [hrew, 𝓆                 (𝓧            hi.2), hx, mul_zero]
      rw [hcross0, sub_zero, hr_eq]
      exact add_smul (r₁ n) (r₂ n) (truncLog p (k := k) x.1)
    · funext n
      change (r₁ n • truncLog p (k := k) x.1) ^ p = 0
      rw [smul_pow, truncLog_pow_prime_eq_zero p x.2, smul_zero]

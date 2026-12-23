import OMAStatements.S_mo_107497
open Algebra renaming smul_def → 𝒳,algebraMap_eq_smul_one → 𝒻
open Algebra.IsAlgebraic renaming isAlgebraic → 𝒰,of_finite → 𝔜
open Finset renaming range → 𝒦,mem_range → 𝒱,mem_image_of_mem → 𝒵,mem_erase → 𝓃,mem_univ → 𝓉,mem_insert_of_mem → 𝓏,sum_eq_zero → 𝓐,univ → 𝓒,mem_insert_self → 𝓓,mem_image → 𝓗,sum_eq_single → 𝓘,induction_on → 𝓠,sum_congr → 𝓩,prod_range_succ → 𝓫,mul_sum → 𝓭,exists_min_image → 𝔄,exists_max_image → 𝔅,mem_union_right → 𝔍,sum_range_succ → 𝔐,mem_union_left → 𝔑,sum_range_add → 𝔓,disjoint_left → 𝔔,sum_insert → 𝔚,mem_insert → 𝔛,le_sup → 𝔡,univ_nonempty → 𝕒,sum_range_one → 𝕓,sum_ite_eq' → 𝕔,prod_insert → 𝕕,prod_cons → 𝕖,mem_union → 𝕗,mem_singleton_self → 𝕘,mem_cons_self → 𝕙,mem_cons_of_mem → 𝕚,add_sum_erase → 𝕛
open Fintype renaming sum_equiv → 𝔙,prod_equiv → 𝕐
open Function renaming comp_def → 𝓊,comp_apply → 𝔏
open List renaming ofFn → 𝓼,prod_cons → 𝔀,map_cons → 𝔇,length_cons → 𝔞,prod_nil → 𝕝,prod_eq_zero_iff → 𝕞,mem_map → 𝕟,mem_cons → 𝕠,map_nil → 𝕡,length_ofFn → 𝕢,getElem_ofFn → 𝕣,getElem_cons_zero → 𝕤,getElem_cons_succ → 𝕥
open Multiset renaming mem_cons_of_mem → 𝒥,prod_cons → 𝒪,map_cons → 𝒬,induction_on → 𝒲,mem_cons_self → 𝒶,map_map → 𝓌,map_congr → 𝓎,exists_cons_of_mem → 𝓜,mem_toFinset → 𝓪,mem_cons → 𝓴,exists_mem_of_ne_zero → 𝓸,prod_zero → 𝔒,map_zero → 𝔖,mem_map → 𝔘,prod_pos → 𝕆,prod_eq_zero_iff → 𝕊,prod → 𝕌,nodup_cons → 𝕍,card_zero → 𝕎,card_cons → 𝕏
open Nat renaming find_min' → 𝓷,le_one_iff_eq_zero_or_eq_one → 𝓻,find_spec → 𝔎,find → 𝔢
open Polynomial renaming eval_map → 𝒜,eval → 𝒞,eval_mul → 𝒢,eval_C → 𝒩,eval_sub → 𝒯,eval_X → 𝒴,coeff_eq_zero_of_natDegree_lt → 𝒷,leadingCoeff_ne_zero → 𝒸,map_ne_zero → 𝒹,eq_C_of_natDegree_eq_zero → 𝒽,IsRoot → 𝒾,eval_multiset_prod → 𝒿,natDegree_mul → 𝓀,monic_X_sub_C → 𝓁,aeval_def → 𝓂,natDegree_X_sub_C → 𝓅,eval_add → 𝓆,mem_roots → 𝓇,natDegree_map_eq_of_injective → 𝓈,derivative_map → 𝓋,natDegree_modByMonic_lt → 𝓍,natDegree_C → 𝓑,natDegree → 𝓔,modByMonic_add_div → 𝓖,natDegree_sub_le → 𝓙,map_mul → 𝓚,finsetSum_coeff → 𝓛,dvd_iff_isRoot → 𝓢,derivative_mul → 𝓣,natDegree_one → 𝓥,coeff_X_pow → 𝓦,coeff_C_mul → 𝓧,eq_X_add_C_of_natDegree_le_one → 𝓨,natDegree_eq_zero_of_isUnit → 𝓬,map_sum → 𝓮,map_pow → 𝓯,degree_C_mul_X_pow_le → 𝓰,map_X → 𝓱,map_C → 𝓲,aeval → 𝓳,natDegree_le_of_dvd → 𝓵,monic_of_injective → 𝓶,monic_X_pow_add → 𝓹,derivative_sub → 𝓺,degree_add_le → 𝓽,derivative_X → 𝓾,derivative_C → 𝓿,coeff_sub → 𝔁,coeff_one → 𝔂,coeff_mul → 𝔃,map_map → 𝔈,coeff_X → 𝔉,coeff_C → 𝔊,nodup_roots → 𝔤,natDegree_zero → 𝔥,natDegree_mul_le → 𝔦,natDegree_mul_C → 𝔧,natDegree_add_le → 𝔨,natDegree_add_eq_right_of_natDegree_lt → 𝔩,natDegree_add_eq_left_of_degree_lt → 𝔪,natDegree_X_pow → 𝔫,natDegree_X → 𝔬,monic_one → 𝔭,map_list_prod → 𝔮,map_add → 𝔯,leadingCoeff_mul → 𝔰,leadingCoeff_C → 𝔱,isUnit_iff → 𝔲,induction_on' → 𝔳,eval_one → 𝔴,eval_monomial → 𝔵,eval_list_prod → 𝔶,eval_eq_sum_range' → 𝔷,eval_eq_sum_range → 𝔸,derivative_monomial → 𝔹,derivative_add → 𝔾,degree_X_pow → 𝕀,coeff_map → 𝕁,coeff_derivative → 𝕂,coeff_add → 𝕃,Monic → 𝕄
open Set renaming mem_singleton_iff → 𝔗


open OMA.S_mo_107497

namespace OMA.P_mo_107497

open Polynomial FirstOrder Language Valuation IsLocalRing
open scoped Pointwise IntermediateField

section FirstOrderTranslation

def PolyMin {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) : Prop :=
  ∀ P : K[X], ∃ x : K, ∀ y : K, w (P.eval x) ≤ w (P.eval y)

lemma realize_polynomialTerm_list {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) {α : Type}
    (l : List (valuedFieldLanguage.Term α)) (tx : valuedFieldLanguage.Term α)
    (assign : α → K) :
    letI := valuedFieldStructure w
    (polynomialTerm l tx).realize assign =
      ∑ i : Fin l.length, (l[i]).realize assign * (tx.realize assign) ^ (i : ℕ) := by
  letI := valuedFieldStructure w
  induction l with
  | nil =>
    simp [polynomialTerm]
    rfl
  | cons a l ih =>
    have hstep : (polynomialTerm (a :: l) tx).realize assign =
        a.realize assign + tx.realize assign * (polynomialTerm l tx).realize assign := rfl
    have hrhs : (∑ i : Fin (a :: l).length,
          ((a :: l)[i]).realize assign * (tx.realize assign) ^ (i : ℕ)) =
        ∑ i : Fin (l.length + 1),
          ((a :: l)[(i : ℕ)]'(Nat.lt_of_lt_of_eq i.isLt 𝔞.symm               )).realize assign *
            (tx.realize assign) ^ (i : ℕ) :=
      𝔙                 (finCongr 𝔞               ) _ _ (fun _ => rfl)
    rw [hstep, ih, hrhs, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, 𝕤                     ,
      Fin.val_succ, 𝕥                     , Fin.getElem_fin, 𝓭             ]
    congr 1
    refine 𝓩                rfl fun i _ => ?_
    ring

lemma realize_polynomialTerm_ofFn {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀)
    {n : ℕ} (c : Fin (n + 1) → K) (tx : valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3)))
    (assign : Empty ⊕ Fin (n + 3) → K)
    (hc : ∀ i : Fin (n + 1), assign (Sum.inr (Fin.castAdd 2 i)) = c i) :
    letI := valuedFieldStructure w
    (polynomialTerm (𝓼         fun i : Fin (n + 1) => .var (Sum.inr (Fin.castAdd 2 i))) tx).realize
        assign =
      (∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)).eval (tx.realize assign) := by
  letI := valuedFieldStructure w
  rw [realize_polynomialTerm_list]
  simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  refine 𝔙                 (finCongr 𝕢               ) _ _ fun i => ?_
  rw [Fin.getElem_fin, 𝕣                ]
  dsimp only [Term.realize]
  rw [hc, finCongr_apply_coe]
  exact congrArg (fun a => a * Term.realize assign tx ^ (i : ℕ))
    (congrArg c (Fin.ext (finCongr_apply_coe _ i).symm))

lemma sentence_iff_polyMin {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) :
    (letI := valuedFieldStructure w
     ∀ n : ℕ, 0 < n → K ⊨ polynomialSentence n) ↔ PolyMin w := by
  letI := valuedFieldStructure w
  constructor
  · intro h P
    set n := max P.natDegree 1
    have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hsat : @Sentence.Realize valuedFieldLanguage K (valuedFieldStructure w)
        (polynomialSentence n) := h n hn
    simp only [Sentence.Realize, polynomialSentence, BoundedFormula.realize_alls,
      BoundedFormula.realize_ex, BoundedFormula.realize_all] at hsat
    let c : Fin (n + 1) → K := fun i => P.coeff i
    obtain ⟨x, hx⟩ := hsat c
    refine ⟨x, fun y => ?_⟩
    have hxy := hx y
    change w ((polynomialTerm (𝓼         fun i : Fin (n + 1) =>
        .var (Sum.inr (Fin.castAdd 2 i)))
        (.var (Sum.inr (Fin.castSucc (Fin.last (n + 1)))))).realize
        (Sum.elim default (Fin.snoc (Fin.snoc c x) y))) ≤
      w ((polynomialTerm (𝓼         fun i : Fin (n + 1) =>
        .var (Sum.inr (Fin.castAdd 2 i)))
        (.var (Sum.inr (Fin.last (n + 2))))).realize
        (Sum.elim default (Fin.snoc (Fin.snoc c x) y))) at hxy
    have hP_eq : ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ) = P := by
      ext k
      simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        𝕔                 , 𝓉              , ↓reduceIte]
      by_cases hk : k < n + 1
      · have hsum : (∑ i : Fin (n + 1), if k = (i : ℕ) then c i else 0) = c ⟨k, hk⟩ := by
          rw [𝓘                    ⟨k, hk⟩]
          · simp
          · intro b _ hb
            have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
            simp [hne]
          · simp
        exact hsum
      · have hn_le : P.natDegree ≤ n := le_max_left _ _
        have hk' : P.natDegree < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt hk']
        refine 𝓐                  fun i _ => ?_
        have hne : k ≠ (i : ℕ) := fun h => hk (h ▸ i.isLt)
        simp [hne]
    have hc_assign : ∀ i : Fin (n + 1),
        (Sum.elim (default : Empty → K) (Fin.snoc (Fin.snoc c x) y))
          (Sum.inr (Fin.castAdd 2 i)) = c i := by
      intro i
      have hi : Fin.castAdd 2 i = i.castSucc.castSucc := Fin.ext rfl
      simp only [Sum.elim_inr, hi, Fin.snoc_castSucc]
    rw [realize_polynomialTerm_ofFn w c _ _ hc_assign,
      realize_polynomialTerm_ofFn w c _ _ hc_assign, hP_eq] at hxy
    have htx : Term.realize (Sum.elim (default : Empty → K) (Fin.snoc (Fin.snoc c x) y))
        (.var (Sum.inr (Fin.castSucc (Fin.last (n + 1)))) :
          valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3))) = x := by
      simp [Term.realize]
    have hty : Term.realize (Sum.elim (default : Empty → K) (Fin.snoc (Fin.snoc c x) y))
        (.var (Sum.inr (Fin.last (n + 2))) :
          valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3))) = y := by
      simp [Term.realize]
    rwa [htx, hty] at hxy
  · intro hPM n _
    simp only [Sentence.Realize, polynomialSentence, BoundedFormula.realize_alls,
      BoundedFormula.realize_ex, BoundedFormula.realize_all]
    intro c
    let P : K[X] := ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)
    obtain ⟨x, hx⟩ := hPM P
    refine ⟨x, fun y => ?_⟩
    change w ((polynomialTerm (𝓼         fun i : Fin (n + 1) =>
        .var (Sum.inr (Fin.castAdd 2 i)))
        (.var (Sum.inr (Fin.castSucc (Fin.last (n + 1)))))).realize
        (Sum.elim default (Fin.snoc (Fin.snoc c x) y))) ≤
      w ((polynomialTerm (𝓼         fun i : Fin (n + 1) =>
        .var (Sum.inr (Fin.castAdd 2 i)))
        (.var (Sum.inr (Fin.last (n + 2))))).realize
        (Sum.elim default (Fin.snoc (Fin.snoc c x) y)))
    have hc_assign : ∀ i : Fin (n + 1),
        (Sum.elim (default : Empty → K) (Fin.snoc (Fin.snoc c x) y))
          (Sum.inr (Fin.castAdd 2 i)) = c i := by
      intro i
      have hi : Fin.castAdd 2 i = i.castSucc.castSucc := Fin.ext rfl
      simp only [Sum.elim_inr, hi, Fin.snoc_castSucc]
    rw [realize_polynomialTerm_ofFn w c _ _ hc_assign,
      realize_polynomialTerm_ofFn w c _ _ hc_assign]
    have htx : Term.realize (Sum.elim (default : Empty → K) (Fin.snoc (Fin.snoc c x) y))
        (.var (Sum.inr (Fin.castSucc (Fin.last (n + 1)))) :
          valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3))) = x := by
      simp [Term.realize]
    have hty : Term.realize (Sum.elim (default : Empty → K) (Fin.snoc (Fin.snoc c x) y))
        (.var (Sum.inr (Fin.last (n + 2))) :
          valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3))) = y := by
      simp [Term.realize]
    rw [htx, hty]
    exact hx y

end FirstOrderTranslation

section ValuationExtension

lemma exists_valuationSubring_extension {K : Type u} {L : Type*} [Field K] [Field L] [Algebra K L]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) :
    ∃ B : ValuationSubring L, (B.valuation.comap (algebraMap K L)).IsEquiv w := by
  let A := w.valuationSubring
  let f : A →+* L := (algebraMap K L).comp A.subtype
  obtain ⟨B, hB1, hB2⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨B, ?_⟩
  rw [Valuation.isEquiv_iff_valuationSubring]
  have hcomap : B.comap (algebraMap K L) = A := by
    ext x
    constructor
    · intro hx
      by_contra hxA
      have hx0 : x ≠ 0 := fun h => hxA (h ▸ A.zero_mem)
      have hxinv : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
      have hnu : ¬ IsUnit (⟨x⁻¹, hxinv⟩ : A) := by
        intro hu
        obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
        have hu'' : x⁻¹ * (u : K) = 1 := congrArg Subtype.val hu'
        have : (u : K) = x := by
          calc (u : K) = x * (x⁻¹ * (u : K)) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
            _ = x := by rw [hu'', mul_one]
        exact hxA (this ▸ u.2)
      have hunitB : IsUnit (f.codRestrict B.toSubring hB1 ⟨x⁻¹, hxinv⟩) := by
        rw [isUnit_iff_exists_inv]
        refine ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
        simp only [RingHom.codRestrict_apply, f, RingHom.comp_apply, ValuationSubring.coe_subtype,
          map_inv₀, Subring.coe_mul, OneMemClass.coe_one]
        exact inv_mul_cancel₀ ((map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr hx0)
      exact hnu (IsUnit.of_map (f.codRestrict B.toSubring hB1) ⟨x⁻¹, hxinv⟩ hunitB)
    · intro hx
      exact hB1 ⟨x, hx⟩
  have hsub : (B.valuation.comap (algebraMap K L)).valuationSubring = B.comap (algebraMap K L) := by
    ext x
    simp [Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff]
  rw [hsub, hcomap]

lemma exists_valuationSubring_over {K L : Type*} [Field K] [Field L] [Algebra K L]
    (R : ValuationSubring K) :
    ∃ B : ValuationSubring L, B.comap (algebraMap K L) = R := by
  obtain ⟨B, hB⟩ := exists_valuationSubring_extension (L := L) R.valuation
  refine ⟨B, ?_⟩
  rw [Valuation.isEquiv_iff_valuationSubring] at hB
  ext x
  have h1 : x ∈ B.comap (algebraMap K L) ↔
      (B.valuation.comap (algebraMap K L)) x ≤ 1 := by
    simp [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]
  have h2 : x ∈ R ↔ R.valuation x ≤ 1 := (ValuationSubring.valuation_le_one_iff R x).symm
  rw [h1, h2]
  have hmem : x ∈ (B.valuation.comap (algebraMap K L)).valuationSubring ↔
      x ∈ R.valuation.valuationSubring := by rw [hB]
  simpa [Valuation.mem_valuationSubring_iff] using hmem

lemma valuationSubring_pow_mem_iff {E : Type*} [Field E] (B : ValuationSubring E)
    {x : E} {k : ℕ} (hk : 0 < k) : x ^ k ∈ B ↔ x ∈ B := by
  simp only [← B.valuation_le_one_iff, map_pow]
  constructor
  · intro h
    by_contra h1
    rw [not_le] at h1
    exact absurd h (not_le_of_gt (one_lt_pow₀ h1 hk.ne'))
  · intro h
    exact pow_le_one₀ zero_le h

lemma valuation_purelyInseparable_unique {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsPurelyInseparable F E] (B₁ B₂ : ValuationSubring E)
    (h : B₁.comap (algebraMap F E) = B₂.comap (algebraMap F E)) : B₁ = B₂ := by
  ext x
  let q := ringExpChar F
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem F q x
  have hpos : 0 < q ^ n := expChar_pow_pos (R := F) (ringExpChar F) n
  rw [← valuationSubring_pow_mem_iff B₁ hpos, ← valuationSubring_pow_mem_iff B₂ hpos, ← hy]
  simpa [ValuationSubring.mem_comap] using congrArg (fun S => y ∈ S) h

lemma mem_maximalIdeal_val_lt_one {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) (a : w.valuationSubring) :
    a ∈ maximalIdeal w.valuationSubring ↔ w (a : K) < 1 := by
  rw [Valuation.mem_maximalIdeal_iff]

lemma isUnit_valuationSubring_iff {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) (a : w.valuationSubring) :
    IsUnit a ↔ w (a : K) = 1 := by
  rw [← notMem_maximalIdeal, mem_maximalIdeal_val_lt_one, not_lt]
  exact ⟨fun h => le_antisymm a.2 h, fun h => h.ge⟩

lemma valuationSubring_mem_maximalIdeal_iff {E : Type*} [Field E] (B : ValuationSubring E)
    (a : E) (ha : a ∈ B) :
    (⟨a, ha⟩ : B) ∈ maximalIdeal B ↔ B.valuation a < 1 :=
  B.valuation_lt_one_iff ⟨a, ha⟩

end ValuationExtension

section ForwardDirection

private noncomputable def dist {K L : Type u} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) (α : L) (x : K) : B.ValueGroup :=
  B.valuation (algebraMap K L x - α)

private lemma exists_min_dist {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀)
    (hMax : IsAlgebraicallyMaximal w)
    (B_L : ValuationSubring (AlgebraicClosure K))
    (hBL : (B_L.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv w)
    (α : AlgebraicClosure K) :
    ∃ a : K, ∀ x : K, dist B_L α a ≤ dist B_L α x := by
  classical
  let L := AlgebraicClosure K
  let v := B_L.valuation
  by_contra hno
  push Not at hno
  have hne_alpha : ∀ x : K, algebraMap K L x ≠ α := by
    intro x hxeq
    obtain ⟨y, hy⟩ := hno x
    have h0 : dist B_L α x = 0 := by
      change B_L.valuation (algebraMap K L x - α) = 0
      rw [hxeq, sub_self, map_zero]
    rw [h0] at hy
    exact not_lt_of_ge zero_le hy
  have hdist_pos : ∀ x : K, 0 < dist B_L α x := fun x =>
    zero_lt_iff.mpr ((v.ne_zero_iff).mpr (sub_ne_zero.mpr (hne_alpha x)))
  let EvConst (R : K[X]) : Prop :=
    ∃ y₀ : K, ∀ x₁ x₂ : K, dist B_L α x₁ < dist B_L α y₀ → dist B_L α x₂ < dist B_L α y₀ →
      w (R.eval x₁) = w (R.eval x₂)
  have hroot_cases : ∀ β : L,
      (∃ y : K, dist B_L α y < v (α - β)) ∨
      (∀ x : K, v (α - β) < dist B_L α x) := by
    intro β
    by_cases h1 : ∃ y : K, dist B_L α y < v (α - β)
    · exact Or.inl h1
    · push Not at h1
      right
      intro x
      obtain ⟨y, hy⟩ := hno x
      exact lt_of_le_of_lt (h1 y) hy
  have hpoly_dichotomy : ∀ R : K[X],
      (EvConst R ∧ (R ≠ 0 → ∃ y₀ : K, ∀ x : K, dist B_L α x < dist B_L α y₀ →
        R.eval x ≠ 0 ∧ ∀ r ∈ (R.map (algebraMap K L)).roots, dist B_L α x < v (α - r))) ∨
      (R ≠ 0 ∧ ¬ EvConst R ∧ ∃ y₀ : K, ∀ x₁ x₂ : K,
        dist B_L α x₁ < dist B_L α x₂ → dist B_L α x₂ < dist B_L α y₀ →
        w (R.eval x₁) < w (R.eval x₂)) := by
    intro R
    by_cases hR0 : R = 0
    · left
      refine ⟨⟨0, fun _ _ _ _ => by simp [hR0]⟩, fun h => absurd hR0 h⟩
    · let RL := R.map (algebraMap K L)
      have hRL0 : RL ≠ 0 := 𝒹                      hR0
      have hsplits : RL.Splits := IsAlgClosed.splits RL
      have hprod := hsplits.eq_prod_roots
      have hfin : ∃ y₀ : K, ∀ r ∈ RL.roots,
          (∃ y : K, dist B_L α y < v (α - r)) → dist B_L α y₀ < v (α - r) := by
        have hlist : ∀ rs : Multiset L,
            ∃ y₀ : K, ∀ r ∈ rs,
              (∃ y : K, dist B_L α y < v (α - r)) → dist B_L α y₀ < v (α - r) := by
          intro rs
          induction rs using 𝒲                     with
          | empty => exact ⟨0, by simp⟩
          | @cons r rs ih =>
            obtain ⟨y₁, hy₁⟩ := ih
            by_cases hr : ∃ y : K, dist B_L α y < v (α - r)
            · obtain ⟨y₂, hy₂⟩ := hr
              by_cases hcmp : dist B_L α y₁ ≤ dist B_L α y₂
              · refine ⟨y₁, fun s hs hsex => ?_⟩
                rcases 𝓴.mp                 hs with rfl | hs'
                · exact lt_of_le_of_lt hcmp hy₂
                · exact hy₁ s hs' hsex
              · refine ⟨y₂, fun s hs hsex => ?_⟩
                rcases 𝓴.mp                 hs with rfl | hs'
                · exact hy₂
                · exact lt_trans (lt_of_not_ge hcmp) (hy₁ s hs' hsex)
            · refine ⟨y₁, fun s hs hsex => ?_⟩
              rcases 𝓴.mp                 hs with rfl | hs'
              · exact absurd hsex hr
              · exact hy₁ s hs' hsex
        exact hlist RL.roots
      obtain ⟨y₀, hy₀⟩ := hfin
      have heval_v : ∀ x : K, dist B_L α x < dist B_L α y₀ →
          v (algebraMap K L (R.eval x)) =
            v (algebraMap K L R.leadingCoeff) *
              (RL.roots.map fun r =>
                if (∃ y : K, dist B_L α y < v (α - r)) then v (α - r) else dist B_L α x).prod := by
        intro x hx
        have hev : algebraMap K L (R.eval x) = RL.eval (algebraMap K L x) := by
          rw [𝒜                  , Polynomial.eval₂_at_apply]
        rw [hev]
        conv_lhs => rw [hprod]
        simp only [𝒢                  , 𝒩                , 𝒿                            ,
          𝓌               , 𝓊                , map_mul, map_multiset_prod]
        congr 1
        · simp [RL]
        · congr 1
          refine 𝓎                  rfl fun r hr => ?_
          simp only [𝒯                  , 𝒴                , 𝒩                ]
          rcases hroot_cases r with hr1 | hr2
          · rw [if_pos hr1]
            have hlt : dist B_L α x < v (α - r) := lt_trans hx (hy₀ r hr hr1)
            have heq : algebraMap K L x - r = (algebraMap K L x - α) + (α - r) := by ring
            rw [heq, v.map_add_eq_of_lt_right hlt]
          · have hnot : ¬ ∃ y : K, dist B_L α y < v (α - r) := by
              push Not
              exact fun y => le_of_lt (hr2 y)
            rw [if_neg hnot]
            have heq : algebraMap K L x - r = (algebraMap K L x - α) + (α - r) := by ring
            rw [heq, v.map_add_eq_of_lt_left (hr2 x)]
            rfl
      by_cases hex2 : ∃ r ∈ RL.roots, ¬ ∃ y : K, dist B_L α y < v (α - r)
      · have hstrict : ∀ x₁ x₂ : K,
            dist B_L α x₁ < dist B_L α x₂ → dist B_L α x₂ < dist B_L α y₀ →
            w (R.eval x₁) < w (R.eval x₂) := by
          intro x₁ x₂ hx₁₂ hx₂
          have hx₁ : dist B_L α x₁ < dist B_L α y₀ := lt_trans hx₁₂ hx₂
          have hv1 := heval_v x₁ hx₁
          have hv2 := heval_v x₂ hx₂
          have hlt_prod :
              v (algebraMap K L (R.eval x₁)) < v (algebraMap K L (R.eval x₂)) := by
            rw [hv1, hv2]
            have hlc : 0 < v (algebraMap K L R.leadingCoeff) :=
              zero_lt_iff.mpr ((v.ne_zero_iff).mpr
                ((map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr
                  (𝒸.mpr                               hR0)))
            refine mul_lt_mul_of_pos_left ?_ hlc
            have hle_elem : ∀ r ∈ RL.roots,
                (if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₁) ≤
                (if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₂) := by
              intro r _
              split_ifs
              · exact le_rfl
              · exact le_of_lt hx₁₂
            have hpos_elem : ∀ r ∈ RL.roots,
                0 < (if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₁) := by
              intro r _
              split_ifs with hr1
              · obtain ⟨y, hy⟩ := hr1
                exact lt_of_le_of_lt zero_le hy
              · exact hdist_pos x₁
            obtain ⟨r₀, hr₀, hr₀_neg⟩ := hex2
            have hlt_r₀ :
                (if ∃ y : K, dist B_L α y < v (α - r₀) then v (α - r₀) else dist B_L α x₁) <
                (if ∃ y : K, dist B_L α y < v (α - r₀) then v (α - r₀) else dist B_L α x₂) := by
              rw [if_neg hr₀_neg, if_neg hr₀_neg]
              exact hx₁₂
            obtain ⟨t, ht⟩ := 𝓜                           hr₀
            rw [ht, 𝒬                , 𝒪                 , 𝒬                , 𝒪                 ]
            have ht_le_gen : ∀ u : Multiset L,
                (∀ r ∈ u, (if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₁) ≤
                  (if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₂)) →
                (u.map fun r =>
                  if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₁).prod ≤
                (u.map fun r =>
                  if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₂).prod := by
              intro u hu
              induction u using 𝒲                     with
              | empty => simp
              | @cons s u ih =>
                simp only [𝒬                , 𝒪                 ]
                exact mul_le_mul (hu s (𝒶                      _ _))
                  (ih fun r hr => hu r (𝒥                        hr)) zero_le zero_le
            have ht_le := ht_le_gen t fun r hr => hle_elem r (ht ▸ 𝒥                        hr)
            have ht_pos :
                0 < (t.map fun r =>
                  if ∃ y : K, dist B_L α y < v (α - r) then v (α - r) else dist B_L α x₁).prod := by
              refine 𝕆                 fun r hr => ?_
              rw [𝔘               ] at hr
              obtain ⟨s, hs, rfl⟩ := hr
              exact hpos_elem s (ht ▸ 𝒥                        hs)
            exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hlt_r₀ ht_le ht_pos zero_le
          exact (Valuation.isEquiv_iff_val_lt_val.mp hBL).mp hlt_prod
        right
        refine ⟨hR0, ?_, y₀, hstrict⟩
        intro ⟨y₁, hy₁⟩
        have hy_both : ∃ y : K, dist B_L α y < dist B_L α y₁ ∧ dist B_L α y < dist B_L α y₀ := by
          rcases le_total (dist B_L α y₁) (dist B_L α y₀) with h10 | h01
          · obtain ⟨y, hy⟩ := hno y₁
            exact ⟨y, hy, lt_of_lt_of_le hy h10⟩
          · obtain ⟨y, hy⟩ := hno y₀
            exact ⟨y, lt_of_lt_of_le hy h01, hy⟩
        obtain ⟨y, hy1, hy0⟩ := hy_both
        obtain ⟨x, hx⟩ := hno y
        exact ne_of_lt (hstrict x y hx hy0) (hy₁ x y (lt_trans hx hy1) hy1)
      · left
        push Not at hex2
        refine ⟨⟨y₀, fun x₁ x₂ hx₁ hx₂ => ?_⟩, fun _ => ⟨y₀, fun x hx => ⟨?_, fun r hr => ?_⟩⟩⟩
        · have heq_v : v (algebraMap K L (R.eval x₁)) = v (algebraMap K L (R.eval x₂)) := by
            rw [heval_v x₁ hx₁, heval_v x₂ hx₂]
            congr 1
            exact congrArg 𝕌             (𝓎                  rfl fun r hr => by
              rw [if_pos (hex2 r hr), if_pos (hex2 r hr)])
          exact (Valuation.IsEquiv.eq_iff hBL).mp heq_v
        · intro hev0
          have hv0 : v (algebraMap K L (R.eval x)) = 0 := by simp [hev0]
          rw [heval_v x hx] at hv0
          rcases mul_eq_zero.mp hv0 with hlc0 | hprod0
          · rw [v.zero_iff, map_eq_zero_iff (algebraMap K L) (RingHom.injective _)] at hlc0
            exact 𝒸.mpr                               hR0 hlc0
          · rw [𝕊                        , 𝔘               ] at hprod0
            obtain ⟨r, hr, hrg⟩ := hprod0
            rw [if_pos (hex2 r hr)] at hrg
            obtain ⟨y, hy⟩ := hex2 r hr
            rw [hrg] at hy
            exact not_lt_of_ge zero_le hy
        · exact lt_trans hx (hy₀ r hr (hex2 r hr))
  have hminpoly_not_ev : ¬ EvConst (minpoly K α) := by
    have hMP0 : minpoly K α ≠ 0 :=
      minpoly.ne_zero (𝒰                               (R := K) α).isIntegral
    have hα_root : α ∈ ((minpoly K α).map (algebraMap K L)).roots := by
      rw [𝓇                    (𝒹                      hMP0), 𝒾                ,
        𝒜                  , ← 𝓂                   , minpoly.aeval]
    rcases hpoly_dichotomy (minpoly K α) with ⟨_, hmem⟩ | ⟨_, hnev, _⟩
    · exfalso
      obtain ⟨y₀, hy₀⟩ := hmem hMP0
      obtain ⟨x, hx⟩ := hno y₀
      have hlt := (hy₀ x hx).2 α hα_root
      simp only [sub_self, map_zero] at hlt
      exact not_lt_of_ge zero_le hlt
    · exact hnev
  have hex_Q : ∃ m : ℕ, ∃ Q : K[X], Q ≠ 0 ∧ ¬ EvConst Q ∧ Q.natDegree = m :=
    ⟨(minpoly K α).natDegree, minpoly K α,
      minpoly.ne_zero (𝒰                               (R := K) α).isIntegral,
      hminpoly_not_ev, rfl⟩
  classical
  let n := 𝔢        hex_Q
  obtain ⟨Q_raw, hQraw0, hQraw_nev, hQraw_deg⟩ := 𝔎             hex_Q
  let Q := Q_raw * C (Q_raw.leadingCoeff⁻¹)
  have hQ_monic : Q.Monic := by
    rw [𝕄               , 𝔰                          , 𝔱                        ]
    exact mul_inv_cancel₀ (𝒸.mpr                               hQraw0)
  have hQ0 : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree = n := by
    dsimp only [n]
    rw [← hQraw_deg]
    exact 𝔧                          (inv_ne_zero (𝒸.mpr                               hQraw0))
  have hQ_nev : ¬ EvConst Q := by
    intro ⟨y₀, hy₀⟩
    apply hQraw_nev
    refine ⟨y₀, fun x₁ x₂ hx₁ hx₂ => ?_⟩
    have heq := hy₀ x₁ x₂ hx₁ hx₂
    simp only [Q, 𝒢                  , 𝒩                , map_mul] at heq
    have hinv0 : w (Q_raw.leadingCoeff⁻¹) ≠ 0 :=
      (w.ne_zero_iff).mpr (inv_ne_zero (𝒸.mpr                               hQraw0))
    exact mul_right_cancel₀ hinv0 heq
  have hQ_min : ∀ R : K[X], R ≠ 0 → ¬ EvConst R → Q.natDegree ≤ R.natDegree := by
    intro R hR0 hRnev
    rw [hQ_deg]
    exact 𝓷             hex_Q ⟨R, hR0, hRnev, rfl⟩
  have hQ_deg_ge2 : 2 ≤ Q.natDegree := by
    by_contra hlt
    have hle1 : Q.natDegree ≤ 1 := by omega
    rcases 𝓻.mp                                hle1 with hd0 | hd1
    · apply hQ_nev
      refine ⟨0, fun x₁ x₂ _ _ => ?_⟩
      rw [𝒽                                    hd0]
      simp
    · apply hQ_nev
      have hQ_form : Q = X + C (Q.coeff 0) := by
        have hlc1 : Q.coeff 1 = 1 := by
          rw [← hd1]
          exact hQ_monic.coeff_natDegree
        conv_lhs => rw [𝓨                                         hle1, hlc1, map_one, one_mul]
      let a : K := -Q.coeff 0
      refine ⟨a, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      have hev : ∀ x : K, dist B_L α x < dist B_L α a →
          v (algebraMap K L (Q.eval x)) = dist B_L α a := by
        intro x hx
        rw [hQ_form]
        simp only [𝓆                  , 𝒴                , 𝒩                ]
        have hsub : algebraMap K L (x + Q.coeff 0) =
            (algebraMap K L x - α) - (algebraMap K L a - α) := by
          simp only [a, _root_.map_neg, _root_.map_add]
          ring
        rw [hsub, v.map_sub_eq_of_lt_right hx]
        rfl
      exact (Valuation.IsEquiv.eq_iff hBL).mp ((hev x₁ hx₁).trans (hev x₂ hx₂).symm)
  have hQ_irr : Irreducible Q := by
    refine ⟨fun hu => by
      obtain ⟨r, _, hr⟩ := 𝔲.mp                     hu
      rw [← hr, 𝓑                     ] at hQ_deg_ge2
      omega, fun A B hAB => ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hnA, hnB⟩ := hnot
    have hA0 : A ≠ 0 := fun h => hQ0 (by simp [hAB, h])
    have hB0 : B ≠ 0 := fun h => hQ0 (by simp [hAB, h])
    have hdegA_pos : 0 < A.natDegree := by
      by_contra h0
      have hA0' : A.natDegree = 0 := by omega
      rw [𝒽                                    hA0'] at hnA hA0
      exact hnA (isUnit_C.mpr (Ne.isUnit (by simpa using hA0)))
    have hdegB_pos : 0 < B.natDegree := by
      by_contra h0
      have hB0' : B.natDegree = 0 := by omega
      rw [𝒽                                    hB0'] at hnB hB0
      exact hnB (isUnit_C.mpr (Ne.isUnit (by simpa using hB0)))
    have hdeg_sum : Q.natDegree = A.natDegree + B.natDegree := by
      rw [hAB]
      exact 𝓀                        hA0 hB0
    have hAlt : A.natDegree < Q.natDegree := by omega
    have hBlt : B.natDegree < Q.natDegree := by omega
    have hEvA : EvConst A := by
      by_contra hnev
      exact not_lt_of_ge (hQ_min A hA0 hnev) hAlt
    have hEvB : EvConst B := by
      by_contra hnev
      exact not_lt_of_ge (hQ_min B hB0 hnev) hBlt
    obtain ⟨yA, hyA⟩ := hEvA
    obtain ⟨yB, hyB⟩ := hEvB
    apply hQ_nev
    rcases le_total (dist B_L α yA) (dist B_L α yB) with hAB_le | hBA_le
    · refine ⟨yA, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      rw [hAB]
      simp only [𝒢                  , map_mul]
      rw [hyA x₁ x₂ hx₁ hx₂, hyB x₁ x₂ (lt_of_lt_of_le hx₁ hAB_le) (lt_of_lt_of_le hx₂ hAB_le)]
    · refine ⟨yB, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      rw [hAB]
      simp only [𝒢                  , map_mul]
      rw [hyA x₁ x₂ (lt_of_lt_of_le hx₁ hBA_le) (lt_of_lt_of_le hx₂ hBA_le), hyB x₁ x₂ hx₁ hx₂]
  have h_small_ev : ∀ R : K[X], R = 0 ∨ R.natDegree < Q.natDegree → EvConst R := by
    intro R hR
    rcases hR with rfl | hdeg
    · exact ⟨0, fun _ _ _ _ => by simp⟩
    · by_contra hnev
      have hR0 : R ≠ 0 := fun h => hnev ⟨0, fun _ _ _ _ => by simp [h]⟩
      exact not_lt_of_ge (hQ_min R hR0 hnev) hdeg
  let : Fact (Irreducible Q) := ⟨hQ_irr⟩
  let E := AdjoinRoot Q
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis hQ0).finite
  have : Algebra.IsAlgebraic K E := 𝔜                             K E
  let constVal (R : K[X]) : Γ₀ :=
    if h : EvConst R then w (R.eval (Classical.choose (hno (Classical.choose h)))) else 0
  have hconstVal_eq : ∀ R : K[X], ∀ y : K,
      (∀ x₁ x₂ : K, dist B_L α x₁ < dist B_L α y → dist B_L α x₂ < dist B_L α y →
        w (R.eval x₁) = w (R.eval x₂)) →
      ∀ x : K, dist B_L α x < dist B_L α y → w (R.eval x) = constVal R := by
    intro R y hy x hx
    have hEv : EvConst R := ⟨y, hy⟩
    simp only [constVal, dif_pos hEv]
    set y' := Classical.choose hEv
    have hy' := Classical.choose_spec hEv
    set x₀ := Classical.choose (hno y')
    have hx₀ : dist B_L α x₀ < dist B_L α y' := Classical.choose_spec (hno y')
    have hz : ∃ z : K, dist B_L α z < dist B_L α y ∧ dist B_L α z < dist B_L α y' := by
      rcases le_total (dist B_L α y) (dist B_L α y') with h1 | h2
      · obtain ⟨z, hz⟩ := hno y
        exact ⟨z, hz, lt_of_lt_of_le hz h1⟩
      · obtain ⟨z, hz⟩ := hno y'
        exact ⟨z, lt_of_lt_of_le hz h2, hz⟩
    obtain ⟨z, hzy, hzy'⟩ := hz
    exact (hy x z hx hzy).trans (hy' z x₀ hzy' hx₀)
  have hconstVal_C : ∀ c : K, constVal (C c) = w c := by
    intro c
    simpa [𝒩                ] using
      (hconstVal_eq (C c) 0 (fun _ _ _ _ => by simp) _ (Classical.choose_spec (hno 0))).symm
  have hQ_ne1 : Q ≠ 1 := by
    intro h
    rw [h, 𝓥                       ] at hQ_deg_ge2
    omega
  have hrep_exists : ∀ z : E, ∃ R : K[X], R.natDegree < Q.natDegree ∧ AdjoinRoot.mk Q R = z := by
    intro z
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨r %ₘ Q, 𝓍                                  r hQ_monic hQ_ne1, ?_⟩
    rw [AdjoinRoot.mk_eq_mk]
    have hdiv := 𝓖                             r Q
    have hsub : r %ₘ Q - r = -(Q * (r /ₘ Q)) := by
      calc r %ₘ Q - r = r %ₘ Q - (r %ₘ Q + Q * (r /ₘ Q)) := by rw [hdiv]
        _ = -(Q * (r /ₘ Q)) := by ring
    rw [hsub]
    exact dvd_neg.mpr (dvd_mul_right Q _)
  let rep (z : E) : K[X] := Classical.choose (hrep_exists z)
  have hrep_deg : ∀ z : E, (rep z).natDegree < Q.natDegree := fun z =>
    (Classical.choose_spec (hrep_exists z)).1
  have hrep_mk : ∀ z : E, AdjoinRoot.mk Q (rep z) = z := fun z =>
    (Classical.choose_spec (hrep_exists z)).2
  have hrep_unique : ∀ R₁ R₂ : K[X], R₁.natDegree < Q.natDegree → R₂.natDegree < Q.natDegree →
      AdjoinRoot.mk Q R₁ = AdjoinRoot.mk Q R₂ → R₁ = R₂ := by
    intro R₁ R₂ h1 h2 hmk
    rw [AdjoinRoot.mk_eq_mk] at hmk
    by_contra hne
    have hle := 𝓵                              hmk (sub_ne_zero.mpr hne)
    have hlt : (R₁ - R₂).natDegree < Q.natDegree :=
      lt_of_le_of_lt (𝓙                           R₁ R₂) (max_lt h1 h2)
    exact not_lt_of_ge hle hlt
  have hconstVal_mul_mod : ∀ R₁ R₂ : K[X],
      R₁.natDegree < Q.natDegree → R₂.natDegree < Q.natDegree →
      constVal ((R₁ * R₂) %ₘ Q) = constVal R₁ * constVal R₂ := by
    intro R₁ R₂ h1 h2
    let R₁₂ := (R₁ * R₂) %ₘ Q
    let A := (R₁ * R₂) /ₘ Q
    have hdiv : R₁₂ + Q * A = R₁ * R₂ := 𝓖                             (R₁ * R₂) Q
    have h12_deg : R₁₂.natDegree < Q.natDegree :=
      𝓍                                  (R₁ * R₂) hQ_monic hQ_ne1
    have hA_deg : A = 0 ∨ A.natDegree < Q.natDegree := by
      by_cases hA0 : A = 0
      · exact Or.inl hA0
      · right
        have hQA_deg : (Q * A).natDegree = Q.natDegree + A.natDegree :=
          𝓀                        hQ0 hA0
        have hmul_le : (R₁ * R₂).natDegree ≤ R₁.natDegree + R₂.natDegree :=
          𝔦                          
        have hlt_deg : R₁₂.natDegree < (Q * A).natDegree := by omega
        have hsum_deg : (R₁₂ + Q * A).natDegree = (Q * A).natDegree :=
          𝔩                                                 hlt_deg
        rw [hdiv] at hsum_deg
        omega
    rcases eq_or_ne A 0 with hA0 | hA0
    · have hR_eq : R₁₂ = R₁ * R₂ := by simpa [hA0] using hdiv
      have hEv1 := h_small_ev R₁ (Or.inr h1)
      have hEv2 := h_small_ev R₂ (Or.inr h2)
      obtain ⟨y1, hy1⟩ := hEv1
      obtain ⟨y2, hy2⟩ := hEv2
      rcases le_total (dist B_L α y1) (dist B_L α y2) with h12 | h21
      · obtain ⟨x, hx⟩ := hno y1
        have hx2 := lt_of_lt_of_le hx h12
        have hcv1 := hconstVal_eq R₁ y1 hy1 x hx
        have hcv2 := hconstVal_eq R₂ y2 hy2 x hx2
        have hcv12 := hconstVal_eq R₁₂ y1 (fun a b ha hb => by
          rw [hR_eq]
          simp only [𝒢                  , map_mul]
          rw [hy1 a b ha hb, hy2 a b (lt_of_lt_of_le ha h12) (lt_of_lt_of_le hb h12)]) x hx
        rw [← hcv12, hR_eq, 𝒢                  , map_mul, hcv1, hcv2]
      · obtain ⟨x, hx⟩ := hno y2
        have hx1 := lt_of_lt_of_le hx h21
        have hcv1 := hconstVal_eq R₁ y1 hy1 x hx1
        have hcv2 := hconstVal_eq R₂ y2 hy2 x hx
        have hcv12 := hconstVal_eq R₁₂ y2 (fun a b ha hb => by
          rw [hR_eq]
          simp only [𝒢                  , map_mul]
          rw [hy1 a b (lt_of_lt_of_le ha h21) (lt_of_lt_of_le hb h21), hy2 a b ha hb]) x hx
        rw [← hcv12, hR_eq, 𝒢                  , map_mul, hcv1, hcv2]
    · obtain ⟨y1, hy1⟩ := h_small_ev R₁ (Or.inr h1)
      obtain ⟨y2, hy2⟩ := h_small_ev R₂ (Or.inr h2)
      obtain ⟨y12, hy12⟩ := h_small_ev R₁₂ (Or.inr h12_deg)
      obtain ⟨yA, hyA⟩ := h_small_ev A hA_deg
      have hA_pos : constVal A ≠ 0 := by
        rcases hpoly_dichotomy A with ⟨_, hmem⟩ | ⟨_, hnev, _⟩
        · obtain ⟨yA', hyA'⟩ := hmem hA0
          have hz : ∃ z : K, dist B_L α z < dist B_L α yA ∧ dist B_L α z < dist B_L α yA' := by
            rcases le_total (dist B_L α yA) (dist B_L α yA') with h | h
            · obtain ⟨z, hz⟩ := hno yA; exact ⟨z, hz, lt_of_lt_of_le hz h⟩
            · obtain ⟨z, hz⟩ := hno yA'; exact ⟨z, lt_of_lt_of_le hz h, hz⟩
          obtain ⟨z, hz1, hz2⟩ := hz
          rw [← hconstVal_eq A yA hyA z hz1, w.ne_zero_iff]
          exact (hyA' z hz2).1
        · exact absurd (h_small_ev A hA_deg) hnev
      by_contra hne
      have hy_all : ∃ y : K,
          dist B_L α y ≤ dist B_L α y1 ∧ dist B_L α y ≤ dist B_L α y2 ∧
          dist B_L α y ≤ dist B_L α y12 ∧ dist B_L α y ≤ dist B_L α yA := by
        have hmin2 : ∀ a b : K, ∃ m : K, dist B_L α m ≤ dist B_L α a ∧ dist B_L α m ≤ dist B_L α b := by
          intro a b
          rcases le_total (dist B_L α a) (dist B_L α b) with h | h
          · exact ⟨a, le_rfl, h⟩
          · exact ⟨b, h, le_rfl⟩
        obtain ⟨m1, hm1a, hm1b⟩ := hmin2 y1 y2
        obtain ⟨m2, hm2a, hm2b⟩ := hmin2 y12 yA
        obtain ⟨m, hm1, hm2⟩ := hmin2 m1 m2
        exact ⟨m, le_trans hm1 hm1a, le_trans hm1 hm1b, le_trans hm2 hm2a, le_trans hm2 hm2b⟩
      obtain ⟨y, hy_1, hy_2, hy_12, hy_A⟩ := hy_all
      apply hQ_nev
      refine ⟨y, fun x₁ x₂ hx₁ hx₂ => ?_⟩
      have hQA_val : ∀ x : K, dist B_L α x < dist B_L α y →
          w (Q.eval x) * constVal A = max (constVal R₁ * constVal R₂) (constVal R₁₂) := by
        intro x hx
        have h1x := hconstVal_eq R₁ y1 hy1 x (lt_of_lt_of_le hx hy_1)
        have h2x := hconstVal_eq R₂ y2 hy2 x (lt_of_lt_of_le hx hy_2)
        have h12x := hconstVal_eq R₁₂ y12 hy12 x (lt_of_lt_of_le hx hy_12)
        have hAx := hconstVal_eq A yA hyA x (lt_of_lt_of_le hx hy_A)
        have heq : (Q * A).eval x = (R₁ * R₂).eval x - R₁₂.eval x := by
          have : Q * A = R₁ * R₂ - R₁₂ := by
            calc Q * A = R₁₂ + Q * A - R₁₂ := by ring
              _ = R₁ * R₂ - R₁₂ := by rw [hdiv]
          rw [this, 𝒯                  ]
        have hdist_val : w ((R₁ * R₂).eval x) ≠ w (R₁₂.eval x) := by
          rw [𝒢                  , map_mul, h1x, h2x, h12x]
          exact ne_comm.mpr hne
        have hsub_val : w ((R₁ * R₂).eval x - R₁₂.eval x) =
            max (w ((R₁ * R₂).eval x)) (w (R₁₂.eval x)) := by
          rcases lt_trichotomy (w ((R₁ * R₂).eval x)) (w (R₁₂.eval x)) with hlt | heq' | hgt
          · rw [w.map_sub_eq_of_lt_right hlt, max_eq_right hlt.le]
          · exact absurd heq' hdist_val
          · rw [w.map_sub_eq_of_lt_left hgt, max_eq_left hgt.le]
        have heq_w : w ((Q * A).eval x) = w (Q.eval x) * constVal A := by
          rw [𝒢                  , map_mul, hAx]
        rw [← heq_w, heq, hsub_val, 𝒢                  , map_mul, h1x, h2x, h12x]
      have hq1 := hQA_val x₁ hx₁
      have hq2 := hQA_val x₂ hx₂
      exact mul_right_cancel₀ hA_pos (hq1.trans hq2.symm)
  let vE : Valuation E Γ₀ :=
    { toFun := fun z => constVal (rep z)
      map_zero' := by
        have hrep0 : rep 0 = 0 := hrep_unique (rep 0) 0 (hrep_deg 0)
          (by rw [𝔥                        ]; omega) (by rw [hrep_mk, map_zero])
        rw [hrep0]
        simpa using hconstVal_C 0
      map_one' := by
        have hrep1 : rep 1 = 1 := hrep_unique (rep 1) 1 (hrep_deg 1)
          (by rw [𝓥                       ]; omega) (by rw [hrep_mk, map_one])
        rw [hrep1]
        simpa using hconstVal_C 1
      map_mul' := fun z₁ z₂ => by
        have hmk : AdjoinRoot.mk Q ((rep z₁ * rep z₂) %ₘ Q) = z₁ * z₂ := by
          have hz12 : z₁ * z₂ = AdjoinRoot.mk Q (rep z₁ * rep z₂) := by
            rw [map_mul, hrep_mk z₁, hrep_mk z₂]
          rw [hz12, AdjoinRoot.mk_eq_mk]
          have hdiv := 𝓖                             (rep z₁ * rep z₂) Q
          have hsub : (rep z₁ * rep z₂) %ₘ Q - rep z₁ * rep z₂ =
              -(Q * ((rep z₁ * rep z₂) /ₘ Q)) := by
            calc (rep z₁ * rep z₂) %ₘ Q - rep z₁ * rep z₂
                = (rep z₁ * rep z₂) %ₘ Q - ((rep z₁ * rep z₂) %ₘ Q + Q * ((rep z₁ * rep z₂) /ₘ Q)) := by rw [hdiv]
              _ = -(Q * ((rep z₁ * rep z₂) /ₘ Q)) := by ring
          rw [hsub]
          exact dvd_neg.mpr (dvd_mul_right Q _)
        have hQ_ne1 : Q ≠ 1 := by
          intro h
          rw [h, 𝓥                       ] at hQ_deg_ge2
          omega
        have hrep_eq : rep (z₁ * z₂) = (rep z₁ * rep z₂) %ₘ Q :=
          hrep_unique _ _ (hrep_deg _) (𝓍                                  _ hQ_monic hQ_ne1)
            (by rw [hrep_mk, hmk])
        rw [hrep_eq]
        exact hconstVal_mul_mod (rep z₁) (rep z₂) (hrep_deg z₁) (hrep_deg z₂)
      map_add_le_max' := fun z₁ z₂ => by
        have hsum_deg : (rep z₁ + rep z₂).natDegree < Q.natDegree :=
          lt_of_le_of_lt (𝔨                           (rep z₁) (rep z₂))
            (max_lt (hrep_deg z₁) (hrep_deg z₂))
        have hrep_sum : rep (z₁ + z₂) = rep z₁ + rep z₂ :=
          hrep_unique _ _ (hrep_deg _) hsum_deg (by rw [hrep_mk, map_add, hrep_mk, hrep_mk])
        rw [hrep_sum]
        obtain ⟨y1, hy1⟩ := h_small_ev (rep z₁) (Or.inr (hrep_deg z₁))
        obtain ⟨y2, hy2⟩ := h_small_ev (rep z₂) (Or.inr (hrep_deg z₂))
        obtain ⟨y12, hy12⟩ := h_small_ev (rep z₁ + rep z₂) (Or.inr hsum_deg)
        have hy_all : ∃ y : K, dist B_L α y ≤ dist B_L α y1 ∧ dist B_L α y ≤ dist B_L α y2 ∧
            dist B_L α y ≤ dist B_L α y12 := by
          rcases le_total (dist B_L α y1) (dist B_L α y2) with h12 | h21
          · rcases le_total (dist B_L α y1) (dist B_L α y12) with h13 | h31
            · exact ⟨y1, le_rfl, h12, h13⟩
            · exact ⟨y12, h31, le_trans h31 h12, le_rfl⟩
          · rcases le_total (dist B_L α y2) (dist B_L α y12) with h23 | h32
            · exact ⟨y2, h21, le_rfl, h23⟩
            · exact ⟨y12, le_trans h32 h21, h32, le_rfl⟩
        obtain ⟨y, hy_1, hy_2, hy_12⟩ := hy_all
        obtain ⟨x, hx⟩ := hno y
        rw [← hconstVal_eq (rep z₁ + rep z₂) y12 hy12 x (lt_of_lt_of_le hx hy_12),
          ← hconstVal_eq (rep z₁) y1 hy1 x (lt_of_lt_of_le hx hy_1),
          ← hconstVal_eq (rep z₂) y2 hy2 x (lt_of_lt_of_le hx hy_2),
          𝓆                  ]
        exact w.map_add _ _ }
  have hvE_map : ∀ a : K, vE (algebraMap K E a) = w a := by
    intro a
    change constVal (rep (AdjoinRoot.mk Q (C a))) = w a
    have hrep_a : rep (AdjoinRoot.mk Q (C a)) = C a :=
      hrep_unique _ _ (hrep_deg _) (by rw [𝓑                     ]; omega) (by rw [hrep_mk])
    rw [hrep_a]
    exact hconstVal_C a
  let B := vE.valuationSubring
  have hB_equiv : (B.valuation.comap (algebraMap K E)).IsEquiv w := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro a
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    change vE (algebraMap K E a) ≤ 1 ↔ w a ≤ 1
    rw [hvE_map]
  have hB_valgrp : ∀ z : E, ∃ a : K, B.valuation (algebraMap K E a) = B.valuation z := by
    intro z
    have hEv := h_small_ev (rep z) (Or.inr (hrep_deg z))
    obtain ⟨y, hy⟩ := hEv
    obtain ⟨x, hx⟩ := hno y
    let a := (rep z).eval x
    refine ⟨a, ?_⟩
    have hv_eq : vE (algebraMap K E a) = vE z := by
      rw [hvE_map]
      exact hconstVal_eq (rep z) y hy x hx
    exact (Valuation.IsEquiv.eq_iff (Valuation.isEquiv_valuation_valuationSubring vE)).mp hv_eq
  have hB_res : ∀ z : E, B.valuation z ≤ 1 →
      ∃ a : K, B.valuation (algebraMap K E a) ≤ 1 ∧ B.valuation (z - algebraMap K E a) < 1 := by
    intro z hz
    have hvz : vE z ≤ 1 := by
      rwa [ValuationSubring.valuation_le_one_iff, Valuation.mem_valuationSubring_iff] at hz
    by_cases hvz_lt : vE z < 1
    · refine ⟨0, by simp, ?_⟩
      simp only [_root_.map_zero, sub_zero]
      rw [← Valuation.isEquiv_iff_val_lt_one.mp
        (Valuation.isEquiv_valuation_valuationSubring vE)]
      exact hvz_lt
    · have hvz_eq : vE z = 1 := le_antisymm hvz (le_of_not_gt hvz_lt)
      have hRz0 : rep z ≠ 0 := by
        intro h0
        have : vE z = 0 := by change constVal (rep z) = 0; rw [h0]; simpa using hconstVal_C 0
        rw [this] at hvz_eq
        exact zero_ne_one hvz_eq
      have hEv := h_small_ev (rep z) (Or.inr (hrep_deg z))
      rcases hpoly_dichotomy (rep z) with ⟨⟨y₁, hy₁⟩, hmem⟩ | ⟨_, hnev, _⟩
      · obtain ⟨y₂, hy₂⟩ := hmem hRz0
        have hy_both : ∃ y : K, dist B_L α y ≤ dist B_L α y₁ ∧ dist B_L α y ≤ dist B_L α y₂ := by
          rcases le_total (dist B_L α y₁) (dist B_L α y₂) with h | h
          · exact ⟨y₁, le_rfl, h⟩
          · exact ⟨y₂, h, le_rfl⟩
        obtain ⟨y, hy_1, hy_2⟩ := hy_both
        obtain ⟨x₀, hx₀⟩ := hno y
        let a := (rep z).eval x₀
        have hwa : w a = 1 := by
          rw [← hvz_eq]
          exact hconstVal_eq (rep z) y₁ hy₁ x₀ (lt_of_lt_of_le hx₀ hy_1)
        refine ⟨a, ?_, ?_⟩
        · rw [ValuationSubring.valuation_le_one_iff]
          change vE (algebraMap K E a) ≤ 1
          rw [hvE_map, hwa]
        · rw [← Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring vE)]
          have hsub_deg : (rep z - C a).natDegree < Q.natDegree := by
            have hCa : (C a).natDegree < Q.natDegree := by
              rw [𝓑                     ]; omega
            exact lt_of_le_of_lt (𝓙                           (rep z) (C a))
              (max_lt (hrep_deg z) hCa)
          have hrep_sub : rep (z - algebraMap K E a) = rep z - C a :=
            hrep_unique _ _ (hrep_deg _) hsub_deg (by
              rw [hrep_mk, _root_.map_sub, hrep_mk]
              rfl)
          change constVal (rep (z - algebraMap K E a)) < 1
          rw [hrep_sub]
          obtain ⟨y_sub, hy_sub⟩ := h_small_ev (rep z - C a) (Or.inr hsub_deg)
          have hz_both : ∃ y' : K, dist B_L α y' ≤ dist B_L α x₀ ∧ dist B_L α y' ≤ dist B_L α y_sub := by
            rcases le_total (dist B_L α x₀) (dist B_L α y_sub) with h | h
            · exact ⟨x₀, le_rfl, h⟩
            · exact ⟨y_sub, h, le_rfl⟩
          obtain ⟨y', hy'1, hy'2⟩ := hz_both
          obtain ⟨x, hx⟩ := hno y'
          have hcv_sub := hconstVal_eq (rep z - C a) y_sub hy_sub x (lt_of_lt_of_le hx hy'2)
          rw [← hcv_sub, 𝒯                  , 𝒩                ]
          have hx_lt_x₀ : dist B_L α x < dist B_L α x₀ := lt_of_lt_of_le hx hy'1
          have hx₀_lt_y2 : dist B_L α x₀ < dist B_L α y₂ := lt_of_lt_of_le hx₀ hy_2
          have ha0 : a ≠ 0 := (hy₂ x₀ hx₀_lt_y2).1
          have hlt_v : v (algebraMap K L ((rep z).eval x - a)) < v (algebraMap K L a) := by
            let RL := (rep z).map (algebraMap K L)
            have hsplits := IsAlgClosed.splits RL
            have hprod := hsplits.eq_prod_roots
            have hv_div : ∀ x' : K, algebraMap K L ((rep z).eval x') =
                algebraMap K L (rep z).leadingCoeff *
                  (RL.roots.map fun r => algebraMap K L x' - r).prod := by
              intro x'
              have hev : algebraMap K L ((rep z).eval x') = RL.eval (algebraMap K L x') := by
                rw [𝒜                  , Polynomial.eval₂_at_apply]
              rw [hev]
              conv_lhs => rw [hprod]
              simp [RL, 𝒿                            , 𝓌               ]
            have hratio : algebraMap K L ((rep z).eval x) / algebraMap K L a =
                (RL.roots.map fun r =>
                  1 + (algebraMap K L x - algebraMap K L x₀) / (algebraMap K L x₀ - r)).prod := by
              rw [hv_div x]
              have ha_eq := hv_div x₀
              change algebraMap K L a = _ at ha_eq
              rw [ha_eq, mul_div_mul_left _ _ ((map_ne_zero_iff (algebraMap K L)
                (RingHom.injective _)).mpr (𝒸.mpr                               hRz0))]
              have heq_fac : ∀ r ∈ RL.roots,
                  (algebraMap K L x - r) / (algebraMap K L x₀ - r) =
                    1 + (algebraMap K L x - algebraMap K L x₀) / (algebraMap K L x₀ - r) := by
                intro r hr
                have hne : algebraMap K L x₀ - r ≠ 0 := by
                  intro h0
                  have hlt := (hy₂ x₀ hx₀_lt_y2).2 r hr
                  have heq : algebraMap K L x₀ - r = (algebraMap K L x₀ - α) + (α - r) := by ring
                  have hv0 : v (algebraMap K L x₀ - r) = 0 := by rw [h0, map_zero]
                  rw [heq, v.map_add_eq_of_lt_right hlt] at hv0
                  rw [hv0] at hlt
                  exact not_lt_of_ge zero_le hlt
                field_simp [hne]
                ring
              have h_prod_div : ∀ rs : Multiset L,
                  (∀ r ∈ rs, (algebraMap K L x - r) / (algebraMap K L x₀ - r) =
                    1 + (algebraMap K L x - algebraMap K L x₀) / (algebraMap K L x₀ - r)) →
                  (rs.map fun r => algebraMap K L x - r).prod /
                    (rs.map fun r => algebraMap K L x₀ - r).prod =
                  (rs.map fun r => 1 + (algebraMap K L x - algebraMap K L x₀) /
                    (algebraMap K L x₀ - r)).prod := by
                intro rs hrs
                induction rs using 𝒲                     with
                | empty => simp
                | @cons r rs ih =>
                  simp only [𝒬                , 𝒪                 ]
                  rw [mul_div_mul_comm, hrs r (𝒶                      _ _),
                    ih (fun s hs => hrs s (𝒥                        hs))]
              exact h_prod_div RL.roots heq_fac
            have h_prod_sub_one : ∀ rs : Multiset L,
                (∀ r ∈ rs, v ((algebraMap K L x - algebraMap K L x₀) / (algebraMap K L x₀ - r)) < 1) →
                v ((rs.map fun r => 1 + (algebraMap K L x - algebraMap K L x₀) /
                  (algebraMap K L x₀ - r)).prod - 1) < 1 := by
              intro rs hrs
              induction rs using 𝒲                     with
              | empty => simp
              | @cons r rs ih =>
                simp only [𝒬                , 𝒪                 ]
                set u := (algebraMap K L x - algebraMap K L x₀) / (algebraMap K L x₀ - r)
                set P := (rs.map fun s => 1 + (algebraMap K L x - algebraMap K L x₀) /
                  (algebraMap K L x₀ - s)).prod
                have hu : v u < 1 := hrs r (𝒶                      _ _)
                have hP : v (P - 1) < 1 := ih (fun s hs => hrs s (𝒥                        hs))
                have hP_le : v P ≤ 1 := by
                  have : P = (P - 1) + 1 := by ring
                  rw [this]
                  exact v.map_add_le (le_of_lt hP) (by simp)
                have hident : (1 + u) * P - 1 = u * P + (P - 1) := by ring
                rw [hident]
                refine v.map_add_lt ?_ hP
                rw [map_mul]
                exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hu hP_le
            have h_lt1 : ∀ r ∈ RL.roots,
                v ((algebraMap K L x - algebraMap K L x₀) / (algebraMap K L x₀ - r)) < 1 := by
              intro r hr
              rw [map_div₀]
              have hnum : v (algebraMap K L x - algebraMap K L x₀) = dist B_L α x₀ := by
                have heq : algebraMap K L x - algebraMap K L x₀ =
                    (algebraMap K L x - α) - (algebraMap K L x₀ - α) := by ring
                rw [heq, v.map_sub_eq_of_lt_right hx_lt_x₀]
                rfl
              have hden : v (algebraMap K L x₀ - r) = v (α - r) := by
                have heq : algebraMap K L x₀ - r = (algebraMap K L x₀ - α) + (α - r) := by ring
                rw [heq, v.map_add_eq_of_lt_right ((hy₂ x₀ hx₀_lt_y2).2 r hr)]
              rw [hnum, hden]
              have hpos_r : 0 < v (α - r) :=
                lt_of_le_of_lt zero_le ((hy₂ x₀ hx₀_lt_y2).2 r hr)
              exact (div_lt_one₀ hpos_r).mpr ((hy₂ x₀ hx₀_lt_y2).2 r hr)
            have hsub1 := h_prod_sub_one RL.roots h_lt1
            rw [← hratio] at hsub1
            have hax_ne : algebraMap K L a ≠ 0 :=
              (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr ha0
            have hdiv_sub : (algebraMap K L ((rep z).eval x - a)) =
                algebraMap K L a * (algebraMap K L ((rep z).eval x) / algebraMap K L a - 1) := by
              rw [_root_.map_sub, mul_sub, mul_div_cancel₀ _ hax_ne, mul_one]
            rw [hdiv_sub, map_mul]
            have hpos_a : 0 < v (algebraMap K L a) :=
              zero_lt_iff.mpr ((v.ne_zero_iff).mpr hax_ne)
            simpa using mul_lt_mul_of_pos_left hsub1 hpos_a
          have hlt_w : w ((rep z).eval x - a) < w a :=
            (Valuation.isEquiv_iff_val_lt_val.mp hBL).mp hlt_v
          rwa [hwa] at hlt_w
      · exact absurd hEv hnev
  have hsurj := hMax E B hB_equiv ⟨hB_valgrp, hB_res⟩
  obtain ⟨a, ha⟩ := hsurj (AdjoinRoot.root Q)
  have hmk0 : AdjoinRoot.mk Q (C a - X) = 0 := by
    rw [_root_.map_sub]
    change algebraMap K E a - AdjoinRoot.root Q = 0
    rw [ha, sub_self]
  have hdvd : Q ∣ C a - X := by
    have := AdjoinRoot.mk_eq_mk (f := Q) (g := C a - X) (h := 0)
    rw [map_zero, sub_zero] at this
    exact this.mp hmk0
  have hne0 : C a - X ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : K[X] => p.coeff 1) h
    simp at hcoeff
  have hle := 𝓵                              hdvd hne0
  have hCa_deg : (C a).natDegree ≤ 1 := by rw [𝓑                     ]; omega
  have hX_deg : (X : K[X]).natDegree ≤ 1 := by rw [𝔬                     ]
  have hdeg_le1 : (C a - X).natDegree ≤ 1 :=
    le_trans (𝓙                           (C a) X) (max_le hCa_deg hX_deg)
  omega

theorem polyMin_of_isAlgebraicallyMaximal {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀)
    (hMax : IsAlgebraicallyMaximal w) : PolyMin w := by
  intro P
  by_cases hP0 : P = 0
  · exact ⟨0, fun y => by simp [hP0]⟩
  by_cases hdeg : P.natDegree = 0
  · refine ⟨0, fun y => ?_⟩
    rw [𝒽                                    hdeg]
    simp
  have hdeg_pos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
  let L := AlgebraicClosure K
  obtain ⟨B_L, hBL⟩ := exists_valuationSubring_extension (L := L) w
  let v := B_L.valuation
  let PL := P.map (algebraMap K L)
  have hPL0 : PL ≠ 0 := 𝒹                      hP0
  have hsplits : PL.Splits := IsAlgClosed.splits PL
  have hprod := hsplits.eq_prod_roots
  have hroots_ne : PL.roots ≠ 0 := by
    intro h0
    have hdeg_PL : PL.natDegree = P.natDegree :=
      𝓈                                        (RingHom.injective (algebraMap K L)) P
    have := hsplits.natDegree_eq_card_roots
    rw [h0, 𝕎                 , hdeg_PL] at this
    omega
  classical
  let a : L → K := fun r => Classical.choose (exists_min_dist w hMax B_L hBL r)
  have ha_min : ∀ r : L, ∀ x : K, dist B_L r (a r) ≤ dist B_L r x := fun r =>
    Classical.choose_spec (exists_min_dist w hMax B_L hBL r)
  have hmax_formula : ∀ r : L, ∀ x : K,
      v (algebraMap K L x - r) = max (v (algebraMap K L (x - a r))) (dist B_L r (a r)) := by
    intro r x
    by_cases hle : v (algebraMap K L (x - a r)) ≤ dist B_L r (a r)
    · rw [max_eq_right hle]
      refine le_antisymm ?_ (ha_min r x)
      have heq : algebraMap K L x - r = algebraMap K L (x - a r) + (algebraMap K L (a r) - r) := by
        rw [_root_.map_sub]; ring
      rw [heq]
      exact v.map_add_le hle le_rfl
    · rw [not_le] at hle
      rw [max_eq_left (le_of_lt hle)]
      have heq : algebraMap K L x - r = algebraMap K L (x - a r) + (algebraMap K L (a r) - r) := by
        rw [_root_.map_sub]; ring
      rw [heq, v.map_add_eq_of_lt_left hle]
  let S : Finset K := PL.roots.toFinset.image a
  have hS_ne : S.Nonempty := by
    obtain ⟨r, hr⟩ := 𝓸                              hroots_ne
    exact ⟨a r, 𝒵                       a (𝓪.mpr                     hr)⟩
  obtain ⟨x₀, _, hx₀_min⟩ := 𝔄                       S (fun x => w (P.eval x)) hS_ne
  refine ⟨x₀, fun y => ?_⟩
  have hS_roots_ne : PL.roots.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := 𝓸                              hroots_ne
    exact ⟨r, 𝓪.mpr                     hr⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    𝔄                       PL.roots.toFinset (fun r => w (y - a r)) hS_roots_ne
  have haj_mem : a r₀ ∈ S := 𝒵                       a hr₀_mem
  have hv_le : v (algebraMap K L (P.eval (a r₀))) ≤ v (algebraMap K L (P.eval y)) := by
    have hev : ∀ x : K, v (algebraMap K L (P.eval x)) =
        v (algebraMap K L P.leadingCoeff) *
          (PL.roots.map fun r => max (v (algebraMap K L (x - a r))) (dist B_L r (a r))).prod := by
      intro x
      have hev' : algebraMap K L (P.eval x) = PL.eval (algebraMap K L x) := by
        rw [𝒜                  , Polynomial.eval₂_at_apply]
      rw [hev']
      conv_lhs => rw [hprod]
      simp only [𝒢                  , 𝒩                , 𝒿                            ,
        𝓌               , 𝓊                , map_mul, map_multiset_prod]
      congr 1
      · simp [PL]
      · congr 1
        refine 𝓎                  rfl fun r _ => ?_
        simp only [𝒯                  , 𝒴                , 𝒩                ]
        exact hmax_formula r x
    rw [hev (a r₀), hev y]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hind_prod : ∀ s : Multiset L, (∀ r ∈ s, r ∈ PL.roots) →
        (s.map fun r => max (v (algebraMap K L (a r₀ - a r))) (dist B_L r (a r))).prod ≤
          (s.map fun r => max (v (algebraMap K L (y - a r))) (dist B_L r (a r))).prod := by
      intro s hs
      induction s using 𝒲                     with
      | empty => simp
      | @cons r rs ih =>
        rw [𝒬                , 𝒬                , 𝒪                 , 𝒪                 ]
        have hr' : r ∈ PL.roots.toFinset :=
          𝓪.mpr                     (hs r (𝒶                      _ _))
        have hwy : w (a r₀ - a r) ≤ w (y - a r) := by
          have heq : a r₀ - a r = (a r₀ - y) + (y - a r) := by ring
          rw [heq]
          refine w.map_add_le ?_ le_rfl
          rw [← w.map_neg (a r₀ - y), neg_sub]
          exact hr₀_min r hr'
        have hvy : v (algebraMap K L (a r₀ - a r)) ≤ v (algebraMap K L (y - a r)) :=
          (hBL _ _).mpr hwy
        exact mul_le_mul (max_le_max hvy le_rfl)
          (ih fun q hq => hs q (𝒥                        hq)) zero_le zero_le
    exact hind_prod PL.roots fun r hr => hr
  have hw_le : w (P.eval (a r₀)) ≤ w (P.eval y) := (hBL _ _).mp hv_le
  exact le_trans (hx₀_min (a r₀) haj_mem) hw_le

end ForwardDirection

section BackwardDirection

lemma eval_add_taylor_quad {R : Type*} [CommRing R] (f : R[X]) (x h : R) :
    ∃ q : R, f.eval (x + h) = f.eval x + f.derivative.eval x * h + h ^ 2 * q := by
  induction f using 𝔳                        with
  | add f g ihf ihg =>
    obtain ⟨qf, hqf⟩ := ihf
    obtain ⟨qg, hqg⟩ := ihg
    refine ⟨qf + qg, ?_⟩
    simp only [𝓆                  , 𝔾                        ]
    rw [hqf, hqg]
    ring
  | monomial n a =>
    have hpow : ∀ k : ℕ, ∃ q : R, (x + h) ^ k = x ^ k + (k : R) * x ^ (k - 1) * h + h ^ 2 * q := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        rcases k with _ | k
        · exact ⟨0, by simp⟩
        · refine ⟨q * (x + h) + (k + 1 : R) * x ^ k, ?_⟩
          rw [pow_succ, hq]
          push_cast
          ring
    obtain ⟨q, hq⟩ := hpow n
    refine ⟨a * q, ?_⟩
    simp only [𝔵                       , 𝔹                             ]
    rw [hq]
    ring

lemma henselian_of_polyMin {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) (hPM : PolyMin w) :
    HenselianLocalRing w.valuationSubring := by
  let R := w.valuationSubring
  by_contra hnot
  have hex : ∃ m : ℕ, ∃ f : R[X], f.Monic ∧ ∃ a₀ : R,
      f.eval a₀ ∈ maximalIdeal R ∧ IsUnit (f.derivative.eval a₀) ∧
      (¬ ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R) ∧ f.natDegree = m := by
    by_contra hall
    push Not at hall
    apply hnot
    exact ⟨fun f hf a₀ h1 h2 => by
      by_contra hno
      exact hall f.natDegree f hf a₀ h1 h2 (fun a ha hmem => hno ⟨a, ha, hmem⟩) rfl⟩
  classical
  let n := 𝔢        hex
  obtain ⟨f, hf_monic, a₀, hf_a₀, hf'_a₀, hf_no_root, hf_deg⟩ := 𝔎             hex
  have hf_min : ∀ g : R[X], g.Monic → ∀ b₀ : R,
      g.eval b₀ ∈ maximalIdeal R → IsUnit (g.derivative.eval b₀) →
      g.natDegree < n → ∃ a : R, g.IsRoot a ∧ a - b₀ ∈ maximalIdeal R := by
    intro g hg b₀ hb1 hb2 hlt
    by_contra hno
    exact not_lt_of_ge (𝓷             hex ⟨g, hg, b₀, hb1, hb2, hno, rfl⟩) hlt
  have hdeg_ge2 : 2 ≤ n := by
    by_contra hlt
    have hle1 : n ≤ 1 := by omega
    dsimp only [n] at hle1
    rw [← hf_deg] at hle1
    rcases 𝓻.mp                                hle1 with hd0 | hd1
    · have hf1 : f = 1 := by
        have hlc : f.coeff 0 = 1 := by rw [← hd0]; exact hf_monic.coeff_natDegree
        calc f = C (f.coeff 0) := 𝒽                                    hd0
          _ = 1 := by rw [hlc, map_one]
      rw [hf1, 𝔴                  ] at hf_a₀
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hf_a₀ isUnit_one)
    · have hf_form : f = X + C (f.coeff 0) := by
        have hlc1 : f.coeff 1 = 1 := by
          rw [← hd1]
          exact hf_monic.coeff_natDegree
        conv_lhs => rw [𝓨                                         hle1, hlc1, map_one, one_mul]
      apply hf_no_root
      refine ⟨-f.coeff 0, ?_, ?_⟩
      · rw [𝒾                , hf_form]
        simp
      · rw [hf_form] at hf_a₀
        simp only [𝓆                  , 𝒴                , 𝒩                ] at hf_a₀
        have heq : -f.coeff 0 - a₀ = -(a₀ + f.coeff 0) := by ring
        rw [heq]
        exact (maximalIdeal R).neg_mem hf_a₀
  have hf_no_R_root : ∀ r : R, ¬ f.IsRoot r := by
    intro r hr
    have hr_nu : ¬ IsUnit (r - a₀) → False := by
      intro hnu
      rw [← notMem_maximalIdeal] at hnu
      exact hf_no_root ⟨r, hr, not_not.mp hnu⟩
    have hunit_sub : IsUnit (a₀ - r) := by
      rw [← neg_sub r a₀]
      refine IsUnit.neg ?_
      by_contra hnu
      exact hr_nu hnu
    obtain ⟨g, hg_eq⟩ := 𝓢.mpr                         hr
    have hg_monic : g.Monic :=
      (𝓁                        r).of_mul_monic_left (hg_eq ▸ hf_monic)
    have hg_deg : g.natDegree < n := by
      have hdeg := congrArg 𝓔                    hg_eq
      rw [hf_deg, 𝓀                        (𝓁                        r).ne_zero hg_monic.ne_zero,
        𝓅                           ] at hdeg
      omega
    have hg_ev : g.eval a₀ ∈ maximalIdeal R := by
      have hev := congrArg (𝒞               a₀) hg_eq
      simp only [𝒢                  , 𝒯                  , 𝒴                , 𝒩                ] at hev
      rw [hev] at hf_a₀
      exact (Ideal.IsPrime.mem_or_mem (maximalIdeal.isMaximal R).isPrime hf_a₀).resolve_left
        (fun hmem => notMem_maximalIdeal.mpr hunit_sub hmem)
    have hg_der : IsUnit (g.derivative.eval a₀) := by
      have hder := congrArg (fun p => p.derivative.eval a₀) hg_eq
      simp only [𝓣                        , 𝓺                        , 𝓾                      ,
        𝓿                      , sub_zero, one_mul, 𝓆                  , 𝒢                  ,
        𝒯                  , 𝒴                , 𝒩                ] at hder
      rw [hder] at hf'_a₀
      have hsub_unit : IsUnit ((a₀ - r) * g.derivative.eval a₀) := by
        by_contra hnu
        rw [← notMem_maximalIdeal, not_not] at hnu
        have hsum : g.eval a₀ + (a₀ - r) * g.derivative.eval a₀ ∈ maximalIdeal R :=
          Ideal.add_mem _ hg_ev hnu
        exact notMem_maximalIdeal.mpr hf'_a₀ hsum
      exact isUnit_of_mul_isUnit_right hsub_unit
    obtain ⟨a, ha1, ha2⟩ := hf_min g hg_monic a₀ hg_ev hg_der hg_deg
    apply hf_no_root
    refine ⟨a, ?_, ha2⟩
    rw [𝒾                , hg_eq, 𝒢                  , ha1.eq_zero, mul_zero]
  let fK : K[X] := f.map R.subtype
  have hfK_monic : fK.Monic := hf_monic.map R.subtype
  have hfK_deg : fK.natDegree = n := by
    dsimp [n]
    rw [← hf_deg]
    exact 𝓈                                        (fun _ _ h => Subtype.ext h) f
  obtain ⟨x₀K, hx₀_min⟩ := hPM fK
  have hx₀R : x₀K ∈ R := by
    by_contra hx₀_not
    have hwy : 1 < w x₀K := by rw [← not_le]; exact fun h => hx₀_not h
    have hle_a₀ := hx₀_min (a₀ : K)
    have ha₀_lt : w (fK.eval (a₀ : K)) < 1 := by
      have : fK.eval (a₀ : K) = ((f.eval a₀ : R) : K) := by
        simp only [fK, 𝒜                  ]
        change f.eval₂ R.subtype (R.subtype a₀) = _
        rw [Polynomial.eval₂_at_apply]
        rfl
      rw [this, ← mem_maximalIdeal_val_lt_one w]
      exact hf_a₀
    have hx₀_gt1 : 1 < w (fK.eval x₀K) := by
      have hmon : ∀ k : ℕ, k < n → w (fK.coeff k * x₀K ^ k) < w (x₀K ^ n) := by
        intro k hk
        rw [map_mul, map_pow, map_pow]
        have hcoeff_le : w (fK.coeff k) ≤ 1 := by
          simp only [fK, 𝕁                   , ValuationSubring.coe_subtype]
          exact (f.coeff k).2
        calc w (fK.coeff k) * w x₀K ^ k ≤ 1 * w x₀K ^ k := mul_le_mul_of_nonneg_right hcoeff_le zero_le
          _ = w x₀K ^ k := one_mul _
          _ < w x₀K ^ n := pow_lt_pow_right₀ hwy hk
      have heval_eq : fK.eval x₀K = x₀K ^ n + ∑ k ∈ 𝒦            n, fK.coeff k * x₀K ^ k := by
        rw [𝔷                             (n := n + 1) (by rw [hfK_deg]; omega),
          𝔐                    , add_comm]
        congr 1
        have hlc : fK.coeff n = 1 := by rw [← hfK_deg]; exact hfK_monic.coeff_natDegree
        simp [hlc]
      have hsum_lt : w (∑ k ∈ 𝒦            n, fK.coeff k * x₀K ^ k) < w (x₀K ^ n) :=
        w.map_sum_lt (by rw [map_pow]; exact ne_of_gt (pow_pos (lt_trans zero_lt_one hwy) n))
          (fun k hk => hmon k (𝒱.mp                hk))
      rw [heval_eq, w.map_add_eq_of_lt_left hsum_lt, map_pow]
      exact one_lt_pow₀ hwy (by omega)
    exact not_lt_of_ge hle_a₀ (lt_trans ha₀_lt hx₀_gt1)
  let x₀ : R := ⟨x₀K, hx₀R⟩
  let S : Set R := { x : R | x - a₀ ∈ maximalIdeal R }
  have ha₀_S : a₀ ∈ S := by simp [S]
  have hS_step : ∀ x ∈ S, ∃ x' ∈ S, w ((f.eval x' : R) : K) ≤ w ((f.eval x : R) : K) ^ 2 ∧
      w ((f.eval x' : R) : K) < w ((f.eval x : R) : K) := by
    intro x hx
    have hfx_lt : w ((f.eval x : R) : K) < 1 := by
      rw [← mem_maximalIdeal_val_lt_one w]
      have hmod : f.eval x - f.eval a₀ ∈ maximalIdeal R := by
        obtain ⟨q, hq⟩ := eval_add_taylor_quad f a₀ (x - a₀)
        have hsum : a₀ + (x - a₀) = x := by ring
        rw [hsum] at hq
        rw [hq]
        have : f.eval a₀ + f.derivative.eval a₀ * (x - a₀) + (x - a₀) ^ 2 * q - f.eval a₀ =
            (x - a₀) * (f.derivative.eval a₀ + (x - a₀) * q) := by ring
        rw [this]
        exact Ideal.mul_mem_right _ _ hx
      have : f.eval x = f.eval a₀ + (f.eval x - f.eval a₀) := by ring
      rw [this]
      exact Ideal.add_mem _ hf_a₀ hmod
    have hf'x_unit : IsUnit (f.derivative.eval x) := by
      rw [← notMem_maximalIdeal]
      intro hmem
      obtain ⟨q, hq⟩ := eval_add_taylor_quad f.derivative a₀ (x - a₀)
      have hsum : a₀ + (x - a₀) = x := by ring
      rw [hsum] at hq
      have hsub : f.derivative.eval a₀ =
          f.derivative.eval x - (x - a₀) * (f.derivative.derivative.eval a₀ + (x - a₀) * q) := by
        rw [hq]; ring
      have : f.derivative.eval a₀ ∈ maximalIdeal R := by
        rw [hsub]
        exact Ideal.sub_mem _ hmem (Ideal.mul_mem_right _ _ hx)
      exact notMem_maximalIdeal.mpr hf'_a₀ this
    let u := hf'x_unit.unit
    let h : R := -(f.eval x * (u⁻¹ : Rˣ))
    have hh_mem : h ∈ maximalIdeal R := by
      rw [Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal_val_lt_one w _).mpr hfx_lt)
    let x' := x + h
    have hx'_S : x' ∈ S := by
      change x + h - a₀ ∈ maximalIdeal R
      have : x + h - a₀ = (x - a₀) + h := by ring
      rw [this]
      exact Ideal.add_mem _ hx hh_mem
    obtain ⟨q, hq⟩ := eval_add_taylor_quad f x h
    have hcancel : f.eval x + f.derivative.eval x * h = 0 := by
      simp only [h, mul_neg, ← mul_assoc]
      have : f.derivative.eval x * (u⁻¹ : Rˣ) = 1 := by
        change (u : R) * (u⁻¹ : Rˣ) = 1
        simp
      rw [mul_comm (f.derivative.eval x) (f.eval x), mul_assoc, this, mul_one, add_neg_cancel]
    have hfx'_eq : f.eval x' = h ^ 2 * q := by
      change f.eval (x + h) = _
      rw [hq, hcancel, zero_add]
    have hwh : w (h : K) = w ((f.eval x : R) : K) := by
      simp only [h, NegMemClass.coe_neg, MulMemClass.coe_mul, Valuation.map_neg, map_mul]
      have hu_inv : w ((u⁻¹ : Rˣ) : K) = 1 :=
        (isUnit_valuationSubring_iff w ((u⁻¹ : Rˣ) : R)).mp (u⁻¹).isUnit
      rw [hu_inv, mul_one]
    have hw_sq : w ((f.eval x' : R) : K) ≤ w ((f.eval x : R) : K) ^ 2 := by
      rw [hfx'_eq]
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hwh]
      exact mul_le_of_le_one_right zero_le q.2
    have hw_pos : 0 < w ((f.eval x : R) : K) := by
      rw [zero_lt_iff, w.ne_zero_iff]
      intro h0
      apply hf_no_R_root x
      rw [𝒾                ]
      exact Subtype.ext h0
    have hw_lt : w ((f.eval x' : R) : K) < w ((f.eval x : R) : K) := by
      refine lt_of_le_of_lt hw_sq ?_
      rw [sq]
      exact mul_lt_of_lt_one_right hw_pos hfx_lt
    exact ⟨x', hx'_S, hw_sq, hw_lt⟩
  have hx₀_not_S : x₀ ∉ S := by
    intro hx₀S
    obtain ⟨x', _, _, hlt⟩ := hS_step x₀ hx₀S
    have hle : w (fK.eval (x₀ : K)) ≤ w (fK.eval (x' : K)) := hx₀_min (x' : K)
    have h1 : w (fK.eval (x₀ : K)) = w ((f.eval x₀ : R) : K) := by
      simp only [fK, 𝒜                  ]
      change w (f.eval₂ R.subtype (R.subtype x₀)) = _
      rw [Polynomial.eval₂_at_apply]
      rfl
    have h2 : w (fK.eval (x' : K)) = w ((f.eval x' : R) : K) := by
      simp only [fK, 𝒜                  ]
      change w (f.eval₂ R.subtype (R.subtype x')) = _
      rw [Polynomial.eval₂_at_apply]
      rfl
    rw [h1, h2] at hle
    exact not_lt_of_ge hle hlt
  have hx₀_lt_S : ∀ x ∈ S, w ((f.eval x₀ : R) : K) < w ((f.eval x : R) : K) := by
    intro x hx
    obtain ⟨x', _, _, hlt⟩ := hS_step x hx
    have hle : w (fK.eval (x₀ : K)) ≤ w (fK.eval (x' : K)) := hx₀_min (x' : K)
    have h1 : w (fK.eval (x₀ : K)) = w ((f.eval x₀ : R) : K) := by
      simp only [fK, 𝒜                  ]
      change w (f.eval₂ R.subtype (R.subtype x₀)) = _
      rw [Polynomial.eval₂_at_apply]
      rfl
    have h2 : w (fK.eval (x' : K)) = w ((f.eval x' : R) : K) := by
      simp only [fK, 𝒜                  ]
      change w (f.eval₂ R.subtype (R.subtype x')) = _
      rw [Polynomial.eval₂_at_apply]
      rfl
    rw [h1, h2] at hle
    exact lt_of_le_of_lt hle hlt
  let P : Ideal R :=
    { carrier := { z : R | ∀ x ∈ S, w (z : K) < w ((f.eval x : R) : K) }
      zero_mem' := fun x _ => by
        simp only [ZeroMemClass.coe_zero, map_zero, zero_lt_iff, w.ne_zero_iff]
        intro h0
        exact hf_no_R_root x (Subtype.ext h0)
      add_mem' := fun ha hb x hx => w.map_add_lt (ha x hx) (hb x hx)
      smul_mem' := fun c z hz x hx => by
        simp only [smul_eq_mul, MulMemClass.coe_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le c.2) (hz x hx) }
  have hP_prime : P.IsPrime := by
    refine ⟨?_, fun {u v} huv => ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ P := htop ▸ Submodule.mem_top
      have hlt1 := h1 a₀ ha₀_S
      have hfa₀_lt : w ((f.eval a₀ : R) : K) < 1 :=
        (mem_maximalIdeal_val_lt_one w _).mp hf_a₀
      exact not_lt_of_gt hfa₀_lt (by simpa using hlt1)
    · by_contra hno
      rw [not_or] at hno
      obtain ⟨hu, hv⟩ := hno
      change ¬ ∀ x ∈ S, w (u : K) < w ((f.eval x : R) : K) at hu
      change ¬ ∀ x ∈ S, w (v : K) < w ((f.eval x : R) : K) at hv
      change ∀ x ∈ S, w ((u * v : R) : K) < w ((f.eval x : R) : K) at huv
      push Not at hu hv
      obtain ⟨x₁, hx₁S, hx₁⟩ := hu
      obtain ⟨x₂, hx₂S, hx₂⟩ := hv
      rcases le_total (w ((f.eval x₁ : R) : K)) (w ((f.eval x₂ : R) : K)) with h12 | h21
      · obtain ⟨x', hx'S, hx'sq, _⟩ := hS_step x₁ hx₁S
        have hle : w ((f.eval x' : R) : K) ≤ w ((u * v : R) : K) := by
          calc w ((f.eval x' : R) : K) ≤ w ((f.eval x₁ : R) : K) ^ 2 := hx'sq
            _ = w ((f.eval x₁ : R) : K) * w ((f.eval x₁ : R) : K) := sq _
            _ ≤ w (u : K) * w (v : K) := mul_le_mul hx₁ (le_trans h12 hx₂) zero_le zero_le
            _ = w ((u * v : R) : K) := by simp
        exact not_lt_of_ge hle (huv x' hx'S)
      · obtain ⟨x', hx'S, hx'sq, _⟩ := hS_step x₂ hx₂S
        have hle : w ((f.eval x' : R) : K) ≤ w ((u * v : R) : K) := by
          calc w ((f.eval x' : R) : K) ≤ w ((f.eval x₂ : R) : K) ^ 2 := hx'sq
            _ = w ((f.eval x₂ : R) : K) * w ((f.eval x₂ : R) : K) := sq _
            _ ≤ w (u : K) * w (v : K) := mul_le_mul (le_trans h21 hx₁) hx₂ zero_le zero_le
            _ = w ((u * v : R) : K) := by simp
        exact not_lt_of_ge hle (huv x' hx'S)
  have hP_le_max : P ≤ maximalIdeal R := by
    intro z hz
    rw [mem_maximalIdeal_val_lt_one w]
    have hfa₀ : w ((f.eval a₀ : R) : K) < 1 := (mem_maximalIdeal_val_lt_one w _).mp hf_a₀
    exact lt_trans (hz a₀ ha₀_S) hfa₀
  let : P.IsPrime := hP_prime
  let mkP := Ideal.Quotient.mk P
  let fP := f.map mkP
  have hfP_monic : fP.Monic := hf_monic.map mkP
  have hfP_deg : fP.natDegree = n := by
    dsimp [n]
    rw [← hf_deg]
    exact hf_monic.natDegree_map mkP
  have hfactor : ∀ (k : ℕ) (g : (R ⧸ P)[X]), g.Monic → g.natDegree = k →
      ∃ (rs : List (R ⧸ P)) (h : (R ⧸ P)[X]), h.Monic ∧
        g = (rs.map fun r => X - C r).prod * h ∧
        (∀ r ∈ rs, g.eval r = 0) ∧
        (∀ r : R ⧸ P, h.eval r ≠ 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro g hg hdeg
      by_cases hroot : ∃ r : R ⧸ P, g.eval r = 0
      · obtain ⟨r, hr⟩ := hroot
        obtain ⟨g₁, hg₁_eq⟩ := 𝓢.mpr                         hr
        have hg₁_monic : g₁.Monic :=
          (𝓁                        r).of_mul_monic_left (hg₁_eq ▸ hg)
        have hdeg_g₁ : g₁.natDegree < k := by
          have := congrArg 𝓔                    hg₁_eq
          rw [hdeg, 𝓀                        (𝓁                        r).ne_zero hg₁_monic.ne_zero,
            𝓅                           ] at this
          omega
        obtain ⟨rs, h, hhm, hfact, hrs, hno⟩ := ih g₁.natDegree hdeg_g₁ g₁ hg₁_monic rfl
        refine ⟨r :: rs, h, hhm, ?_, ?_, hno⟩
        · rw [𝔇            , 𝔀             , mul_assoc, ← hfact, ← hg₁_eq]
        · intro s hs
          rcases 𝕠.mp             hs with rfl | hs'
          · exact hr
          · rw [hg₁_eq, 𝒢                  , hrs s hs', mul_zero]
      · push Not at hroot
        exact ⟨[], g, hg, (one_mul g).symm, by simp, hroot⟩
  obtain ⟨rs, hP, hhPm, hfactP, hrs_roots, hhP_no⟩ := hfactor n fP hfP_monic hfP_deg
  have hx₀_root : fP.eval (mkP x₀) = 0 := by
    rw [𝒜                  , Polynomial.eval₂_at_apply, ← RingHom.mem_ker, Ideal.mk_ker]
    exact hx₀_lt_S
  have hrs_ne : rs ≠ [] := by
    intro h0
    rw [h0, 𝕡           , 𝕝            , one_mul] at hfactP
    rw [← hfactP] at hhP_no
    exact hhP_no (mkP x₀) hx₀_root
  have hlist_monic : ∀ ls : List (R ⧸ P), ((ls.map fun s => X - C s).prod).Monic := by
    intro ls
    induction ls with
    | nil => exact 𝔭                   
    | cons s ls ih =>
      rw [𝔇            , 𝔀             ]
      exact (𝓁                        s).mul ih
  have hqP_deg_pos : 1 ≤ ((rs.map fun r => X - C r).prod).natDegree := by
    rcases rs with _ | ⟨r, rs'⟩
    · exact absurd rfl hrs_ne
    · have hprod_rs'_m := hlist_monic rs'
      rw [𝔇            , 𝔀             , 𝓀                       
        (𝓁                        r).ne_zero hprod_rs'_m.ne_zero, 𝓅                           ]
      omega
  have hqPm : ((rs.map fun r => X - C r).prod).Monic := hlist_monic rs
  have hhP_deg_lt : hP.natDegree < n := by
    have := congrArg 𝓔                    hfactP
    rw [hfP_deg, 𝓀                        hqPm.ne_zero hhPm.ne_zero] at this
    omega
  let d := hP.natDegree
  let liftCoef : ℕ → R := fun i => Classical.choose (Ideal.Quotient.mk_surjective (hP.coeff i))
  have hliftCoef : ∀ i, mkP (liftCoef i) = hP.coeff i := fun i =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective (hP.coeff i))
  let h : R[X] := X ^ d + ∑ i ∈ 𝒦            d, C (liftCoef i) * X ^ i
  have hsum_deg : (∑ i ∈ 𝒦            d, C (liftCoef i) * X ^ i).degree < (d : WithBot ℕ) := by
    have hsum_deg_lt : ∀ (s : Finset ℕ) (g : ℕ → R[X]),
        (∀ i ∈ s, (g i).degree < (d : WithBot ℕ)) →
        (∑ i ∈ s, g i).degree < (d : WithBot ℕ) := by
      intro s g hg
      induction s using 𝓠                   with
      | empty => simp
      | @insert i s hni ih =>
        rw [𝔚                 hni]
        exact lt_of_le_of_lt (𝓽                        _ _)
          (max_lt (hg i (𝓓                      _ _))
            (ih fun j hj => hg j (𝓏                        hj)))
    exact hsum_deg_lt (𝒦            d) _ fun i hi =>
      lt_of_le_of_lt (𝓰                                i _)
        (WithBot.coe_lt_coe.mpr (𝒱.mp                hi))
  have hh_deg : h.natDegree = d := by
    have hdeg_X : ((X : R[X]) ^ d).degree = (d : WithBot ℕ) := 𝕀                       d
    have hlt' : (∑ i ∈ 𝒦            d, C (liftCoef i) * X ^ i).degree < ((X : R[X]) ^ d).degree := by
      rwa [hdeg_X]
    rw [show h = X ^ d + ∑ i ∈ 𝒦            d, C (liftCoef i) * X ^ i from rfl,
      𝔪                                             hlt', 𝔫                         ]
  have hh_monic : h.Monic := 𝓹                          hsum_deg
  have hh_map : h.map mkP = hP := by
    ext k
    simp only [h, 𝔯                 , 𝓯                 , 𝓱               , 𝓮                 ,
      𝓚                 , 𝓲               , 𝓛                         , 𝕃                   ,
      𝓦                     , 𝓧                     , mul_ite, mul_one, mul_zero]
    by_cases hk : k < d
    · have h0 : (if k = d then (1 : R ⧸ P) else 0) = 0 := by simp [hk.ne]
      rw [h0, zero_add]
      have hsum : (∑ i ∈ 𝒦            d, if k = i then mkP (liftCoef i) else 0) =
          mkP (liftCoef k) := by
        rw [𝓘                    k]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hk'; exact absurd (𝒱.mpr                hk) hk'
      rw [hsum, hliftCoef]
    · by_cases hkd : k = d
      · subst hkd
        have hsum : (∑ i ∈ 𝒦            d, if d = i then mkP (liftCoef i) else 0) = 0 := by
          refine 𝓐                  fun i hi => ?_
          exact if_neg (ne_of_gt (𝒱.mp                hi))
        rw [hsum, add_zero]
        simp only [↓reduceIte]
        exact hhPm.coeff_natDegree.symm
      · have hgt : d < k := by omega
        have hsum : (∑ i ∈ 𝒦            d, if k = i then mkP (liftCoef i) else 0) = 0 := by
          refine 𝓐                  fun i hi => ?_
          exact if_neg (ne_of_gt (lt_trans (𝒱.mp                hi) hgt))
        rw [if_neg hkd, hsum, zero_add, 𝒷                                        hgt]
  let mkM := Ideal.Quotient.mk (maximalIdeal R)
  let phi : R ⧸ P →+* R ⧸ maximalIdeal R := Ideal.Quotient.factor hP_le_max
  have hphi_mk : ∀ r : R, phi (mkP r) = mkM r := fun _ => rfl
  let qP := (rs.map fun r => X - C r).prod
  have hqP_nroot_a₀ : (qP.map phi).eval (mkM a₀) ≠ 0 := by
    have hprod_map : qP.map phi = (rs.map fun r => X - C (phi r)).prod := by
      simp [qP, 𝔮                       , 𝓊                ]
    rw [hprod_map, 𝔶                        ]
    intro h0
    simp only [𝕞                    , 𝕟           ] at h0
    obtain ⟨g, ⟨r, hr, rfl⟩, hx0⟩ := h0
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp only [𝒯                  , 𝒴                , 𝒩                , sub_eq_zero] at hx0
    have hr₀_S : r₀ ∈ S := by
      change r₀ - a₀ ∈ maximalIdeal R
      rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.map_sub, hx0]
      change mkM r₀ - phi (mkP r₀) = 0
      rw [hphi_mk, sub_self]
    have hfr₀ : fP.eval (mkP r₀) = 0 := hrs_roots (mkP r₀) hr
    rw [𝒜                  , Polynomial.eval₂_at_apply, ← RingHom.mem_ker, Ideal.mk_ker] at hfr₀
    have hlt := hfr₀ r₀ hr₀_S
    exact lt_irrefl _ hlt
  have hfactM : f.map mkM = qP.map phi * h.map mkM := by
    have hfM : f.map mkM = fP.map phi := by
      rw [𝔈                 ]
      congr 1
    have hhM : h.map mkM = hP.map phi := by
      rw [← hh_map, 𝔈                 ]
      congr 1
    rw [hfM, hhM, hfactP, 𝓚                 ]
  have hh_a₀ : h.eval a₀ ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmeq : mkM (h.eval a₀) = (h.map mkM).eval (mkM a₀) := by
      rw [𝒜                  , Polynomial.eval₂_at_apply]
    rw [hmeq]
    have hfM0 : (f.map mkM).eval (mkM a₀) = 0 := by
      rw [𝒜                  , Polynomial.eval₂_at_apply]
      change Ideal.Quotient.mk (maximalIdeal R) (f.eval a₀) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hf_a₀
    rw [hfactM, 𝒢                  ] at hfM0
    exact (mul_eq_zero.mp hfM0).resolve_left hqP_nroot_a₀
  have hh'_a₀ : IsUnit (h.derivative.eval a₀) := by
    rw [← notMem_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
    have hderM : (f.map mkM).derivative.eval (mkM a₀) ≠ 0 := by
      rw [𝓋                        , 𝒜                  , Polynomial.eval₂_at_apply]
      dsimp only [mkM]
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, notMem_maximalIdeal]
      exact hf'_a₀
    rw [hfactM, 𝓣                        , 𝓆                  , 𝒢                  ,
      𝒢                  ] at hderM
    have hhM0 : (h.map mkM).eval (mkM a₀) = 0 := by
      rw [𝒜                  , Polynomial.eval₂_at_apply]
      dsimp only [mkM]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hh_a₀
    rw [hhM0, mul_zero, zero_add] at hderM
    intro hh'0
    have hh'M0 : (h.map mkM).derivative.eval (mkM a₀) = 0 := by
      rw [𝓋                        , 𝒜                  , Polynomial.eval₂_at_apply]
      exact hh'0
    rw [hh'M0, mul_zero] at hderM
    exact hderM rfl
  obtain ⟨a, ha_root, _⟩ := hf_min h hh_monic a₀ hh_a₀ hh'_a₀ (by rw [hh_deg]; exact hhP_deg_lt)
  have hhP_root : hP.eval (mkP a) = 0 := by
    rw [← hh_map, 𝒜                  , Polynomial.eval₂_at_apply, ha_root.eq_zero, map_zero]
  exact hhP_no (mkP a) hhP_root

lemma eq_of_le_of_comap_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {B₁ B₂ : ValuationSubring L}
    (hle : B₁ ≤ B₂) (hcomap : B₁.comap (algebraMap K L) = B₂.comap (algebraMap K L)) :
    B₁ = B₂ := by
  refine le_antisymm hle fun z hz => ?_
  by_contra hz1
  have hz0 : z ≠ 0 := fun h => hz1 (h ▸ B₁.zero_mem)
  have hzinv_max1 : (⟨z⁻¹, (B₁.mem_or_inv_mem z).resolve_left hz1⟩ : B₁) ∈ maximalIdeal B₁ := by
    rw [B₁.valuation_lt_one_iff]
    rw [← B₁.valuation_le_one_iff, not_le] at hz1
    simpa [map_inv₀] using inv_lt_one_of_one_lt₀ hz1
  have hz_unit2 : IsUnit (⟨z, hz⟩ : B₂) := by
    rw [← notMem_maximalIdeal, B₂.valuation_lt_one_iff, not_lt]
    by_contra hlt2
    have hlt1 : B₁.valuation z < 1 := by
      by_contra hge1
      rw [not_lt] at hge1
      have hinv1 : z⁻¹ ∈ B₁ := by
        rw [← B₁.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge1
      have hinv2 : z⁻¹ ∈ B₂ := hle hinv1
      rw [← B₂.valuation_le_one_iff, map_inv₀] at hinv2
      exact absurd hinv2 (not_le_of_gt (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr ((B₂.valuation.ne_zero_iff).mpr hz0), not_le.mp hlt2⟩))
    exact hz1 ((B₁.valuation_le_one_iff z).mp (le_of_lt hlt1))
  have hzinv_val2 : B₂.valuation (z⁻¹) = 1 := by
    have hzu : B₂.valuation z = 1 := by
      have := (valuationSubring_mem_maximalIdeal_iff B₂ z hz).not.mp (notMem_maximalIdeal.mpr hz_unit2)
      exact le_antisymm ((B₂.valuation_le_one_iff z).mpr hz) (not_lt.mp this)
    simp [map_inv₀, hzu]
  let P := minpoly K (z⁻¹)
  have hP_int : IsIntegral K (z⁻¹) := (𝒰                               (R := K) (z⁻¹)).isIntegral
  have hP0 : P ≠ 0 := minpoly.ne_zero hP_int
  have hP_c0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hP_int (inv_ne_zero hz0)
  let R := B₁.comap (algebraMap K L)
  let d := P.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hP_int
  let S_idx := 𝒦            (d + 1)
  have hS_ne : S_idx.Nonempty := ⟨0, 𝒱.mpr                (by omega)⟩
  obtain ⟨k, hk_mem, hk_max⟩ :=
    𝔅                       S_idx (fun i => R.valuation (P.coeff i)) hS_ne
  have hck0 : P.coeff k ≠ 0 := by
    intro h0
    have h0_le : R.valuation (P.coeff 0) ≤ R.valuation (P.coeff k) := hk_max 0 (𝒱.mpr                (by omega))
    rw [h0, map_zero] at h0_le
    have h0_eq : R.valuation (P.coeff 0) = 0 := le_antisymm h0_le zero_le
    exact hP_c0 ((R.valuation.zero_iff).mp h0_eq)
  let a : ℕ → R := fun i =>
    ⟨P.coeff i / P.coeff k, by
      rw [← R.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (by
        by_cases hi : i ∈ S_idx
        · exact hk_max i hi
        · have hgt : d < i := by simp [S_idx] at hi; omega
          rw [𝒷                                        hgt, map_zero]
          exact zero_le) zero_le⟩
  have hak_unit : IsUnit (a k) := by
    have h1 : a k = 1 := Subtype.ext (div_self hck0)
    rw [h1]
    exact isUnit_one
  have hex_unit : ∃ j ∈ S_idx, IsUnit (a j) := ⟨k, hk_mem, hak_unit⟩
  classical
  let j := 𝔢        (⟨k, hak_unit⟩ : ∃ m : ℕ, IsUnit (a m))
  have hj_unit : IsUnit (a j) := 𝔎             (⟨k, hak_unit⟩ : ∃ m : ℕ, IsUnit (a m))
  have hj_le_k : j ≤ k := 𝓷             _ hak_unit
  have hj_le_d : j ≤ d := Nat.le_of_lt_succ (𝒱.mp                hk_mem) |>.trans' hj_le_k
  have hj_min : ∀ i : ℕ, i < j → a i ∈ maximalIdeal R := by
    intro i hi
    by_contra hmem
    exact not_lt_of_ge (𝓷             (⟨k, hak_unit⟩ : ∃ m : ℕ, IsUnit (a m))
      (notMem_maximalIdeal.mp hmem)) hi
  have hsum_eq : ∑ i ∈ S_idx, algebraMap K L (a i : K) * (z⁻¹) ^ i = 0 := by
    have hev : 𝓳                (z⁻¹) P = 0 := minpoly.aeval K (z⁻¹)
    rw [𝓂                   , Polynomial.eval₂_eq_sum_range] at hev
    have : ∑ i ∈ S_idx, algebraMap K L (a i : K) * (z⁻¹) ^ i =
        (algebraMap K L (P.coeff k))⁻¹ * ∑ i ∈ S_idx, algebraMap K L (P.coeff i) * (z⁻¹) ^ i := by
      rw [𝓭             ]
      refine 𝓩                rfl fun i _ => ?_
      simp only [a, div_eq_inv_mul, map_mul, map_inv₀]
      ring
    rw [this, hev, mul_zero]
  have h_split :
      ∑ i ∈ 𝒦            j, algebraMap K L (a i : K) * (z⁻¹) ^ i =
      -((z⁻¹) ^ j * ∑ i ∈ 𝒦            (d + 1 - j),
        algebraMap K L (a (j + i) : K) * (z⁻¹) ^ i) := by
    have hsplit := 𝔓                    (fun i => algebraMap K L (a i : K) * (z⁻¹) ^ i) j (d + 1 - j)
    have hadd_eq : j + (d + 1 - j) = d + 1 := by omega
    rw [hadd_eq] at hsplit
    change ∑ i ∈ S_idx, algebraMap K L (a i : K) * (z⁻¹) ^ i = _ at hsplit
    rw [hsum_eq] at hsplit
    have hpull : ∑ i ∈ 𝒦            (d + 1 - j), algebraMap K L (a (j + i) : K) * (z⁻¹) ^ (j + i) =
        (z⁻¹) ^ j * ∑ i ∈ 𝒦            (d + 1 - j), algebraMap K L (a (j + i) : K) * (z⁻¹) ^ i := by
      rw [𝓭             ]
      refine 𝓩                rfl fun i _ => ?_
      rw [pow_add]
      ring
    rw [hpull] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  let u_B1 : B₁ := ∑ i ∈ 𝒦            (d + 1 - j),
    ⟨algebraMap K L (a (j + i) : K), (a (j + i)).2⟩ *
    ⟨z⁻¹, (B₁.mem_or_inv_mem z).resolve_left hz1⟩ ^ i
  have hu_unit1 : IsUnit u_B1 := by
    have hsplit' : u_B1 = ⟨algebraMap K L (a j : K), (a j).2⟩ +
        ∑ i ∈ 𝒦            (d - j),
          ⟨algebraMap K L (a (j + (i + 1)) : K), (a (j + (i + 1))).2⟩ *
          ⟨z⁻¹, (B₁.mem_or_inv_mem z).resolve_left hz1⟩ ^ (i + 1) := by
      dsimp [u_B1]
      have : d + 1 - j = 1 + (d - j) := by omega
      rw [this, 𝔓                   , 𝕓                   ]
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, AddMemClass.coe_add, MulMemClass.coe_mul,
        pow_zero, mul_one, add_zero]
      congr 1
      congr 1
      funext i
      rw [Nat.add_comm 1 i]
    rw [hsplit', ← notMem_maximalIdeal]
    intro hmem
    have htail_mem : ∑ i ∈ 𝒦            (d - j),
        (⟨algebraMap K L (a (j + (i + 1)) : K), (a (j + (i + 1))).2⟩ : B₁) *
        ⟨z⁻¹, (B₁.mem_or_inv_mem z).resolve_left hz1⟩ ^ (i + 1) ∈ maximalIdeal B₁ := by
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hzinv_max1)
    have hhead_mem : (⟨algebraMap K L (a j : K), (a j).2⟩ : B₁) ∈ maximalIdeal B₁ := by
      have := Ideal.sub_mem _ hmem htail_mem
      simpa using this
    have haj_unit_B1 : IsUnit (⟨algebraMap K L (a j : K), (a j).2⟩ : B₁) := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hj_unit
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L (v : K), v.2⟩, Subtype.ext ?_⟩
      simpa [← map_mul] using congrArg (fun t : R => algebraMap K L (t : K)) hv
    exact notMem_maximalIdeal.mpr haj_unit_B1 hhead_mem
  have hu_val2 : B₂.valuation (u_B1 : L) = 1 := by
    have hu_B2 : (u_B1 : L) ∈ B₂ := hle u_B1.2
    have hu_unit2 : IsUnit (⟨(u_B1 : L), hu_B2⟩ : B₂) := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu_unit1
      refine isUnit_iff_exists_inv.mpr ⟨⟨(v : L), hle v.2⟩, Subtype.ext ?_⟩
      exact congrArg (fun t : B₁ => (t : L)) hv
    exact le_antisymm ((B₂.valuation_le_one_iff _).mpr hu_B2)
      (not_lt.mp ((B₂.valuation_lt_one_iff ⟨_, hu_B2⟩).not.mp (notMem_maximalIdeal.mpr hu_unit2)))
  have hlhs_lt : B₂.valuation (∑ i ∈ 𝒦            j, algebraMap K L (a i : K) * (z⁻¹) ^ i) < 1 := by
    refine B₂.valuation.map_sum_lt' zero_lt_one fun i hi => ?_
    rw [map_mul, map_pow, hzinv_val2, one_pow, mul_one]
    have hai_maxR : a i ∈ maximalIdeal R := hj_min i (𝒱.mp                hi)
    have hai_mem2 : algebraMap K L (a i : K) ∈ B₂ := hle (a i).2
    have hai_maxB2 : (⟨algebraMap K L (a i : K), hai_mem2⟩ : B₂) ∈ maximalIdeal B₂ := by
      rw [B₂.valuation_lt_one_iff]
      by_contra hge
      rw [not_lt] at hge
      have ha_eq : B₂.valuation (algebraMap K L (a i : K)) = 1 :=
        le_antisymm ((B₂.valuation_le_one_iff _).mpr hai_mem2) hge
      have hai_inv : (a i : K)⁻¹ ∈ B₂.comap (algebraMap K L) := by
        rw [ValuationSubring.mem_comap, ← B₂.valuation_le_one_iff, map_inv₀, map_inv₀, ha_eq, inv_one]
      rw [← hcomap] at hai_inv
      have hai_unitR : IsUnit (a i) := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨(a i : K)⁻¹, hai_inv⟩, Subtype.ext ?_⟩
        refine mul_inv_cancel₀ ?_
        intro h0
        have ha0 : a i = 0 := Subtype.ext h0
        have hval0 : B₂.valuation (algebraMap K L (a i : K)) = 0 := by simp [ha0]
        rw [ha_eq] at hval0
        exact one_ne_zero hval0
      exact notMem_maximalIdeal.mpr hai_unitR hai_maxR
    exact (B₂.valuation_lt_one_iff ⟨_, hai_mem2⟩).mp hai_maxB2
  have hrhs_eq : B₂.valuation (-((z⁻¹) ^ j * ∑ i ∈ 𝒦            (d + 1 - j),
      algebraMap K L (a (j + i) : K) * (z⁻¹) ^ i)) = 1 := by
    have hcoe : (u_B1 : L) = ∑ i ∈ 𝒦            (d + 1 - j),
        algebraMap K L (a (j + i) : K) * (z⁻¹) ^ i := by
      simp [u_B1]
    rw [Valuation.map_neg, map_mul, map_pow, hzinv_val2, one_pow, one_mul, ← hcoe, hu_val2]
  rw [h_split, hrhs_eq] at hlhs_lt
  exact lt_irrefl 1 hlhs_lt

lemma approx_valuationSubrings {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (R : ValuationSubring K) (B₀ : ValuationSubring L)
    (hB₀ : B₀.comap (algebraMap K L) = R) (S : Finset (ValuationSubring L))
    (hS : ∀ B ∈ S, B.comap (algebraMap K L) = R ∧ B ≠ B₀) :
    ∃ t : L, t - 1 ∈ B₀ ∧ B₀.valuation (t - 1) < 1 ∧
      ∀ B ∈ S, t ∈ B ∧ B.valuation t < 1 := by
  classical
  induction S using 𝓠                   with
  | empty =>
    refine ⟨1, by simp, by simp, fun _ h => by simp at h⟩
  | @insert B_r S' hnotmem ih =>
    have hS' : ∀ B ∈ S', B.comap (algebraMap K L) = R ∧ B ≠ B₀ :=
      fun B hB => hS B (𝓏                        hB)
    obtain ⟨t, ht0_mem, ht0_lt, htS'⟩ := ih hS'
    have hBr : B_r.comap (algebraMap K L) = R ∧ B_r ≠ B₀ := hS B_r (𝓓                      _ _)
    by_cases hBr_lt : B_r.valuation t < 1
    · refine ⟨t, ht0_mem, ht0_lt, fun B hB => ?_⟩
      rcases 𝔛.mp                 hB with rfl | hB'
      · exact ⟨(ValuationSubring.valuation_le_one_iff _ t).mp (le_of_lt hBr_lt), hBr_lt⟩
      · exact htS' B hB'
    · have hBr_ge : 1 ≤ B_r.valuation t := not_lt.mp hBr_lt
      have hnot_le1 : ¬ B₀ ≤ B_r := fun h => hBr.2 (eq_of_le_of_comap_eq h (hB₀.trans hBr.1.symm)).symm
      have hnot_le2 : ¬ B_r ≤ B₀ := fun h => hBr.2 (eq_of_le_of_comap_eq h (hBr.1.trans hB₀.symm))
      rw [SetLike.not_le_iff_exists] at hnot_le1 hnot_le2
      obtain ⟨x₁, hx₁_in, hx₁_not⟩ := hnot_le1
      obtain ⟨x₂, hx₂_in, hx₂_not⟩ := hnot_le2
      have hx₁_val0 : B₀.valuation x₁ ≤ 1 := (B₀.valuation_le_one_iff x₁).mpr hx₁_in
      have hx₁_valr : 1 < B_r.valuation x₁ := not_le.mp ((B_r.valuation_le_one_iff x₁).not.mpr hx₁_not)
      have hx₂_valr : B_r.valuation x₂ ≤ 1 := (B_r.valuation_le_one_iff x₂).mpr hx₂_in
      have hx₂_val0 : 1 < B₀.valuation x₂ := not_le.mp ((B₀.valuation_le_one_iff x₂).not.mpr hx₂_not)
      have hx₂_ne : x₂ ≠ 0 := fun h => by simp [h] at hx₂_val0
      let y := x₁ * x₂⁻¹
      have hy0 : B₀.valuation y < 1 := by
        rw [map_mul, map_inv₀]
        exact mul_lt_one_of_nonneg_of_lt_one_right hx₁_val0 zero_le (inv_lt_one_of_one_lt₀ hx₂_val0)
      have hyr : 1 < B_r.valuation y := by
        rw [map_mul, map_inv₀]
        have hx₂_inv_ge : 1 ≤ (B_r.valuation x₂)⁻¹ := by
          have hx₂_pos : 0 < B_r.valuation x₂ := zero_lt_iff.mpr ((B_r.valuation.ne_zero_iff).mpr hx₂_ne)
          exact (one_le_inv₀ hx₂_pos).mpr hx₂_valr
        exact one_lt_mul_of_lt_of_le' hx₁_valr hx₂_inv_ge
      have ht_val0 : B₀.valuation t = 1 := by
        have ht_le : B₀.valuation t ≤ 1 := by
          have : t = (t - 1) + 1 := by ring
          rw [this]
          exact B₀.valuation.map_add_le (le_of_lt ht0_lt) le_rfl
        have : t = 1 + (t - 1) := by ring
        rw [this, B₀.valuation.map_add_eq_of_lt_left (by simpa using ht0_lt), map_one]
      have hex_k : ∃ k : ℕ, 1 ≤ k ∧ ∀ B ∈ S', B.valuation (t ^ k * y) ≠ 1 := by
        let bad := S'.filter (fun B => ∃ k : ℕ, 1 ≤ k ∧ B.valuation (t ^ k * y) = 1)
        let f : ValuationSubring L → ℕ := fun B =>
          if h : ∃ k : ℕ, 1 ≤ k ∧ B.valuation (t ^ k * y) = 1 then Classical.choose h else 0
        let N := (S'.image f).sup id + 1
        refine ⟨N, by omega, fun B hB heq => ?_⟩
        have hBk : ∃ k : ℕ, 1 ≤ k ∧ B.valuation (t ^ k * y) = 1 := ⟨N, by omega, heq⟩
        let k₀ := f B
        have hk₀_spec : 1 ≤ k₀ ∧ B.valuation (t ^ k₀ * y) = 1 := by
          dsimp only [k₀, f]
          rw [dif_pos hBk]
          exact Classical.choose_spec hBk
        have hk₀_le : k₀ < N := by
          have : f B ≤ (S'.image f).sup id := 𝔡             (f := id) (𝒵                       f hB)
          omega
        have htB_lt : B.valuation t < 1 := (htS' B hB).2
        have htB_pos : 0 < B.valuation t := by
          by_contra h0
          have htB0 : B.valuation t = 0 := le_antisymm (not_lt.mp h0) zero_le
          have : B.valuation (t ^ N * y) = 0 := by simp [htB0, show N ≠ 0 by omega]
          rw [this] at heq
          exact zero_ne_one heq
        have hlt_pow : B.valuation (t ^ N * y) < B.valuation (t ^ k₀ * y) := by
          simp only [map_mul, map_pow]
          have hy_pos : 0 < B.valuation y := by
            by_contra h0
            have hyB0 : B.valuation y = 0 := le_antisymm (not_lt.mp h0) zero_le
            rw [map_mul, hyB0, mul_zero] at hk₀_spec
            exact zero_ne_one hk₀_spec.2
          exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ htB_pos htB_lt hk₀_le) hy_pos
        rw [heq, hk₀_spec.2] at hlt_pow
        exact lt_irrefl 1 hlt_pow
      obtain ⟨k, hk_pos, hk_ne⟩ := hex_k
      let u := (1 + t ^ k * y)⁻¹
      have htk_y_0 : B₀.valuation (t ^ k * y) < 1 := by
        rw [map_mul, map_pow, ht_val0, one_pow, one_mul]
        exact hy0
      have htk_y_r : 1 < B_r.valuation (t ^ k * y) := by
        rw [map_mul, map_pow]
        exact one_lt_mul_of_le_of_lt (one_le_pow₀ hBr_ge) hyr
      have hu_sub0 : B₀.valuation (u - 1) < 1 := by
        have hne : 1 + t ^ k * y ≠ 0 := by
          intro h0
          have : B₀.valuation (1 + t ^ k * y) = 0 := by simp [h0]
          rw [B₀.valuation.map_add_eq_of_lt_left (by simpa using htk_y_0), map_one] at this
          exact one_ne_zero this
        have heq : u - 1 = -(t ^ k * y) / (1 + t ^ k * y) := by
          dsimp [u]; field_simp [hne]; ring
        rw [heq, map_div₀, Valuation.map_neg, B₀.valuation.map_add_eq_of_lt_left (by simpa using htk_y_0),
          map_one, div_one]
        exact htk_y_0
      have hur : B_r.valuation u < 1 := by
        have heq : B_r.valuation (1 + t ^ k * y) = B_r.valuation (t ^ k * y) :=
          B_r.valuation.map_add_eq_of_lt_right (by simpa using htk_y_r)
        dsimp [u]
        rw [map_inv₀, heq]
        exact inv_lt_one_of_one_lt₀ htk_y_r
      have htr_lt : B_r.valuation (t * u) < 1 := by
        have heq_den : B_r.valuation (1 + t ^ k * y) = B_r.valuation (t ^ k * y) :=
          B_r.valuation.map_add_eq_of_lt_right (by simpa using htk_y_r)
        have htu : B_r.valuation (t * u) = (B_r.valuation t ^ (k - 1) * B_r.valuation y)⁻¹ := by
          dsimp [u]
          rw [map_mul, map_inv₀, heq_den, map_mul, map_pow]
          have ht_pos : 0 < B_r.valuation t := lt_of_lt_of_le zero_lt_one hBr_ge
          have hpow_k : B_r.valuation t ^ k = B_r.valuation t * B_r.valuation t ^ (k - 1) := by
            have hk1 : k = 1 + (k - 1) := by omega
            conv_lhs => rw [hk1, pow_add, pow_one]
          rw [hpow_k, mul_assoc, mul_inv_rev, mul_comm ((B_r.valuation t ^ (k - 1) * B_r.valuation y)⁻¹),
            ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul]
        rw [htu]
        refine inv_lt_one_of_one_lt₀ ?_
        exact one_lt_mul_of_le_of_lt (one_le_pow₀ hBr_ge) hyr
      refine ⟨t * u, ?_, ?_, fun B hB => ?_⟩
      · rw [← B₀.valuation_le_one_iff]
        have heq : t * u - 1 = t * (u - 1) + (t - 1) := by ring
        rw [heq]
        refine B₀.valuation.map_add_le ?_ (le_of_lt ht0_lt)
        rw [map_mul, ht_val0, one_mul]
        exact le_of_lt hu_sub0
      · have heq : t * u - 1 = t * (u - 1) + (t - 1) := by ring
        rw [heq]
        refine B₀.valuation.map_add_lt ?_ ht0_lt
        rw [map_mul, ht_val0, one_mul]
        exact hu_sub0
      · rcases 𝔛.mp                 hB with rfl | hB'
        · exact ⟨(ValuationSubring.valuation_le_one_iff _ _).mp (le_of_lt htr_lt), htr_lt⟩
        · have hu_le : B.valuation u ≤ 1 := by
            rcases lt_or_gt_of_ne (hk_ne B hB') with hlt | hgt
            · dsimp [u]
              rw [map_inv₀, B.valuation.map_add_eq_of_lt_left (by simpa using hlt), map_one, inv_one]
            · dsimp [u]
              rw [map_inv₀, B.valuation.map_add_eq_of_lt_right (by simpa using hgt)]
              exact le_of_lt (inv_lt_one_of_one_lt₀ hgt)
          have htu_lt : B.valuation (t * u) < 1 := by
            rw [map_mul]
            exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (htS' B hB').2 hu_le
          exact ⟨(B.valuation_le_one_iff _).mp (le_of_lt htu_lt), htu_lt⟩

lemma galois_transitive_valuationSubring {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (R : ValuationSubring K)
    (B₁ B₂ : ValuationSubring L)
    (hB₁ : B₁.comap (algebraMap K L) = R) (hB₂ : B₂.comap (algebraMap K L) = R) :
    ∃ σ : L ≃ₐ[K] L, B₂ = σ • B₁ := by
  classical
  by_contra hno
  push Not at hno
  let G := L ≃ₐ[K] L
  let S₁ : Finset (ValuationSubring L) := 𝓒.image           (fun σ : G => σ • B₁)
  let S₂ : Finset (ValuationSubring L) := 𝓒.image           (fun σ : G => σ • B₂)
  have hdisj : Disjoint S₁ S₂ := by
    rw [𝔔                   ]
    intro C hC1 hC2
    rw [𝓗               ] at hC1 hC2
    obtain ⟨σ₁, _, rfl⟩ := hC1
    obtain ⟨σ₂, _, hEq⟩ := hC2
    apply hno (σ₂⁻¹ * σ₁)
    rw [mul_smul]
    exact eq_inv_smul_iff.mpr hEq
  have hcomap_smul : ∀ (B : ValuationSubring L), B.comap (algebraMap K L) = R →
      ∀ σ : G, (σ • B).comap (algebraMap K L) = R := by
    intro B hB σ
    ext x
    simp only [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : σ⁻¹ • algebraMap K L x = algebraMap K L x := AlgEquiv.commutes σ⁻¹ x
    rw [hinv]
    simpa [ValuationSubring.mem_comap] using congrArg (fun S => x ∈ S) hB
  have h_elem : ∀ C ∈ S₂, ∃ e : L, (e - 1 ∈ C ∧ C.valuation (e - 1) < 1) ∧
      ∀ D ∈ S₁ ∪ S₂.erase C, D ∈ S₁ ∪ S₂.erase C → e ∈ D ∧ D.valuation e < 1 := by
    intro C hC
    have hC_comap : C.comap (algebraMap K L) = R := by
      rw [𝓗               ] at hC
      obtain ⟨σ, _, rfl⟩ := hC
      exact hcomap_smul B₂ hB₂ σ
    have hS : ∀ D ∈ (S₁ ∪ S₂.erase C), D.comap (algebraMap K L) = R ∧ D ≠ C := by
      intro D hD
      rcases 𝕗.mp                hD with hD1 | hD2
      · rw [𝓗               ] at hD1
        obtain ⟨σ, _, rfl⟩ := hD1
        refine ⟨hcomap_smul B₁ hB₁ σ, ?_⟩
        intro heq
        exact 𝔔.mp                    hdisj (𝒵                       _ (𝓉               σ)) (heq.symm ▸ hC)
      · have hne := (𝓃.mp                hD2).1
        have hD2' := (𝓃.mp                hD2).2
        rw [𝓗               ] at hD2'
        obtain ⟨σ, _, rfl⟩ := hD2'
        exact ⟨hcomap_smul B₂ hB₂ σ, hne⟩
    obtain ⟨e, he1, he2, heS⟩ := approx_valuationSubrings R C hC_comap (S₁ ∪ S₂.erase C) hS
    exact ⟨e, ⟨he1, he2⟩, fun D hD _ => heS D hD⟩
  classical
  let e : ValuationSubring L → L := fun C =>
    if h : C ∈ S₂ then Classical.choose (h_elem C h) else 0
  let t : L := ∑ C ∈ S₂, e C
  have ht_S2 : ∀ C ∈ S₂, t - 1 ∈ C ∧ C.valuation (t - 1) < 1 := by
    intro C hC
    have heC : (e C - 1 ∈ C ∧ C.valuation (e C - 1) < 1) := by
      simp only [e, dif_pos hC]
      exact (Classical.choose_spec (h_elem C hC)).1
    have he_other : ∀ C' ∈ S₂.erase C, e C' ∈ C ∧ C.valuation (e C') < 1 := by
      intro C' hC'
      have hC'_S2 := (𝓃.mp                hC').2
      have hC_ne : C ≠ C' := (𝓃.mp                hC').1.symm
      simp only [e, dif_pos hC'_S2]
      exact (Classical.choose_spec (h_elem C' hC'_S2)).2 C
        (𝔍                      _ (𝓃.mpr                ⟨hC_ne, hC⟩))
        (𝔍                      _ (𝓃.mpr                ⟨hC_ne, hC⟩))
    have hdecomp : t - 1 = (e C - 1) + ∑ C' ∈ S₂.erase C, e C' := by
      dsimp [t]
      rw [← 𝕛                    S₂ e hC]
      ring
    rw [hdecomp]
    refine ⟨add_mem heC.1 (sum_mem fun C' hC' => (he_other C' hC').1), ?_⟩
    exact C.valuation.map_add_lt heC.2
      (C.valuation.map_sum_lt' zero_lt_one fun C' hC' => (he_other C' hC').2)
  have ht_S1 : ∀ D ∈ S₁, t ∈ D ∧ D.valuation t < 1 := by
    intro D hD
    have he_all : ∀ C ∈ S₂, e C ∈ D ∧ D.valuation (e C) < 1 := by
      intro C hC
      simp only [e, dif_pos hC]
      exact (Classical.choose_spec (h_elem C hC)).2 D
        (𝔑                     _ hD) (𝔑                     _ hD)
    refine ⟨D.toSubring.sum_mem fun C hC => (he_all C hC).1, ?_⟩
    exact D.valuation.map_sum_lt' zero_lt_one fun C hC => (he_all C hC).2
  let norm_t : L := ∏ σ : G, σ t
  have hnorm_fixed : ∀ τ : G, τ norm_t = norm_t := by
    intro τ
    dsimp [norm_t]
    rw [map_prod]
    refine 𝕐                  (Equiv.mulLeft τ) _ _ fun σ => rfl
  have hnorm_in_K : norm_t ∈ (⊥ : IntermediateField K L) := by
    rw [← IsGalois.fixedField_top (F := K) (E := L), IntermediateField.mem_fixedField_iff]
    intro τ _
    exact hnorm_fixed τ
  rw [IntermediateField.mem_bot] at hnorm_in_K
  obtain ⟨r, hr⟩ := hnorm_in_K
  have hr_B1 : algebraMap K L r ∈ B₁ ∧ B₁.valuation (algebraMap K L r) < 1 := by
    rw [hr]
    have hfac : ∀ σ : G, σ t ∈ B₁ ∧ B₁.valuation (σ t) < 1 := by
      intro σ
      have hD : σ⁻¹ • B₁ ∈ S₁ := 𝒵                       _ (𝓉               σ⁻¹)
      obtain ⟨hmem, hlt⟩ := ht_S1 (σ⁻¹ • B₁) hD
      constructor
      · exact (ValuationSubring.mem_inv_pointwise_smul_iff).mp hmem
      · by_contra hge
        rw [not_lt] at hge
        have hinv : (σ t)⁻¹ ∈ B₁ := by
          rw [← B₁.valuation_le_one_iff, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
        have hinv' : t⁻¹ ∈ σ⁻¹ • B₁ := by
          rw [ValuationSubring.mem_inv_pointwise_smul_iff]
          change σ (t⁻¹) ∈ B₁
          simpa [map_inv₀] using hinv
        rw [← (σ⁻¹ • B₁).valuation_le_one_iff, map_inv₀] at hinv'
        have ht_pos : 0 < (σ⁻¹ • B₁).valuation t := by
          by_contra h0
          have ht0 : (σ⁻¹ • B₁).valuation t = 0 := le_antisymm (not_lt.mp h0) zero_le
          have ht0' : t = 0 := ((σ⁻¹ • B₁).valuation.zero_iff).mp ht0
          have h0_1 : σ t = 0 := by simp [ht0']
          rw [h0_1, map_zero] at hge
          exact not_le_of_gt zero_lt_one hge
        exact absurd hinv' (not_le_of_gt ((one_lt_inv₀ ht_pos).mpr hlt))
    refine ⟨B₁.toSubring.prod_mem fun σ _ => (hfac σ).1, ?_⟩
    rw [map_prod]
    have hprod_lt : ∀ (s : Finset G), s.Nonempty → (∀ σ ∈ s, B₁.valuation (σ t) < 1) →
        ∏ σ ∈ s, B₁.valuation (σ t) < 1 := by
      intro s hs hlt
      induction hs using Finset.Nonempty.cons_induction with
      | singleton σ => simpa using hlt σ (𝕘                         σ)
      | cons σ s hnot hs_ne ih =>
        rw [𝕖               ]
        have h1 := hlt σ (𝕙                    σ s)
        have h2 := ih (fun τ hτ => hlt τ (𝕚                      hτ))
        exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 (le_of_lt h2)
    exact hprod_lt 𝓒           𝕒                    (fun σ _ => (hfac σ).2)
  have hr_B2 : algebraMap K L r ∈ B₂ ∧ B₂.valuation (algebraMap K L r - 1) < 1 := by
    rw [hr]
    have hfac : ∀ σ : G, σ t - 1 ∈ B₂ ∧ B₂.valuation (σ t - 1) < 1 := by
      intro σ
      have hC : σ⁻¹ • B₂ ∈ S₂ := 𝒵                       _ (𝓉               σ⁻¹)
      obtain ⟨hmem, hlt⟩ := ht_S2 (σ⁻¹ • B₂) hC
      constructor
      · rw [ValuationSubring.mem_inv_pointwise_smul_iff] at hmem
        change σ (t - 1) ∈ B₂ at hmem
        simpa using hmem
      · by_contra hge
        rw [not_lt] at hge
        have hinv : (σ t - 1)⁻¹ ∈ B₂ := by
          rw [← B₂.valuation_le_one_iff, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
        have hinv' : (t - 1)⁻¹ ∈ σ⁻¹ • B₂ := by
          have : σ ((t - 1)⁻¹) = (σ t - 1)⁻¹ := by simp
          rw [ValuationSubring.mem_inv_pointwise_smul_iff]
          change σ ((t - 1)⁻¹) ∈ B₂
          rwa [this]
        rw [← (σ⁻¹ • B₂).valuation_le_one_iff, map_inv₀] at hinv'
        have ht_pos : 0 < (σ⁻¹ • B₂).valuation (t - 1) := by
          by_contra h0
          have ht0 : (σ⁻¹ • B₂).valuation (t - 1) = 0 := le_antisymm (not_lt.mp h0) zero_le
          have ht0' : t - 1 = 0 := ((σ⁻¹ • B₂).valuation.zero_iff).mp ht0
          have h0_1 : σ t - 1 = 0 := by
            have : σ t - 1 = σ (t - 1) := by simp
            rw [this, ht0', map_zero]
          rw [h0_1, map_zero] at hge
          exact not_le_of_gt zero_lt_one hge
        exact absurd hinv' (not_le_of_gt ((one_lt_inv₀ ht_pos).mpr hlt))
    have hprod_sub : ∀ (s : Finset G), (∀ σ ∈ s, σ t - 1 ∈ B₂ ∧ B₂.valuation (σ t - 1) < 1) →
        (∏ σ ∈ s, σ t) - 1 ∈ B₂ ∧ B₂.valuation ((∏ σ ∈ s, σ t) - 1) < 1 := by
      intro s hs
      induction s using 𝓠                   with
      | empty => simp
      | @insert σ s hnot ih =>
        obtain ⟨hs1, hs2⟩ := ih (fun τ hτ => hs τ (𝓏                        hτ))
        obtain ⟨hσ1, hσ2⟩ := hs σ (𝓓                      _ _)
        rw [𝕕                  hnot]
        set P := ∏ τ ∈ s, τ t
        have hP_mem : P ∈ B₂ := by
          have : P = (P - 1) + 1 := by ring
          rw [this]; exact add_mem hs1 B₂.one_mem
        have hP_le : B₂.valuation P ≤ 1 := (B₂.valuation_le_one_iff P).mpr hP_mem
        have hident : σ t * P - 1 = (σ t - 1) * P + (P - 1) := by ring
        rw [hident]
        refine ⟨add_mem (mul_mem hσ1 hP_mem) hs1, ?_⟩
        exact B₂.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hσ2 hP_le) hs2
    obtain ⟨h1, h2⟩ := hprod_sub 𝓒           (fun σ _ => hfac σ)
    have hmem : norm_t ∈ B₂ := by
      have : norm_t = (norm_t - 1) + 1 := by ring
      rw [this]; exact add_mem h1 B₂.one_mem
    exact ⟨hmem, h2⟩
  have h1_lt : B₂.valuation (algebraMap K L r) = 1 := by
    have : algebraMap K L r = 1 + (algebraMap K L r - 1) := by ring
    rw [this, B₂.valuation.map_add_eq_of_lt_left (by simpa using hr_B2.2), map_one]
  have hr_inv_R : r⁻¹ ∈ R := by
    rw [← hB₂, ValuationSubring.mem_comap, ← B₂.valuation_le_one_iff, map_inv₀, map_inv₀, h1_lt, inv_one]
  have hr_inv_B1 : (algebraMap K L r)⁻¹ ∈ B₁ := by
    rw [← map_inv₀]
    rw [← hB₁] at hr_inv_R
    exact hr_inv_R
  rw [← B₁.valuation_le_one_iff, map_inv₀] at hr_inv_B1
  have hr_pos1 : 0 < B₁.valuation (algebraMap K L r) := by
    by_contra h0
    have h0' : B₁.valuation (algebraMap K L r) = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hr0 : algebraMap K L r = 0 := (B₁.valuation.zero_iff).mp h0'
    rw [hr0, zero_sub, Valuation.map_neg, map_one] at hr_B2
    exact lt_irrefl 1 hr_B2.2
  exact absurd hr_inv_B1 (not_le_of_gt ((one_lt_inv₀ hr_pos1).mpr hr_B1.2))

private lemma henselian_split_contradiction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (R : ValuationSubring K) [hR : HenselianLocalRing R]
    (B₁ : ValuationSubring L) (hB₁ : B₁.comap (algebraMap K L) = R)
    (a' : L) (P : K[X]) (PR : R[X])
    (hPR_map : PR.map R.subtype = P) (hPR_monic : PR.Monic)
    (hP_irr : Irreducible P) (hP_monic : P.Monic)
    (hP_splits : (P.map (algebraMap K L)).Splits) (hP_sep : P.Separable)
    (hP_deg_ge2 : 2 ≤ P.natDegree) (hP_aeval : 𝓳                a' P = 0)
    (ha'_B1_sub1 : B₁.valuation (a' - 1) < 1)
    (hP_roots_in_B1 : ∀ r ∈ (P.map (algebraMap K L)).roots, r ∈ B₁)
    (hother_roots_max : ∀ r ∈ (P.map (algebraMap K L)).roots, r ≠ a' → B₁.valuation r < 1) :
    False := by
  have hPR_eval1 : PR.eval 1 ∈ maximalIdeal R := by
    rw [R.valuation_lt_one_iff]
    have hlt_B1 : B₁.valuation (algebraMap K L ((PR.eval 1 : R) : K)) < 1 := by
      have heq1 : ((PR.eval 1 : R) : K) = P.eval 1 :=
        calc ((PR.eval 1 : R) : K) = R.subtype (PR.eval 1) := rfl
          _ = PR.eval₂ R.subtype (R.subtype 1) := by rw [Polynomial.eval₂_at_apply]
          _ = (PR.map R.subtype).eval (R.subtype 1) := by rw [𝒜                  ]
          _ = P.eval 1 := by rw [hPR_map, map_one]
      have heq : algebraMap K L ((PR.eval 1 : R) : K) = (P.map (algebraMap K L)).eval 1 :=
        calc algebraMap K L ((PR.eval 1 : R) : K) = algebraMap K L (P.eval 1) := by rw [heq1]
          _ = P.eval₂ (algebraMap K L) (algebraMap K L 1) := by rw [Polynomial.eval₂_at_apply]
          _ = (P.map (algebraMap K L)).eval 1 := by rw [𝒜                  , map_one]
      rw [heq, hP_splits.eq_prod_roots_of_monic (hP_monic.map (algebraMap K L)),
        𝒿                            , map_multiset_prod]
      simp only [𝓌               , 𝓊                ]
      have ha'_mem : a' ∈ (P.map (algebraMap K L)).roots := by
        rw [𝓇                    (𝒹                      hP_monic.ne_zero), 𝒾                ,
          𝒜                  , ← 𝓂                   , hP_aeval]
      obtain ⟨t, ht⟩ := 𝓜                           ha'_mem
      rw [ht, 𝒬                , 𝒪                 ]
      have h1 : B₁.valuation ((X - C a').eval 1) < 1 := by
        simp only [𝒯                  , 𝒴                , 𝒩                ]
        rw [← B₁.valuation.map_neg, neg_sub]
        exact ha'_B1_sub1
      have h2 : (t.map fun r => B₁.valuation ((X - C r).eval 1)).prod ≤ 1 := by
        have hind : ∀ s : Multiset L, (∀ r ∈ s, r ∈ (P.map (algebraMap K L)).roots) →
            (s.map fun r => B₁.valuation ((X - C r).eval 1)).prod ≤ 1 := by
          intro s hs
          induction s using 𝒲                     with
          | empty => simp
          | @cons r rs ih =>
            simp only [𝒬                , 𝒪                 ]
            have hle1 : B₁.valuation ((X - C r).eval 1) ≤ 1 := by
              simp only [𝒯                  , 𝒴                , 𝒩                ]
              exact B₁.valuation.map_sub_le (by simp) ((B₁.valuation_le_one_iff r).mpr
                (hP_roots_in_B1 r (hs r (𝒶                      _ _))))
            exact mul_le_one' hle1 (ih fun q hq => hs q (𝒥                        hq))
        exact hind t (fun r hr => ht ▸ 𝒥                        hr)
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    by_contra hge
    rw [← R.valuation_lt_one_iff] at hge
    have hPR1_unit : IsUnit (PR.eval 1) := notMem_maximalIdeal.mp hge
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hPR1_unit
    have hv1 : algebraMap K L ((PR.eval 1 : R) : K) * algebraMap K L (v : K) = 1 := by
      simpa [← map_mul] using congrArg (fun t : R => algebraMap K L (t : K)) hv
    have hv_B1 : algebraMap K L (v : K) ∈ B₁ := by
      rw [← ValuationSubring.mem_comap (f := algebraMap K L), hB₁]; exact v.2
    have hv_le : B₁.valuation (algebraMap K L (v : K)) ≤ 1 := (B₁.valuation_le_one_iff _).mpr hv_B1
    have hmul : B₁.valuation (algebraMap K L ((PR.eval 1 : R) : K) * algebraMap K L (v : K)) = 1 := by
      rw [hv1, map_one]
    rw [map_mul] at hmul
    exact ne_of_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt_B1 hv_le) hmul
  have hPR'_eval1 : IsUnit (PR.derivative.eval 1) := by
    rw [← notMem_maximalIdeal]
    intro hmem
    have hmem_B1 : B₁.valuation (algebraMap K L ((PR.derivative.eval 1 : R) : K)) < 1 := by
      rw [R.valuation_lt_one_iff] at hmem
      by_cases h0 : (PR.derivative.eval 1 : R) = 0
      · simp [h0]
      · by_contra hge
        rw [not_lt] at hge
        have hinv : ((PR.derivative.eval 1 : R) : K)⁻¹ ∈ B₁.comap (algebraMap K L) := by
          rw [ValuationSubring.mem_comap, ← B₁.valuation_le_one_iff, map_inv₀, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
        rw [hB₁] at hinv
        have hw_ge : 1 ≤ R.valuation ((PR.derivative.eval 1 : R) : K) := by
          have hne0 : ((PR.derivative.eval 1 : R) : K) ≠ 0 := fun h => h0 (Subtype.ext h)
          have hw_ne0 : R.valuation ((PR.derivative.eval 1 : R) : K) ≠ 0 :=
            (R.valuation.ne_zero_iff).mpr hne0
          have hle1 : (R.valuation ((PR.derivative.eval 1 : R) : K))⁻¹ ≤ 1 := by
            rw [← map_inv₀]
            exact (R.valuation_le_one_iff _).mpr hinv
          exact (inv_le_one_iff₀.mp hle1).resolve_left (not_le_of_gt (zero_lt_iff.mpr hw_ne0))
        exact not_le_of_gt hmem hw_ge
    have heq_der : algebraMap K L ((PR.derivative.eval 1 : R) : K) = (P.map (algebraMap K L)).derivative.eval 1 := by
      have h1 : ((PR.derivative.eval 1 : R) : K) = P.derivative.eval 1 :=
        calc ((PR.derivative.eval 1 : R) : K) = R.subtype (PR.derivative.eval 1) := rfl
          _ = PR.derivative.eval₂ R.subtype (R.subtype 1) := by rw [Polynomial.eval₂_at_apply]
          _ = (PR.derivative.map R.subtype).eval (R.subtype 1) := by rw [𝒜                  ]
          _ = P.derivative.eval 1 := by rw [← 𝓋                        , hPR_map, map_one]
      calc algebraMap K L ((PR.derivative.eval 1 : R) : K)
          = algebraMap K L (P.derivative.eval 1) := by rw [h1]
        _ = P.derivative.eval₂ (algebraMap K L) (algebraMap K L 1) := by rw [Polynomial.eval₂_at_apply]
        _ = (P.map (algebraMap K L)).derivative.eval 1 := by
          rw [𝓋                        , 𝒜                  , map_one]
    have ha'_mem : a' ∈ (P.map (algebraMap K L)).roots := by
      rw [𝓇                    (𝒹                      hP_monic.ne_zero), 𝒾                ,
        𝒜                  , ← 𝓂                   , hP_aeval]
    obtain ⟨t, ht⟩ := 𝓜                           ha'_mem
    have hnodup : (P.map (algebraMap K L)).roots.Nodup :=
      𝔤                      hP_sep.map
    have ha'_not_in_t : a' ∉ t := by
      rw [ht, 𝕍                  ] at hnodup
      exact hnodup.1
    let Q_prod := (t.map fun r => X - C r).prod
    have hfact_L : P.map (algebraMap K L) = (X - C a') * Q_prod := by
      rw [hP_splits.eq_prod_roots_of_monic (hP_monic.map (algebraMap K L)), ht, 𝒬                ,
        𝒪                 ]
    have hder_L : (P.map (algebraMap K L)).derivative.eval 1 =
        Q_prod.eval 1 + (1 - a') * Q_prod.derivative.eval 1 := by
      rw [hfact_L, 𝓣                        , 𝓺                        , 𝓾                      ,
        𝓿                      , sub_zero, one_mul, 𝓆                  , 𝒢                  ,
        𝒯                  , 𝒴                , 𝒩                ]
    have hQ_eval1 : B₁.valuation (Q_prod.eval 1) = 1 := by
      dsimp [Q_prod]
      rw [𝒿                            , map_multiset_prod]
      simp only [𝓌               , 𝓊                ]
      have hind : ∀ s : Multiset L, (∀ r ∈ s, r ∈ (P.map (algebraMap K L)).roots ∧ r ≠ a') →
          (s.map fun r => B₁.valuation ((X - C r).eval 1)).prod = 1 := by
        intro s hs
        induction s using 𝒲                     with
        | empty => simp
        | @cons r rs ih =>
          simp only [𝒬                , 𝒪                 ]
          have h1 : B₁.valuation ((X - C r).eval 1) = 1 := by
            have hr := hs r (𝒶                      _ _)
            have hr_lt := hother_roots_max r hr.1 hr.2
            simp only [𝒯                  , 𝒴                , 𝒩                ]
            rw [B₁.valuation.map_sub_eq_of_lt_left (by simpa using hr_lt), map_one]
          rw [h1, one_mul]
          exact ih fun q hq => hs q (𝒥                        hq)
      exact hind t (fun r hr => ⟨ht ▸ 𝒥                        hr, fun h => ha'_not_in_t (h ▸ hr)⟩)
    have hQ_der_B1 : Q_prod.derivative.eval 1 ∈ B₁ := by
      have hQ_coeffs : ∀ j : ℕ, Q_prod.coeff j ∈ B₁ := by
        have hprod_in_B1 : ∀ rs : Multiset L, (∀ r ∈ rs, r ∈ B₁) →
            ∀ j : ℕ, ((rs.map fun r => X - C r).prod).coeff j ∈ B₁ := by
          have hmul_B1 : ∀ p q : L[X], (∀ i, p.coeff i ∈ B₁) → (∀ i, q.coeff i ∈ B₁) →
              ∀ i, (p * q).coeff i ∈ B₁ := by
            intro p q hp hq i
            rw [𝔃                   ]
            exact sum_mem fun x _ => mul_mem (hp x.1) (hq x.2)
          intro rs hrs
          induction rs using 𝒲                     with
          | empty =>
            intro j
            simp only [𝔖                , 𝔒                 ]
            rw [𝔂                   ]
            by_cases hj : j = 0
            · rw [if_pos hj]; exact B₁.one_mem
            · rw [if_neg hj]; exact B₁.zero_mem
          | @cons r rs ih =>
            intro j
            simp only [𝒬                , 𝒪                 ]
            refine hmul_B1 (X - C r) _ (fun i => ?_)
              (ih (fun s hs => hrs s (𝒥                        hs))) j
            rw [𝔁                   , 𝔉                 , 𝔊                 ]
            rcases i with _ | _ | i
            · rw [if_neg (by omega), if_pos rfl, zero_sub]
              exact neg_mem (hrs r (𝒶                      _ _))
            · rw [if_pos rfl, if_neg (by omega), sub_zero]
              exact B₁.one_mem
            · rw [if_neg (by omega), if_neg (by omega), sub_zero]
              exact B₁.zero_mem
        exact hprod_in_B1 t (fun r hr => hP_roots_in_B1 r (ht ▸ 𝒥                        hr))
      have hnat_mem : ∀ k : ℕ, (k : L) ∈ B₁ := by
        intro k
        induction k with
        | zero => simp [B₁.zero_mem]
        | succ _ ih => rw [Nat.cast_succ]; exact add_mem ih B₁.one_mem
      rw [𝔸                           ]
      refine sum_mem fun j _ => ?_
      rw [𝕂                          , one_pow, mul_one]
      exact mul_mem (hQ_coeffs (j + 1)) (add_mem (hnat_mem j) B₁.one_mem)
    have hrem_lt : B₁.valuation ((1 - a') * Q_prod.derivative.eval 1) < 1 := by
      rw [map_mul]
      have h1 : B₁.valuation (1 - a') < 1 := by
        rw [← B₁.valuation.map_neg, neg_sub]
        exact ha'_B1_sub1
      have h2 : B₁.valuation (Q_prod.derivative.eval 1) ≤ 1 := (B₁.valuation_le_one_iff _).mpr hQ_der_B1
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have hder_val1 : B₁.valuation ((P.map (algebraMap K L)).derivative.eval 1) = 1 := by
      rw [hder_L, B₁.valuation.map_add_eq_of_lt_left (by rw [hQ_eval1]; exact hrem_lt), hQ_eval1]
    rw [heq_der, hder_val1] at hmem_B1
    exact lt_irrefl 1 hmem_B1
  obtain ⟨r, hr_root, _⟩ := hR.is_henselian PR hPR_monic 1 hPR_eval1 hPR'_eval1
  have hP_root : P.IsRoot (r : K) := by
    rw [𝒾                , ← hPR_map, 𝒜                  ]
    change PR.eval₂ R.subtype (R.subtype r) = 0
    rw [Polynomial.eval₂_at_apply]
    simpa using congrArg Subtype.val hr_root.eq_zero
  obtain ⟨q, hq⟩ := 𝓢.mpr                         hP_root
  rcases hP_irr.isUnit_or_isUnit hq with hu | hu
  · have h1 := 𝓬                                      hu
    rw [𝓅                           ] at h1
    exact one_ne_zero h1
  · have hq0 := 𝓬                                      hu
    have hdeg := congrArg 𝓔                    hq
    rw [𝓀                        (𝓁                        _).ne_zero (fun h0 => by simp [h0] at hu),
      𝓅                           , hq0, add_zero] at hdeg
    omega

lemma unique_valuationSubring_of_henselian_galois {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (R : ValuationSubring K) [hR : HenselianLocalRing R]
    (B₁ B₂ : ValuationSubring L)
    (hB₁ : B₁.comap (algebraMap K L) = R) (hB₂ : B₂.comap (algebraMap K L) = R) :
    B₁ = B₂ := by
  classical
  by_cases hRtop : R = ⊤
  · have htop : ∀ B : ValuationSubring L, B.comap (algebraMap K L) = R → B = ⊤ := by
      intro B hB
      rw [eq_top_iff]
      intro x _
      have hx_int : IsIntegral R x := by
        have hxK : IsIntegral K x := IsGalois.integral K x
        obtain ⟨p, hp_monic, hp_ev⟩ := hxK
        let pR : R[X] := ∑ i ∈ 𝒦            (p.natDegree + 1),
          C ⟨p.coeff i, hRtop ▸ ValuationSubring.mem_top _⟩ * X ^ i
        have hpR_eq : pR.map R.subtype = p := by
          ext k
          simp only [pR, 𝓮                 , 𝓚                 , 𝓲               ,
            𝓯                 , 𝓱               , 𝓛                         ,
            𝓧                     , 𝓦                     , mul_ite, mul_one, mul_zero]
          by_cases hk : k < p.natDegree + 1
          · rw [𝓘                    k]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (𝒱.mpr                hk) h
          · rw [𝓐                  (fun b hb => by simp [show k ≠ b by have := 𝒱.mp                hb; omega]),
              𝒷                                        (by omega)]
        refine ⟨pR, ?_, ?_⟩
        · apply 𝓶                             (f := R.subtype) (fun _ _ h => Subtype.ext h)
          rwa [hpR_eq]
        · have hmap : algebraMap (↥R) L = (algebraMap K L).comp R.subtype := RingHom.ext fun r => by
            rw [𝒻                             ]
            exact (𝒳                (r : K) (1 : L)).trans (mul_one _)
          rw [hmap, ← Polynomial.eval₂_map, hpR_eq]
          exact hp_ev
      have : IsIntegrallyClosedIn B L := inferInstance
      obtain ⟨pR, hpR_monic, hpR_ev⟩ := hx_int
      have hRB : ∀ r : R, algebraMap K L (r : K) ∈ B := fun r => by
        rw [← ValuationSubring.mem_comap (f := algebraMap K L), hB]; exact r.2
      let ι : R →+* B := ((algebraMap K L).comp R.subtype).codRestrict B.toSubring hRB
      have hx_intB : IsIntegral B x := by
        refine ⟨pR.map ι, hpR_monic.map ι, ?_⟩
        have hmapB : (algebraMap (↥B) L).comp ι = algebraMap (↥R) L := RingHom.ext fun r => by
          rw [RingHom.coe_comp, 𝔏                  , 𝒻                             ,
            𝒻                             ]
          change (algebraMap K L (r : K)) * (1 : L) = (r : K) • (1 : L)
          rw [mul_one, 𝒳               , mul_one]
        rw [Polynomial.eval₂_map, hmapB]
        exact hpR_ev
      exact (Subring.isIntegrallyClosedIn_iff.mp inferInstance) hx_intB
    exact (htop B₁ hB₁).trans (htop B₂ hB₂).symm
  · have hpi : ∃ π : R, π ≠ 0 ∧ π ∈ maximalIdeal R := by
      by_contra hno
      push Not at hno
      apply hRtop
      rw [eq_top_iff]
      intro x _
      by_contra hxR
      have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
      have hxinv : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
      have hxinv_ne0 : (⟨x⁻¹, hxinv⟩ : R) ≠ 0 := by
        intro h
        exact inv_ne_zero hx0 (congrArg Subtype.val h)
      have hunit := hno ⟨x⁻¹, hxinv⟩ hxinv_ne0
      rw [notMem_maximalIdeal] at hunit
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hunit
      have hu' : x⁻¹ * (u : K) = 1 := congrArg Subtype.val hu
      have : (u : K) = x := by
        calc (u : K) = x * (x⁻¹ * (u : K)) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
          _ = x := by rw [hu', mul_one]
      exact hxR (this ▸ u.2)
    obtain ⟨π, hπ0, hπ_max⟩ := hpi
    obtain ⟨σ, hσ⟩ := galois_transitive_valuationSubring R B₁ B₂ hB₁ hB₂
    by_contra hne
    let G := L ≃ₐ[K] L
    let H : Subgroup G := MulAction.stabilizer G B₁
    have hσ_not_H : σ ∉ H := fun h => hne (by rw [hσ, h])
    let F : IntermediateField K L := IntermediateField.fixedField H
    have hFix : IntermediateField.fixingSubgroup F = H :=
      IntermediateField.fixingSubgroup_fixedField H
    let C₀ : ValuationSubring F := B₁.comap F.val
    let S₀ : Finset (ValuationSubring F) := 𝓒.image           (fun τ : G => (τ • B₁).comap F.val)
    let S := S₀.erase C₀
    have hC₀_comap : C₀.comap (algebraMap K F) = R := by
      ext x
      change algebraMap K L x ∈ B₁ ↔ x ∈ R
      rw [← hB₁]
      rfl
    have hS_comap : ∀ C ∈ S, C.comap (algebraMap K F) = R ∧ C ≠ C₀ := by
      intro C hC
      have hne_C := (𝓃.mp                hC).1
      have hC_in := (𝓃.mp                hC).2
      rw [𝓗               ] at hC_in
      obtain ⟨τ, _, rfl⟩ := hC_in
      refine ⟨?_, hne_C⟩
      ext x
      simp only [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change (τ⁻¹ : L ≃ₐ[K] L) (algebraMap K L x) ∈ B₁ ↔ x ∈ R
      rw [AlgEquiv.commutes τ⁻¹ x, ← hB₁]
      rfl
    have hS_ne_check : ∀ τ : G, (τ • B₁).comap F.val = C₀ → τ ∈ H := by
      intro τ hτ
      have : IsGalois F L := inferInstance
      have : FiniteDimensional F L := FiniteDimensional.right K F L
      obtain ⟨μ, hμ⟩ := galois_transitive_valuationSubring C₀ B₁ (τ • B₁) (by ext x; rfl) hτ
      let μ' : G := μ.restrictScalars K
      have hμ'_in_H : μ' ∈ H := by
        rw [← hFix, IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        exact μ.commutes ⟨x, hx⟩
      have hτ_eq : τ • B₁ = B₁ := by
        have h1 : μ • B₁ = μ' • B₁ := rfl
        rw [hμ, h1, hμ'_in_H]
      exact hτ_eq
    obtain ⟨a, ha0_mem, ha0_lt, ha_S⟩ := approx_valuationSubrings R C₀ hC₀_comap S hS_comap
    obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K F
    let pθ := minpoly K θ
    have hpθ_int : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
    have hpθ0 : pθ ≠ 0 := minpoly.ne_zero hpθ_int
    let S_p := 𝒦            (pθ.natDegree + 1)
    have hS_p_ne : S_p.Nonempty := ⟨0, 𝒱.mpr                (by omega)⟩
    obtain ⟨k_p, hk_p_mem, hk_p_max⟩ :=
      𝔅                       S_p (fun i => R.valuation (pθ.coeff i)) hS_p_ne
    let d_coeff : K := if R.valuation (pθ.coeff k_p) ≤ 1 then 1 else pθ.coeff k_p
    have hd_coeff_ne0 : d_coeff ≠ 0 := by
      dsimp [d_coeff]
      split_ifs with hle
      · exact one_ne_zero
      · intro h0
        rw [h0, map_zero] at hle
        exact hle zero_le_one
    have hd_coeff_ge1 : 1 ≤ R.valuation d_coeff := by
      dsimp [d_coeff]
      split_ifs with hle
      · simp
      · exact le_of_not_ge hle
    have hcoeff_le_d : ∀ i : ℕ, R.valuation (pθ.coeff i) ≤ R.valuation d_coeff := by
      intro i
      by_cases hi : i ∈ S_p
      · have hle := hk_p_max i hi
        dsimp [d_coeff]
        split_ifs with hle1
        · exact le_trans hle hle1
        · exact hle
      · have hgt : pθ.natDegree < i := by simp [S_p] at hi; omega
        rw [𝒷                                        hgt, map_zero]
        exact zero_le
    let θ₀ : F := d_coeff⁻¹ • θ
    have hθ₀_int : IsIntegral R θ₀ := by
      let m := pθ.natDegree
      have hcoeff_mem : ∀ i : Fin m, pθ.coeff i / d_coeff ^ (m - (i : ℕ)) ∈ R := by
        intro i
        rw [← R.valuation_le_one_iff, map_div₀, map_pow]
        have hpow_ge : R.valuation d_coeff ≤ R.valuation d_coeff ^ (m - (i : ℕ)) := by
          have : 1 ≤ m - (i : ℕ) := Nat.sub_pos_of_lt i.isLt
          exact le_self_pow₀ hd_coeff_ge1 (by omega)
        exact div_le_one_of_le₀ (le_trans (hcoeff_le_d i) hpow_ge) zero_le
      let qR : R[X] := X ^ m + ∑ i : Fin m,
        C ⟨pθ.coeff i / d_coeff ^ (m - i), hcoeff_mem i⟩ * X ^ (i : ℕ)
      refine ⟨qR, ?_, ?_⟩
      · refine 𝓹                          ?_
        have hsum_deg_lt : ∀ (s : Finset (Fin m)) (g : Fin m → R[X]),
            (∀ i ∈ s, (g i).degree < (m : WithBot ℕ)) →
            (∑ i ∈ s, g i).degree < (m : WithBot ℕ) := by
          intro s g hg
          induction s using 𝓠                   with
          | empty => simp
          | @insert i s hni ih =>
            rw [𝔚                 hni]
            exact lt_of_le_of_lt (𝓽                        _ _)
              (max_lt (hg i (𝓓                      _ _))
                (ih fun j hj => hg j (𝓏                        hj)))
        exact hsum_deg_lt 𝓒           _ fun i _ =>
          lt_of_le_of_lt (𝓰                                (i : ℕ) _) (WithBot.coe_lt_coe.mpr i.isLt)
      · have hpθ_monic : pθ.Monic := minpoly.monic hpθ_int
        have halgRF : ∀ r : R, algebraMap (↥R) F r = algebraMap K F (r : K) := fun r => by
          rw [𝒻                             ]
          exact (𝒳                (r : K) (1 : F)).trans (mul_one _)
        have hev0 : 𝓳                θ pθ = 0 := minpoly.aeval K θ
        rw [𝓂                   , Polynomial.eval₂_eq_sum_range, 𝔐                    ,
          pθ.coeff_natDegree, hpθ_monic.leadingCoeff, map_one, one_mul, add_comm,
          ← Fin.sum_univ_eq_sum_range] at hev0
        have hscale : θ₀ ^ m + ∑ i : Fin m,
            (algebraMap R F ⟨pθ.coeff i / d_coeff ^ (m - i), hcoeff_mem i⟩) * θ₀ ^ (i : ℕ) =
            (algebraMap K F d_coeff)⁻¹ ^ m * (θ ^ m + ∑ i : Fin m,
              algebraMap K F (pθ.coeff i) * θ ^ (i : ℕ)) := by
          rw [mul_add, 𝓭             ]
          simp only [θ₀, 𝒳               , mul_pow, ← map_pow]
          congr 1
          · rw [map_pow, map_inv₀]
          · refine 𝓩                rfl fun i _ => ?_
            have hmi : m = (i : ℕ) + (m - (i : ℕ)) := (Nat.add_sub_cancel' (le_of_lt i.isLt)).symm
            rw [halgRF, map_div₀, map_pow, map_pow, map_inv₀]
            have hpow_m : (algebraMap K F d_coeff)⁻¹ ^ m =
                (algebraMap K F d_coeff)⁻¹ ^ (i : ℕ) * (algebraMap K F d_coeff)⁻¹ ^ (m - (i : ℕ)) := by
              rw [← pow_add, ← hmi]
            rw [div_eq_mul_inv, ← inv_pow, hpow_m]
            ring
        have heval : Polynomial.eval₂ (algebraMap R F) θ₀ qR =
            θ₀ ^ m + ∑ i : Fin m,
              (algebraMap R F ⟨pθ.coeff i / d_coeff ^ (m - i), hcoeff_mem i⟩) * θ₀ ^ (i : ℕ) := by
          simp only [qR, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
            Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [heval, hscale, hev0, mul_zero]
    have hθ₀_in_C : ∀ C : ValuationSubring F, C.comap (algebraMap K F) = R →
        (π : K) • θ₀ ∈ C ∧ C.valuation ((π : K) • θ₀) < 1 := by
      intro C hC
      have : IsIntegrallyClosedIn C F := inferInstance
      have hθ₀_C : θ₀ ∈ C := by
        obtain ⟨pR, hpR_monic, hpR_ev⟩ := hθ₀_int
        have hRC : ∀ r : R, algebraMap K F (r : K) ∈ C := fun r => by
          rw [← ValuationSubring.mem_comap (f := algebraMap K F), hC]; exact r.2
        let ι : R →+* C := ((algebraMap K F).comp R.subtype).codRestrict C.toSubring hRC
        have h_intC : IsIntegral C θ₀ := by
          refine ⟨pR.map ι, hpR_monic.map ι, ?_⟩
          have hmapC : (algebraMap (↥C) F).comp ι = algebraMap (↥R) F := RingHom.ext fun r => by
            rw [RingHom.coe_comp, 𝔏                  , 𝒻                             ,
              𝒻                             ]
            change (algebraMap K F (r : K)) * (1 : F) = (r : K) • (1 : F)
            rw [mul_one, 𝒳               , mul_one]
          rw [Polynomial.eval₂_map, hmapC]
          exact hpR_ev
        exact (Subring.isIntegrallyClosedIn_iff.mp inferInstance) h_intC
      have hπ_maxC : C.valuation (algebraMap K F (π : K)) < 1 := by
        by_contra hge
        rw [not_lt] at hge
        have hinv : (π : K)⁻¹ ∈ C.comap (algebraMap K F) := by
          rw [ValuationSubring.mem_comap, ← C.valuation_le_one_iff, map_inv₀, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
        rw [hC] at hinv
        have hπ_unit : IsUnit π := by
          refine isUnit_iff_exists_inv.mpr ⟨⟨(π : K)⁻¹, hinv⟩, Subtype.ext ?_⟩
          exact mul_inv_cancel₀ (fun h0 => hπ0 (Subtype.ext h0))
        exact notMem_maximalIdeal.mpr hπ_unit hπ_max
      have hπθ_C : (π : K) • θ₀ ∈ C := by
        rw [𝒳               ]
        exact mul_mem (by rw [← ValuationSubring.mem_comap (f := algebraMap K F), hC]; exact π.2) hθ₀_C
      refine ⟨hπθ_C, ?_⟩
      rw [𝒳               , map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hπ_maxC ((C.valuation_le_one_iff θ₀).mpr hθ₀_C)
    have hπ_lt1 : R.valuation (π : K) < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have hinv : (π : K)⁻¹ ∈ R := by
        rw [← R.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
      have hπ_unit : IsUnit π := isUnit_iff_exists_inv.mpr ⟨⟨(π : K)⁻¹, hinv⟩,
        Subtype.ext (mul_inv_cancel₀ (fun h0 => hπ0 (Subtype.ext h0)))⟩
      exact notMem_maximalIdeal.mpr hπ_unit hπ_max
    have hπ_pos : 0 < R.valuation (π : K) :=
      zero_lt_iff.mpr ((R.valuation.ne_zero_iff).mpr (fun h0 => hπ0 (Subtype.ext h0)))
    let bad_k (τ : G) : ℕ :=
      if h : ∃ k : ℕ, 1 ≤ k ∧ τ ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) =
          ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) then Classical.choose h else 0
    let k_good : ℕ := ((𝓒           : Finset G).image bad_k).sup id + 1
    have hk_good_pos : 1 ≤ k_good := by omega
    let a' : F := a + ((π : K) ^ k_good) • ((π : K) • θ₀)
    have ha'_gen : ∀ τ : G, τ (a' : L) = (a' : L) → τ ∈ H := by
      intro τ hτ
      by_contra hnotH
      have hτ_θ : τ (θ : L) ≠ (θ : L) := by
        intro heq
        apply hnotH
        rw [← hFix, IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have hF_fix : ∀ y : F, τ (y : L) = (y : L) := by
          intro y
          have hy : y ∈ (⊤ : IntermediateField K F) := trivial
          rw [← hθ] at hy
          induction hy using IntermediateField.adjoin_induction with
          | mem z hz =>
            rw [𝔗                    ] at hz
            subst hz
            exact heq
          | algebraMap r => exact AlgEquiv.commutes τ r
          | add x₁ x₂ _ _ ih₁ ih₂ =>
            push_cast
            rw [map_add, ih₁, ih₂]
          | mul x₁ x₂ _ _ ih₁ ih₂ =>
            push_cast
            rw [map_mul, ih₁, ih₂]
          | inv x₁ _ ih =>
            push_cast
            rw [map_inv₀, ih]
        exact hF_fix ⟨x, hx⟩
      have hτ_πθ₀ : τ (((π : K) • θ₀ : F) : L) ≠ (((π : K) • θ₀ : F) : L) := by
        intro heq
        have hcoe : (((π : K) • θ₀ : F) : L) = algebraMap K L ((π : K) * d_coeff⁻¹) * (θ : L) := by
          simp only [θ₀, 𝒳               , MulMemClass.coe_mul]
          change algebraMap K L (π : K) * (algebraMap K L d_coeff⁻¹ * (θ : L)) = _
          rw [← mul_assoc, ← map_mul]
        rw [hcoe, map_mul, AlgEquiv.commutes] at heq
        have hne0 : algebraMap K L ((π : K) * d_coeff⁻¹) ≠ 0 := by
          rw [map_ne_zero_iff (algebraMap K L) (RingHom.injective _)]
          exact mul_ne_zero (fun h0 => hπ0 (Subtype.ext h0)) (inv_ne_zero hd_coeff_ne0)
        exact hτ_θ (mul_left_cancel₀ hne0 heq)
      have hex_k : ∃ k : ℕ, 1 ≤ k ∧ τ ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) =
          ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) := ⟨k_good, hk_good_pos, hτ⟩
      let k₀ := bad_k τ
      have hk₀ : 1 ≤ k₀ ∧ τ ((a + ((π : K) ^ k₀) • ((π : K) • θ₀) : F) : L) =
          ((a + ((π : K) ^ k₀) • ((π : K) • θ₀) : F) : L) := by
        dsimp only [k₀, bad_k]
        rw [dif_pos hex_k]
        exact Classical.choose_spec hex_k
      have hk₀_lt : k₀ < k_good := by
        have hle := 𝔡             (f := id) (𝒵                       bad_k (𝓉               τ))
        dsimp only [id] at hle
        change k₀ ≤ ((𝓒           : Finset G).image bad_k).sup id at hle
        omega
      have hsub_eq : ∀ k : ℕ,
          τ ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) =
            ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) →
          algebraMap K L ((π : K) ^ k) * (τ (((π : K) • θ₀ : F) : L) - (((π : K) • θ₀ : F) : L)) =
            (a : L) - τ (a : L) := by
        intro k hk
        have h1 : ((a + ((π : K) ^ k) • ((π : K) • θ₀) : F) : L) =
            (a : L) + algebraMap K L ((π : K) ^ k) * (((π : K) • θ₀ : F) : L) := by
          simp [𝒳               ]
        rw [h1, map_add, map_mul, AlgEquiv.commutes] at hk
        linear_combination hk
      have hdiff_eq := (hsub_eq k_good hτ).trans (hsub_eq k₀ hk₀.2).symm
      have hpow_eq := mul_right_cancel₀ (sub_ne_zero.mpr hτ_πθ₀) hdiff_eq
      have hpow_K : (π : K) ^ k_good = (π : K) ^ k₀ := (RingHom.injective (algebraMap K L)) hpow_eq
      have hpow_val : R.valuation (π : K) ^ k_good = R.valuation (π : K) ^ k₀ := by
        rw [← map_pow, ← map_pow, hpow_K]
      exact ne_of_lt (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt1 hk₀_lt) hpow_val
    have ha'_B1_all : ∀ τ : G, τ (a' : L) ∈ B₁ := by
      intro τ
      let C : ValuationSubring F := (τ⁻¹ • B₁).comap F.val
      have hC_comap : C.comap (algebraMap K F) = R := by
        ext x
        simp only [C, ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
        change ((τ⁻¹)⁻¹ : L ≃ₐ[K] L) (algebraMap K L x) ∈ B₁ ↔ x ∈ R
        rw [inv_inv, AlgEquiv.commutes τ x, ← hB₁]
        rfl
      have ha_C : a ∈ C := by
        by_cases hC0 : C = C₀
        · rw [hC0]
          have : a = (a - 1) + 1 := by ring
          rw [this]; exact add_mem ha0_mem C₀.one_mem
        · have hCS : C ∈ S := 𝓃.mpr                ⟨hC0, 𝒵                       _ (𝓉               τ⁻¹)⟩
          exact (ha_S C hCS).1
      have hπθ_C : (π : K) • θ₀ ∈ C := (hθ₀_in_C C hC_comap).1
      have hπk_C : (π : K) ^ k_good • ((π : K) • θ₀) ∈ C := by
        rw [𝒳               ]
        exact mul_mem (by rw [← ValuationSubring.mem_comap (f := algebraMap K F), hC_comap]; exact pow_mem π.2 _) hπθ_C
      have ha'_C : a' ∈ C := add_mem ha_C hπk_C
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        inv_inv] at ha'_C
      exact ha'_C
    let P := minpoly K (a' : L)
    have hP_int : IsIntegral K (a' : L) := IsGalois.integral K (a' : L)
    have hP_monic : P.Monic := minpoly.monic hP_int
    have hP_splits : (P.map (algebraMap K L)).Splits := IsGalois.splits K (a' : L)
    have hP_sep : P.Separable := IsGalois.separable K (a' : L)
    have hP_deg_ge2 : 2 ≤ P.natDegree := by
      have hFix_a' : IntermediateField.fixingSubgroup K⟮(a' : L)⟯ = H := by
        ext τ
        rw [IntermediateField.mem_fixingSubgroup_iff]
        constructor
        · intro h
          exact ha'_gen τ (h (a' : L) (IntermediateField.mem_adjoin_simple_self K (a' : L)))
        · intro hτ x hx
          induction hx using IntermediateField.adjoin_induction with
          | mem y hy =>
            rw [𝔗                    ] at hy
            subst hy
            have hm := a'.2
            rw [IntermediateField.mem_fixedField_iff] at hm
            exact hm τ hτ
          | algebraMap r => exact AlgEquiv.commutes τ r
          | add x₁ x₂ _ _ ih₁ ih₂ => exact (map_add τ _ _).trans (congrArg₂ (· + ·) ih₁ ih₂)
          | mul x₁ x₂ _ _ ih₁ ih₂ => exact (map_mul τ _ _).trans (congrArg₂ (· * ·) ih₁ ih₂)
          | inv x₁ _ ih => exact (map_inv₀ τ _).trans (congrArg Inv.inv ih)
      have hKa'_eq_F : K⟮(a' : L)⟯ = F := by
        rw [← IsGalois.fixedField_fixingSubgroup (K := K⟮(a' : L)⟯), hFix_a']
      have hF_ne_bot : F ≠ ⊥ := by
        intro hbot
        have := congrArg IntermediateField.fixingSubgroup hbot
        rw [hFix, IntermediateField.fixingSubgroup_bot] at this
        exact hσ_not_H (this ▸ Subgroup.mem_top σ)
      have hrank : 2 ≤ Module.finrank K K⟮(a' : L)⟯ := by
        rw [hKa'_eq_F]
        by_contra hlt
        have hle1 : Module.finrank K F ≤ 1 := by omega
        have hpos : 0 < Module.finrank K F := Module.finrank_pos
        have heq1 : Module.finrank K F = 1 := by omega
        exact hF_ne_bot (IntermediateField.finrank_eq_one_iff.mp heq1)
      rwa [IntermediateField.adjoin.finrank hP_int] at hrank
    have hP_roots_in_B1 : ∀ r ∈ (P.map (algebraMap K L)).roots, r ∈ B₁ := by
      intro r hr
      rw [𝓇                    (𝒹                      hP_monic.ne_zero), 𝒾                ,
        𝒜                  , ← 𝓂                   ] at hr
      obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root (K := K) (L := L)
        (𝒰                               (a' : L)) hr
      have hτ : σ₀.symm (a' : L) = r := (σ₀.symm_apply_eq).mpr hσ₀.symm
      rw [← hτ]
      exact ha'_B1_all σ₀.symm
    have hP_coeffs_in_R : ∀ i : ℕ, P.coeff i ∈ R := by
      intro i
      rw [← hB₁, ValuationSubring.mem_comap]
      have hprod := hP_splits.eq_prod_roots_of_monic (hP_monic.map (algebraMap K L))
      have heq_coeff : algebraMap K L (P.coeff i) = (P.map (algebraMap K L)).coeff i := by
        simp
      rw [heq_coeff, hprod]
      have hprod_in_B1 : ∀ rs : Multiset L, (∀ r ∈ rs, r ∈ B₁) →
          ∀ j : ℕ, ((rs.map fun r => X - C r).prod).coeff j ∈ B₁ := by
        have hmul_B1 : ∀ p q : L[X], (∀ i, p.coeff i ∈ B₁) → (∀ i, q.coeff i ∈ B₁) →
            ∀ i, (p * q).coeff i ∈ B₁ := by
          intro p q hp hq i
          rw [𝔃                   ]
          exact sum_mem fun x _ => mul_mem (hp x.1) (hq x.2)
        intro rs hrs
        induction rs using 𝒲                     with
        | empty =>
          intro j
          simp only [𝔖                , 𝔒                 ]
          rw [𝔂                   ]
          by_cases hj : j = 0
          · rw [if_pos hj]; exact B₁.one_mem
          · rw [if_neg hj]; exact B₁.zero_mem
        | @cons r rs ih =>
          intro j
          simp only [𝒬                , 𝒪                 ]
          refine hmul_B1 (X - C r) _ (fun i => ?_)
            (ih (fun s hs => hrs s (𝒥                        hs))) j
          rw [𝔁                   , 𝔉                 , 𝔊                 ]
          rcases i with _ | _ | i
          · rw [if_neg (by omega), if_pos rfl, zero_sub]
            exact neg_mem (hrs r (𝒶                      _ _))
          · rw [if_pos rfl, if_neg (by omega), sub_zero]
            exact B₁.one_mem
          · rw [if_neg (by omega), if_neg (by omega), sub_zero]
            exact B₁.zero_mem
      exact hprod_in_B1 _ hP_roots_in_B1 i
    let PR : R[X] := ∑ i ∈ 𝒦            (P.natDegree + 1),
      C ⟨P.coeff i, hP_coeffs_in_R i⟩ * X ^ i
    have hPR_map : PR.map R.subtype = P := by
      ext k
      simp only [PR, 𝓮                 , 𝓚                 , 𝓲               ,
        𝓯                 , 𝓱               , 𝓛                         ,
        𝓧                     , 𝓦                     , mul_ite, mul_one, mul_zero]
      by_cases hk : k < P.natDegree + 1
      · rw [𝓘                    k]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (𝒱.mpr                hk) h
      · rw [𝓐                  (fun b hb => by simp [show k ≠ b by have := 𝒱.mp                hb; omega]),
          𝒷                                        (by omega)]
    have hPR_monic : PR.Monic := by
      apply 𝓶                             (f := R.subtype) (fun _ _ h => Subtype.ext h)
      rwa [hPR_map]
    have ha'_in_1_max : a' - 1 ∈ C₀ ∧ C₀.valuation (a' - 1) < 1 := by
      have hπθ := hθ₀_in_C C₀ hC₀_comap
      have hπk : (π : K) ^ k_good • ((π : K) • θ₀) ∈ C₀ ∧
          C₀.valuation ((π : K) ^ k_good • ((π : K) • θ₀)) < 1 := by
        refine ⟨by rw [𝒳               ]; exact mul_mem (by rw [← ValuationSubring.mem_comap (f := algebraMap K F), hC₀_comap]; exact pow_mem π.2 _) hπθ.1, ?_⟩
        rw [𝒳               , map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right
          (C₀.valuation_le_one_iff _ |>.mpr (by rw [← ValuationSubring.mem_comap (f := algebraMap K F), hC₀_comap]; exact pow_mem π.2 _)) zero_le hπθ.2
      have hident : a' - 1 = (a - 1) + (π : K) ^ k_good • ((π : K) • θ₀) := by dsimp [a']; ring
      rw [hident]
      exact ⟨add_mem ha0_mem hπk.1, C₀.valuation.map_add_lt ha0_lt hπk.2⟩
    have ha'_B1_sub1 : B₁.valuation ((a' : L) - 1) < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have hinv : ((a' : L) - 1)⁻¹ ∈ B₁ := by
        rw [← B₁.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
      have hinv_C0 : (a' - 1)⁻¹ ∈ C₀ := by
        change ((a' - 1)⁻¹ : F) ∈ B₁.comap F.val
        simpa [ValuationSubring.mem_comap] using hinv
      rw [← C₀.valuation_le_one_iff, map_inv₀] at hinv_C0
      have hpos : 0 < C₀.valuation (a' - 1) := by
        by_contra h0
        have h0' : C₀.valuation (a' - 1) = 0 := le_antisymm (not_lt.mp h0) zero_le
        have h0'' : a' - 1 = 0 := (C₀.valuation.zero_iff).mp h0'
        have hL0 : (a' : L) - 1 = 0 := by
          have : (a' : L) - 1 = ((a' - 1 : F) : L) := by simp
          rw [this, h0'', ZeroMemClass.coe_zero]
        rw [hL0, map_zero] at hge
        exact not_le_of_gt zero_lt_one hge
      exact absurd hinv_C0 (not_le_of_gt ((one_lt_inv₀ hpos).mpr ha'_in_1_max.2))
    have hother_roots_max : ∀ r ∈ (P.map (algebraMap K L)).roots, r ≠ (a' : L) →
        B₁.valuation r < 1 := by
      intro r hr hr_ne
      rw [𝓇                    (𝒹                      hP_monic.ne_zero), 𝒾                ,
        𝒜                  , ← 𝓂                   ] at hr
      obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root (K := K) (L := L)
        (𝒰                               (a' : L)) hr
      let τ : G := σ₀.symm
      have hτ : τ (a' : L) = r := (σ₀.symm_apply_eq).mpr hσ₀.symm
      have hτ_not_H : τ ∉ H := fun h => hr_ne (by
        rw [← hτ]
        have hm := a'.2
        rw [IntermediateField.mem_fixedField_iff] at hm
        exact hm τ h)
      have hτinv_not_H : τ⁻¹ ∉ H := fun h => hτ_not_H (inv_inv τ ▸ Subgroup.inv_mem H h)
      let C : ValuationSubring F := (τ⁻¹ • B₁).comap F.val
      have hC_ne : C ≠ C₀ := fun h => hτinv_not_H (hS_ne_check τ⁻¹ h)
      have hC_S : C ∈ S := 𝓃.mpr                ⟨hC_ne, 𝒵                       _ (𝓉               τ⁻¹)⟩
      have hC_comap : C.comap (algebraMap K F) = R := (hS_comap C hC_S).1
      have ha'_C : C.valuation a' < 1 := by
        have h1 := (ha_S C hC_S).2
        have hπθ := (hθ₀_in_C C hC_comap).2
        have hπk : C.valuation ((π : K) ^ k_good • ((π : K) • θ₀)) < 1 := by
          rw [𝒳               , map_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_right
            (C.valuation_le_one_iff _ |>.mpr (by rw [← ValuationSubring.mem_comap (f := algebraMap K F), hC_comap]; exact pow_mem π.2 _)) zero_le hπθ
        exact C.valuation.map_add_lt h1 hπk
      by_contra hge
      rw [not_lt] at hge
      have hinv : r⁻¹ ∈ B₁ := by
        rw [← B₁.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
      rw [← hτ] at hinv
      have hinv' : (a' : L)⁻¹ ∈ τ⁻¹ • B₁ := by
        rw [ValuationSubring.mem_inv_pointwise_smul_iff]
        change τ ((a' : L)⁻¹) ∈ B₁
        rw [map_inv₀]
        exact hinv
      have hinv_C : (a')⁻¹ ∈ C := by
        change ((a'⁻¹ : F) : L) ∈ τ⁻¹ • B₁
        rw [IntermediateField.coe_inv]
        exact hinv'
      rw [← C.valuation_le_one_iff, map_inv₀] at hinv_C
      have hpos : 0 < C.valuation a' := by
        by_contra h0
        have h0' : C.valuation a' = 0 := le_antisymm (not_lt.mp h0) zero_le
        have h0'' : a' = 0 := (C.valuation.zero_iff).mp h0'
        have hr0 : r = 0 := by rw [← hτ, h0'', ZeroMemClass.coe_zero, map_zero]
        rw [hr0, map_zero] at hge
        exact not_le_of_gt zero_lt_one hge
      exact absurd hinv_C (not_le_of_gt ((one_lt_inv₀ hpos).mpr ha'_C))
    exact henselian_split_contradiction R B₁ hB₁ (a' : L) P PR hPR_map hPR_monic
      (minpoly.irreducible hP_int) hP_monic hP_splits hP_sep hP_deg_ge2 (minpoly.aeval K (a' : L))
      ha'_B1_sub1 hP_roots_in_B1 hother_roots_max

lemma unique_valuationSubring_of_henselian_normal {K N : Type u} [Field K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [Normal K N] (R : ValuationSubring K) [HenselianLocalRing R]
    (B₁ B₂ : ValuationSubring N)
    (hB₁ : B₁.comap (algebraMap K N) = R) (hB₂ : B₂.comap (algebraMap K N) = R) :
    B₁ = B₂ := by
  let Nsep := separableClosure K N
  have : FiniteDimensional K Nsep := FiniteDimensional.left K Nsep N
  have : IsGalois K Nsep := separableClosure.isGalois K N
  have : IsPurelyInseparable Nsep N := separableClosure.isPurelyInseparable K N
  have hsep_eq : B₁.comap (algebraMap Nsep N) = B₂.comap (algebraMap Nsep N) := by
    apply unique_valuationSubring_of_henselian_galois R
    · ext x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
        ← IsScalarTower.algebraMap_apply K Nsep N, ← hB₁, ValuationSubring.mem_comap]
    · ext x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
        ← IsScalarTower.algebraMap_apply K Nsep N, ← hB₂, ValuationSubring.mem_comap]
  exact valuation_purelyInseparable_unique B₁ B₂ hsep_eq

theorem isAlgebraicallyMaximal_of_polyMin {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) (hPM : PolyMin w) :
    IsAlgebraicallyMaximal w := by
  have : HenselianLocalRing w.valuationSubring := henselian_of_polyMin w hPM
  intro E _ _ _ B hB_equiv ⟨hvalgrp, hres⟩ α
  by_contra hnot_surj
  push Not at hnot_surj
  let L := AlgebraicClosure E
  obtain ⟨B_L, hBL_equiv⟩ := exists_valuationSubring_extension (L := L) B.valuation
  have hBL_comap_E : B_L.comap (algebraMap E L) = B := by
    have hBL_sub := hBL_equiv
    rw [Valuation.isEquiv_iff_valuationSubring] at hBL_sub
    ext x
    have h1 : x ∈ B_L.comap (algebraMap E L) ↔ (B_L.valuation.comap (algebraMap E L)) x ≤ 1 := by
      simp [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]
    have h2 : x ∈ B ↔ B.valuation x ≤ 1 := (ValuationSubring.valuation_le_one_iff B x).symm
    rw [h1, h2]
    have hmem : x ∈ (B_L.valuation.comap (algebraMap E L)).valuationSubring ↔
        x ∈ B.valuation.valuationSubring := by rw [hBL_sub]
    simpa [Valuation.mem_valuationSubring_iff] using hmem
  have hBL_comap_K : B_L.comap (algebraMap K L) = w.valuationSubring := by
    have hB_sub := hB_equiv
    rw [Valuation.isEquiv_iff_valuationSubring] at hB_sub
    ext x
    have h1 : x ∈ B_L.comap (algebraMap K L) ↔ algebraMap K E x ∈ B_L.comap (algebraMap E L) := by
      simp [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply K E L]
    rw [h1, hBL_comap_E, ← ValuationSubring.valuation_le_one_iff]
    change (B.valuation.comap (algebraMap K E)) x ≤ 1 ↔ x ∈ w.valuationSubring
    have hmem : x ∈ (B.valuation.comap (algebraMap K E)).valuationSubring ↔
        x ∈ w.valuationSubring := by rw [hB_sub]
    simpa [Valuation.mem_valuationSubring_iff] using hmem
  let αL : L := algebraMap E L α
  let M₀ : IntermediateField K L := K⟮αL⟯
  let N : IntermediateField K L := IntermediateField.normalClosure K M₀ L
  have hα_int : IsIntegral K α := (𝒰                               (R := K) α).isIntegral
  have hαL_int : IsIntegral K αL := IsIntegral.algebraMap hα_int
  have : FiniteDimensional K M₀ := IntermediateField.adjoin.finiteDimensional hαL_int
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K M₀ L
  have : Normal K N := normalClosure.normal K M₀ L
  let BN : ValuationSubring N := B_L.comap N.val
  have hBN_comap : BN.comap (algebraMap K N) = w.valuationSubring := by
    ext x
    change algebraMap K L x ∈ B_L ↔ x ∈ w.valuationSubring
    rw [← hBL_comap_K]
    rfl
  have hαL_mem_N : αL ∈ N :=
    M₀.le_normalClosure (IntermediateField.mem_adjoin_simple_self K αL)
  let αN : N := ⟨αL, hαL_mem_N⟩
  let P := minpoly K α
  have hP_eq : minpoly K αN = P := by
    have h1 : minpoly K αL = P := minpoly.algHom_eq (IsScalarTower.toAlgHom K E L)
      (RingHom.injective (algebraMap E L)) α
    have h2 : minpoly K αL = minpoly K αN := minpoly.algHom_eq N.val Subtype.val_injective αN
    exact h2.symm.trans h1
  have hP_splits : (P.map (algebraMap K N)).Splits := by
    rw [← hP_eq]
    exact (inferInstance : Normal K N).splits' αN
  have hP_monic : P.Monic := minpoly.monic hα_int
  have hP_deg_pos : 0 < P.natDegree := minpoly.natDegree_pos hα_int
  have hroot_val : ∀ r ∈ (P.map (algebraMap K N)).roots, ∀ a : K,
      B_L.valuation ((r : L) - algebraMap K L a) = B_L.valuation (αL - algebraMap K L a) := by
    intro r hr a
    rw [𝓇                    (𝒹                      hP_monic.ne_zero), 𝒾                ,
      𝒜                  , ← 𝓂                   , ← hP_eq] at hr
    obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root (K := K) (L := N)
      (𝒰                               αN) hr
    let τ : N ≃ₐ[K] N := σ₀.symm
    have hτ : τ αN = r := (σ₀.symm_apply_eq).mpr hσ₀.symm
    have hBN_smul : (τ⁻¹ • BN) = BN := by
      apply unique_valuationSubring_of_henselian_normal w.valuationSubring
      · ext x
        simp only [ValuationSubring.mem_comap, ValuationSubring.mem_inv_pointwise_smul_iff]
        change τ (algebraMap K N x) ∈ BN ↔ x ∈ w.valuationSubring
        rw [AlgEquiv.commutes τ x, ← hBN_comap]
        rfl
      · exact hBN_comap
    have hBN_val : ∀ z : N, BN.valuation (τ z) = BN.valuation z := by
      have hτ_mem : ∀ x : N, τ x ∈ BN ↔ x ∈ BN := fun x => by
        change τ • x ∈ BN ↔ x ∈ BN
        rw [← ValuationSubring.mem_inv_pointwise_smul_iff, hBN_smul]
      have hτ_pow_mem : ∀ k : ℕ, ∀ x : N, (τ ^ k) x ∈ BN ↔ x ∈ BN := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ', AlgEquiv.mul_apply, hτ_mem, ih]
      have hτ_pow_lt1 : ∀ k : ℕ, ∀ x : N, BN.valuation x < 1 → BN.valuation ((τ ^ k) x) < 1 := by
        intro k x hx
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hx_inv_gt1 : 1 < BN.valuation x⁻¹ := by
            rw [map_inv₀]
            exact (one_lt_inv₀ (zero_lt_iff.mpr ((BN.valuation.ne_zero_iff).mpr hx0))).mpr hx
          have hx_inv_not : x⁻¹ ∉ BN := fun h => not_le_of_gt hx_inv_gt1 ((BN.valuation_le_one_iff _).mpr h)
          have hpow_not : ((τ ^ k) x)⁻¹ ∉ BN := by
            rw [← map_inv₀, hτ_pow_mem]
            exact hx_inv_not
          have hpow_inv_gt1 : 1 < BN.valuation ((τ ^ k) x)⁻¹ :=
            not_le.mp ((BN.valuation_le_one_iff _).not.mpr hpow_not)
          rw [map_inv₀] at hpow_inv_gt1
          exact inv_lt_one_of_one_lt₀ hpow_inv_gt1 |> fun h => by simpa using h
      have hprod_lt1 : ∀ u : N, BN.valuation u < 1 →
          ∀ (m : ℕ), 0 < m → BN.valuation (∏ k ∈ 𝒦            m, (τ ^ k) u) < 1 := by
        intro u hu m hm
        rw [map_prod]
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simpa using hu
          | succ m =>
            rw [𝓫                     ]
            exact mul_lt_one_of_nonneg_of_lt_one_right
              (le_of_lt (ih (Nat.succ_pos m))) zero_le (hτ_pow_lt1 (m + 1) u hu)
      intro z
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hτz0 : τ z ≠ 0 := (map_ne_zero_iff τ (EquivLike.injective τ)).mpr hz0
        have hz_pos : 0 < BN.valuation z := zero_lt_iff.mpr ((BN.valuation.ne_zero_iff).mpr hz0)
        have hτz_pos : 0 < BN.valuation (τ z) := zero_lt_iff.mpr ((BN.valuation.ne_zero_iff).mpr hτz0)
        have hm_pos : 0 < orderOf τ := (isOfFinOrder_of_finite τ).orderOf_pos
        have hτm : τ ^ orderOf τ = 1 := pow_orderOf_eq_one τ
        have hprod_id1 : ∀ n : ℕ, ∏ k ∈ 𝒦            n, (τ ^ (k + 1)) z / (τ ^ k) z = (τ ^ n) z / z := by
          intro n; induction n with
          | zero => simp [hz0]
          | succ n ih =>
            rw [𝓫                     , ih]
            have hn0 : (τ ^ n) z ≠ 0 := (map_ne_zero_iff (τ ^ n) (EquivLike.injective _)).mpr hz0
            field_simp [hn0, hz0]
        have hprod_id2 : ∀ n : ℕ, ∏ k ∈ 𝒦            n, (τ ^ k) z / (τ ^ (k + 1)) z = z / (τ ^ n) z := by
          intro n; induction n with
          | zero => simp [hz0]
          | succ n ih =>
            rw [𝓫                     , ih]
            have hn0 : (τ ^ n) z ≠ 0 := (map_ne_zero_iff (τ ^ n) (EquivLike.injective _)).mpr hz0
            have hn10 : (τ ^ (n + 1)) z ≠ 0 :=
              (map_ne_zero_iff (τ ^ (n + 1)) (EquivLike.injective _)).mpr hz0
            field_simp [hn0, hn10]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let u := τ z * z⁻¹
          have hu_lt : BN.valuation u < 1 := by
            dsimp [u]; rw [map_mul, map_inv₀]
            have h1 := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hz_pos)
            rwa [mul_inv_cancel₀ hz_pos.ne'] at h1
          have hprod : ∏ k ∈ 𝒦            (orderOf τ), (τ ^ k) u = 1 := by
            have hterm : ∀ k : ℕ, (τ ^ k) u = (τ ^ (k + 1)) z / (τ ^ k) z := fun k => by
              dsimp [u]
              rw [map_mul, map_inv₀, ← AlgEquiv.mul_apply, ← pow_succ, div_eq_mul_inv]
            simp_rw [hterm]
            rw [hprod_id1, hτm]
            simp [hz0]
          have hbad := hprod_lt1 u hu_lt (orderOf τ) hm_pos
          rw [hprod, map_one] at hbad
          exact lt_irrefl 1 hbad
        · let u := z * (τ z)⁻¹
          have hu_lt : BN.valuation u < 1 := by
            dsimp [u]; rw [map_mul, map_inv₀]
            have h1 := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hτz_pos)
            rwa [mul_inv_cancel₀ hτz_pos.ne'] at h1
          have hprod : ∏ k ∈ 𝒦            (orderOf τ), (τ ^ k) u = 1 := by
            have hterm : ∀ k : ℕ, (τ ^ k) u = (τ ^ k) z / (τ ^ (k + 1)) z := fun k => by
              dsimp [u]
              rw [map_mul, map_inv₀, ← AlgEquiv.mul_apply, ← pow_succ, div_eq_mul_inv]
            simp_rw [hterm]
            rw [hprod_id2, hτm]
            simp [hz0]
          have hbad := hprod_lt1 u hu_lt (orderOf τ) hm_pos
          rw [hprod, map_one] at hbad
          exact lt_irrefl 1 hbad
    have hBN_eq : ∀ z₁ z₂ : N, BN.valuation z₁ = BN.valuation z₂ →
        B_L.valuation (z₁ : L) = B_L.valuation (z₂ : L) := by
      intro z₁ z₂ hz
      have h_equiv : (B_L.valuation.comap N.val.toRingHom).IsEquiv BN.valuation := by
        rw [Valuation.isEquiv_iff_valuationSubring]
        ext y
        simp [Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff, BN]
      exact le_antisymm ((h_equiv z₁ z₂).mpr (le_of_eq hz)) ((h_equiv z₂ z₁).mpr (le_of_eq hz.symm))
    have heq_sub : r - algebraMap K N a = τ (αN - algebraMap K N a) := by
      rw [_root_.map_sub, AlgEquiv.commutes, hτ]
    have hvalN := hBN_val (αN - algebraMap K N a)
    rw [← heq_sub] at hvalN
    exact hBN_eq (r - algebraMap K N a) (αN - algebraMap K N a) hvalN
  have hP_eval_eq : ∀ a : K,
      B_L.valuation (algebraMap K L (P.eval a)) =
        B_L.valuation (αL - algebraMap K L a) ^ P.natDegree := by
    intro a
    have hev : algebraMap K L (P.eval a) = N.val ((P.map (algebraMap K N)).eval (algebraMap K N a)) := by
      rw [𝒜                  , Polynomial.eval₂_at_apply]
      rfl
    rw [hev, hP_splits.eq_prod_roots_of_monic (hP_monic.map (algebraMap K N)),
      𝒿                            , map_multiset_prod, map_multiset_prod]
    simp only [𝓌               , 𝓊                ]
    have hcard : (P.map (algebraMap K N)).roots.card = P.natDegree := by
      rw [← hP_splits.natDegree_eq_card_roots, 𝓈                                        (RingHom.injective _)]
    have hmap : ((P.map (algebraMap K N)).roots.map fun r : N =>
        B_L.valuation ((r : L) - algebraMap K L a)).prod =
        B_L.valuation (αL - algebraMap K L a) ^ P.natDegree := by
      have hind : ∀ s : Multiset N, (∀ r ∈ s, r ∈ (P.map (algebraMap K N)).roots) →
          (s.map fun r : N => B_L.valuation ((r : L) - algebraMap K L a)).prod =
            B_L.valuation (αL - algebraMap K L a) ^ s.card := by
        intro s hs
        induction s using 𝒲                     with
        | empty => simp
        | @cons r rs ih =>
          rw [𝒬                , 𝒪                 , 𝕏                 , pow_succ',
            hroot_val r (hs r (𝒶                      _ _)) a,
            ih fun q hq => hs q (𝒥                        hq)]
      rw [hind _ (fun r hr => hr), hcard]
    have hneg : ∀ r ∈ (P.map (algebraMap K N)).roots,
        B_L.valuation (algebraMap K L a - (r : L)) = B_L.valuation ((r : L) - algebraMap K L a) := by
      intro r _
      rw [← B_L.valuation.map_neg, neg_sub]
    calc ((P.map (algebraMap K N)).roots.map fun x : N =>
            B_L.valuation (N.val ((X - C x).eval (algebraMap K N a)))).prod
        = ((P.map (algebraMap K N)).roots.map fun x : N =>
            B_L.valuation (algebraMap K L a - (x : L))).prod := by
          congr 1
          refine 𝓎                  rfl fun r _ => ?_
          simp only [𝒯                  , 𝒴                , 𝒩                , _root_.map_sub]
          rfl
      _ = ((P.map (algebraMap K N)).roots.map fun r : N =>
            B_L.valuation ((r : L) - algebraMap K L a)).prod := by
          congr 1
          exact 𝓎                  rfl hneg
      _ = B_L.valuation (αL - algebraMap K L a) ^ P.natDegree := hmap
  obtain ⟨a₀, ha₀_min⟩ := hPM P
  have ha₀_dist_min : ∀ y : K, B.valuation (α - algebraMap K E a₀) ≤ B.valuation (α - algebraMap K E y) := by
    intro y
    have hw_le : w (P.eval a₀) ≤ w (P.eval y) := ha₀_min y
    have hBL_K : (B_L.valuation.comap (algebraMap K L)).IsEquiv w := by
      rw [Valuation.isEquiv_iff_valuationSubring]
      ext x
      simp only [Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
        ValuationSubring.valuation_le_one_iff]
      rw [← ValuationSubring.mem_comap (f := algebraMap K L), hBL_comap_K,
        Valuation.mem_valuationSubring_iff]
    have hpow_le : B_L.valuation (αL - algebraMap K L a₀) ^ P.natDegree ≤
        B_L.valuation (αL - algebraMap K L y) ^ P.natDegree := by
      rw [← hP_eval_eq a₀, ← hP_eval_eq y]
      exact (hBL_K (P.eval a₀) (P.eval y)).mpr hw_le
    have hL_le : B_L.valuation (αL - algebraMap K L a₀) ≤ B_L.valuation (αL - algebraMap K L y) := by
      by_contra hgt
      rw [not_le] at hgt
      exact not_le_of_gt (pow_lt_pow_left₀ hgt zero_le hP_deg_pos.ne') hpow_le
    have hL_le' : (B_L.valuation.comap (algebraMap E L)) (α - algebraMap K E a₀) ≤
        (B_L.valuation.comap (algebraMap E L)) (α - algebraMap K E y) := by
      simpa [αL, _root_.map_sub, IsScalarTower.algebraMap_apply K E L] using hL_le
    exact (hBL_equiv _ _).mp hL_le'
  obtain ⟨c, hc⟩ := hvalgrp (α - algebraMap K E a₀)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hc
    have hsub0 : α - algebraMap K E a₀ = 0 := (B.valuation.zero_iff).mp hc.symm
    exact hnot_surj a₀ (sub_eq_zero.mp hsub0).symm
  let z : E := (α - algebraMap K E a₀) / algebraMap K E c
  have hz_le1 : B.valuation z ≤ 1 := by
    dsimp [z]
    rw [map_div₀, ← hc, div_self ((B.valuation.ne_zero_iff).mpr
      ((map_ne_zero_iff (algebraMap K E) (RingHom.injective _)).mpr hc0))]
  obtain ⟨b, _, hb_lt⟩ := hres z hz_le1
  have hlt_min : B.valuation (α - algebraMap K E (a₀ + c * b)) < B.valuation (α - algebraMap K E a₀) := by
    have heq : α - algebraMap K E (a₀ + c * b) = algebraMap K E c * (z - algebraMap K E b) := by
      have hcE : algebraMap K E c ≠ 0 := (map_ne_zero_iff (algebraMap K E) (RingHom.injective _)).mpr hc0
      dsimp [z]
      rw [map_add, map_mul, mul_sub, mul_div_cancel₀ _ hcE]
      ring
    rw [heq, map_mul, hc]
    have hpos : 0 < B.valuation (α - algebraMap K E a₀) :=
      zero_lt_iff.mpr ((B.valuation.ne_zero_iff).mpr (sub_ne_zero.mpr (Ne.symm (hnot_surj a₀))))
    exact mul_lt_of_lt_one_right hpos hb_lt
  exact not_le_of_gt hlt_min (ha₀_dist_min (a₀ + c * b))

end BackwardDirection

end OMA.P_mo_107497

theorem OMA.solution : type_of% @OMA.S_mo_107497.main := by
  intro K _ Γ₀ _ w
  rw [OMA.P_mo_107497.sentence_iff_polyMin w]
  exact ⟨OMA.P_mo_107497.polyMin_of_isAlgebraicallyMaximal w,
    OMA.P_mo_107497.isAlgebraicallyMaximal_of_polyMin w⟩


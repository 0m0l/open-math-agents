import OMAReductions.R_mo_361229_R1_H2_R1
open Algebra renaming smul_def → 𝓻
open Finite renaming injective_iff_bijective → 𝔚
open Finset renaming mem_filter → 𝒢,mem_univ → 𝒥,sum_congr → 𝒩,univ → 𝒰,card_univ → 𝒲,card_image_of_injective → 𝒷,prod_eq_zero → 𝒿,sum_le_sum → 𝓀,sum_comm → 𝓂,mem_image → 𝓅,mul_sum → 𝓉,single_le_sum → 𝓌,sum_add_distrib → 𝓎,sum_const → 𝓐,sum_eq_single → 𝓓,prod_ne_zero_iff → 𝓗,sum_sub_distrib → 𝓘,prod_eq_multiset_prod → 𝓛,mem_range → 𝓢,mem_erase → 𝓣,sum_product → 𝓦,mem_product → 𝓧,prod_eq_zero_iff → 𝓨,range → 𝓫,card_filter → 𝓵,mem_range_succ_iff → 𝓸,sum_nonneg → 𝓹,mem_image_of_mem → 𝓾,sum_mul → 𝔅,card_filter_add_card_filter_not → 𝔈,sum_eq_zero → 𝔎,card_eq_sum_card_fiberwise → 𝔑,prod_congr → 𝔓,mem_insert → 𝔔,card_bij → 𝔞,card_le_card_of_injOn → 𝔟,sum_le_sum_of_subset → 𝔣,sup_le → 𝔬,sum_le_card_nsmul → 𝔰,card_erase_of_mem → 𝔱,mem_insert_self → 𝔸,mem_singleton → 𝕊,induction_on → 𝕐,card_product → 𝕒,card_le_card → 𝕓,sum_ite_eq' → 𝕖,mem_biUnion → 𝕗,sum_subset → 𝕚,sum_insert → 𝕛,sum_image → 𝕞,sup_mono → 𝕟,mem_coe → 𝕠,Iic → 𝕨,sum_subtype → ġ,sum_pair → Ģ,sum_ite_eq → ģ,sum_filter → Ĥ,sum_fiberwise_of_maps_to → ĥ,sum_div → Ħ,sum_boole → ħ,sum_add_sum_compl → Ĩ,subset_union_right → ĩ,subset_union_left → Ī,subset_insert → ī,prod_nbij' → Ĭ,prod_insert → ĭ,prod_image → Į,prod_fiberwise_of_maps_to → į,prod_coe_sort → İ,prod_bij → ı,mul_prod_erase → Ĳ,mem_singleton_self → ĳ,mem_sigma → Ĵ,mem_insert_of_mem → ĵ,mem_def → Ķ,mem_compl → ķ,mem_Iic → ĸ,filter_true_of_mem → Ĺ,exists_ne_zero_of_sum_ne_zero → ĺ,exists_mem_notMem_of_card_lt_card → Ļ,exists_mem_eq_sup → ļ,esymm_map_val → Ľ,eq_empty_of_forall_notMem → ľ,dvd_sum → Ŀ,dvd_prod_of_mem → ŀ,coe_image → Ł,coe_filter → ł,card_val → Ń,card_singleton → ń,card_sigma → Ņ,card_nsmul_le_sum → ņ,card_le_univ → Ň,card_insert_of_notMem → ň,card_insert_le → ŉ,card_image_of_injOn → Ŋ,card_image_le → ŋ,card_filter_le → Ō,card_equiv → ō,card_eq_sum_ones → Ŏ,card_empty → ŏ,card_biUnion_le → Ő,abs_sum_le_sum_abs → ő
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝕘,antidiagonal → 𝕙
open Fintype renaming card → 𝒞,card_fin → 𝒶,piFinset → 𝒽,card_perm → 𝓈,card_pos → 𝓏,prod_equiv → 𝓥,mem_piFinset → 𝓮,linearIndependent_iff → 𝔙,equivFinOfCardEq → 𝔫,sum_equiv → 𝕕,sum_prod_type → Ĕ,one_lt_card → ĕ,equivFin → Ė,card_units → ė,card_subtype → Ę,card_prod → ę,card_piFinset_const → Ě,card_piFinset → ě,card_fun → Ĝ,card_congr → ĝ,card_coe → Ğ
open Function renaming Injective → 𝒦,iterate_succ_apply' → 𝓙,ne_iff → Ē,comp_apply → ē
open Int renaming castRingHom → 𝓩
open Matrix renaming of_apply → 𝔜,det_apply → 𝕝,cons_val_zero → ğ,cons_val_one → Ġ
open Multiset renaming mem_toFinset → 𝒸,toFinset_card_le → 𝓑,prod_X_sub_C_dvd_iff_le_roots → 𝔃,map_map → 𝔒,le_iff_subset → 𝔮,dedup_eq_self → 𝔯,toFinset_val → 𝔵,mem_map → 𝕔,toFinset_sum_count_eq → ċ,toFinset_card_of_nodup → Č,prod_X_sub_C_coeff → č,count_eq_zero → Ď,count_eq_one_of_mem → ď,card_map → Đ,card → đ
open Multiset.Nodup renaming map → 𝔩
open MvPolynomial renaming eval → 𝒜,aeval → 𝒬,X → 𝒱,C → 𝓃,rename → 𝓋,algHom_ext → 𝓔,esymmAlgEquiv → 𝓚,map → 𝓜,aeval_X → 𝓬,induction_on → 𝓲,totalDegree → 𝓳,eval_map → 𝓺,eval_C → 𝓿,totalDegree_finsetProd → 𝔀,esymm → 𝔁,coeff → 𝔂,algebraMvPolynomial → 𝔇,mem_support_iff → 𝔏,le_totalDegree → 𝔐,map_map → 𝔨,totalDegree_mul_of_isDomain → 𝕮,totalDegree_mul → 𝕯,totalDegree_finset_sum → 𝕰,totalDegree_X → 𝕱,totalDegree_C → 𝕲,support_map_subset → 𝕳,support_map_of_injective → 𝕴,schwartz_zippel_totalDegree → 𝕵,schwartz_zippel_sum_degreeOf → 𝕶,ringHom_ext → 𝕷,rename_injective → 𝕸,monomial_eq → 𝕹,monomial → 𝕺,map_injective → 𝕻,map_comp_C → 𝕼,map_X → 𝕽,map_C → 𝕾,eval_rename → 𝕿,esymmAlgHom_apply → 𝖀,degrees_map_of_injective → 𝖁,degreeOf_rename_of_injective → 𝖂,degreeOf_def → 𝖃,coeff_zero → 𝖄,coeff_sum → 𝖅,coeff_monomial → 𝖆,coeff_map → 𝖇,coeff_X' → 𝖈,coeff_C_mul → 𝖉,algebraMap_def → 𝖊,X_ne_zero → 𝖋
open Nat renaming mul_le_mul_right → 𝒯,mul_le_mul_left → 𝒳,card → 𝒴,card_eq_fintype_card → 𝒻,add_le_add_right → 𝓇,lt_succ_of_le → 𝓖,sub_add_cancel → 𝓪,cast_nonneg → 𝓴,zero_le → 𝓽,sub_le → 𝔄,sqrt → 𝔉,one_le_pow → 𝔊,eq_zero_or_pos → 𝔖,le_add_right → 𝔢,card_congr → 𝔲,add_le_add → 𝔳,card_prod → 𝔾,strong_induction_on → 𝕃,mul_div_cancel_left → 𝕄,le_mul_of_pos_right → 𝕆,card_fun → 𝕍,card_fin → 𝕎,one_le_iff_ne_zero → 𝕏,mod_eq_of_lt → 𝕡,lt_succ_iff → 𝕢,le_self_pow → 𝕣,mul_le_mul → 𝕥,cast_zero → 𝕧,zero_div → 𝕩,succ_mul → 𝕪,cast_pow → 𝕫,cast_one → 𝕬,cast → Ċ
open Polynomial renaming map_map → 𝒵,C → 𝓁,map_prod → 𝓆,induction_on' → 𝓊,map_injective → 𝓒,aeval → 𝓠,C_ne_zero → 𝓭,map_sub → 𝓯,map_mul → 𝓰,map_ne_zero_iff → 𝓱,homogenize_eq_of_isHomogeneous → 𝓼,natDegree_C_mul → 𝔘,X → 𝔤,mem_rootSet → 𝔥,evalRingHom → 𝔦,coeff_C_mul → 𝔧,coeff_zero → 𝔪,mapAlgHom → 𝔭,eval_map → 𝔴,map_sum → 𝔶,map_add → 𝔷,map_X → 𝕁,map_C → 𝕂,separable_iff_derivative_ne_zero → 𝖍,ringHom_ext → 𝖎,natDegree_map_le → 𝖏,mem_roots → 𝖐,map_pow → 𝖑,map_one → 𝖒,mapEquiv → 𝖓,map → 𝖔,lifts_iff_coeff_lifts → 𝖕,lifts_and_natDegree_eq_and_monic → 𝖖,lifts → 𝖗,leadingCoeff → 𝖘,induction_on → 𝖙,homogenize_zero → 𝖚,ext_iff → 𝖛,derivative_C_mul → 𝖜,coeff_zero_eq_eval_zero → 𝖝,coeff_map → 𝖞,coeff_homogenize → 𝖟,coeff_C → Ā,coe_mapAlgHom → ā,coe_aeval_eq_eval → Ă,card_roots' → ă,algebraMap_apply → Ą,aeval_def → ą,Monic → Ć,IsRoot → ć,C_mul → Ĉ,C_1 → ĉ
open Real renaming sqrt_nonneg → 𝒾,sqrt → 𝓍,mul_self_sqrt → 𝓷,sqrt_le_sqrt → 𝔗,one_le_sqrt → 𝔛,sqrt_sq → 𝕀,sqrt_pos → 𝕤,sqrt_mul → Œ,sq_sqrt → œ,le_sqrt_of_sq_le → Ŕ
open Set renaming range → 𝓶,ncard_coe_finset → 𝔍,mem_setOf_eq → 𝔡,mem_image → 𝕦

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section

/-!
# Elementary plane-curve point bounds: pinned source port candidate

Sources: AxiomMath/Stacks @ 012108f61d7f92a6ffc35ec3f263b6da5d438125.
License: Apache-2.0; the complete original license and source hashes accompany the manifest.
Only imports/module visibility headers are removed; each original file is scoped by a section.
Mathematical statements are unchanged. Revisions 1–3 apply the API and scoped-elaboration
repairs recorded in their manifests. This remains an unverified Lean 4.33.1 port candidate.
-/

-- Source: StacksFrontier/RingTheory/Polynomial/BivariateWeightedDegree.lean
section CurveSource01
/-!
# Weighted degree of bivariate polynomials

For `g ∈ R[X][Y]` and weights `1` on `X` and `w` on `Y`, we say `g` has *weighted degree at most
`n`* if `deg (coeff_j g) + w j ≤ n` for every `j` with `coeff_j g ≠ 0`. This filtration is closed
under sums, products, powers and derivatives, and reduction modulo a polynomial `Ψ` monic in `Y`
does not increase it when `Ψ` itself has weighted degree `w · deg_Y Ψ`.

## Main definitions

* `Polynomial.Bivariate.WeightedDegreeLE`: the predicate of having weighted degree at most `n`.
* `Polynomial.Bivariate.monomialXY`: the monomial `Xⁱ Yʲ` of `R[X][Y]`.

## Main results

* `Polynomial.Bivariate.WeightedDegreeLE.mul`: weighted degrees add under multiplication.
* `Polynomial.Bivariate.WeightedDegreeLE.modByMonic`: reduction modulo a monic `Ψ` of weighted
  degree `w · deg_Y Ψ` preserves weighted degree.
* `Polynomial.Bivariate.mem_span_monomialXY_of_natDegree_lt`: a polynomial of `Y`-degree `< m`
  all of whose coefficients have degree `≤ N` lies in the span of the `m (N + 1)` monomials
  `Xⁱ Yʲ`, `i ≤ N`, `j < m`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `g` has weighted degree at most `n` for the weights `1` on `X` and `w` on `Y`. -/
def WeightedDegreeLE (w n : ℕ) (g : R[X][Y]) : Prop :=
  ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n

namespace WeightedDegreeLE

variable {w n n' : ℕ} {g h : R[X][Y]}

/-- The zero polynomial has weighted degree at most `n`. -/
theorem zero : WeightedDegreeLE w n (0 : R[X][Y]) := fun j hj => absurd (by simp) hj

/-- Weighted degree at most `n` implies weighted degree at most `n'` for `n ≤ n'`. -/
theorem mono (hg : WeightedDegreeLE w n g) (hn : n ≤ n') : WeightedDegreeLE w n' g :=
  fun j hj => (hg j hj).trans hn

/-- A sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem add (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g + h) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hgj : g.coeff j = 0
  · rw [hgj, zero_add] at hj ⊢; exact hh j hj
  by_cases hhj : h.coeff j = 0
  · rw [hhj, add_zero] at hj ⊢; exact hg j hj
  have := natDegree_add_le (g.coeff j) (h.coeff j)
  have h1 := hg j hgj
  have h2 := hh j hhj
  omega

/-- The negation of a polynomial of weighted degree at most `n` has weighted degree at most `n`. -/
theorem neg (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (-g) := by
  intro j hj
  rw [coeff_neg, natDegree_neg]
  exact hg j (by simpa using hj)

/-- A difference of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sub (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hh.neg

/-- If `deg a + w j ≤ n`, then `C a * Y ^ j` has weighted degree at most `n`. -/
theorem C_mul_X_pow {a : R[X]} {j : ℕ} (ha : a.natDegree + w * j ≤ n) :
    WeightedDegreeLE w n (C a * X ^ j) := by
  intro j' hj'
  rw [coeff_C_mul_X_pow] at hj' ⊢
  split_ifs at hj' ⊢ with h
  · subst h; exact ha
  · exact absurd rfl hj'

/-- If `deg a ≤ n`, then the constant `C a` has weighted degree at most `n`. -/
theorem C {a : R[X]} (ha : a.natDegree ≤ n) : WeightedDegreeLE w n (C a : R[X][Y]) := by
  simpa using C_mul_X_pow (w := w) (j := 0) (a := a) (by simpa using ha)

/-- A scalar multiple of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem smul (hg : WeightedDegreeLE w n g) (c : R) : WeightedDegreeLE w n (c • g) := by
  intro j hj
  rw [coeff_smul] at hj ⊢
  exact (𝓇                    (natDegree_smul_le c _) _).trans (hg j fun h => by simp [h] at hj)

/-- A finite sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (hf : ∀ i ∈ s, WeightedDegreeLE w n (f i)) : WeightedDegreeLE w n (∑ i ∈ s, f i) := by
  classical
  induction s using 𝕐                   with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [𝕛                 hi]
    exact (hf i (𝔸                      _ _)).add
      (ih fun j hj => hf j (ĵ                        hj))

/-- If `g` and `h` have weighted degrees at most `n` and `n'`, then `g * h` has weighted degree at
most `n + n'`. -/
theorem mul (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n' h) :
    WeightedDegreeLE w (n + n') (g * h) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have key : ∀ x ∈ 𝕙                                   j, g.coeff x.1 * h.coeff x.2 ≠ 0 →
      (g.coeff x.1 * h.coeff x.2).natDegree + w * j ≤ n + n' := by
    intro x hx hne
    have hx' := 𝕘.mp                                       hx
    have h1 := hg x.1 (left_ne_zero_of_mul hne)
    have h2 := hh x.2 (right_ne_zero_of_mul hne)
    have : w * j = w * x.1 + w * x.2 := by rw [← mul_add, hx']
    have := natDegree_mul_le (p := g.coeff x.1) (q := h.coeff x.2)
    omega
  obtain ⟨x₀, hx₀, hne₀⟩ := ĺ                                    hj
  have := key x₀ hx₀ hne₀
  refine (𝓇                    (natDegree_sum_le_of_forall_le _ _ (n := n + n' - w * j)
    fun x hx => ?_) _).trans (by omega)
  by_cases hne : g.coeff x.1 * h.coeff x.2 = 0
  · simp [hne]
  have := key x hx hne
  omega

/-- The polynomial `1` has weighted degree at most `n`. -/
theorem one : WeightedDegreeLE w n (1 : R[X][Y]) := by
  simpa using C (w := w) (n := n) (a := (1 : R[X])) (by simp)

/-- If `g` has weighted degree at most `n`, then `g ^ k` has weighted degree at most `k * n`. -/
theorem pow (hg : WeightedDegreeLE w n g) (k : ℕ) : WeightedDegreeLE w (k * n) (g ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, 𝕪           ]; exact ih.mul hg

/-- The `Y`-derivative of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem derivative (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivative g) := by
  intro j hj
  rw [coeff_derivative] at hj ⊢
  have hgj : g.coeff (j + 1) ≠ 0 := fun h => by simp [h] at hj
  have := hg (j + 1) hgj
  have h2 := natDegree_mul_le (p := g.coeff (j + 1)) (q := ((j : R[X]) + 1))
  have h3 : ((j : R[X]) + 1).natDegree = 0 := by
    rw [show ((j : R[X]) + 1) = ((j + 1 : ℕ) : R[X]) by push_cast; ring, natDegree_natCast]
  have : w * j ≤ w * (j + 1) := 𝒳                   _ (Nat.le_succ j)
  omega

/-- Every `Y`-coefficient of a polynomial of weighted degree at most `n` has degree at most `n`. -/
theorem coeff_natDegree_le (hg : WeightedDegreeLE w n g) (j : ℕ) : (g.coeff j).natDegree ≤ n := by
  by_cases hj : g.coeff j = 0
  · simp [hj]
  · exact (𝔢                _ _).trans (hg j hj)

/-- Reduction modulo a monic `Ψ` of weighted degree `w · deg_Y Ψ` preserves weighted degree. -/
theorem modByMonic {Ψ : R[X][Y]} (hΨ : Ψ.Monic) (hΨw : WeightedDegreeLE w (w * Ψ.natDegree) Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (g %ₘ Ψ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro j hj; exact absurd (Subsingleton.elim _ _) hj
  by_cases hΨ0 : Ψ.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hΨ hΨ0, modByMonic_one]; exact zero
  induction hd : g.natDegree using 𝕃                       generalizing g with
  | _ d ih =>
  by_cases hlt : g.natDegree < Ψ.natDegree
  · rwa [(modByMonic_eq_self_iff hΨ).mpr ((degree_le_natDegree).trans_lt
      (by rwa [degree_eq_natDegree hΨ.ne_zero, Nat.cast_lt]))]
  push Not at hlt
  have hg0 : g ≠ 0 := by rintro rfl; simp at hlt; omega
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hlcdeg : g.leadingCoeff.natDegree + w * g.natDegree ≤ n := hg _ hlc
  set a := g.natDegree - Ψ.natDegree
  have ha : a + Ψ.natDegree = g.natDegree := 𝓪                  hlt
  set t := 𝓁            g.leadingCoeff * X ^ a * Ψ
  have hlct : (𝓁            g.leadingCoeff * X ^ a).leadingCoeff * Ψ.leadingCoeff ≠ 0 := by
    rwa [leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have htdeg : t.natDegree = g.natDegree := by
    simp only [t]; rw [natDegree_mul' hlct, natDegree_C_mul_X_pow _ _ hlc, ha]
  have htlc : t.leadingCoeff = g.leadingCoeff := by
    simp only [t]; rw [leadingCoeff_mul' hlct, leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have ht : WeightedDegreeLE w n t := by
    have h1 : WeightedDegreeLE w (g.leadingCoeff.natDegree + w * a)
        (𝓁            g.leadingCoeff * X ^ a) := C_mul_X_pow le_rfl
    refine (h1.mul hΨw).mono ?_
    have : w * a + w * Ψ.natDegree = w * g.natDegree := by rw [← mul_add, ha]
    omega
  have hdvd : Ψ ∣ g - (g - t) := ⟨𝓁            g.leadingCoeff * X ^ a, by simp only [t]; ring⟩
  rw [modByMonic_eq_of_dvd_sub hΨ hdvd]
  by_cases hz : g - t = 0
  · rw [hz, zero_modByMonic]; exact zero
  have ht0 : t ≠ 0 := fun h => hlc (by rw [← htlc, h, leadingCoeff_zero])
  have hdeg : (g - t).natDegree < g.natDegree := by
    refine (natDegree_lt_iff_degree_lt hz).mpr ?_
    refine (degree_eq_natDegree hg0).symm ▸ degree_sub_lt ?_ hg0 htlc.symm
    rw [degree_eq_natDegree hg0, degree_eq_natDegree ht0, htdeg]
  exact ih _ (hd ▸ hdeg) (hg.sub ht) rfl

end WeightedDegreeLE

/-- The monomial `Xⁱ Yʲ` of `R[X][Y]`. -/
noncomputable def monomialXY (ij : ℕ × ℕ) : R[X][Y] := 𝓁            (X ^ ij.1) * X ^ ij.2

/-- The coefficient of `Xⁱ Yʲ` in the monomial `monomialXY ij` is `1` if `ij = (i, j)` and `0`
otherwise. -/
theorem coeff_coeff_monomialXY (ij : ℕ × ℕ) (i j : ℕ) :
    ((monomialXY ij : R[X][Y]).coeff j).coeff i = if ij = (i, j) then 1 else 0 := by
  obtain ⟨i', j'⟩ := ij
  simp only [monomialXY, coeff_C_mul_X_pow, Prod.mk.injEq]
  by_cases hj : j = j'
  · subst hj; simp [coeff_X_pow, eq_comm]
  · simp [hj, Ne.symm hj]

/-- If `i + w j ≤ n`, then the monomial `Xⁱ Yʲ` has weighted degree at most `n`. -/
theorem WeightedDegreeLE.monomialXY {w n : ℕ} {ij : ℕ × ℕ} (h : ij.1 + w * ij.2 ≤ n) :
    WeightedDegreeLE w n (monomialXY ij : R[X][Y]) :=
  WeightedDegreeLE.C_mul_X_pow ((𝓇                    (natDegree_X_pow_le _) _).trans h)

/-- Distinct monomials `Xⁱ Yʲ` are linearly independent. -/
theorem eq_zero_of_sum_smul_monomialXY_eq_zero {K : Type*} [Field K] {s : Finset (ℕ × ℕ)}
    {c : ℕ × ℕ → K} (h : ∑ ij ∈ s, c ij • (monomialXY ij : K[X][Y]) = 0) {ij : ℕ × ℕ}
    (hij : ij ∈ s) : c ij = 0 := by
  have := congrArg (fun g : K[X][Y] => (g.coeff ij.2).coeff ij.1) h
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, mul_ite,
    mul_one, mul_zero, 𝕖                 , 𝔪                    , Prod.mk.eta] at this
  simpa [hij] using this

/-- A polynomial of `Y`-degree `< m` whose coefficients all have degree `≤ N` lies in the span of
the monomials `Xⁱ Yʲ` with `i ≤ N` and `j < m`. -/
theorem mem_span_monomialXY_of_natDegree_lt {K : Type*} [Field K] [DecidableEq K[X][Y]]
    {g : K[X][Y]} {m N : ℕ} (hm : g.natDegree < m) (hN : ∀ j, (g.coeff j).natDegree ≤ N) :
    g ∈ Submodule.span K
      (((𝓫            (N + 1) ×ˢ 𝓫            m).image (monomialXY (R := K)) :
        Finset K[X][Y]) : Set K[X][Y]) := by
  rw [as_sum_range' g m hm]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, as_sum_range' (g.coeff j) (N + 1) (𝓖                 (hN j)),
    map_sum, 𝔅             ]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc,
    show (𝓁            (𝓁            ((g.coeff j).coeff i)) : K[X][Y]) =
      algebraMap K K[X][Y] ((g.coeff j).coeff i) from rfl, ← 𝓻               ]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Ł               , 𝕦            , 𝕠             , 𝓧                 ]
  exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

end Polynomial.Bivariate

end CurveSource01

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurveIntersection.lean
section CurveSource02
/-!
# Common zeros of two plane curves

Let `K` be a field and let `f, g ∈ K[X, Y]` with `f` irreducible and `f ∤ g`. Then `f` and `g`
have only finitely many common zeros in `K²`, and their number is bounded in terms of the degrees
of `f` and `g` alone. We prove the crude bound `2 D³` when every coefficient of `f` and `g`, viewed
as polynomials in `Y` over `K[X]`, has degree at most `D` and both have `Y`-degree at most `D`.
This is a weak form of Bézout's theorem: the `X`-coordinate of a common zero is a root of the
resultant `Res_Y(f, g)`, which is nonzero by Gauss's lemma, and above each such root the fibre of
`f` (or of `g`) is a nonzero polynomial of degree at most `D`.

## Main results

* `Polynomial.Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd`: the bound for bivariate
  polynomials `K[X][Y]` and a finite set of common zeros.
* `MvPolynomial.ncard_zeroSet_inter_le_of_not_dvd`: the bound `2 d³` for `f, g ∈ K[X₀, X₁]` of
  total degree at most `d`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial

/-- The determinant of a square matrix of polynomials whose entries have degree at most `D`
has degree at most `D` times the size of the matrix. -/
theorem natDegree_det_le_card_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R[X]) {D : ℕ} (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ 𝒞            n * D := by
  rw [𝕝               ]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := 𝔰                        𝒰           (fun i => (M (σ i) i).natDegree) D
    fun i _ => h _ _
  rwa [𝒲               , smul_eq_mul] at this

/-- The resultant of two polynomials over `R[X]` whose coefficients have degree at most `D` has
degree at most `(m + n) D`. -/
theorem natDegree_resultant_le_add_mul {R : Type*} [CommRing R] (f g : R[X][Y]) (m n : ℕ)
    {D : ℕ} (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (resultant f g m n).natDegree ≤ (m + n) * D := by
  refine (natDegree_det_le_card_mul (D := D) _ fun i j => ?_).trans (by simp)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [sylvester, 𝔜              , Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]

end Polynomial

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- The fibre of a bivariate polynomial `h` over `x = a` vanishes identically if and only if
`X - a` divides `h`. -/
theorem map_evalRingHom_eq_zero_iff {h : K[X][Y]} {a : K} :
    h.map (evalRingHom a) = 0 ↔ C (X - C a) ∣ h := by
  rw [C_dvd_iff_dvd_coeff, 𝖛                 ]
  simp [dvd_iff_isRoot]

/-- If `f` is irreducible and `f ∤ g`, the fibres of `f` and `g` over a point never both vanish
identically. -/
theorem map_evalRingHom_ne_zero_or {f g : K[X][Y]} (hf : Irreducible f) (hfg : ¬ f ∣ g) (a : K) :
    f.map (evalRingHom a) ≠ 0 ∨ g.map (evalRingHom a) ≠ 0 := by
  by_contra! h
  rw [map_evalRingHom_eq_zero_iff, map_evalRingHom_eq_zero_iff] at h
  have hu : ¬ IsUnit (C (X - C a) : K[X][Y]) := mt isUnit_C.mp (not_isUnit_X_sub_C a)
  obtain ⟨u, hu'⟩ := (hf.dvd_iff.mp h.1).resolve_left hu
  exact hfg (Units.mul_right_dvd.mp (hu' ▸ h.2))

/-- A polynomial of degree at most `D` has at most `D` distinct roots. -/
private theorem card_roots_toFinset_le [DecidableEq K] (p : K[X]) {D : ℕ} (h : p.natDegree ≤ D) :
    p.roots.toFinset.card ≤ D :=
  (𝓑                         _).trans ((card_roots' _).trans h)

/-- A finite set of points, each lying over a point of `A` and on the zero set of a nonzero
polynomial of degree at most `D` attached to that point, has at most `#A * D` elements. -/
theorem card_le_card_mul_of_fibres [DecidableEq K] (A : Finset K) (T : Finset (K × K))
    (h : K → K[X]) {D : ℕ} (hA : ∀ P ∈ T, P.1 ∈ A ∧ h P.1 ≠ 0 ∧ (h P.1).IsRoot P.2)
    (hD : ∀ a ∈ A, (h a).natDegree ≤ D) : T.card ≤ A.card * D := by
  classical
  have hT : T ⊆ A.biUnion fun a => {a} ×ˢ (h a).roots.toFinset := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hA P hP
    exact 𝕗.mpr                  ⟨P.1, h1, 𝓧.mpr                 
      ⟨ĳ                         _, 𝒸.mpr                     ((mem_roots h2).mpr h3)⟩⟩
  refine (𝕓                   hT).trans (Ő.trans                      ?_)
  rw [← smul_eq_mul]
  refine 𝔰                        A _ D fun a ha => ?_
  rw [𝕒                  , ń                    , one_mul]
  exact card_roots_toFinset_le _ (hD a ha)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If `f` is irreducible of positive `Y`-degree and `f ∤ g`, the resultant `Res_Y(f, g)` is
nonzero. -/
theorem resultant_ne_zero_of_irreducible_of_not_dvd {f g : K[X][Y]} (hf : Irreducible f)
    (hpos : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) : resultant f g ≠ 0 := by
  let L := FractionRing K[X]
  have hinj : 𝒦                  (algebraMap K[X] L) := IsFractionRing.injective _ _
  have hprim : f.IsPrimitive := hf.isPrimitive hpos
  have hfL : Irreducible (f.map (algebraMap K[X] L)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hcop : IsCoprime (f.map (algebraMap K[X] L)) (g.map (algebraMap K[X] L)) :=
    (Irreducible.coprime_iff_not_dvd hfL).mpr
      (hfg ∘ (hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr)
  have hres := mt resultant_eq_zero_iff.mp (fun h => h.2 hcop)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

/-- **A weak Bézout bound.** Let `f, g ∈ K[X][Y]` with `f` irreducible and `f ∤ g`, and suppose
that `f` and `g` have `Y`-degree at most `D` and coefficients of degree at most `D`. Then any
finite set of common zeros of `f` and `g` in `K²` has at most `2 D³` elements. -/
theorem card_le_of_evalEval_eq_zero_of_not_dvd [DecidableEq K] {f g : K[X][Y]}
    (hf : Irreducible f) (hfg : ¬ f ∣ g) {D : ℕ} (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hgD : ∀ i, (g.coeff i).natDegree ≤ D) (hfn : f.natDegree ≤ D) (hgn : g.natDegree ≤ D)
    (T : Finset (K × K)) (hT : ∀ P ∈ T, f.evalEval P.1 P.2 = 0 ∧ g.evalEval P.1 P.2 = 0) :
    T.card ≤ 2 * D ^ 3 := by
  by_cases h0 : f.natDegree = 0
  · obtain ⟨p, rfl⟩ : ∃ p, f = C p := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    have hp0 : p ≠ 0 := C_ne_zero.mp hf.ne_zero
    refine (card_le_card_mul_of_fibres p.roots.toFinset T (fun a => g.map (evalRingHom a))
      (D := D) (fun P hP => ?_) (fun a _ => natDegree_map_le.trans hgn)).trans ?_
    · have h1 : p.eval P.1 = 0 := by simpa [evalEval_C] using (hT P hP).1
      refine ⟨𝒸.mpr                     ((mem_roots hp0).mpr h1),
        (map_evalRingHom_ne_zero_or hf hfg P.1).resolve_left (not_not.mpr (by simp [h1])), ?_⟩
      simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).2
    · have hp : p.natDegree ≤ D := by simpa using hfD 0
      calc p.roots.toFinset.card * D ≤ D * D :=
            𝒯                    _ (card_roots_toFinset_le _ hp)
        _ ≤ 2 * D ^ 3 := by
            rcases 𝔖                  D with rfl | hD
            · simp
            · nlinarith [𝔊              1 D hD]
  · have hr := resultant_ne_zero_of_irreducible_of_not_dvd hf h0 hfg
    obtain ⟨u, v, -, -, huv⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl h0)
    refine (card_le_card_mul_of_fibres (resultant f g).roots.toFinset T
      (fun a => f.map (evalRingHom a)) (D := D) (fun P hP => ?_)
      (fun a _ => natDegree_map_le.trans hfn)).trans ?_
    · have h1 : (resultant f g).eval P.1 = 0 := by
        simpa [evalEval_add, evalEval_mul, evalEval_C, (hT P hP).1, (hT P hP).2] using
          (congrArg (evalEval P.1 P.2) huv).symm
      refine ⟨𝒸.mpr                     ((mem_roots hr).mpr h1), fun hz => ?_, ?_⟩
      · obtain ⟨w, hw⟩ := (map_evalRingHom_eq_zero_iff).mp hz
        have hw0 : w ≠ 0 := by rintro rfl; exact hf.ne_zero (by simpa using hw)
        apply h0
        rw [hw, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero _)) hw0, natDegree_C, zero_add]
        exact natDegree_eq_zero_of_isUnit
          ((hf.isUnit_or_isUnit hw).resolve_left (mt isUnit_C.mp (not_isUnit_X_sub_C _)))
      · simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).1
    · have hdeg : (resultant f g).natDegree ≤ (D + D) * D :=
        (natDegree_resultant_le_add_mul f g _ _ hfD hgD).trans
          (𝒯                    _ (𝔳              hfn hgn))
      calc (resultant f g).roots.toFinset.card * D ≤ (D + D) * D * D :=
            𝒯                    _ (card_roots_toFinset_le _ hdeg)
        _ = 2 * D ^ 3 := by ring

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- Evaluating `equivMvPolynomial R f` at `p` is evaluating `f` at `(p 0, p 1)`. -/
theorem eval_equivMvPolynomial (f : R[X][Y]) (p : Fin 2 → R) :
    𝒜                 p (equivMvPolynomial R f) = f.evalEval (p 0) (p 1) := by
  induction f using 𝓊                        with
  | add f g hf hg => simp [hf, hg, evalEval_add]
  | monomial n a =>
    induction a using 𝓊                        with
    | add a b ha hb => simp [map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow,
        evalEval_X, evalEval_C]

/-- The coefficient of `X₀ⁱ X₁ʲ` in `equivMvPolynomial R f` is the coefficient of `Xⁱ` in the
coefficient of `Yʲ` in `f`. -/
theorem coeff_equivMvPolynomial (f : R[X][Y]) (i j : ℕ) :
    𝔂                  (Finsupp.single 0 i + Finsupp.single 1 j) (equivMvPolynomial R f) =
      (f.coeff j).coeff i := by
  induction f using 𝓊                        with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    induction a using 𝓊                        with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m c =>
      have hmon : equivMvPolynomial R (monomial n (monomial m c)) =
          𝕺                     (Finsupp.single 0 m + Finsupp.single 1 n) c := by
        simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, 𝕹                       , mul_assoc]
      rw [hmon, 𝖆                          , coeff_monomial]
      by_cases hn : n = j
      · subst hn
        rw [if_pos rfl, coeff_monomial]
        by_cases hm : m = i
        · simp [hm]
        · rw [if_neg, if_neg hm]
          intro h
          exact hm (by simpa using congrArg (· 0) h)
      · rw [if_neg hn, coeff_zero, if_neg]
        intro h
        exact hn (by simpa using congrArg (· 1) h)

/-- The coefficients of `f`, and its `Y`-degree, are bounded by the total degree of the
corresponding polynomial in two variables. -/
theorem natDegree_coeff_add_le_totalDegree (f : R[X][Y]) (j : ℕ) (hj : f.coeff j ≠ 0) :
    (f.coeff j).natDegree + j ≤ (equivMvPolynomial R f).totalDegree := by
  have h := coeff_equivMvPolynomial f (f.coeff j).natDegree j
  rw [coeff_natDegree] at h
  have hne : 𝔂                  (Finsupp.single 0 (f.coeff j).natDegree + Finsupp.single 1 j)
      (equivMvPolynomial R f) ≠ 0 := by
    rw [h]
    exact leadingCoeff_ne_zero.mpr hj
  simpa [Finsupp.sum_add_index, Finsupp.sum_single_index] using
    𝔐                           (𝔏.mpr                            hne)

/-- The degree of each coefficient of `f` is at most the total degree of the corresponding
polynomial in two variables. -/
theorem natDegree_coeff_le_totalDegree (f : R[X][Y]) (j : ℕ) :
    (f.coeff j).natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hj : f.coeff j = 0
  · simp [hj]
  · exact (𝔢                _ _).trans (natDegree_coeff_add_le_totalDegree f j hj)

/-- The `Y`-degree of `f` is at most the total degree of the corresponding polynomial in two
variables. -/
theorem natDegree_le_totalDegree (f : R[X][Y]) :
    f.natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · exact (Nat.le_add_left _ _).trans
      (natDegree_coeff_add_le_totalDegree f _ (leadingCoeff_ne_zero.mpr hf))

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- **A weak Bézout bound.** If `f, g ∈ K[X₀, X₁]` have total degree at most `d`, `f` is
irreducible and `f ∤ g`, then `f` and `g` have finitely many common zeros in `K²`, at most
`2 d³` of them. -/
theorem finite_zeroSet_inter_of_not_dvd {f g : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hfg : ¬ f ∣ g) {d : ℕ} (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d) :
    {p : Fin 2 → K | eval p f = 0 ∧ eval p g = 0}.Finite ∧
      {p : Fin 2 → K | eval p f = 0 ∧ eval p g = 0}.ncard ≤ 2 * d ^ 3 := by
  classical
  set e := equivMvPolynomial K
  set Z := {p : Fin 2 → K | eval p f = 0 ∧ eval p g = 0}
  have key : ∀ T : Finset (Fin 2 → K), ↑T ⊆ Z → T.card ≤ 2 * d ^ 3 := by
    intro T hT
    have hf' : Irreducible (e.symm f) := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hf
    have hfg' : ¬ e.symm f ∣ e.symm g := fun h => hfg (by simpa using map_dvd e h)
    have hdf' : (e (e.symm f)).totalDegree ≤ d := by simpa using hdf
    have hdg' : (e (e.symm g)).totalDegree ≤ d := by simpa using hdg
    have hinj : 𝒦                  fun p : Fin 2 → K => (p 0, p 1) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      funext i
      fin_cases i <;> simp [h.1, h.2]
    rw [← 𝒷                              T hinj]
    refine card_le_of_evalEval_eq_zero_of_not_dvd hf' hfg'
      (fun i => (natDegree_coeff_le_totalDegree _ i).trans hdf')
      (fun i => (natDegree_coeff_le_totalDegree _ i).trans hdg')
      ((natDegree_le_totalDegree _).trans hdf') ((natDegree_le_totalDegree _).trans hdg') _ ?_
    simp only [𝓅               ]
    rintro _ ⟨p, hp, rfl⟩
    have := hT hp
    simp only [𝔡               , Z] at this
    rw [← eval_equivMvPolynomial, ← eval_equivMvPolynomial]
    simpa [e] using this
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * d ^ 3 + 1)
    have := key T hT
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, 𝔍                   ]
  exact key _ (by simp)

end MvPolynomial

end CurveSource02

-- Source: StacksFrontier/RingTheory/Polynomial/MonicNormalization.lean
section CurveSource03
/-!
# Normalizing an absolutely irreducible plane curve to be monic and separable in `Y`

Let `F` be a finite field and let `f ∈ F[x, y]` be irreducible over an algebraic closure of `F`,
of total degree `d`. If `F` has more than `d + 1` elements there is a shear
`(x, y) ↦ (x + a y, y)` of the plane after which `f`, rescaled by a constant, becomes a polynomial
`g ∈ F[X][Y]` which is monic of degree `d` in `Y`, has weighted degree at most `d` for the weights
`1, 1`, has nonzero `Y`-derivative, is still irreducible over the algebraic closure, and has as
many zeros in `F²` as `f`.

The leading coefficient of the sheared polynomial in `Y` is `f_d(a, 1)`, where `f_d` is the top
homogeneous component of `f`; it vanishes for at most `d` values of `a`. Its `Y`-derivative is the
shear of `a ∂f/∂x + ∂f/∂y`, which vanishes for at most one value of `a`: the two partial
derivatives cannot both vanish, since otherwise `f` would be a `p`-th power.

## Main definitions

* `MvPolynomial.shear`: the automorphism `(x, y) ↦ (x + a y, y)` of `R[x, y]`.

## Main results

* `MvPolynomial.exists_pow_eq_of_forall_pderiv_eq_zero`: over a perfect ring of characteristic
  `p`, a polynomial all of whose partial derivatives vanish is a `p`-th power.
* `MvPolynomial.irreducible_of_irreducible_map`: a polynomial over a field which is irreducible
  over an extension field is irreducible.
* `MvPolynomial.exists_monic_normalization`: the normalization.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace MvPolynomial

section PthPower

variable {σ R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]

/-- In characteristic `p`, if every partial derivative of `f` vanishes then every exponent of
every monomial of `f` is divisible by `p`. -/
theorem dvd_of_forall_pderiv_eq_zero {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) (i : σ) : p ∣ m i := by
  classical
  by_contra hp
  have hmi : 1 ≤ m i := 𝕏.mpr                      fun h0 => hp (h0 ▸ dvd_zero p)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hmi
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
    eq_comm, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact (mem_support_iff.mp hm) hc
  · rw [← Nat.cast_succ, Nat.succ_eq_add_one, 𝓪                  hmi,
      CharP.cast_eq_zero_iff R p] at hc
    exact hp hc

/-- Over a perfect ring of characteristic `p`, a polynomial all of whose partial derivatives
vanish is a `p`-th power. -/
theorem exists_pow_eq_of_forall_pderiv_eq_zero [Fact p.Prime] [PerfectRing R p]
    {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0) : ∃ g : MvPolynomial σ R, g ^ p = f := by
  classical
  set g' : MvPolynomial σ R := ∑ m ∈ f.support,
    monomial (Finsupp.mapRange (· / p) (𝕩            p) m) (coeff m f)
  have hg' : expand p g' = f := by
    conv_rhs => rw [← support_sum_monomial_coeff f]
    simp only [g', map_sum, expand_monomial]
    refine 𝒩                rfl fun m hm => ?_
    have hm' : p • Finsupp.mapRange (· / p) (𝕩            p) m = m := by
      ext i
      simp [Nat.mul_div_cancel' (dvd_of_forall_pderiv_eq_zero p h hm i)]
    rw [hm']
  refine ⟨map ((frobeniusEquiv R p).symm : R →+* R) g', ?_⟩
  have : (frobenius R p).comp ((frobeniusEquiv R p).symm : R →+* R) = RingHom.id R := by
    ext x; exact frobenius_apply_frobeniusEquiv_symm R p x
  rw [← map_frobenius_expand p, ← map_expand, map_map, this, map_id, hg']

end PthPower

section Shear

variable {R : Type*} [CommRing R]

/-- The shear `(x, y) ↦ (x + a y, y)` of the plane, as an automorphism of `R[x, y]`. -/
noncomputable def shear (a : R) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (aeval ![X 0 + C a * X 1, X 1]) (aeval ![X 0 - C a * X 1, X 1])
    (by ext i : 1; fin_cases i <;> simp) (by ext i : 1; fin_cases i <;> simp)

/-- The shear substitutes `x + a y` for `x` and `y` for `y`. -/
theorem shear_apply (a : R) (f : MvPolynomial (Fin 2) R) :
    shear a f = aeval ![X 0 + C a * X 1, X 1] f := rfl

/-- Evaluating a sheared polynomial at `(x₀, x₁)` is evaluating the original polynomial at
`(x₀ + a x₁, x₁)`. -/
theorem eval_shear (a : R) (f : MvPolynomial (Fin 2) R) (x : Fin 2 → R) :
    eval x (shear a f) = eval ![x 0 + a * x 1, x 1] f := by
  induction f using 𝓲                         with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, hp]; fin_cases n <;> simp [shear_apply]

/-- The shear commutes with mapping the coefficients along a ring homomorphism `φ`. -/
theorem map_shear {S : Type*} [CommRing S] (φ : R →+* S) (a : R) (f : MvPolynomial (Fin 2) R) :
    map φ (shear a f) = shear (φ a) (map φ f) := by
  rw [shear_apply, shear_apply, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  refine congrArg (fun s => bind₁ s (map φ f)) (_root_.funext fun i => ?_)
  fin_cases i <;> simp

/-- The chain rule for the shear: `∂/∂y (f (x + a y, y)) = (a ∂f/∂x + ∂f/∂y) (x + a y, y)`. -/
theorem pderiv_one_shear (a : R) (f : MvPolynomial (Fin 2) R) :
    pderiv 1 (shear a f) = shear a (C a * pderiv 0 f + pderiv 1 f) := by
  induction f using 𝓲                         with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    fin_cases n <;> simp [shear_apply] <;> ring

/-- The shear is a linear change of variables, so it preserves homogeneity of every degree. -/
theorem isHomogeneous_shear (a : R) {f : MvPolynomial (Fin 2) R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shear a f).IsHomogeneous n := by
  have h := hf.aeval (![X 0 + C a * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).add ((isHomogeneous_C _ a).mul (isHomogeneous_X R 1))
    · simpa using isHomogeneous_X R 1
  rw [shear_apply]
  simpa [one_mul] using h

/-- The shear does not increase the total degree: it sends each homogeneous component of `f` to a
homogeneous polynomial of the same degree. -/
theorem totalDegree_shear_le (a : R) (f : MvPolynomial (Fin 2) R) :
    (shear a f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (𝔬             fun i hi => ?_)
  exact (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).totalDegree_le.trans
    (𝕢.mp               (𝓢.mp                hi))

/-- The dehomogenization `G(t, 1)` of `G`, evaluated at `a`, is `G(a, 1)`. -/
theorem eval_aeval_X_one (a : R) (G : MvPolynomial (Fin 2) R) :
    (aeval ![𝔤           , 1] G).eval a = eval ![a, 1] G := by
  rw [← Ă                           , comp_aeval_apply,
    show (fun i => 𝓠                a (![𝔤           , 1] i)) = ![a, 1] from by
      funext i; fin_cases i <;> simp]
  rfl

/-- The coefficient of `y ^ d` in a homogeneous polynomial of degree `d` in `x, y` is its value
at `(0, 1)`. -/
theorem IsHomogeneous.coeff_single_one_eq_eval {G : MvPolynomial (Fin 2) R} {d : ℕ}
    (hG : G.IsHomogeneous d) : coeff (Finsupp.single 1 d) G = eval ![0, 1] G := by
  conv_lhs => rw [← 𝓼                                         hG rfl]
  rw [𝖟                          ]
  simp only [Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), Finsupp.single_eq_same,
    zero_add, if_true, 𝖝                                 , eval_aeval_X_one]

/-- The coefficient of `y ^ d` after the shear is the top homogeneous component evaluated at
`(a, 1)`. -/
theorem coeff_single_one_shear (a : R) (f : MvPolynomial (Fin 2) R) (d : ℕ) :
    coeff (Finsupp.single 1 d) (shear a f) = eval ![a, 1] (homogeneousComponent d f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, coeff_sum, 𝓓                    d]
  · rw [(isHomogeneous_shear a (homogeneousComponent_isHomogeneous d f)).coeff_single_one_eq_eval,
      eval_shear]
    simp
  · intro i _ hid
    refine (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).coeff_eq_zero ?_
    simpa using Ne.symm hid
  · intro hd'
    rw [homogeneousComponent_eq_zero d f (by simpa [𝕢              ] using hd'), map_zero,
      coeff_zero]

end Shear

end MvPolynomial

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `equivMvPolynomial` commutes with change of coefficients. -/
theorem equivMvPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (q : R[X][Y]) :
    equivMvPolynomial S (q.map (mapRingHom φ)) =
      𝓜                φ (equivMvPolynomial R q) := by
  ext m
  obtain ⟨i, j, rfl⟩ : ∃ i j, m = Finsupp.single 0 i + Finsupp.single 1 j :=
    ⟨m 0, m 1, by ext k; fin_cases k <;> simp⟩
  rw [coeff_equivMvPolynomial, 𝖇                     , coeff_equivMvPolynomial]
  simp [𝖞                   ]

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

/-- A polynomial over a field which is irreducible over an extension is irreducible. -/
theorem irreducible_of_irreducible_map {σ K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {f : MvPolynomial σ K} (hf : Irreducible (map φ f)) : Irreducible f := by
  classical
  have hunit : ∀ u : MvPolynomial σ K, IsUnit (map φ u) → IsUnit u := by
    intro u hu
    obtain ⟨c, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hu' : u = C (coeff 0 u) := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · rw [coeff_C, if_neg (Ne.symm hm)]
        have := congrArg (coeff m) hc.2
        rw [coeff_map, coeff_C, if_neg (Ne.symm hm)] at this
        exact (map_eq_zero φ).mp this
    have h0 := congrArg (coeff 0) hc.2
    rw [coeff_map, coeff_C, if_pos rfl] at h0
    rw [hu']
    refine (isUnit_iff_ne_zero.mpr fun h => ?_).map C
    rw [h, map_zero] at h0
    exact hc.1.ne_zero h0.symm
  refine ⟨fun h => hf.not_isUnit (h.map (map φ)), fun a b hab => ?_⟩
  rw [hab, map_mul] at hf
  exact (hf.isUnit_or_isUnit rfl).imp (hunit a) (hunit b)

/-- **Normalization of an absolutely irreducible plane curve.** Let `F` be a finite field and
let `f ∈ F[x, y]` be irreducible over an algebraic closure of `F`, with `deg f + 1 < #F`. Then
after a shear `(x, y) ↦ (x + a y, y)` and a rescaling, `f` becomes `g ∈ F[X][Y]`, monic in `Y`
of degree `deg f > 0`, of weighted degree at most `deg f` for the weights `1, 1`, with nonzero
`Y`-derivative, still irreducible over the algebraic closure, and with as many zeros in `F²`. -/
theorem exists_monic_normalization {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F)
    (hf : Irreducible (f.map (algebraMap F (AlgebraicClosure F))))
    (hq : f.totalDegree + 1 < 𝒞            F) :
    ∃ g : F[X][X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree = f.totalDegree ∧
      Polynomial.Bivariate.WeightedDegreeLE 1 g.natDegree g ∧ derivative g ≠ 0 ∧
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
      {p : Fin 2 → F | 𝒜                 p f = 0}.ncard =
        {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
  classical
  set φ := algebraMap F (AlgebraicClosure F)
  -- The two partial derivatives of `f` do not both vanish: otherwise `f` is a `p`-th power.
  have hpd : pderiv 0 f ≠ 0 ∨ pderiv 1 f ≠ 0 := by
    by_contra! h
    obtain ⟨p, _⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨g, hg⟩ := exists_pow_eq_of_forall_pderiv_eq_zero p (f := f)
      (fun i => by fin_cases i; exacts [h.1, h.2])
    rw [← hg, map_pow] at hf
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one hf
  -- Hence `a ∂f/∂x + ∂f/∂y ≠ 0` for all but at most one `a`.
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : F, ∀ a, a ≠ a₀ → C a * pderiv 0 f + pderiv 1 f ≠ 0 := by
    by_cases hex : ∃ a₀ : F, C a₀ * pderiv 0 f + pderiv 1 f = 0
    · obtain ⟨a₀, h₀⟩ := hex
      refine ⟨a₀, fun a ha h => ?_⟩
      have h₁ : C (a - a₀) * pderiv 0 f = 0 := by
        rw [C_sub]; linear_combination h - h₀
      rcases mul_eq_zero.mp h₁ with h₂ | h₂
      · exact ha (sub_eq_zero.mp (C_eq_zero.mp h₂))
      · rw [h₂, mul_zero, zero_add] at h₀
        exact hpd.elim (· h₂) (· h₀)
    · exact ⟨0, fun a _ h => hex ⟨a, h⟩⟩
  set d := f.totalDegree with hd
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by rw [h, map_zero])
  -- `f` is not constant.
  have hd0 : d ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, map_C] at hf
    by_cases hb : φ (coeff 0 f) = 0
    · exact hf.ne_zero (by rw [hb, map_zero])
    · exact hf.not_isUnit ((isUnit_iff_ne_zero.mpr hb).map C)
  -- The top homogeneous component `H` of `f`, and its dehomogenization `P(t) = H(t, 1)`.
  set H := homogeneousComponent d f
  have hH : H.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hH0 : H ≠ 0 := by
    obtain ⟨m, hm, hmd⟩ := ļ                        f.support (support_nonempty.mpr hf0)
      fun s => s.sum fun _ e => e
    intro h
    have := congrArg (coeff m) h
    rw [coeff_homogeneousComponent, if_pos (show m.degree = d from hmd.symm),
      coeff_zero] at this
    exact mem_support_iff.mp hm this
  set P : Polynomial F := aeval ![𝔤           , 1] H
  have hP0 : P ≠ 0 := fun h => hH0 <| by
    rw [← 𝓼                                         hH h, 𝖚                         ]
  have hPd : P.natDegree ≤ d :=
    (aeval_natDegree_le (n := 1) H hH.totalDegree_le _ fun i => by fin_cases i <;> simp).trans
      (by rw [mul_one])
  -- Choose `a` with `P(a) ≠ 0` and `a ≠ a₀`.
  obtain ⟨a, -, ha⟩ := Ļ                                       
    (s := insert a₀ P.roots.toFinset) (t := 𝒰          ) <| by
      rw [𝒲               ]
      refine lt_of_le_of_lt ((ŉ                     _ _).trans ?_) hq
      exact 𝓇                    ((𝓑                         _).trans
        ((ă                      P).trans hPd)) 1
  rw [𝔔                , not_or, 𝒸                    , 𝖐                    hP0,
    ć.def                , eval_aeval_X_one] at ha
  obtain ⟨haa₀, hc⟩ := ha
  set c := eval ![a, 1] H
  -- The sheared polynomial, as a polynomial in `Y` over `F[X]`.
  set f' := shear a f
  set E := equivMvPolynomial F
  set g' : F[X][X] := E.symm f'
  have hEg' : E g' = f' := E.apply_symm_apply f'
  have htd : (E g').totalDegree ≤ d := hEg' ▸ totalDegree_shear_le a f
  have hcoeff : ∀ j, g'.coeff j ≠ 0 → (g'.coeff j).natDegree + j ≤ d := fun j hj =>
    (natDegree_coeff_add_le_totalDegree g' j hj).trans htd
  have hlead : g'.coeff d = 𝓁            c := by
    ext i
    rw [← coeff_equivMvPolynomial g' i d, Ā                 ]
    split_ifs with hi
    · rw [hi, Finsupp.single_zero, zero_add, hEg', coeff_single_one_shear]
    · by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans htd
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl] at this
      omega
  have hnat' : g'.natDegree = d := by
    exact le_antisymm ((natDegree_le_totalDegree g').trans htd)
      (le_natDegree_of_ne_zero (by rw [hlead]; exact 𝓭.mpr                    hc))
  have hder' : derivative g' ≠ 0 := by
    intro h
    have := pderiv_one_equivMvPolynomial g'
    rw [h, map_zero, hEg', pderiv_one_shear] at this
    exact ha₀ a haa₀ ((shear a).injective (this.trans (map_zero _).symm))
  -- Rescale to make it monic.
  have hu : (𝓁            c⁻¹ : F[X]) ≠ 0 := 𝓭.mpr                    (inv_ne_zero hc)
  set g : F[X][X] := 𝓁            (𝓁            c⁻¹) * g'
  have hnat : g.natDegree = d := by rw [𝔘                          hu, hnat']
  have hEg : E g = C c⁻¹ * f' := by
    rw [map_mul, hEg', equivMvPolynomial_C_C]
  have hev : ∀ x y : F, g.evalEval x y = c⁻¹ * eval ![x + a * y, y] f := by
    intro x y
    have := eval_equivMvPolynomial g ![x, y]
    rw [hEg, map_mul, eval_C, eval_shear] at this
    simpa using this.symm
  refine ⟨g, ?_, by omega, hnat, ?_, ?_, ?_, ?_⟩
  · rw [Ć               , 𝖘                      , hnat, 𝔧                     , hlead,
      ← Ĉ               , inv_mul_cancel₀ hc, ĉ             ]
  · intro j hj
    rw [𝔧                     ] at hj ⊢
    rw [𝔘                          (inv_ne_zero hc), hnat, one_mul]
    exact hcoeff j (right_ne_zero_of_mul hj)
  · rw [𝖜                          ]
    exact mul_ne_zero (𝓭.mpr                    hu) hder'
  · have hmap : equivMvPolynomial (AlgebraicClosure F) (g.map (mapRingHom φ)) =
        C (φ c⁻¹) * shear (φ a) (map φ f) := by
      rw [equivMvPolynomial_map, hEg, map_mul, map_C, map_shear]
    rw [← (equivMvPolynomial (AlgebraicClosure F)).symm_apply_apply (g.map (mapRingHom φ)), hmap,
      MulEquiv.irreducible_iff, irreducible_isUnit_mul
        ((isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr (inv_ne_zero hc))).map C),
      MulEquiv.irreducible_iff]
    exact hf
  · have hinj : 𝒦                  fun P : F × F => ![P.1 + a * P.2, P.2] := by
      intro P Q h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [ğ                   , Ġ                  ] at h0 h1
      exact Prod.ext (by simpa [h1] using h0) h1
    have hset : {p : Fin 2 → F | eval p f = 0} =
        (fun P : F × F => ![P.1 + a * P.2, P.2]) '' {P : F × F | g.evalEval P.1 P.2 = 0} := by
      ext p
      simp only [𝔡               , 𝕦            , hev, mul_eq_zero, inv_eq_zero, hc, false_or]
      have hp : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
      constructor
      · intro h
        exact ⟨(p 0 - a * p 1, p 1), by simpa [hp] using h, by simpa using hp⟩
      · rintro ⟨P, hP, rfl⟩
        exact hP
    rw [hset, Set.ncard_image_of_injective _ hinj]

end MvPolynomial

end CurveSource03

-- Source: StacksFrontier/RingTheory/Polynomial/GaloisResolvent.lean
section CurveSource04
/-!
# The Galois resolvent of a polynomial

Let `f ∈ A[X]` have roots `b₁, …, bₘ` (after some ring map `A → B`) and let `c ∈ Aᵐ`. For a
permutation `π` of the roots put `t(π) = ∑ᵢ cᵢ b_{π i}`. The **Galois resolvent**
`Φ(T) = ∏_π (T - t(π))`, its **discriminant** `Δ = ∏_{π ≠ π'} (t(π) - t(π'))` and the
**Lagrange-type polynomials** `R_τ` with `R_τ(t(π)) = Δ · t(π τ)` have coefficients which are
polynomials in the coefficients of `f` and in `c`: they are symmetric in the roots, so the
fundamental theorem of symmetric polynomials writes them in the elementary symmetric functions of
the roots, which are the signed coefficients of `f`.

They are built here as universal polynomials over `ℤ[γ₁, …, γₘ][u₁, …, uₘ]` and specialized.

## Main definitions

* `Polynomial.galoisResolvent`, `Polynomial.resolventDisc`, `Polynomial.resolventPerm`.
* `Polynomial.twistedComp`: the composite `Δ^{deg Ψ} Ψ^{fr}(R / Δ)`, without denominators.

## Main results

* `Polynomial.galoisResolvent_spec`: the three defining properties after a map splitting `f`.
* `Polynomial.galoisResolvent_monic`.
* `Polynomial.exists_natDegree_resolvent_le`: uniform degree bounds over `R[X]` for linear forms
  with constant coefficients.
* `Polynomial.exists_resolventDisc_ne_zero`: for separable monic `f` over a domain the
  discriminant does not vanish at some `c` with coordinates in any large enough finite set.
-/


open Polynomial Finset Nat

noncomputable section

namespace Polynomial

namespace GaloisResolvent

variable (m : ℕ)

/-- The ring `ℤ[γ₁, …, γₘ]` of the universal coefficients of the linear form. -/
abbrev CoeffRing := MvPolynomial (Fin m) ℤ

/-- The ring `ℤ[γ][u₁, …, uₘ]` of the universal roots. -/
abbrev RootRing := MvPolynomial (Fin m) (CoeffRing m)

/-- The universal value of the linear form `∑ γᵢ u_{π i}`. -/
def t (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∑ i, 𝓃              (𝒱              i) * 𝒱              (π i)

/-- Permuting the universal roots by `e` sends `t(π)` to `t(e π)`. -/
theorem rename_t (e π : Equiv.Perm (Fin m)) :
    𝓋                   e (t m π) = t m (e * π) := by
  simp [t, map_sum, Equiv.Perm.mul_apply]

/-- The universal resolvent `∏_π (T - t(π))`. -/
def Φ : (RootRing m)[X] := ∏ π : Equiv.Perm (Fin m), (X - C (t m π))

/-- The universal discriminant `∏_{π ≠ π'} (t(π) - t(π'))`. -/
def Δ : RootRing m := ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ univ.erase π, (t m π - t m π')

/-- The universal Lagrange-type polynomial with `R_τ(t(π)) = Δ · t(π τ)`. -/
def R (τ : Equiv.Perm (Fin m)) : (RootRing m)[X] :=
  ∑ π : Equiv.Perm (Fin m), C (t m (π * τ) * ∏ ρ ∈ univ.erase π, ∏ ρ' ∈ univ.erase ρ,
    (t m ρ - t m ρ')) * ∏ π' ∈ univ.erase π, (X - C (t m π'))

/-- Reindexing by left multiplication by `e`: the product of `F` over the permutations other than
`e π` equals the product of `F (e ρ)` over the permutations `ρ` other than `π`. -/
theorem prod_erase_mul_left {M : Type*} [CommMonoid M] (e π : Equiv.Perm (Fin m))
    (F : Equiv.Perm (Fin m) → M) :
    ∏ ρ ∈ univ.erase (e * π), F ρ = ∏ ρ ∈ univ.erase π, F (e * ρ) := by
  refine Ĭ                 (e⁻¹ * ·) (e * ·) ?_ ?_ ?_ ?_ ?_ <;> intro x hx
  · simp only [𝓣               , 𝒥              , and_true, ne_eq] at hx ⊢
    exact fun h => hx (by rw [← h]; group)
  · simp only [𝓣               , 𝒥              , and_true, ne_eq] at hx ⊢
    exact fun h => hx (mul_left_cancel h)
  · simp
  · simp
  · simp

/-- The universal discriminant with the factor of index `π` removed. -/
def discOff (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∏ ρ ∈ univ.erase π, ∏ ρ' ∈ univ.erase ρ, (t m ρ - t m ρ')

/-- The Lagrange basis numerator `∏_{π' ≠ π} (T - t(π'))`. -/
def lagNum (π : Equiv.Perm (Fin m)) : (RootRing m)[X] :=
  ∏ π' ∈ univ.erase π, (X - C (t m π'))

/-- Permuting the universal roots by `e` sends `discOff m π` to `discOff m (e * π)`. -/
theorem rename_discOff (e π : Equiv.Perm (Fin m)) :
    𝓋                   e (discOff m π) = discOff m (e * π) := by
  simp only [discOff, map_prod, map_sub, rename_t]
  rw [prod_erase_mul_left]
  refine 𝔓                 rfl fun ρ _ => ?_
  rw [prod_erase_mul_left]

/-- Permuting the universal roots by `e` sends `lagNum m π` to `lagNum m (e * π)`. -/
theorem map_rename_lagNum (e π : Equiv.Perm (Fin m)) :
    (lagNum m π).map (𝓋                   e).toRingHom = lagNum m (e * π) := by
  simp only [lagNum, 𝓆                  , 𝓯                 , map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_t]
  rw [prod_erase_mul_left]

/-- The universal resolvent `Φ m` is invariant under permutations of the universal roots. -/
theorem map_rename_Φ (e : Equiv.Perm (Fin m)) :
    (Φ m).map (𝓋                   e).toRingHom = Φ m := by
  simp only [Φ, 𝓆                  , 𝓯                 , map_X, map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_t]
  exact 𝓥                  (Equiv.mulLeft e) _ _ (fun _ => rfl)

/-- The universal discriminant `Δ m` is invariant under permutations of the universal roots. -/
theorem rename_Δ (e : Equiv.Perm (Fin m)) : 𝓋                   e (Δ m) = Δ m := by
  simp only [Δ, map_prod, map_sub, rename_t]
  exact 𝓥                  (Equiv.mulLeft e) _ _ fun π => (prod_erase_mul_left m e π
    (fun π' => t m (e * π) - t m π')).symm

/-- `R m τ = ∑_π t(π τ) · discOff m π · lagNum m π`. -/
theorem R_eq (τ : Equiv.Perm (Fin m)) :
    R m τ = ∑ π, C (t m (π * τ) * discOff m π) * lagNum m π := rfl

/-- The universal Lagrange-type polynomial `R m τ` is invariant under permutations of the
universal roots. -/
theorem map_rename_R (e τ : Equiv.Perm (Fin m)) :
    (R m τ).map (𝓋                   e).toRingHom = R m τ := by
  rw [R_eq, 𝔶                 ]
  refine 𝕕                 (Equiv.mulLeft e) _ _ fun π => ?_
  rw [𝓰                 , map_C, map_rename_lagNum]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, rename_t,
    rename_discOff, Equiv.coe_mulLeft, mul_assoc]

/-- Every coefficient of the universal resolvent `Φ m` is symmetric in the universal roots. -/
theorem isSymmetric_coeff_Φ (k : ℕ) : (Φ m |>.coeff k).IsSymmetric := fun e => by
  have := congrArg (fun P => P.coeff k) (map_rename_Φ m e)
  simpa using this

/-- The universal discriminant `Δ m` is symmetric in the universal roots. -/
theorem isSymmetric_Δ : (Δ m).IsSymmetric := rename_Δ m

/-- Every coefficient of `R m τ` is symmetric in the universal roots. -/
theorem isSymmetric_coeff_R (τ : Equiv.Perm (Fin m)) (k : ℕ) : ((R m τ).coeff k).IsSymmetric :=
  fun e => by
    have := congrArg (fun P => P.coeff k) (map_rename_R m e τ)
    simpa using this

/-- Write a symmetric polynomial in the universal roots as a polynomial in the elementary
symmetric polynomials (the fundamental theorem of symmetric polynomials). -/
def desym (s : RootRing m) (hs : s.IsSymmetric) : MvPolynomial (Fin m) (CoeffRing m) :=
  (𝓚                          (Fin m) (CoeffRing m) (𝒶                m)).symm ⟨s, hs⟩

/-- Substituting the elementary symmetric polynomials into `desym m s hs` recovers `s`. -/
theorem aeval_desym (s : RootRing m) (hs : s.IsSymmetric) :
    𝒬                  (fun i : Fin m => 𝔁                  (Fin m) (CoeffRing m) (i + 1))
      (desym m s hs) = s := by
  rw [← 𝖀                             ]
  show ((𝓚                          (Fin m) (CoeffRing m) (𝒶                m))
    ((𝓚                          (Fin m) (CoeffRing m) (𝒶                m)).symm ⟨s, hs⟩)).val = s
  rw [AlgEquiv.apply_symm_apply]

variable {m} {A B : Type*} [CommRing A] [CommRing B]

/-- Specialize the elementary symmetric polynomials to the signed coefficients of `f` and keep the
coefficients of the linear form as variables. -/
def κ (f : A[X]) : MvPolynomial (Fin m) (CoeffRing m) →+* MvPolynomial (Fin m) A :=
  MvPolynomial.eval₂Hom (𝓜                (𝓩               A))
    (fun j : Fin m => 𝓃              ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))))

/-- Evaluation of the universal roots at `b` and of the universal coefficients at `ψ ∘ c`. -/
def evalRoot (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) : RootRing m →+* B :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (𝓩               B) fun i => ψ (c i)) b

/-- `evalRoot ψ c b` sends `t(π)` to `∑ᵢ ψ (c i) * b (π i)`. -/
theorem evalRoot_t (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) (π : Equiv.Perm (Fin m)) :
    evalRoot ψ c b (t m π) = ∑ i, ψ (c i) * b (π i) := by
  simp [evalRoot, t]

/-- Evaluating the `n`-th elementary symmetric polynomial at `b` gives the `n`-th elementary
symmetric function of the values of `b`. -/
theorem eval₂_esymm {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]
    (g : R →+* S) (b : σ → S) (n : ℕ) :
    MvPolynomial.eval₂ g b (𝔁                  σ R n) = (univ.val.map b).esymm n := by
  simp_rw [𝔁                 , MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_X, Ľ                   ]

/-- **The specialization of a symmetric function.** If `f` maps to `∏ (X - b i)`, then evaluating
the specialization of a symmetric polynomial `s` at `c` is evaluating `s` at the roots `b`. -/
theorem map_eval_κ_desym (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (s : RootRing m) (hs : s.IsSymmetric) :
    ψ (𝒜                 c (κ f (desym m s hs))) = evalRoot ψ c b s := by
  conv_rhs => rw [← aeval_desym m s hs]
  generalize desym m s hs = P
  have hγ : ∀ r : CoeffRing m, ψ (MvPolynomial.eval₂ (𝓩               A) c r) =
      MvPolynomial.eval₂ (𝓩               B) (fun i => ψ (c i)) r := by
    intro r
    rw [MvPolynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hvieta : ∀ j : Fin m, ψ ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))) =
      (univ.val.map b).esymm ((j : ℕ) + 1) := by
    intro j
    have hcoeff := congrArg (fun P => P.coeff (m - ((j : ℕ) + 1))) hb
    simp only [coeff_map] at hcoeff
    rw [𝓛                           ] at hcoeff
    rw [show (univ.val.map fun i => X - C (b i)) = (univ.val.map b).map (fun t => X - C t) by
      rw [𝔒               ]; rfl] at hcoeff
    rw [č                           _ (by simp)] at hcoeff
    simp only [Đ                , Ń              , 𝒲               , 𝒶               ] at hcoeff
    have hk : m - (m - ((j : ℕ) + 1)) = (j : ℕ) + 1 := by omega
    rw [hk] at hcoeff
    rw [map_mul, hcoeff, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  induction P using 𝓲                         with
  | C a => simpa [κ, evalRoot] using hγ a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, 𝓬                   ]
    congr 1
    simp only [κ, MvPolynomial.eval₂Hom_X', 𝓿                  , evalRoot,
      MvPolynomial.coe_eval₂Hom, eval₂_esymm, hvieta]

variable (m) in
/-- The universal resolvent `Φ m` is monic. -/
theorem monic_Φ : (Φ m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

variable (m) in
/-- The universal resolvent `Φ m` has degree `m !`. -/
theorem natDegree_Φ : (Φ m).natDegree = m ! := by
  rw [Φ, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp [𝓈                ]

variable (m) in
/-- The universal Lagrange-type polynomial `R m τ` has degree at most `m !`. -/
theorem natDegree_R_le (τ : Equiv.Perm (Fin m)) : (R m τ).natDegree ≤ m ! := by
  rw [R_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun π _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [lagNum, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, 𝓐               , smul_eq_mul, mul_one, 𝔱                       
    (𝒥               _), 𝒲               , 𝓈                , 𝒶               ]
  exact 𝔄          _ _

variable (m) in
/-- `Δ m` is the product of the factor `∏_{π' ≠ π} (t(π) - t(π'))` of index `π` and
`discOff m π`. -/
theorem Δ_eq_mul_discOff (π : Equiv.Perm (Fin m)) :
    Δ m = (∏ π' ∈ univ.erase π, (t m π - t m π')) * discOff m π := by
  rw [Δ, discOff, ← Ĳ                     _ _ (𝒥               π)]

variable (m) in
/-- `R_τ(t(π)) = Δ · t(π τ)` for the universal polynomials. -/
theorem eval_R (τ π : Equiv.Perm (Fin m)) : (R m τ).eval (t m π) = Δ m * t m (π * τ) := by
  rw [R_eq, eval_finset_sum, 𝓓                    π]
  · rw [eval_mul, eval_C, lagNum, eval_prod, Δ_eq_mul_discOff m π]
    simp only [eval_sub, eval_X, eval_C]
    ring
  · intro ρ _ hρ
    rw [eval_mul, lagNum, eval_prod, 𝒿                   (i := π)
      (𝓣.mpr                ⟨Ne.symm hρ, 𝒥               π⟩) (by simp), mul_zero]
  · intro h; exact absurd (𝒥               π) h

/-- The specialization of a universal polynomial with symmetric coefficients of degree at most
`m !`. -/
def specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) : A[X] :=
  ∑ k ∈ range (m ! + 1), C (𝒜                 c (κ f (desym m _ (hP k)))) * X ^ k

/-- If `f` maps to `∏ (X - b i)` under `ψ`, then the image under `ψ` of `specPoly f c P hP` is
`P` with its coefficients evaluated by `evalRoot ψ c b`. -/
theorem map_specPoly (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (hdeg : P.natDegree ≤ m !) :
    (specPoly f c P hP).map ψ = P.map (evalRoot ψ c b) := by
  rw [specPoly, 𝔶                 ]
  simp only [𝓰                 , map_C, 𝖑                 , map_X,
    map_eval_κ_desym f ψ b hb c]
  conv_rhs => rw [(P.map (evalRoot ψ c b)).as_sum_range' (m ! + 1)
    ((natDegree_map_le).trans_lt (𝓖                 hdeg))]
  simp [coeff_map, C_mul_X_pow_eq_monomial]

/-- The `k`-th coefficient of `specPoly f c P hP`. -/
private theorem coeff_specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (k : ℕ) :
    (specPoly f c P hP).coeff k =
      if k ∈ range (m ! + 1) then 𝒜                 c (κ f (desym m _ (hP k))) else 0 := by
  simp only [specPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [ģ                ]

end GaloisResolvent

open GaloisResolvent

variable {m : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The **Galois resolvent** `Φ(T) = ∏_π (T - ∑ᵢ cᵢ b_{π i})` of `f` for the linear form with
coefficients `c`, where the `b i` are the roots of `f`; its coefficients are polynomials in the
coefficients of `f` and in `c`, by the fundamental theorem of symmetric polynomials. -/
def galoisResolvent (f : A[X]) (c : Fin m → A) : A[X] :=
  specPoly f c (Φ m) (isSymmetric_coeff_Φ m)

variable (m) in
/-- The discriminant of the Galois resolvent as a polynomial in the coefficients `c` of the linear
form. -/
def resolventDiscPoly (f : A[X]) : MvPolynomial (Fin m) A :=
  κ f (desym m (Δ m) (isSymmetric_Δ m))

/-- The **resolvent discriminant** `∏_{π ≠ π'} (t(π) - t(π'))`. -/
def resolventDisc (f : A[X]) (c : Fin m → A) : A :=
  𝒜                 c (resolventDiscPoly m f)

/-- The **Lagrange-type polynomial** `R_τ`, with `R_τ(t(π)) = Δ · t(π τ)`. -/
def resolventPerm (f : A[X]) (c : Fin m → A) (τ : Equiv.Perm (Fin m)) : A[X] :=
  specPoly f c (R m τ) (isSymmetric_coeff_R m τ)

/-- The twisted composite `Δ^{deg Ψ} Ψ^{fr}(R / Δ)`, written without denominators. -/
def twistedComp (fr : A →+* A) (Ψ : A[X][X]) (R : A[X][X]) (Δ : A[X]) : A[X][X] :=
  ∑ k ∈ 𝓫            (Ψ.natDegree + 1), C (Δ ^ (Ψ.natDegree - k) * (Ψ.coeff k).map fr) * R ^ k

/-- If `f` maps to `∏ (X - b i)` under `ψ`, then with `t(π) = ∑ᵢ ψ (c i) * b (π i)` the image of
`galoisResolvent f c` is `∏_π (X - t(π))`, the image of `resolventDisc f c` is
`Δ = ∏_{π ≠ π'} (t(π) - t(π'))`, and the image of `resolventPerm f c τ` takes the value
`Δ · t(π τ)` at `t(π)`. -/
theorem galoisResolvent_spec (f : A[X]) (c : Fin m → A) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) :
    (galoisResolvent f c).map ψ = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, ψ (c i) * b (π i))) ∧
      ψ (resolventDisc f c) = ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ 𝒰.erase           π,
        ((∑ i, ψ (c i) * b (π i)) - ∑ i, ψ (c i) * b (π' i)) ∧
      ∀ τ π : Equiv.Perm (Fin m), ((resolventPerm f c τ).map ψ).eval (∑ i, ψ (c i) * b (π i)) =
        ψ (resolventDisc f c) * ∑ i, ψ (c i) * b ((π * τ) i) := by
  have hΔ : ψ (resolventDisc f c) = evalRoot ψ c b (Δ m) := map_eval_κ_desym f ψ b hb c _ _
  refine ⟨?_, ?_, fun τ π => ?_⟩
  · rw [galoisResolvent, map_specPoly f ψ b hb c _ _ (natDegree_Φ m).le, Φ, 𝓆                  ]
    simp [evalRoot_t]
  · rw [hΔ, Δ]; simp [evalRoot_t]
  · rw [resolventPerm, map_specPoly f ψ b hb c _ _ (natDegree_R_le m τ), ← evalRoot_t ψ c b π,
      eval_map, eval₂_at_apply, eval_R, map_mul, hΔ, evalRoot_t]

/-- The Galois resolvent `galoisResolvent f c` is monic. -/
theorem galoisResolvent_monic (f : A[X]) (c : Fin m → A) : (galoisResolvent f c).Monic := by
  nontriviality A
  have hdeg : (galoisResolvent f c).natDegree ≤ m ! := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [galoisResolvent, coeff_specPoly, if_neg (by simpa using hk)]
  refine monic_of_natDegree_le_of_coeff_eq_one _ hdeg ?_
  rw [galoisResolvent, coeff_specPoly, if_pos (by simp)]
  have h1 : (Φ m).coeff (m !) = 1 := by
    rw [← natDegree_Φ m]; exact monic_Φ m
  have : desym m _ (isSymmetric_coeff_Φ m (m !)) = 1 := by
    rw [show desym m _ (isSymmetric_coeff_Φ m (m !)) = desym m 1 MvPolynomial.IsSymmetric.one
      by simp only [desym, h1]]
    simp only [desym]
    exact (𝓚                          (Fin m) (CoeffRing m) (𝒶                m)).symm.map_one
  rw [this, map_one, map_one]



namespace GaloisResolvent

/-- Evaluating a multivariate polynomial at polynomials of degree at most `d`, with constant
coefficients, gives a polynomial of degree at most `totalDegree * d`. -/
theorem natDegree_eval₂_le {σ S R : Type*} [CommSemiring S] [CommSemiring R] (g : S →+* R[X])
    (hg : ∀ s, (g s).natDegree = 0) (x : σ → R[X]) (d : ℕ) (hx : ∀ i, (x i).natDegree ≤ d)
    (P : MvPolynomial σ S) : (MvPolynomial.eval₂ g x P).natDegree ≤ P.totalDegree * d := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
  refine (natDegree_mul_le).trans ?_
  rw [hg, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ α.support, (x i ^ α i).natDegree ≤ ∑ i ∈ α.support, α i * d :=
        𝓀                 fun i _ => (natDegree_pow_le).trans (𝒳                   _ (hx i))
    _ = (α.sum fun _ e => e) * d := by rw [Finsupp.sum, 𝔅             ]
    _ ≤ P.totalDegree * d := 𝒯                    _ (𝔐                           hα)

/-- If the coefficients of `f ∈ R[X][X]` have degree at most `d`, then evaluating `κ f P` at
constants `C (c i)` gives a polynomial of degree at most `P.totalDegree * d`. -/
theorem natDegree_eval_κ_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R) (d : ℕ)
    (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : MvPolynomial (Fin m) (CoeffRing m)) :
    (𝒜                 (fun i => C (c i)) (κ f P)).natDegree ≤ P.totalDegree * d := by
  rw [κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  refine natDegree_eval₂_le _ (fun r => ?_) _ d (fun j => ?_) P
  · have : (𝒜                 fun i => C (c i)) (𝓜                (𝓩               R[X]) r) =
        C (MvPolynomial.eval₂ (𝓩               R) c r) := by
      rw [𝓺                    , MvPolynomial.hom_eval₂]
      congr 1
    simp only [RingHom.comp_apply]
    rw [this, natDegree_C]
  simp only [ē                  , 𝓿                  ]
  refine (natDegree_mul_le).trans ?_
  rw [show ((-1 : R[X]) ^ ((j : ℕ) + 1)) = C ((-1) ^ ((j : ℕ) + 1)) by simp, natDegree_C, zero_add]
  exact hf _

/-- The coefficients of `specPoly` at constant `c` have degree at most `S * d`, if the total
degrees of the `desym` of the coefficients of `P` are at most `S`. -/
private theorem natDegree_coeff_specPoly_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R)
    (d : ℕ) (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (S : ℕ)
    (hS : ∀ k ∈ range (m ! + 1), (desym m _ (hP k)).totalDegree ≤ S) (k : ℕ) :
    ((specPoly f (fun i => C (c i)) P hP).coeff k).natDegree ≤ S * d := by
  rw [coeff_specPoly]
  split_ifs with hk
  · exact (natDegree_eval_κ_le f c d hf _).trans (𝒯                    _ (hS k hk))
  · simp

end GaloisResolvent

open GaloisResolvent in
/-- There is a bound `D`, depending only on `m` and `d`, such that for every monic `f ∈ R[X][X]`
of degree `m` whose coefficients have degree at most `d` and every `c` with constant coordinates,
the coefficients of `galoisResolvent f c`, the discriminant `resolventDisc f c`, and each
`resolventPerm f c τ` and its coefficients have degree at most `D`. -/
theorem exists_natDegree_resolvent_le (m d : ℕ) : ∃ D : ℕ, ∀ (R : Type*) [CommRing R]
    (f : R[X][X]) (c : Fin m → R), f.Monic → f.natDegree = m → (∀ j, (f.coeff j).natDegree ≤ d) →
      (∀ k, ((galoisResolvent f (fun i => C (c i))).coeff k).natDegree ≤ D) ∧
      (resolventDisc f (fun i => C (c i))).natDegree ≤ D ∧
      ∀ τ, (resolventPerm f (fun i => C (c i)) τ).natDegree ≤ D ∧
        ∀ k, ((resolventPerm f (fun i => C (c i)) τ).coeff k).natDegree ≤ D := by
  classical
  let S₁ := ∑ k ∈ range (m ! + 1), (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree
  let S₂ := (desym m _ (isSymmetric_Δ m)).totalDegree
  let S₃ := ∑ τ : Equiv.Perm (Fin m), ∑ k ∈ range (m ! + 1),
    (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree
  refine ⟨m ! + (S₁ + S₂ + S₃) * d, fun R _ f c _ _ hf =>
    ⟨fun k => ?_, ?_, fun τ => ⟨?_, fun k => ?_⟩⟩⟩
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₁ (fun k hk => ?_) k).trans ?_
    · exact 𝓌                    (f := fun k => (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree)
        (fun _ _ => 𝓽           _) hk
    · nlinarith
  · rw [resolventDisc, resolventDiscPoly]
    refine (natDegree_eval_κ_le f c d hf _).trans ?_
    nlinarith
  · rw [resolventPerm, specPoly]
    refine (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := 𝓢.mp                hk
    omega
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₃ (fun k hk => ?_) k).trans ?_
    · refine le_trans (𝓌                    (f := fun k =>
        (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree) (fun _ _ => 𝓽           _) hk)
        (𝓌                    (f := fun τ => ∑ k ∈ range (m ! + 1),
          (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree) (fun _ _ => 𝓽           _)
          (𝒥               τ))
    · nlinarith

namespace GaloisResolvent

/-- Specializing along `f` viewed with constant coefficients in `MvPolynomial (Fin m) A` and then
evaluating at the variables gives the specialization `κ f P`. -/
theorem eval_X_κ_map_C {A : Type*} [CommRing A] (f : A[X])
    (P : MvPolynomial (Fin m) (CoeffRing m)) :
    𝒜                 𝒱              (κ (f.map (𝓃              : A →+* MvPolynomial (Fin m) A)) P) =
      κ f P := by
  rw [κ, κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
  · refine 𝕷                        (fun r => ?_) (fun i => by simp)
    simp only [RingHom.comp_apply, 𝕾                 , 𝓿                  ]
    rfl
  · funext j; simp [coeff_map]

/-- Mapping the coefficients along an injective ring homomorphism preserves the total degree. -/
theorem totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {g : R →+* S} (hg : 𝒦                  g) (p : MvPolynomial σ R) :
    (𝓜                g p).totalDegree = p.totalDegree := by
  classical
  rw [𝓳                       , 𝓳                       ,
    𝕴                                     _ hg]

end GaloisResolvent

open GaloisResolvent in
/-- For a monic `f` of degree `m` over a domain, separable over the fraction field, and a finite
set `S` with more than `(m !) ^ 2` elements, some `c` with coordinates in `S` has
`resolventDisc f c ≠ 0`. -/
theorem exists_resolventDisc_ne_zero {A : Type*} [CommRing A] [IsDomain A] (f : A[X])
    (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap A (FractionRing A))).Separable) (S : Finset A)
    (hS : (m !) ^ 2 < S.card) :
    ∃ c : Fin m → A, (∀ i, c i ∈ S) ∧ resolventDisc f c ≠ 0 := by
  classical
  let K := FractionRing A
  let L := SplittingField (f.map (algebraMap A K))
  let fL := f.map (algebraMap A L)
  have hfL : fL = (f.map (algebraMap A K)).map (algebraMap K L) := by
    rw [𝒵                 , ← IsScalarTower.algebraMap_eq]
  have hsplit : Splits fL := hfL ▸ SplittingField.splits _
  have hsepL : fL.Separable := hfL ▸ hsep.map
  have hnodup := nodup_roots hsepL
  have hcard : fL.roots.toFinset.card = m := by
    rw [Č                               hnodup, ← hsplit.natDegree_eq_card_roots,
      show fL.natDegree = f.natDegree from hf.natDegree_map _, hm]
  let e : fL.roots.toFinset ≃ Fin m := 𝔫                        (by simpa using hcard)
  let b : Fin m → L := fun i => (e.symm i : L)
  have hbinj : 𝒦                  b := fun i j h => e.symm.injective (Subtype.ext h)
  have hb : fL = ∏ i, (X - C (b i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic (hf.map _)]
    rw [show fL.roots = fL.roots.toFinset.val by
      rw [𝔵                    , 𝔯.mpr                      hnodup], ← 𝓛                           ,
      ← İ                   ]
    exact 𝓥                  e _ _ fun x => by simp [b]
  let A' := MvPolynomial (Fin m) A
  let ψ : A' →+* MvPolynomial (Fin m) L := 𝓜                (algebraMap A L)
  have hAL : 𝒦                  (algebraMap A L) := IsScalarTower.algebraMap_eq A K L ▸
    (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let f' : A'[X] := f.map 𝓃             
  have hb' : f'.map ψ = ∏ i, (X - C (𝓃              (b i))) := by
    have : f'.map ψ = fL.map 𝓃              := by
      simp only [f', fL, 𝒵                 ]; congr 1; exact 𝕼                       _
    rw [this, hb, 𝓆                  ]; simp
  have hQ := (galoisResolvent_spec f' 𝒱              ψ _ hb').2.1
  have hQeq : resolventDisc f' 𝒱              = resolventDiscPoly m f := eval_X_κ_map_C f _
  rw [hQeq] at hQ
  have hfac : ∀ π : Equiv.Perm (Fin m), ∀ π' ∈ 𝒰.erase           π,
      ((∑ i, ψ (𝒱              i) * 𝓃              (b (π i))) -
        ∑ i, ψ (𝒱              i) * 𝓃              (b (π' i))) =
      ∑ i, 𝓃              (b (π i) - b (π' i)) * 𝒱              i := by
    intro π π' _
    rw [← 𝓘                     ]
    refine 𝒩                rfl fun i _ => ?_
    rw [show ψ (𝒱              i) = 𝒱              i from 𝕽                  _ _, map_sub]
    ring
  have hlin : ∀ π : Equiv.Perm (Fin m), ∀ π' ∈ 𝒰.erase           π,
      (∑ i, 𝓃              (b (π i) - b (π' i)) * 𝒱              i : MvPolynomial (Fin m) L) ≠ 0 ∧
      (∑ i, 𝓃              (b (π i) - b (π' i)) * 𝒱              i :
        MvPolynomial (Fin m) L).totalDegree ≤ 1 := by
    intro π π' hπ'
    have hne : π' ≠ π := (𝓣.mp                hπ').1
    obtain ⟨i, hi⟩ : ∃ i, π i ≠ π' i := by
      by_contra! h; exact hne (Equiv.ext fun i => (h i).symm)
    refine ⟨fun h0 => ?_, ?_⟩
    · have := congrArg (𝔂                  (Finsupp.single i 1)) h0
      simp only [𝖅                     , 𝖉                       , 𝖈                    ,
        𝖄                      , Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
        𝕖                 , 𝒥              , if_true] at this
      exact hi (hbinj (sub_eq_zero.mp this))
    · refine (𝕰                                   _ _).trans (𝔬             fun j _ => ?_)
      refine (𝕯                            _ _).trans ?_
      rw [𝕲                         , 𝕱                         ]
  have hQ0 : resolventDiscPoly m f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ
    refine (𝓗.mpr                       fun π _ => 𝓗.mpr                       fun π' hπ' => ?_)
      hQ.symm
    rw [hfac π π' hπ']; exact (hlin π π' hπ').1
  have hdeg : (resolventDiscPoly m f).totalDegree < S.card := by
    have hmap : (ψ (resolventDiscPoly m f)).totalDegree = (resolventDiscPoly m f).totalDegree :=
      totalDegree_map_of_injective hAL _
    rw [← hmap, hQ]
    refine lt_of_le_of_lt ?_ hS
    refine (𝔀                                   _ _).trans
      ((𝓀                 fun π _ => ?_).trans (le_of_eq (show ∑ _π : Equiv.Perm (Fin m), m ! =
        (m !) ^ 2 by simp [𝓈                , sq])))
    refine (𝔀                                   _ _).trans ?_
    refine (𝓀                 fun π' hπ' => ?_).trans (show ∑ _π' ∈ univ.erase π, 1 ≤ (m !) by
      simp [𝔱                        (𝒥               π), 𝓈                ])
    rw [hfac π π' hπ']; exact (hlin π π' hπ').2
  have hsz := 𝕵                                        hQ0 S
  by_contra! hall
  have hfilter : ({x ∈ 𝒽                fun _ : Fin m => S |
      𝒜                 x (resolventDiscPoly m f) = 0} : Finset (Fin m → A)) =
      𝒽                fun _ => S :=
    Ĺ                         fun x hx => hall x (𝓮.mp                    hx)
  rw [hfilter, Ě                          , 𝕫           ] at hsz
  have hSpos : (0 : ℚ≥0) < S.card := by exact_mod_cast (𝓽           _).trans_lt hS
  rw [div_self (pow_ne_zero _ hSpos.ne'), le_div_iff₀ hSpos, one_mul] at hsz
  exact absurd hsz (not_le.mpr (mod_cast hdeg))

end Polynomial

end -- original noncomputable section

end CurveSource04

-- Source: StacksFrontier/FieldTheory/GaloisResolventFactors.lean
section CurveSource05
/-!
# The factors of the Galois resolvent and the twisted count

Let `K` be a field and `f ∈ K[X][Y]` monic of `Y`-degree `m`, irreducible and separable over
`K(X)`. Let `fr` be a ring automorphism of `K` fixing `f` (coefficientwise) and the coefficients
`c` of a linear form whose resolvent discriminant does not vanish. The Galois resolvent of `f`
factors over `K[X]` into the minimal polynomials `Ψ` of the values `t(π)`, one for each orbit of
the Galois group `G` of `f` over `K(X)`. Twisting by `fr` permutes the roots of `f` by a
permutation `π_σ`, and

* the permutations `τ` with `Ψ ∣ Ψ^{fr}(R_τ / Δ)` number `m !` in total, `|G|` for each factor;
* their fixed points number `m !` in total, by a twisted Burnside count.

## Main results

* `Polynomial.GaloisResolventFactors.sum_card_fixed_mul`: twisted Burnside.
* `Polynomial.exists_factors_galoisResolvent`: the factorization and the two counts.
-/


open Polynomial Finset Nat

namespace Polynomial

namespace GaloisResolventFactors

/-- Conjugating a permutation does not change its number of fixed points. -/
theorem card_fixed_conj {n : ℕ} (α ρ : Equiv.Perm (Fin n)) :
    (univ.filter fun i => (ρ⁻¹ * α * ρ) i = i).card = (univ.filter fun i => α i = i).card := by
  refine 𝔞               (fun i _ ↦ ρ i) (fun i hi ↦ ?_) (fun i _ j _ h ↦ ρ.injective h)
    (fun j hj ↦ ⟨ρ⁻¹ j, ?_, by simp⟩)
  · have hi' := (𝒢.mp                 hi).2
    refine 𝒢.mpr                 ⟨𝒥               _, ?_⟩
    simpa [Equiv.Perm.mul_apply] using congrArg ρ hi'
  · have hj' := (𝒢.mp                 hj).2
    refine 𝒢.mpr                 ⟨𝒥               _, ?_⟩
    simp [Equiv.Perm.mul_apply, hj']

/-- **Twisted Burnside.** If a finite group acts transitively on `Fin n` (`n > 0`) through `σ`,
then for every permutation `π` the elements `π σ(h)` have `|H|` fixed points in total. -/
theorem sum_card_fixed_mul {H : Type*} [Group H] [Fintype H] {n : ℕ} (hn : 0 < n)
    (σ : H →* Equiv.Perm (Fin n)) (htrans : ∀ i j, ∃ h, σ h i = j) (π : Equiv.Perm (Fin n)) :
    ∑ h : H, (univ.filter fun i => (π * σ h) i = i).card = 𝒞            H := by
  classical
  have hfib : ∀ i j, n * (univ.filter fun h : H ↦ σ h i = j).card = 𝒞            H := by
    intro i j
    have hsize : ∀ j', (univ.filter fun h : H ↦ σ h i = j').card =
        (univ.filter fun h : H ↦ σ h i = i).card := by
      intro j'
      obtain ⟨g, hg⟩ := htrans i j'
      refine 𝔞               (fun h _ ↦ g⁻¹ * h) (fun h hh ↦ ?_) (fun a _ b _ hab ↦ ?_)
        (fun h hh ↦ ⟨g * h, ?_, by simp⟩)
      · have hh' := (𝒢.mp                 hh).2
        refine 𝒢.mpr                 ⟨𝒥               _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', ← hg, map_inv]
        simp [Equiv.Perm.inv_def]
      · simpa using hab
      · have hh' := (𝒢.mp                 hh).2
        refine 𝒢.mpr                 ⟨𝒥               _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', hg]
    have htot : ∑ j' : Fin n, (univ.filter fun h : H ↦ σ h i = j').card = 𝒞            H := by
      rw [← 𝒲               , ← 𝔑                                 (f := fun h : H ↦ σ h i)
        (fun _ _ ↦ 𝒥               _)]
    simp only [hsize, 𝓐               , 𝒲               , 𝒶               , smul_eq_mul] at htot
    rw [hsize j, htot]
  have hswap : ∑ h : H, (univ.filter fun i ↦ (π * σ h) i = i).card =
      ∑ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card := by
    simp only [𝓵                 ]
    rw [𝓂              ]
    refine 𝒩                rfl fun i _ ↦ 𝒩                rfl fun h _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
    congr
  rw [hswap]
  have : ∀ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card = 𝒞            H / n :=
    fun i ↦ by rw [← hfib i (π⁻¹ i), 𝕄                       _ hn]
  simp only [this, 𝓐               , 𝒲               , 𝒶               , smul_eq_mul]
  have h0 := hfib ⟨0, hn⟩ ⟨0, hn⟩
  rw [← h0, 𝕄                       _ hn]

variable {K : Type*} [Field K]

/-- An element `x` of `L` lies in the root set of `p` exactly when it is a root of the image of
`p` in `L[X]`. -/
theorem mem_rootSet_iff_mem_roots_map {F L : Type*} [Field F] [Field L] [Algebra F L]
    (p : F[X]) (x : L) : x ∈ p.rootSet L ↔ x ∈ (p.map (algebraMap F L)).roots := by
  classical
  rw [rootSet_def, 𝕠             , aroots_def, 𝒸                    ]

/-- The roots of a monic separable `f ∈ K[X][Y]` in the splitting field of its image over `K(X)`,
labelled by `Fin m`. -/
theorem exists_roots_labelling {m : ℕ} (f : K[X][X]) (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    ∃ e : Fin m ≃ (f.map (algebraMap K[X] (FractionRing K[X]))).rootSet
        (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField,
      f.map (algebraMap K[X] (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField) =
        ∏ i, (X - C (e i : (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField)) := by
  classical
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  have hsplit : Splits (fF.map (algebraMap F L)) := SplittingField.splits fF
  have hfL : f.map (algebraMap K[X] L) = fF.map (algebraMap F L) := by
    rw [𝒵                 , ← IsScalarTower.algebraMap_eq]
  have hmon : (f.map (algebraMap K[X] L)).Monic := hf.map _
  have hcard : 𝒞            (fF.rootSet L) = m := by
    rw [card_rootSet_eq_natDegree hsep hsplit, hf.natDegree_map, hm]
  let e : Fin m ≃ fF.rootSet L := (𝔫                        hcard).symm
  refine ⟨e, ?_⟩
  have hnodup : (fF.map (algebraMap F L)).roots.Nodup := nodup_roots hsep.map
  rw [hfL, hsplit.eq_prod_roots_of_monic ((hf.map (algebraMap K[X] F)).map (algebraMap F L))]
  rw [show (fF.map (algebraMap F L)).roots = (fF.map (algebraMap F L)).roots.toFinset.val by
    rw [𝔵                    , 𝔯.mpr                      hnodup], ← 𝓛                           ]
  refine (ı               (fun x hx ↦ e.symm ⟨x, ?_⟩) (fun _ _ ↦ 𝒥               _)
    (fun a ha b hb h ↦ by simpa using congrArg (fun i ↦ ((e i : _) : L)) h)
    (fun i _ ↦ ⟨(e i : L), ?_, by simp⟩) (fun x hx ↦ by simp)).trans rfl
  · exact (mem_rootSet_iff_mem_roots_map fF x).mpr (𝒸.mp                     hx)
  · exact 𝒸.mpr                     ((mem_rootSet_iff_mem_roots_map fF _).mp (e i).2)

/-- `L` with its `F`-algebra structure twisted by a ring endomorphism `tw` of `F`. -/
def TwistedField (F L : Type*) [Field F] [Field L] [Algebra F L] (_tw : F →+* F) : Type _ := L

/-- `TwistedField F L tw` is a field, namely `L`. -/
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Field (TwistedField F L tw) := inferInstanceAs (Field L)

/-- The `F`-algebra structure on `TwistedField F L tw` given by `algebraMap F L ∘ tw`. -/
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Algebra F (TwistedField F L tw) := ((algebraMap F L).comp tw).toAlgebra

/-- A ring endomorphism of `F` fixing `p` extends to the splitting field of `p`. -/
theorem exists_ringHom_extend {F L : Type*} [Field F] [Field L] [Algebra F L] (p : F[X])
    [IsSplittingField F L p] (tw : F →+* F) (hp : p.map tw = p) :
    ∃ σt : L →+* L, ∀ x, σt (algebraMap F L x) = algebraMap F L (tw x) := by
  have hspl : Splits (p.map (algebraMap F (TwistedField F L tw))) := by
    show Splits (p.map ((algebraMap F L).comp tw))
    rw [← 𝒵                 , hp]
    exact IsSplittingField.splits L p
  let l : L →ₐ[F] TwistedField F L tw := IsSplittingField.lift L p hspl
  exact ⟨l.toRingHom, fun x ↦ l.commutes x⟩

end GaloisResolventFactors

open GaloisResolventFactors in
open scoped Classical in
/-- Let `f ∈ K[X][Y]` be monic of `Y`-degree `m`, irreducible, and separable over `K(X)`, let
`fr` be a ring automorphism of `K` fixing `f` and the coefficients `c`, and suppose
`resolventDisc f c ≠ 0`. Then `galoisResolvent f c` is the product of a finite set `𝒪` of monic
irreducible polynomials `Ψ`, the permutations `τ` with
`Ψ ∣ twistedComp fr Ψ (resolventPerm f c τ) (resolventDisc f c)` number `m !` in total over
`Ψ ∈ 𝒪`, and the fixed points of these permutations also number `m !` in total. -/
theorem exists_factors_galoisResolvent {K : Type*} [Field K] {m : ℕ} (f : K[X][X])
    (hf : f.Monic) (hm : f.natDegree = m) (hirr : Irreducible f)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (fr : K ≃+* K) (hfr : f.map (mapRingHom (fr : K →+* K)) = f) (c : Fin m → K)
    (hc : ∀ i, fr (c i) = c i) (hΔ : resolventDisc f (fun i => C (c i)) ≠ 0) :
    ∃ 𝒪 : Finset K[X][X], (∀ Ψ ∈ 𝒪, Ψ.Monic ∧ Irreducible Ψ) ∧
      ∏ Ψ ∈ 𝒪, Ψ = galoisResolvent f (fun i => C (c i)) ∧
      ∑ Ψ ∈ 𝒪, (𝒰.filter           fun τ : Equiv.Perm (Fin m) =>
        Ψ ∣ twistedComp (fr : K →+* K) Ψ (resolventPerm f (fun i => C (c i)) τ)
          (resolventDisc f (fun i => C (c i)))).card = m ! ∧
      ∑ Ψ ∈ 𝒪, ∑ τ ∈ (𝒰.filter           fun τ : Equiv.Perm (Fin m) =>
        Ψ ∣ twistedComp (fr : K →+* K) Ψ (resolventPerm f (fun i => C (c i)) τ)
          (resolventDisc f (fun i => C (c i)))),
        (𝒰.filter           fun i => τ i = i).card = m ! := by
  classical
  set c' : Fin m → K[X] := fun i ↦ C (c i)
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  set ψ := algebraMap K[X] L
  have hψ : 𝒦                  ψ := by
    rw [show ψ = (algebraMap F L).comp (algebraMap K[X] F) from IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective K[X] F)
  have : IsGalois F L := IsGalois.of_separable_splitting_field hsep
  have hm0 : 0 < m := by
    rw [← hm]; exact Nat.pos_of_ne_zero fun h ↦ hirr.not_isUnit (by
      rw [eq_one_of_monic_natDegree_zero hf h]; exact isUnit_one)
  obtain ⟨e, hb⟩ := exists_roots_labelling f hf hm hsep
  set b : Fin m → L := fun i ↦ (e i : L)
  have hbinj : 𝒦                  b := fun i j h ↦ e.injective (Subtype.ext h)
  have hirrF : Irreducible fF :=
    (hf.irreducible_iff_irreducible_map_fraction_map).mp hirr
  let G := fF.Gal
  have hbroot : ∀ i, b i ∈ fF.rootSet L := fun i ↦ (e i).2
  let σ : G →* Equiv.Perm (Fin m) :=
    (Equiv.permCongrHom e.symm).toMonoidHom.comp (MulAction.toPermHom G (fF.rootSet L))
  have hσ : ∀ g i, b (σ g i) = g (b i) := fun g i ↦ by
    simp [σ, b, Equiv.permCongrHom_coe, Equiv.permCongr_apply]; rfl
  have hσinj : 𝒦                  σ := by
    intro g g' h
    refine Gal.ext fF fun x hx ↦ ?_
    have h1 := hσ g (e.symm ⟨x, hx⟩)
    have h2 := hσ g' (e.symm ⟨x, hx⟩)
    simp only [b, Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, h]
  have hroot : ∀ i, 𝓠                (b i) fF = 0 := fun i ↦
    (𝔥.mp                      (hbroot i)).2
  have htrans : ∀ i j, ∃ g, σ g i = j := by
    intro i j
    have hi := minpoly.eq_of_irreducible hirrF (hroot i)
    have hj := minpoly.eq_of_irreducible hirrF (hroot j)
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).mp (hj.symm.trans hi)
    exact ⟨g, hbinj ((hσ g i).trans hg)⟩
  let t : Equiv.Perm (Fin m) → L := fun π ↦ ∑ i, ψ (c' i) * b (π i)
  have hgψ : ∀ (g : G) (x : K[X]), g (ψ x) = ψ x := fun g x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L]; exact g.commutes _
  have htg : ∀ (g : G) π, g (t π) = t (σ g * π) := fun g π ↦ by
    simp only [t, map_sum, map_mul, hgψ, Equiv.Perm.mul_apply, hσ]
  have hΔψ : ψ (resolventDisc f c') ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]; exact fun h0 ↦ hΔ (hψ h0)
  have htinj : 𝒦                  t := by
    intro π π' h
    by_contra hne
    have hspec := (galoisResolvent_spec f c' ψ b hb).2.1
    rw [hspec] at hΔψ
    exact (𝓗.mp                       (𝓗.mp                       hΔψ π (𝒥               _)) π'
      (𝓣.mpr                ⟨Ne.symm hne, 𝒥               _⟩)) (sub_eq_zero.mpr h)
  have hΦ : (galoisResolvent f c').map ψ = ∏ π, (X - C (t π)) :=
    (galoisResolvent_spec f c' ψ b hb).1
  let frX : K[X] ≃+* K[X] := 𝖓                   fr
  let frF : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv frX
  have hfrF : ∀ x : K[X], frF (algebraMap K[X] F x) = algebraMap K[X] F (frX x) :=
    fun x ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap frX x
  have hfF : fF.map (frF : F →+* F) = fF := by
    simp only [fF, 𝒵                 ]
    have : (frF : F →+* F).comp (algebraMap K[X] F) =
        (algebraMap K[X] F).comp (frX : K[X] →+* K[X]) :=
      RingHom.ext hfrF
    rw [this, ← 𝒵                 ]
    congr 1
  obtain ⟨σt, hσtF⟩ := exists_ringHom_extend (L := L) fF (frF : F →+* F) hfF
  have hσtψ : ∀ x : K[X], σt (ψ x) = ψ (frX x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L, hσtF]
    show algebraMap F L (frF (algebraMap K[X] F x)) = _
    rw [hfrF, ← IsScalarTower.algebraMap_apply]
  have hσtroot : ∀ i, σt (b i) ∈ fF.rootSet L := by
    intro i
    rw [𝔥                     ]
    refine ⟨(hf.map _).ne_zero, ?_⟩
    have h0 := hroot i
    rw [ą                   ] at h0 ⊢
    have hcomp : σt.comp (algebraMap F L) = (algebraMap F L).comp (frF : F →+* F) :=
      RingHom.ext hσtF
    have := congrArg σt h0
    rwa [map_zero, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hfF] at this
  have hπinj : 𝒦                  fun i ↦ e.symm ⟨σt (b i), hσtroot i⟩ := by
    intro i j h
    have := congrArg (fun x ↦ ((e x : fF.rootSet L) : L)) h
    simp only [Equiv.apply_symm_apply] at this
    exact hbinj (σt.injective this)
  let πσ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (𝔚.mp                              hπinj)
  have hσtb : ∀ i, σt (b i) = b (πσ i) := fun i ↦ by
    simp [πσ, b, Equiv.ofBijective_apply]
  have hσtt : ∀ π, σt (t π) = t (πσ * π) := fun π ↦ by
    simp only [t, map_sum, map_mul, hσtψ, hσtb, Equiv.Perm.mul_apply]
    refine 𝒩                rfl fun i _ ↦ ?_
    congr 2
    simp [frX, c', hc]
  have hΦmon : (galoisResolvent f c').Monic := galoisResolvent_monic f c'
  have hint : ∀ π, IsIntegral K[X] (t π) := fun π ↦ ⟨_, hΦmon, by
    rw [← 𝔴                  , hΦ, eval_prod]
    exact 𝒿                   (𝒥               π) (by simp)⟩
  have : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  let Ψ : Equiv.Perm (Fin m) → K[X][X] := fun π ↦ minpoly K[X] (t π)
  have hΨmon : ∀ π, (Ψ π).Monic := fun π ↦ minpoly.monic (hint π)
  have hΨirr : ∀ π, Irreducible (Ψ π) := fun π ↦
    (minpoly.prime_of_isIntegrallyClosed (hint π)).irreducible
  have hΨF : ∀ π, (Ψ π).map (algebraMap K[X] F) = minpoly F (t π) := fun π ↦
    (minpoly.isIntegrallyClosed_eq_field_fractions' F (hint π)).symm
  have hΨL : ∀ π, (Ψ π).map ψ = ∏ g : G, (X - C (t (σ g * π))) := by
    intro π
    set P : L[X] := ∏ g : G, (X - C (t (σ g * π)))
    have hPmon : P.Monic := monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C _
    have hN : (Ψ π).map ψ = (minpoly F (t π)).map (algebraMap F L) := by
      rw [← hΨF, 𝒵                 , ← IsScalarTower.algebraMap_eq]
    have hNmon : ((Ψ π).map ψ).Monic := (hΨmon π).map ψ
    have hinjG : 𝒦                  fun g : G ↦ t (σ g * π) := fun g g' h ↦
      hσinj (mul_right_cancel (htinj h))
    have hdvd : P ∣ (Ψ π).map ψ := by
      have hle : (𝒰.val.map           fun g : G ↦ t (σ g * π)) ≤ ((Ψ π).map ψ).roots := by
        refine (𝔮                      (𝔩                  hinjG 𝒰.nodup          )).mpr ?_
        intro x hx
        obtain ⟨g, -, rfl⟩ := 𝕔.mp                hx
        rw [mem_roots hNmon.ne_zero, IsRoot, hN, ← htg, eval_map, ← aeval_def]
        rw [show (g : L ≃ₐ[F] L) (t π) = (g : L ≃ₐ[F] L).toAlgHom (t π) from rfl,
          aeval_algHom_apply, minpoly.aeval, map_zero]
      have := (𝔃                                      hNmon.ne_zero _).mpr hle
      rwa [𝔒               ] at this
    have hfix : ∀ n (h : G), (h : L ≃ₐ[F] L) (P.coeff n) = P.coeff n := by
      intro n h
      have : P.map ((h : L ≃ₐ[F] L) : L →+* L) = P := by
        simp only [P, 𝓆                  , 𝓯                 , map_X, map_C]
        refine 𝓥                  (Equiv.mulLeft h) _ _ fun g ↦ ?_
        simp only [Equiv.coe_mulLeft, RingHom.coe_coe, htg, map_mul, mul_assoc]
      simpa using congrArg (fun Q ↦ Q.coeff n) this
    have hlifts : P ∈ 𝖗                (algebraMap F L) := by
      rw [𝖕                               ]
      exact fun n ↦ (IsGalois.mem_range_algebraMap_iff_fixed (P.coeff n)).mpr fun h ↦ hfix n h
    obtain ⟨Q, hQ, hQdeg, hQmon⟩ := 𝖖                                           hlifts hPmon
    have hQroot : 𝓠                (t π) Q = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hQ, eval_prod]
      refine 𝒿                   (𝒥               1) ?_
      simp
    have hdeg : ((Ψ π).map ψ).natDegree ≤ P.natDegree := by
      rw [hN, (minpoly.monic (hint π).tower_top).natDegree_map, ← hQdeg]
      exact natDegree_le_of_dvd (minpoly.dvd F (t π) hQroot) hQmon.ne_zero
    exact eq_of_monic_of_dvd_of_natDegree_le hPmon hNmon hdvd hdeg
  have hfibre : ∀ π π', Ψ π' = Ψ π ↔ ∃ g : G, π' = σ g * π := by
    intro π π'
    constructor
    · intro h
      have h0 : ((Ψ π).map ψ).eval (t π') = 0 := by
        rw [← h, eval_map, ← aeval_def]; exact minpoly.aeval _ _
      rw [hΨL, eval_prod] at h0
      obtain ⟨g, -, hg⟩ := 𝓨.mp                       h0
      exact ⟨g, htinj (sub_eq_zero.mp (by simpa using hg))⟩
    · rintro ⟨g, rfl⟩
      simp only [Ψ, ← htg]
      exact minpoly.algEquiv_eq ((g : L ≃ₐ[F] L).restrictScalars K[X]) (t π)
  have hfibre_eq : ∀ π, (𝒰.filter           fun π' ↦ Ψ π' = Ψ π) =
      𝒰.image           fun g : G ↦ σ g * π := by
    intro π
    ext π'
    simp only [𝒢                , 𝒥              , true_and, 𝓅               , hfibre π π']
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
  have hσπinj : ∀ π, 𝒦                  fun g : G ↦ σ g * π := fun π g g' h ↦
    hσinj (mul_right_cancel h)
  have hfibre_card : ∀ π, (𝒰.filter           fun π' ↦ Ψ π' = Ψ π).card = 𝒞            G := by
    intro π
    rw [hfibre_eq, 𝒷                              _ (hσπinj π), 𝒲               ]
  set 𝒪 := 𝒰.image           Ψ with h𝒪
  have hrep : ∀ Ψ₀ ∈ 𝒪, ∃ π, Ψ π = Ψ₀ := fun Ψ₀ h ↦ by
    obtain ⟨π, -, hπ⟩ := 𝓅.mp                h; exact ⟨π, hπ⟩
  have hconst : ∀ F : K[X][X] → ℕ, (∀ π, F (Ψ π) = 𝒞            G) →
      ∑ Ψ₀ ∈ 𝒪, F Ψ₀ = m ! := fun F hF ↦ by
    have := 𝔑                                 (f := Ψ) (s := 𝒰          ) (t := 𝒪)
      (fun π _ ↦ 𝓾                       _ (𝒥               π))
    rw [𝒲               , 𝓈                , 𝒶               ] at this
    rw [this]
    refine 𝒩                rfl fun Ψ₀ h ↦ ?_
    obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    rw [hF, hfibre_card]
  have hprod : ∏ Ψ₀ ∈ 𝒪, Ψ₀ = galoisResolvent f c' := by
    apply 𝓒                        ψ hψ
    rw [𝓆                  , hΦ, ← į                                (g := Ψ) (t := 𝒪)
      (fun π _ ↦ 𝓾                       _ (𝒥               π))]
    refine 𝔓                 rfl fun Ψ₀ h ↦ ?_
    obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    rw [hΨL, hfibre_eq, Į                 fun g _ g' _ hg ↦ hσπinj π hg]
  have hcomp : ψ.comp (frX : K[X] →+* K[X]) = σt.comp ψ := RingHom.ext fun x ↦ (hσtψ x).symm
  have hTC : ∀ π₀ τ, 𝓠                (t π₀) (twistedComp (fr : K →+* K) (Ψ π₀)
      (resolventPerm f c' τ) (resolventDisc f c')) =
      ψ (resolventDisc f c') ^ (Ψ π₀).natDegree *
        (((Ψ π₀).map ψ).map σt).eval (t (π₀ * τ)) := by
    intro π₀ τ
    have hR : 𝓠                (t π₀) (resolventPerm f c' τ) =
        ψ (resolventDisc f c') * t (π₀ * τ) := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (galoisResolvent_spec f c' ψ b hb).2.2 τ π₀
    have hmap : ((Ψ π₀).map ψ).map σt = ((Ψ π₀).map (frX : K[X] →+* K[X])).map ψ := by
      rw [𝒵                 , 𝒵                 , hcomp]
    have hdeg : (((Ψ π₀).map (frX : K[X] →+* K[X])).map ψ).natDegree < (Ψ π₀).natDegree + 1 :=
      𝓖                 (natDegree_map_le.trans natDegree_map_le)
    rw [hmap, eval_eq_sum_range' hdeg, twistedComp]
    simp only [map_sum, map_mul, aeval_C, map_pow, hR]
    conv_rhs => rw [𝓉             ]
    apply 𝒩                rfl
    intro k hk
    have hk' : k ≤ (Ψ π₀).natDegree := Nat.le_of_lt_succ (𝓢.mp                hk)
    rw [coeff_map, coeff_map]
    have : ((Ψ π₀).coeff k).map (fr : K →+* K) = frX ((Ψ π₀).coeff k) := rfl
    rw [show algebraMap K[X] L = ψ from rfl, this, mul_pow,
      show ψ (resolventDisc f c') ^ (Ψ π₀).natDegree =
          ψ (resolventDisc f c') ^ ((Ψ π₀).natDegree - k) * ψ (resolventDisc f c') ^ k by
        rw [← pow_add, 𝓪                  hk']]
    simp only [RingEquiv.coe_toRingHom]
    ring
  have hT : ∀ π₀, (𝒰.filter           fun τ : Equiv.Perm (Fin m) ↦
      Ψ π₀ ∣ twistedComp (fr : K →+* K) (Ψ π₀) (resolventPerm f c' τ) (resolventDisc f c')) =
      𝒰.image           fun g : G ↦ π₀⁻¹ * (πσ * (σ g * π₀)) := by
    intro π₀
    ext τ
    simp only [𝒢                , 𝒥              , true_and, 𝓅               ]
    rw [← minpoly.isIntegrallyClosed_dvd_iff (hint π₀), hTC]
    refine Iff.trans (mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hΔψ))) ?_
    rw [hΨL, 𝓆                  , eval_prod]
    simp only [𝓯                 , map_X, map_C, eval_sub, eval_X, eval_C, hσtt]
    rw [𝓨                      ]
    simp only [𝒥              , true_and, sub_eq_zero]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      rw [← htinj hg]; group
    · rintro ⟨g, rfl⟩
      refine ⟨g, congrArg t ?_⟩
      group
  have hTinj : ∀ π₀, 𝒦                  fun g : G ↦ π₀⁻¹ * (πσ * (σ g * π₀)) := by
    intro π₀ g g' h
    simp only [mul_left_cancel_iff, mul_right_cancel_iff] at h
    exact hσinj h
  refine ⟨𝒪, fun Ψ₀ h ↦ ?_, hprod, ?_, ?_⟩
  · obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    exact ⟨hΨmon π, hΨirr π⟩
  · refine hconst _ fun π ↦ ?_
    rw [hT, 𝒷                              _ (hTinj π), 𝒲               ]
  · refine hconst _ fun π ↦ ?_
    rw [hT, 𝕞                fun g _ g' _ hg ↦ hTinj π hg, ← sum_card_fixed_mul hm0 σ htrans πσ]
    refine 𝒩                rfl fun g _ ↦ ?_
    simpa only [mul_assoc] using card_fixed_conj (πσ * σ g) π

end Polynomial

end CurveSource05

-- Source: StacksFrontier/RingTheory/Polynomial/GaloisResolventPoints.lean
section CurveSource06
/-!
# Points of the factors of the Galois resolvent

Auxiliary facts for counting points on the factors of the Galois resolvent of a plane curve over
a finite field.

## Main results

* `FiniteField.exists_algebraMap_eq_of_pow_card_eq`: an element fixed by the `q`-power map lies
  in the image of the field with `q` elements.
* `Polynomial.Bivariate.WeightedDegreeLE.of_dvd`: a divisor of a nonzero polynomial of total
  degree at most `T` has total degree at most `T`.
* `Polynomial.Bivariate.existsUnique_factor_root`: over a point where the resolvent splits into
  distinct linear factors, each root lies on exactly one factor, and is a simple point of it.
* `Polynomial.evalEval_twistedComp`: the twisted composite at a point.
* `Polynomial.Bivariate.weightedDegreeLE_zero_twistedComp`, `Polynomial.natDegree_twistedComp_le`:
  degree bounds for the twisted composite.
-/


open Polynomial Finset
open scoped Polynomial.Bivariate

/-- **Fixed points of the Frobenius are rational.** In an extension `L` of a finite field `F`
with `q` elements, an element `x` with `x ^ q = x` lies in the image of `F`. -/
theorem FiniteField.exists_algebraMap_eq_of_pow_card_eq {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {x : L} (hx : x ^ 𝒞            F = x) :
    ∃ a : F, algebraMap F L a = x := by
  classical
  by_contra hne
  push Not at hne
  set q := 𝒞            F
  have hq : 1 < q := ĕ                  
  set p : L[X] := X ^ q - X
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  set S := 𝒰.image           (algebraMap F L)
  have hS : S.card = q := by
    rw [𝒷                              _ (algebraMap F L).injective, 𝒲               ]
  have hsub : insert x S ⊆ p.roots.toFinset := by
    intro y hy
    rw [𝒸                    , mem_roots hp0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases 𝔔.mp                 hy with rfl | hy
    · exact hx
    · obtain ⟨a, -, rfl⟩ := 𝓅.mp                hy
      rw [← map_pow, FiniteField.pow_card]
  have hcard := 𝕓                   hsub
  rw [ň                            (fun h => by
    obtain ⟨a, -, ha⟩ := 𝓅.mp                h; exact hne a ha), hS] at hcard
  have := (𝓑                         _).trans (card_roots' p)
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow] at this
  omega

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- If `g` has weighted degree at most `T` for the weights `1` on `X` and `1` on `Y`, then the
total degree of `equivMvPolynomial R g` is at most `T`. -/
theorem totalDegree_equivMvPolynomial_le_of_weightedDegreeLE {g : R[X][Y]} {T : ℕ}
    (hg : WeightedDegreeLE 1 T g) : (equivMvPolynomial R g).totalDegree ≤ T := by
  rw [𝓳                       ]
  refine 𝔬             fun s hs => ?_
  have hs' : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  have hcoeff := 𝔏.mp                            hs
  rw [hs', coeff_equivMvPolynomial] at hcoeff
  have hj : g.coeff (s 1) ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  have hi : s 0 ≤ (g.coeff (s 1)).natDegree := le_natDegree_of_ne_zero hcoeff
  have := hg (s 1) hj
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  omega

/-- A polynomial `g` has weighted degree, for the weights `1` on `X` and `1` on `Y`, at most the
total degree of `equivMvPolynomial R g`. -/
theorem weightedDegreeLE_one_totalDegree (g : R[X][Y]) :
    WeightedDegreeLE 1 (equivMvPolynomial R g).totalDegree g := fun j hj => by
  simpa using natDegree_coeff_add_le_totalDegree g j hj

/-- A divisor of a nonzero polynomial of total degree at most `T` has total degree at most
`T`. -/
theorem WeightedDegreeLE.of_dvd {K : Type*} [Field K] {Ψ Φ : K[X][X]} (hΦ : Φ ≠ 0) (h : Ψ ∣ Φ)
    {T : ℕ} (hT : WeightedDegreeLE 1 T Φ) : WeightedDegreeLE 1 T Ψ := by
  obtain ⟨Q, rfl⟩ := h
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hΦ
  have hΨ : Ψ ≠ 0 := left_ne_zero_of_mul hΦ
  have htot := totalDegree_equivMvPolynomial_le_of_weightedDegreeLE hT
  have hne : ∀ g : K[X][X], g ≠ 0 → equivMvPolynomial K g ≠ 0 := fun g hg => by
    rwa [ne_eq, map_eq_zero_iff _ (equivMvPolynomial K).injective]
  rw [map_mul, 𝕮                                        (hne _ hΨ) (hne _ hQ)] at htot
  exact (weightedDegreeLE_one_totalDegree Ψ).mono (by omega)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

/-- **Each root lies on exactly one factor, simply.** If `∏_{Ψ ∈ 𝒪} Ψ = Φ` and the fibre of `Φ`
over `a` splits into distinct linear factors `X - t i`, then each `t i` is a root of exactly one
`Ψ(a, ·)`, and a simple one. -/
theorem existsUnique_factor_root {K : Type*} [Field K] {𝒪 : Finset K[X][X]} {Φ : K[X][X]}
    (hΦ : ∏ Ψ ∈ 𝒪, Ψ = Φ) {a : K} {ι : Type*} [Fintype ι] {t : ι → K}
    (ht : 𝒦                  t) (hspl : Φ.map (evalRingHom a) = ∏ i, (X - C (t i))) (i : ι) :
    (∃! Ψ, Ψ ∈ 𝒪 ∧ Ψ.evalEval a (t i) = 0) ∧
      ∀ Ψ ∈ 𝒪, Ψ.evalEval a (t i) = 0 → (derivative Ψ).evalEval a (t i) ≠ 0 := by
  classical
  set P : K[X][X] → K[X] := fun Ψ => Ψ.map (evalRingHom a)
  have hprod : ∏ Ψ ∈ 𝒪, P Ψ = ∏ j, (X - C (t j)) := by
    rw [← hspl, ← hΦ, 𝓆                  ]
  have hne : ∏ j, (X - C (t j)) ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero
  have hPne : ∀ Ψ ∈ 𝒪, P Ψ ≠ 0 := fun Ψ hΨ h =>
    hne (hprod ▸ 𝒿                   hΨ h)
  -- multiplicities add up to one
  have hmult_prod : ∀ (s : Finset K[X][X]), s ⊆ 𝒪 →
      (∏ Ψ ∈ s, P Ψ).rootMultiplicity (t i) = ∑ Ψ ∈ s, (P Ψ).rootMultiplicity (t i) := by
    intro s hs
    induction s using 𝕐                   with
    | empty => simp
    | insert Ψ s hΨ ih =>
      have hs' : s ⊆ 𝒪 := (ī                    _ _).trans hs
      rw [ĭ                  hΨ, 𝕛                 hΨ, rootMultiplicity_mul, ih hs']
      exact mul_ne_zero (hPne Ψ (hs (𝔸                      _ _)))
        (𝓗.mpr                       fun Ψ' h => hPne Ψ' (hs' h))
  have hone : ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) = 1 := by
    rw [← hmult_prod 𝒪 subset_rfl, hprod, ← count_roots, 𝓛                           ,
      show (𝒰.val.map           fun j => X - C (t j)) =
        (𝒰.val.map           t).map (fun x => X - C x) by rw [𝔒               ]; rfl,
      roots_multiset_prod_X_sub_C]
    rw [ď                            (𝔩                  ht 𝒰.nodup          )
      (𝕔.mpr                ⟨i, 𝒥               _, rfl⟩)]
  have hroot : ∀ Ψ, Ψ.evalEval a (t i) = 0 ↔ (P Ψ).IsRoot (t i) := fun Ψ => by
    rw [IsRoot, map_evalRingHom_eval]
  refine ⟨?_, fun Ψ hΨ h0 h1 => ?_⟩
  · obtain ⟨Ψ, hΨ, hpos⟩ : ∃ Ψ ∈ 𝒪, 0 < (P Ψ).rootMultiplicity (t i) := by
      by_contra! h
      rw [𝔎                  fun Ψ hΨ => Nat.le_zero.mp (h Ψ hΨ)] at hone
      exact zero_ne_one hone
    refine ⟨Ψ, ⟨hΨ, (hroot Ψ).mpr ((rootMultiplicity_pos (hPne Ψ hΨ)).mp hpos)⟩, ?_⟩
    rintro Ψ' ⟨hΨ', h'⟩
    by_contra hne'
    have h1 : 0 < (P Ψ').rootMultiplicity (t i) :=
      (rootMultiplicity_pos (hPne Ψ' hΨ')).mpr ((hroot Ψ').mp h')
    have : (P Ψ).rootMultiplicity (t i) + (P Ψ').rootMultiplicity (t i) ≤
        ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) := by
      rw [← Ģ               (f := fun Ψ => (P Ψ).rootMultiplicity (t i)) (Ne.symm hne')]
      exact 𝔣                           (by
        intro x hx; rcases 𝔔.mp                 hx with rfl | hx
        · exact hΨ
        · rw [𝕊.mp                    hx]; exact hΨ')
    omega
  · have hlt : 1 < (P Ψ).rootMultiplicity (t i) := by
      rw [one_lt_rootMultiplicity_iff_isRoot (hPne Ψ hΨ)]
      refine ⟨(hroot Ψ).mp h0, ?_⟩
      rw [IsRoot, show derivative (P Ψ) = (derivative Ψ).map (evalRingHom a) from
        derivative_map _ _, map_evalRingHom_eval]
      exact h1
    have := 𝓌                    (f := fun Ψ => (P Ψ).rootMultiplicity (t i))
      (fun _ _ => 𝓽           _) hΨ
    omega

end Polynomial.Bivariate

namespace Polynomial

/-- **The twisted composite at a point.** If `fr a = a` and `R(a, u) = Δ(a) fr(u)`, then the
twisted composite `Δ^{deg Ψ} Ψ^{fr}(R / Δ)` takes the value `Δ(a)^{deg Ψ} fr(Ψ(a, u))` at
`(a, u)`. -/
theorem evalEval_twistedComp {K : Type*} [Field K] (fr : K →+* K) (Ψ R : K[X][X]) (Δ : K[X])
    {a u : K} (ha : fr a = a) (hR : R.evalEval a u = Δ.eval a * fr u) :
    (twistedComp fr Ψ R Δ).evalEval a u = Δ.eval a ^ Ψ.natDegree * fr (Ψ.evalEval a u) := by
  have hcoef : ∀ k, ((Ψ.coeff k).map fr).eval a = fr ((Ψ.coeff k).eval a) := fun k => by
    rw [eval_map, eval, hom_eval₂, RingHom.comp_id, ha]
  have hΨ : Ψ.evalEval a u = ∑ k ∈ range (Ψ.natDegree + 1), (Ψ.coeff k).eval a * u ^ k := by
    rw [← map_evalRingHom_eval, eval_eq_sum_range' (𝓖                 natDegree_map_le)]
    simp [coeff_map]
  rw [twistedComp, evalEval_finsetSum, hΨ, map_sum, 𝓉             ]
  refine 𝒩                rfl fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := 𝓸.mp                         hk
  rw [evalEval_mul, evalEval_C, evalEval_pow, hR, eval_mul, eval_pow, hcoef, map_mul, map_pow,
    mul_pow, show Δ.eval a ^ Ψ.natDegree = Δ.eval a ^ (Ψ.natDegree - k) * Δ.eval a ^ k by
      rw [← pow_add, 𝓪                  hk']]
  ring

end Polynomial

namespace Polynomial.Bivariate

/-- **Coefficient degrees of the twisted composite.** If the coefficients of `Ψ` and `R` have
degree at most `DΨ` and `DR` and `Δ` has degree at most `DΔ`, then the coefficients of
`twistedComp fr Ψ R Δ` have degree at most `Ψ.natDegree * (DΔ + DR) + DΨ`. -/
theorem weightedDegreeLE_zero_twistedComp {K : Type*} [Field K] (fr : K →+* K) {Ψ R : K[X][X]}
    {Δ : K[X]} {DΨ DR DΔ : ℕ} (hΨ : WeightedDegreeLE 0 DΨ Ψ) (hR : WeightedDegreeLE 0 DR R)
    (hΔ : Δ.natDegree ≤ DΔ) :
    WeightedDegreeLE 0 (Ψ.natDegree * (DΔ + DR) + DΨ) (twistedComp fr Ψ R Δ) := by
  refine WeightedDegreeLE.sum _ fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := 𝓸.mp                         hk
  have hC : (Δ ^ (Ψ.natDegree - k) * (Ψ.coeff k).map fr).natDegree ≤
      (Ψ.natDegree - k) * DΔ + DΨ :=
    (natDegree_mul_le).trans (𝔳             
      ((natDegree_pow_le).trans (𝒳                   _ hΔ))
      (natDegree_map_le.trans (hΨ.coeff_natDegree_le k)))
  refine ((WeightedDegreeLE.C hC).mul (hR.pow k)).mono ?_
  have : (Ψ.natDegree - k) * DΔ ≤ Ψ.natDegree * DΔ := 𝒯                    _ (𝔄          _ _)
  have : k * DR ≤ Ψ.natDegree * DR := 𝒯                    _ hk'
  nlinarith

end Polynomial.Bivariate

namespace Polynomial

/-- **The `Y`-degree of the twisted composite.** The degree of `twistedComp fr Ψ R Δ` is at most
`Ψ.natDegree * R.natDegree`. -/
theorem natDegree_twistedComp_le {K : Type*} [Field K] (fr : K →+* K) (Ψ R : K[X][X])
    (Δ : K[X]) : (twistedComp fr Ψ R Δ).natDegree ≤ Ψ.natDegree * R.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := 𝓸.mp                         hk
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  exact 𝒯                    _ hk'

end Polynomial

end CurveSource06

-- Source: StacksFrontier/RingTheory/Polynomial/CurveDerivation.lean
section CurveSource07
/-!
# The derivation along a plane curve

For `Ψ ∈ R[X][Y]`, the derivation `δ_Ψ = Ψ_Y ∂_X - Ψ_X ∂_Y` of `R[X][Y]` kills `Ψ`, so it is a
derivation along the curve `Ψ = 0`. On a power-series branch `s ↦ (a + s, β(s))` of the curve it
becomes `u · d/ds`, where `u = Ψ_Y(a + s, β(s))`: this is the chain rule
`d/ds g(a + s, β(s)) = g_X(a + s, β(s)) + g_Y(a + s, β(s)) β'(s)` together with
`Ψ(a + s, β(s)) = 0`.

## Main definitions

* `Polynomial.Bivariate.derivX`: the partial derivative in the inner variable `X`.
* `Polynomial.Bivariate.curveDeriv`: the derivation `Ψ_Y ∂_X - Ψ_X ∂_Y`.
* `Polynomial.Bivariate.branchEval`: evaluation along the power-series curve `s ↦ (a + s, β)`.

## Main results

* `Polynomial.Bivariate.WeightedDegreeLE.iterate_curveDeriv`: `δ_Ψ` raises weighted degree by at
  most that of `Ψ`.
* `Polynomial.Bivariate.derivative_branchEval`: the chain rule along a branch.
* `Polynomial.Bivariate.branchEval_iterate_curveDeriv`: on a branch, `δ_Ψ^j` becomes
  `(u · d/ds)^j`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

section CommRing

variable {R : Type*} [CommRing R]

/-- The partial derivative of a bivariate polynomial with respect to the inner variable `X`. -/
noncomputable def derivX (g : R[X][Y]) : R[X][Y] :=
  ∑ j ∈ g.support, monomial j (derivative (g.coeff j))

/-- The `j`-th coefficient of `∂_X g` is the derivative of the `j`-th coefficient of `g`. -/
@[simp]
theorem coeff_derivX (g : R[X][Y]) (j : ℕ) : (derivX g).coeff j = derivative (g.coeff j) := by
  rw [derivX, finset_sum_coeff]
  simp only [coeff_monomial]
  by_cases hj : j ∈ g.support
  · rw [𝓓                    j (fun b _ hb => if_neg hb) (fun h => absurd hj h), if_pos rfl]
  · rw [𝔎                  fun b hb => if_neg fun h => hj (by rw [← h]; exact hb)]
    rw [notMem_support_iff.mp hj, derivative_zero]

/-- `∂_X` is additive. -/
theorem derivX_add (g h : R[X][Y]) : derivX (g + h) = derivX g + derivX h := by
  ext1 j; simp

/-- `∂_X` commutes with subtraction. -/
theorem derivX_sub (g h : R[X][Y]) : derivX (g - h) = derivX g - derivX h := by
  ext1 j; simp

/-- `∂_X` commutes with scalar multiplication by `R`. -/
theorem derivX_smul (c : R) (g : R[X][Y]) : derivX (c • g) = c • derivX g := by
  ext1 j; simp

/-- The Leibniz rule for `∂_X`. -/
theorem derivX_mul (g h : R[X][Y]) : derivX (g * h) = derivX g * h + g * derivX h := by
  ext1 j
  simp only [coeff_derivX, coeff_mul, coeff_add, derivative_sum, derivative_mul,
    𝓎                     ]

/-- `∂_X` of a constant `C a` in `Y` is `C a'`. -/
@[simp]
theorem derivX_C (a : R[X]) : derivX (C a : R[X][Y]) = C (derivative a) := by
  ext1 j; simp [coeff_C]; split_ifs <;> simp

/-- `∂_X` of the outer variable `Y` vanishes. -/
@[simp]
theorem derivX_X : derivX (X : R[X][Y]) = 0 := by
  ext1 j; simp [coeff_X]; split_ifs <;> simp

/-- `∂_X` as an `R`-linear map. -/
noncomputable def derivXLinear : R[X][Y] →ₗ[R] R[X][Y] where
  toFun := derivX
  map_add' := derivX_add
  map_smul' := derivX_smul

/-- The derivation `δ_Ψ = Ψ_Y ∂_X - Ψ_X ∂_Y` along the curve `Ψ = 0`, as an `R`-linear map. -/
noncomputable def curveDeriv (Ψ : R[X][Y]) : R[X][Y] →ₗ[R] R[X][Y] :=
  LinearMap.mulLeft R (derivative Ψ) ∘ₗ derivXLinear -
    LinearMap.mulLeft R (derivX Ψ) ∘ₗ (derivative : R[X][Y] →ₗ[R[X]] R[X][Y]).restrictScalars R

/-- `δ_Ψ g = Ψ_Y · ∂_X g - Ψ_X · ∂_Y g`. -/
theorem curveDeriv_apply (Ψ g : R[X][Y]) :
    curveDeriv Ψ g = derivative Ψ * derivX g - derivX Ψ * derivative g := rfl

namespace WeightedDegreeLE

variable {w n : ℕ} {g : R[X][Y]}

/-- `∂_X` does not increase the `w`-weighted degree. -/
theorem derivX (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivX g) := by
  intro j hj
  rw [coeff_derivX] at hj ⊢
  have hgj : g.coeff j ≠ 0 := fun h => by simp [h] at hj
  exact (𝓇                    (natDegree_derivative_le _) _).trans
    ((𝓇                    (𝔄          _ 1) _).trans (hg j hgj))

/-- If `Ψ` has weighted degree at most `nΨ` and `g` at most `n`, then `δ_Ψ g` has weighted
degree at most `n + nΨ`. -/
theorem curveDeriv {Ψ : R[X][Y]} {nΨ : ℕ} (hΨ : WeightedDegreeLE w nΨ Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w (n + nΨ) (curveDeriv Ψ g) := by
  rw [curveDeriv_apply, add_comm n]
  exact (hΨ.derivative.mul hg.derivX).sub (hΨ.derivX.mul hg.derivative)

/-- If `Ψ` has weighted degree at most `nΨ` and `g` at most `n`, then `δ_Ψ^j g` has weighted
degree at most `n + j * nΨ`. -/
theorem iterate_curveDeriv {Ψ : R[X][Y]} {nΨ : ℕ} (hΨ : WeightedDegreeLE w nΨ Ψ)
    (hg : WeightedDegreeLE w n g) (j : ℕ) :
    WeightedDegreeLE w (n + j * nΨ) ((Polynomial.Bivariate.curveDeriv Ψ)^[j] g) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [𝓙                           , 𝕪           , ← add_assoc]
    exact WeightedDegreeLE.curveDeriv hΨ ih

end WeightedDegreeLE

end CommRing

section Branch

variable {K : Type*} [Field K]

/-- Evaluation of a bivariate polynomial along the power-series curve `s ↦ (a + s, β)`. -/
noncomputable def branchEval (a : K) (β : PowerSeries K) : K[X][Y] →+* PowerSeries K :=
  (eval₂RingHom (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom β)

/-- `branchEval a β g` is `g`, with `a + s` substituted for `X`, evaluated at `Y = β`. -/
theorem branchEval_apply (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    branchEval a β g =
      (g.map (aeval (R := K)
        (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β := by
  rw [branchEval, coe_eval₂RingHom, eval_map]

/-- Evaluation along a branch commutes with scalar multiplication by `K`. -/
theorem branchEval_smul (a : K) (β : PowerSeries K) (c : K) (g : K[X][Y]) :
    branchEval a β (c • g) = c • branchEval a β g := by
  rw [𝓻               , map_mul, 𝓻               ]
  congr 1
  simp [branchEval, Ą                          ]

/-- The derivative of `h(a + s)` is `h'(a + s)`. -/
theorem derivative_aeval_C_add_X (a : K) (h : K[X]) :
    PowerSeries.derivative K (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K) h) =
      aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K) (derivative h) := by
  induction h using 𝓊                        with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Derivation.leibniz, smul_eq_mul,
      PowerSeries.derivative_pow, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X,
      zero_add, mul_one]
    rw [show (algebraMap K (PowerSeries K) c) = PowerSeries.C c from rfl,
      PowerSeries.derivative_C, mul_zero, add_zero, map_mul, map_natCast,
      show (algebraMap K (PowerSeries K) c) = PowerSeries.C c from rfl]
    ring

/-- **The chain rule along a branch**: the derivative of `g(a + s, β(s))` is
`g_X(a + s, β(s)) + g_Y(a + s, β(s)) β'(s)`. -/
theorem derivative_branchEval (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    PowerSeries.derivative K (branchEval a β g) =
      branchEval a β (derivX g) + branchEval a β (derivative g) * PowerSeries.derivative K β := by
  induction g using 𝖙                       with
  | C h =>
    simp [branchEval]
  | add g h hg hh =>
    rw [map_add, map_add, hg, hh, derivX_add, derivative_add, map_add, map_add]
    ring
  | monomial n h ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      derivX_mul (C h * X ^ n), derivative_mul (f := C h * X ^ n)]
    simp [branchEval]
    ring

/-- On a branch of the curve `Ψ = 0`, the derivation `δ_Ψ` becomes `Ψ_Y · d/ds`. -/
theorem branchEval_curveDeriv {Ψ : K[X][Y]} {a : K} {β : PowerSeries K}
    (hβ : branchEval a β Ψ = 0) (g : K[X][Y]) :
    branchEval a β (curveDeriv Ψ g) =
      branchEval a β (derivative Ψ) * PowerSeries.derivative K (branchEval a β g) := by
  have h0 := derivative_branchEval a β Ψ
  rw [hβ, map_zero] at h0
  rw [curveDeriv_apply, map_sub, map_mul, map_mul, derivative_branchEval,
    eq_neg_of_add_eq_zero_left h0.symm]
  ring

/-- On a branch of the curve `Ψ = 0`, the iterates of `δ_Ψ` become the iterates of
`u · d/ds`, with `u = Ψ_Y` along the branch. -/
theorem branchEval_iterate_curveDeriv {Ψ : K[X][Y]} {a : K} {β : PowerSeries K}
    (hβ : branchEval a β Ψ = 0) (g : K[X][Y]) (j : ℕ) :
    branchEval a β ((curveDeriv Ψ)^[j] g) =
      (fun G => branchEval a β (derivative Ψ) * PowerSeries.derivative K G)^[j]
        (branchEval a β g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [𝓙                           , 𝓙                           , branchEval_curveDeriv hβ, ih]

end Branch

end Polynomial.Bivariate

end CurveSource07

-- Source: StacksFrontier/RingTheory/Polynomial/PowerSeriesBranch.lean
section CurveSource08
/-!
# Power series branches of a plane curve and the multiplicity zero count

Let `Ψ ∈ K[X][Y]` be monic in `Y`. At a point `(a, b)` of the curve `Ψ = 0` where `∂Ψ/∂Y` does not
vanish, Hensel's lemma in `K⟦s⟧` gives a branch: a power series `β(s)` with `β(0) = b` and
`Ψ(a + s, β(s)) = 0`. The order of vanishing of a second polynomial `g` along such branches is
controlled by the resultant: summed over finitely many branches through distinct points, the
orders of `g(a + s, β(s))` are at most the `X`-degree of `Res_Y(Ψ, g)`.

## Main results

* `Polynomial.exists_powerSeries_root_of_simple_root`: the branch through a simple point.
* `Polynomial.order_aeval_C_add_X`: the order of `r(a + s)` is the multiplicity of the root `a`.
* `Polynomial.sum_order_le_rootMultiplicity_resultant`: the branches over one value of `X`.
* `Polynomial.sum_order_le_natDegree_resultant`: the multiplicity zero count.
-/


open Polynomial


namespace Polynomial

variable {K : Type*} [Field K]

/-- The constant coefficient of `r(a + s)` is `r(a)`, as an equality of ring homomorphisms. -/
private theorem constantCoeff_comp_aeval_C_add_X (a : K) :
    PowerSeries.constantCoeff.comp
      (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom =
      evalRingHom a := by
  ext <;> simp

/-- The constant coefficient of `Ψ(a + s, β(s))` is `Ψ(a, β(0))`. -/
theorem constantCoeff_eval_map_aeval_C_add_X (Ψ : K[X][X]) (a : K) (β : PowerSeries K) :
    PowerSeries.constantCoeff
        ((Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β) =
      Ψ.evalEval a (PowerSeries.constantCoeff β) := by
  rw [eval_map, hom_eval₂, constantCoeff_comp_aeval_C_add_X, eval₂_evalRingHom]

/-- **Hensel's lemma along a branch.** If `b` is a simple root of `Ψ(a, Y)` for `Ψ ∈ K[X][Y]`
monic in `Y`, then there is a power series `β(s)` with `β(0) = b` and `Ψ(a + s, β(s)) = 0`. -/
theorem exists_powerSeries_root_of_simple_root {Ψ : K[X][X]} (hΨ : Ψ.Monic) {a b : K}
    (h0 : Ψ.evalEval a b = 0) (h1 : (derivative Ψ).evalEval a b ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = b ∧
      (Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β = 0 := by
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  have hmon : (Ψ.map φ).Monic := hΨ.map φ
  have hc : ∀ f : K[X][X], PowerSeries.constantCoeff ((f.map φ).eval (PowerSeries.C b)) =
      f.evalEval a b := fun f => by
    rw [constantCoeff_eval_map_aeval_C_add_X]; simp
  have hmem : (Ψ.map φ).eval (PowerSeries.C b) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hc, h0]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((Ψ.map φ).derivative.eval (PowerSeries.C b))) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, hc]
    exact h1.isUnit
  obtain ⟨β, hβ, hβb⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Ψ.map φ) hmon (PowerSeries.C b) hmem hunit
  refine ⟨β, ?_, hβ⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hβb

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The order at `s = 0` of `r(a + s)` is the multiplicity of `a` as a root of `r`. -/
theorem order_aeval_C_add_X {r : K[X]} (hr : r ≠ 0) (a : K) :
    (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K) r).order =
      r.rootMultiplicity a := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  have hq0 : q.eval a ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, PowerSeries.order_mul, map_sub, aeval_X, aeval_C,
    show (PowerSeries.C a + PowerSeries.X : PowerSeries K) -
      algebraMap K (PowerSeries K) a = PowerSeries.X by simp,
    PowerSeries.order_X_pow, PowerSeries.order_zero_of_unit, add_zero]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K) q) = q.eval a :=
    RingHom.congr_fun (constantCoeff_comp_aeval_C_add_X a) q
  rw [h]; exact hq0.isUnit

/-- The multiplicities of finitely many roots of a nonzero polynomial add up to at most its
degree. -/
theorem sum_rootMultiplicity_le_natDegree {p : K[X]} (hp : p ≠ 0) (A : Finset K) :
    ∑ a ∈ A, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ A, p.rootMultiplicity a = ∑ a ∈ A, p.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ A ∪ p.roots.toFinset, p.roots.count a :=
        𝔣                           Ī                       
    _ = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
        refine (𝕚                 ĩ                         fun a _ ha => ?_).symm
        exact Ď.mpr                      (by simpa using ha)
    _ = đ             p.roots := ċ                              _
    _ ≤ p.natDegree := card_roots' p

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- **The branches over one point.** Fix `a`. If the power series `β t` for `t ∈ T` are pairwise
distinct roots of `Ψ(a + s, Y)`, then the orders of `g(a + s, β t)` add up to at most the
multiplicity of `a` as a root of `Res_Y(Ψ, g)`. -/
theorem sum_order_le_rootMultiplicity_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (hres : resultant Ψ g ≠ 0) (a : K) (T : Finset (PowerSeries K))
    (hT : ∀ t ∈ T,
      (Ψ.map (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t
        = 0) :
    ∑ t ∈ T, ((g.map (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order ≤
        ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
  classical
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  set Ψa := Ψ.map φ
  set ga := g.map φ
  have hΨa : Ψa.Monic := hΨ.map φ
  have hΨa0 : Ψa ≠ 0 := hΨa.ne_zero
  have hle : T.val ≤ Ψa.roots :=
    (𝔮                      T.nodup).mpr fun t ht =>
      (mem_roots hΨa0).mpr (hT t (Ķ.mpr              ht))
  obtain ⟨H, hH⟩ := (𝔃                                      hΨa0 T.val).mpr hle
  set Pr : (PowerSeries K)[X] := ∏ t ∈ T, (X - C t)
  have hPr : (T.val.map fun t => X - C t).prod = Pr := rfl
  rw [hPr] at hH
  have hPrm : Pr.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hHm : H.Monic := hPrm.of_mul_monic_left (hH ▸ hΨa)
  have hdeg : Ψ.natDegree = Pr.natDegree + H.natDegree := by
    rw [← hΨ.natDegree_map φ, ← hPrm.natDegree_mul hHm, ← hH]
  have hga : ga.natDegree ≤ g.natDegree := natDegree_map_le
  have hφres : φ (resultant Ψ g) =
      (∏ t ∈ T, ga.eval t) * resultant H ga H.natDegree g.natDegree := by
    rw [resultant, ← resultant, ← resultant_map_map, hdeg]
    show Ψa.resultant ga _ _ = _
    rw [hH, resultant_mul_left _ _ _ _ hga,
      resultant_prod_left _ _ _ _ (by simp [leadingCoeff_X_sub_C]) hga]
    congr 1
    refine 𝔓                 rfl fun t _ => ?_
    rw [natDegree_X_sub_C, ← pow_one (X - C t), resultant_X_sub_C_pow_left _ _ _ _ hga, pow_one]
  have hord := order_aeval_C_add_X hres a
  rw [← hord]
  show _ ≤ (φ (resultant Ψ g)).order
  rw [hφres, PowerSeries.order_mul, PowerSeries.order_prod]
  exact le_self_add

/-- **The multiplicity zero count.** Let `Ψ ∈ K[X][Y]` be monic in `Y`, and let `S` be a finite set
of points `P = (P.1, P.2)` together with power series branches `β P` through them, i.e. roots of
`Ψ(P.1 + s, Y)` with `β P (0) = P.2`. Then the orders of vanishing of `g(P.1 + s, β P(s))` add up
to at most the `X`-degree of the resultant `Res_Y(Ψ, g)`, provided it is nonzero. -/
theorem sum_order_le_natDegree_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (S : Finset (K × K)) (β : K × K → PowerSeries K)
    (hβ : ∀ P ∈ S, PowerSeries.constantCoeff (β P) = P.2 ∧
      (Ψ.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P) = 0)
    (hres : resultant Ψ g ≠ 0) :
    ∑ P ∈ S, ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
      (β P)).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  classical
  set A := S.image Prod.fst
  rw [← ĥ                               (g := Prod.fst) (t := A)
    (fun P hP => 𝓾                       _ hP)]
  calc ∑ a ∈ A, ∑ P ∈ S with P.1 = a,
        ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
          (β P)).order
      ≤ ∑ a ∈ A, ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
        refine 𝓀                 fun a _ => ?_
        have hinj : Set.InjOn β (S.filter fun P => P.1 = a) := by
          intro P hP P' hP' h
          simp only [ł                , 𝔡               ] at hP hP'
          have h2 : P.2 = P'.2 := by rw [← (hβ P hP.1).1, ← (hβ P' hP'.1).1, h]
          exact Prod.ext (hP.2.trans hP'.2.symm) h2
        rw [𝒩                rfl (g := fun P => ((g.map (aeval (R := K)
          (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P)).order)
          (fun P hP => by rw [(𝒢.mp                 hP).2]),
          ← 𝕞                (f := fun t => ((g.map (aeval (R := K)
            (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order) hinj]
        refine sum_order_le_rootMultiplicity_resultant hΨ hres a _ fun t ht => ?_
        obtain ⟨P, hP, rfl⟩ := 𝓅.mp                ht
        obtain ⟨hPS, rfl⟩ := 𝒢.mp                 hP
        exact (hβ P hPS).2
    _ = ((∑ a ∈ A, (resultant Ψ g).rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
        exact_mod_cast sum_rootMultiplicity_le_natDegree hres A

end Polynomial

end CurveSource08

-- Source: StacksFrontier/RingTheory/Polynomial/ResultantWeightedDegree.lean
section CurveSource09
/-!
# A weighted degree bound for the resultant

For `Ψ, g ∈ R[X][Y]`, give `Y` the weight `w`. If every monomial of `Ψ` has weighted degree at most
`w · deg_Y Ψ` and every monomial of `g` has weighted degree at most `n`, then the resultant
`Res_Y(Ψ, g) ∈ R[X]` has degree at most `deg_Y Ψ · n`. The proof bounds the degree of each entry of
the Sylvester matrix by a row weight plus a column weight, and the determinant by their sums.

## Main results

* `Polynomial.natDegree_det_le_of_natDegree_le_add`: if the entries of a matrix of polynomials
  satisfy `deg M i j ≤ a i + b j`, the determinant has degree at most `∑ a + ∑ b`.
* `Polynomial.natDegree_resultant_le_of_weightedDegree_le`: the weighted degree bound.
-/


open Polynomial


namespace Polynomial

/-- If every nonzero entry `M i j` of a square matrix of polynomials has degree at most
`a i + b j`, then the determinant has degree at most `∑ i, a i + ∑ j, b j`. -/
theorem natDegree_det_le_of_natDegree_le_add {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R[X]) (a b : ι → ℤ)
    (hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) ≤ a i + b j) :
    M.det.natDegree ≤ (∑ i, a i + ∑ j, b j).toNat := by
  rw [𝕝               ]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases h0 : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := h0
    have h : ∏ i, M (σ i) i = 0 := 𝒿                   (𝒥               i) hi
    rw [h, natDegree_zero]
    exact 𝓽           _
  push Not at h0
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : ((∑ i, (M (σ i) i).natDegree : ℕ) : ℤ) ≤ ∑ i, a i + ∑ j, b j := by
    push_cast
    calc ∑ i, ((M (σ i) i).natDegree : ℤ) ≤ ∑ i, (a (σ i) + b i) :=
          𝓀                 fun i _ => hM _ _ (h0 i)
      _ = ∑ i, a i + ∑ j, b j := by
          rw [𝓎                     , Equiv.sum_comp σ a]
  omega

end Polynomial

namespace Polynomial

/-- **Weighted degree bound for the resultant.** Let `Ψ, g ∈ R[X][Y]`. If the coefficient of `Yⁱ`
in `Ψ` has `X`-degree at most `w (deg_Y Ψ - i)` and that of `Yʲ` in `g` has `X`-degree at most
`n - w j`, then `Res_Y(Ψ, g)` has `X`-degree at most `deg_Y Ψ * n`. -/
theorem natDegree_resultant_le_of_weightedDegree_le {R : Type*} [CommRing R] {Ψ g : R[X][X]}
    (hΨ : Ψ.Monic) {w n : ℕ}
    (hΨw : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree)
    (hgw : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n) :
    (resultant Ψ g).natDegree ≤ Ψ.natDegree * n := by
  classical
  set m := Ψ.natDegree
  set k := g.natDegree
  let a : Fin (m + k) → ℤ := fun i => -((w : ℤ) * (i : ℕ))
  let b : Fin (m + k) → ℤ := fun j => j.addCases (fun j₁ => (n : ℤ) + w * (j₁ : ℕ))
    (fun j₁ => (w : ℤ) * m + w * (j₁ : ℕ))
  have hbound := natDegree_det_le_of_natDegree_le_add (sylvester Ψ g m k) a b ?_
  · refine hbound.trans (le_of_eq ?_)
    have hsum : ∑ i, a i + ∑ j, b j = ((m * n : ℕ) : ℤ) := by
      simp [a, b, Fin.sum_univ_add, 𝓎                     , ← 𝓉             ]
      ring
    rw [hsum]; exact Int.toNat_natCast _
  · have key : ∀ (p : R[X][X]) (c d : ℕ), (∀ j, p.coeff j ≠ 0 → (p.coeff j).natDegree + w * j ≤ c) →
        ∀ i j : ℕ, (if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0) ≠ 0 →
          ((if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0).natDegree : ℤ) ≤
            -(w * i) + (c + w * j) := by
      intro p c d hp i j hij
      split_ifs at hij ⊢ with hi
      · have h' := hp _ hij
        zify [hi.1] at h'
        linarith
      · exact absurd rfl hij
    intro i j hij
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, 𝔜              , Fin.addCases_left, b, a] at hij ⊢
      exact key g n k hgw _ _ hij
    | right j₁ =>
      simp only [sylvester, 𝔜              , Fin.addCases_right, b, a] at hij ⊢
      exact key Ψ (w * m) m hΨw _ _ hij

end Polynomial

end CurveSource09

-- Source: StacksFrontier/RingTheory/PowerSeries/OrderOfDerivative.lean
section CurveSource10
/-!
# Vanishing order from iterated derivatives

Let `K` be a field and `u ∈ K⟦X⟧` a power series with nonzero constant term. Write
`D F = u · F'` for the twisted derivative. If `k` is such that `1, …, k - 1` are nonzero in `K`
(for instance `k ≤ p` in characteristic `p`), and the constant terms of `F, D F, …, D^{k-1} F` all
vanish, then `F` has order at least `k`. This is the form in which Stepanov's method uses
derivatives along a plane curve: at a smooth point the derivation `Ψ_Y ∂_X - Ψ_X ∂_Y` becomes
`u · d/ds` on the branch, with `u` the value of `Ψ_Y` there.

## Main results

* `PowerSeries.order_mul_derivative_eq`: `D` lowers an order `t + 1` to `t` when `t + 1 ≠ 0`.
* `PowerSeries.nat_le_order_of_constantCoeff_iterate_eq_zero`: the vanishing criterion.
-/


namespace PowerSeries

variable {K : Type*} [Field K]

/-- If `F` has order `t + 1` and `t + 1 ≠ 0` in `K`, then `u * F'` has order `t` for any `u`
with nonzero constant term. -/
theorem order_mul_derivative_eq {u F : K⟦X⟧} (hu : constantCoeff u ≠ 0) {t : ℕ}
    (hF : F.order = (t + 1 : ℕ)) (ht : ((t + 1 : ℕ) : K) ≠ 0) :
    (u * d⁄dX K F).order = t := by
  have hu0 : u.order = 0 := by
    by_contra h
    exact hu (order_ne_zero_iff_constCoeff_eq_zero.mp h)
  rw [order_mul, hu0, zero_add, order_eq_nat]
  obtain ⟨h1, h2⟩ := order_eq_nat.mp hF
  refine ⟨?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    exact mul_ne_zero h1 (by exact_mod_cast ht)
  · rw [coeff_derivative, h2 (i + 1) (by omega), zero_mul]

/-- **Vanishing order from iterated twisted derivatives.** Let `u` have nonzero constant term and
let `D F = u * F'`. If `1, …, k - 1` are nonzero in `K` and the constant terms of
`F, D F, …, D^{k-1} F` vanish, then `F` has order at least `k`. -/
theorem nat_le_order_of_constantCoeff_iterate_eq_zero {u : K⟦X⟧} (hu : constantCoeff u ≠ 0)
    (F : K⟦X⟧) {k : ℕ} (hk : ∀ t : ℕ, 0 < t → t < k → (t : K) ≠ 0)
    (h : ∀ j < k, constantCoeff ((fun G => u * d⁄dX K G)^[j] F) = 0) :
    (k : ℕ∞) ≤ F.order := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ : ∃ r : ℕ, F.order = r := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt) |>.imp
    fun _ h => h.symm
  have hrk : r < k := by exact_mod_cast hr ▸ hlt
  have key : ∀ i ≤ r, ((fun G => u * d⁄dX K G)^[i] F).order = (r - i : ℕ) := by
    intro i hi
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      rw [𝓙                           ]
      have h' := ih (by omega)
      rw [show r - i = (r - (i + 1)) + 1 by omega] at h'
      exact order_mul_derivative_eq hu h' (hk _ (by omega) (by omega))
  have h0 := key r le_rfl
  rw [Nat.sub_self, 𝕧            ] at h0
  exact (order_ne_zero_iff_constCoeff_eq_zero.mpr (h r hrk)) h0

end PowerSeries

end CurveSource10

-- Source: StacksFrontier/RingTheory/PowerSeries/FrobeniusIndependence.lean
section CurveSource11
/-!
# Independence of Frobenius powers over a space of small vanishing order

Let `K` be a perfect field of characteristic `p`, let `σ = p ^ a`, and let `U ⊆ K⟦X⟧` be a
finite-dimensional subspace all of whose nonzero elements have order `< σ`. If
`y₁, …, yₙ ∈ K⟦X⟧` are linearly independent over `K`, then

  `u₁ y₁ ^ σ + ⋯ + uₙ yₙ ^ σ = 0` with `uᵢ ∈ U` forces `u₁ = ⋯ = uₙ = 0`.

This is the independence lemma at the heart of Bombieri's version of Stepanov's method: choosing
a basis of `U` with distinct orders, the terms of the sum have orders in distinct residue classes
modulo `σ`, so they cannot cancel. We prove it by induction on `dim U`, splitting off an element
of minimal order and keeping track of the residue modulo `σ` of the order of a nonzero sum.

## Main results

* `PowerSeries.eq_zero_of_sum_mul_pow_eq_zero`: the independence lemma.
-/


namespace PowerSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

private lemma eq_of_add_mul_eq {σ o₁ o₂ t₁ t₂ : ℕ} (h₁ : o₁ < σ) (h₂ : o₂ < σ)
    (h : o₁ + σ * t₁ = o₂ + σ * t₂) : o₁ = o₂ := by
  have := congrArg (· % σ) h
  simpa [Nat.add_mul_mod_self_left, 𝕡                h₁, 𝕡                h₂] using this

private lemma aux (a : ℕ) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧} (hy : LinearIndependent K y) :
    ∀ (n : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U], Module.finrank K U = n →
      (∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) →
      ∀ u : ι → K⟦X⟧, (∀ i, u i ∈ U) →
        ((∑ i, u i * y i ^ p ^ a = 0) → ∀ i, u i = 0) ∧
        (∑ i, u i * y i ^ p ^ a ≠ 0 → ∃ v ∈ U, v ≠ 0 ∧
          ∃ N : ℕ, (∑ i, u i * y i ^ p ^ a).order = (v.order.toNat + p ^ a * N : ℕ)) := by
  intro n
  induction n using 𝕃                       with
  | _ n ih =>
  intro U _ hn hU u hu
  set σ := p ^ a
  by_cases hbot : U = ⊥
  · have h0 : ∀ i, u i = 0 := fun i => by simpa [hbot] using hu i
    simp [h0]
  -- an element `e` of `U` of minimal order `o₀`
  have hex : ∃ o : ℕ, ∃ u ∈ U, u ≠ 0 ∧ u.order = o := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨v.order.toNat, v, hv, hv0, (ENat.coe_toNat (order_eq_top.not.mpr hv0)).symm⟩
  classical
  set o₀ := Nat.find hex
  obtain ⟨e, he, he0, heo⟩ := Nat.find_spec hex
  have hmin : ∀ v ∈ U, v ≠ 0 → (o₀ : ℕ∞) ≤ v.order := by
    intro v hv hv0
    have hfin : v.order ≠ ⊤ := order_eq_top.not.mpr hv0
    rw [← ENat.coe_toNat hfin]
    exact_mod_cast Nat.find_min' hex ⟨v, hv, hv0, (ENat.coe_toNat hfin).symm⟩
  have hγ : coeff o₀ e ≠ 0 := by
    have := coeff_order he0
    rwa [heo, ENat.toNat_coe] at this
  -- the subspace `U'` of elements of `U` whose coefficient of index `o₀` vanishes
  set U' : Submodule K K⟦X⟧ := U ⊓ LinearMap.ker (coeff o₀)
  have hU'le : U' ≤ U := inf_le_left
  have hU'lt : U' < U := lt_of_le_of_ne hU'le fun h => by
    have : e ∈ U' := h ▸ he
    exact hγ (LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2)
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hU'le
  have hrank : Module.finrank K U' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hU'lt
  have hU' : ∀ v ∈ U', v ≠ 0 → v.order < (σ : ℕ) := fun v hv hv0 => hU v (hU'le hv) hv0
  have hU'o : ∀ v ∈ U', v ≠ 0 → (o₀ : ℕ∞) < v.order := by
    intro v hv hv0
    refine lt_of_le_of_ne (hmin v (hU'le hv) hv0) fun h => ?_
    have hc := coeff_order hv0
    rw [← h, ENat.toNat_coe] at hc
    exact hc (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2)
  -- decompose `u i = c i • e + u' i`
  set c : ι → K := fun i => coeff o₀ (u i) / coeff o₀ e
  set u' : ι → K⟦X⟧ := fun i => u i - c i • e
  have hu' : ∀ i, u' i ∈ U' := by
    intro i
    refine Submodule.mem_inf.mpr ⟨U.sub_mem (hu i) (U.smul_mem _ he), ?_⟩
    simp [u', c, LinearMap.mem_ker, div_mul_cancel₀ _ hγ]
  obtain ⟨ih1, ih2⟩ := ih _ hrank U' rfl hU' u' hu'
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦X⟧).injective p
  set fr := iterateFrobeniusEquiv K p a
  set z : K⟦X⟧ := ∑ i, fr.symm (c i) • y i
  have hzpow : z ^ σ = ∑ i, c i • y i ^ σ := by
    rw [sum_pow_char_pow]
    refine 𝒩                rfl fun i _ => ?_
    rw [smul_pow]
    congr 1
    have := fr.apply_symm_apply (c i)
    rwa [iterateFrobeniusEquiv_def] at this
  have hsplit : ∑ i, u i * y i ^ σ = e * z ^ σ + ∑ i, u' i * y i ^ σ := by
    rw [hzpow, 𝓉             , ← 𝓎                     ]
    refine 𝒩                rfl fun i _ => ?_
    simp only [u', sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  by_cases hz : z = 0
  · -- all `c i` vanish, so `u = u'`
    have hc0 : ∀ i, c i = 0 := by
      intro i
      have := (𝔙.mp                             hy) (fun i => fr.symm (c i)) hz i
      simpa using this
    have huu : ∀ i, u' i = u i := fun i => by simp [u', hc0 i]
    simp only [huu] at ih1 ih2
    refine ⟨ih1, fun hne => ?_⟩
    obtain ⟨v, hv, hv0, N, hN⟩ := ih2 hne
    exact ⟨v, hU'le hv, hv0, N, hN⟩
  · -- the term `e * z ^ σ` has order `o₀ + σ * ord z`
    have hzfin : z.order ≠ ⊤ := order_eq_top.not.mpr hz
    set t := z.order.toNat
    have hA : (e * z ^ σ).order = (o₀ + σ * t : ℕ) := by
      rw [order_mul, order_pow, heo, ← ENat.coe_toNat hzfin, nsmul_eq_mul]
      push_cast; ring
    have key : ∃ v ∈ U, v ≠ 0 ∧ ∃ N : ℕ,
        (∑ i, u i * y i ^ σ).order = (v.order.toNat + σ * N : ℕ) := by
      rw [hsplit]
      have heord : e.order.toNat = o₀ := by rw [heo, ENat.toNat_coe]
      by_cases hB : ∑ i, u' i * y i ^ σ = 0
      · exact ⟨e, he, he0, t, by rw [hB, add_zero, hA, heord]⟩
      · obtain ⟨v, hv, hv0, N, hN⟩ := ih2 hB
        have hvfin : v.order ≠ ⊤ := order_eq_top.not.mpr hv0
        have hvlt : v.order.toNat < σ := by
          have := hU' v hv hv0
          rw [← ENat.coe_toNat hvfin] at this
          exact_mod_cast this
        have hvgt : o₀ < v.order.toNat := by
          have := hU'o v hv hv0
          rw [← ENat.coe_toNat hvfin] at this
          exact_mod_cast this
        have ho₀σ : o₀ < σ := hvgt.trans hvlt
        have hne : (e * z ^ σ).order ≠ (∑ i, u' i * y i ^ σ).order := by
          rw [hA, hN]
          intro h
          have := eq_of_add_mul_eq ho₀σ hvlt (by exact_mod_cast h)
          omega
        rw [order_add_of_order_ne _ _ hne]
        rcases le_total (e * z ^ σ).order (∑ i, u' i * y i ^ σ).order with hle | hle
        · exact ⟨e, he, he0, t, by rw [min_eq_left hle, hA, heord]⟩
        · exact ⟨v, hU'le hv, hv0, N, by rw [min_eq_right hle, hN]⟩
    refine ⟨fun h0 => ?_, fun _ => key⟩
    obtain ⟨v, -, -, N, hN⟩ := key
    rw [h0, order_zero] at hN
    exact absurd hN (ENat.top_ne_coe _)

/-- **Independence of Frobenius powers.** Let `K` be a perfect field of characteristic `p`, let
`U ⊆ K⟦X⟧` be a finite-dimensional subspace whose nonzero elements have order `< p ^ a`, and let
`y : ι → K⟦X⟧` be linearly independent over `K`. If `∑ uᵢ yᵢ ^ (p ^ a) = 0` with all `uᵢ ∈ U`,
then every `uᵢ` vanishes. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (a : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U]
    (hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧}
    (hy : LinearIndependent K y) {u : ι → K⟦X⟧} (hu : ∀ i, u i ∈ U)
    (h : ∑ i, u i * y i ^ p ^ a = 0) (i : ι) : u i = 0 :=
  (aux p a hy _ U rfl hU u hu).1 h i

end PowerSeries

end CurveSource11

-- Source: StacksFrontier/RingTheory/Polynomial/StepanovUpperBound.lean
section CurveSource12
/-!
# Stepanov's upper bound for the points of a plane curve

Let `K` be an algebraically closed field of characteristic `p`, `q = p ^ e`, and let `Ψ ∈ K[X][Y]`
be monic and irreducible of `Y`-degree `m` with `∂Ψ/∂Y ≠ 0`. Let `R, D ∈ K[X][Y]` describe a
(possibly twisted) Frobenius: consider the points `P = (a, b)` of `Ψ = 0` with
`∂Ψ/∂Y (P) ≠ 0`, `a ^ q = a`, `D(P) ≠ 0` and `D(P) b ^ q = R(P)`. For `R = Y` and `D = 1` these
are the smooth `𝔽_q`-points of the curve. Stepanov's method, in the form combining Bombieri's
`ρ`-th powers (`ρ = p ^ ⌊e/2⌋`) with derivatives of order `< p` along the curve, bounds the number
of such points by `q + O(√q)`, the implied constant depending only on `m`, the weight `w` of `Ψ`
and the degrees of `R` and `D`.

## Main results

* `Polynomial.Bivariate.le_order_branchEval_sum_mul_pow`: the auxiliary function vanishes to
  order `k` at each point.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If the power series `β` has constant coefficient `b`, then the constant coefficient of
`branchEval a β g` is the value `g(a, b)`. -/
theorem constantCoeff_branchEval {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (g : K[X][Y]) :
    PowerSeries.constantCoeff (branchEval a β g) = g.evalEval a b := by
  rw [branchEval_apply, constantCoeff_eval_map_aeval_C_add_X, hβ0]

/-- The twisted derivative `G ↦ u * G'` as a `K`-linear map. -/
noncomputable def twistedDerivative (u : PowerSeries K) : PowerSeries K →ₗ[K] PowerSeries K :=
  LinearMap.mulLeft K u ∘ₗ (PowerSeries.derivative K).toLinearMap

/-- The `j`-th iterate of `G ↦ u * G'` is the `j`-th power of `twistedDerivative u`. -/
theorem iterate_twistedDerivative (u : PowerSeries K) (j : ℕ) (G : PowerSeries K) :
    (fun G => u * PowerSeries.derivative K G)^[j] G = (twistedDerivative u ^ j) G := by
  rw [Module.End.pow_apply]; rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The inverse of the `e`-fold Frobenius is a `p ^ e`-th root. -/
private theorem pow_iterateFrobeniusEquiv_symm (e : ℕ) (x : K) :
    ((iterateFrobeniusEquiv K p e).symm x) ^ p ^ e = x := by
  have := (iterateFrobeniusEquiv K p e).apply_symm_apply x
  rwa [iterateFrobeniusEquiv_def] at this

/-- **The auxiliary function vanishes to order `k`.** Let `(a₀, b₀)` be a point of `Ψ = 0` with
`∂Ψ/∂Y ≠ 0` there, and `β` the branch through it. Let `q = p ^ (a + b)`, `ρ = p ^ a`,
`σ = p ^ b`, and suppose `F i (P) = λ · W i (P) ^ q` with `λ ≠ 0`. If for every `j < k`
(`k ≤ p`, `k ρ ≤ q`) the combination `∑ (δ_Ψ ^ j v i) ^ ρ F i` vanishes at `P`, then
`∑ v i · W i ^ σ` vanishes to order at least `k` along the branch. -/
theorem le_order_branchEval_sum_mul_pow {Ψ : K[X][Y]} {a₀ b₀ : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b₀) (hβ : branchEval a₀ β Ψ = 0)
    (hP : (derivative Ψ).evalEval a₀ b₀ ≠ 0) {ι : Type*} [Fintype ι] (v W F : ι → K[X][Y])
    {a b k : ℕ} (hk : k ≤ p) (hkq : k * p ^ a ≤ p ^ (a + b)) {lam : K} (hlam : lam ≠ 0)
    (hF : ∀ i, (F i).evalEval a₀ b₀ = lam * (W i).evalEval a₀ b₀ ^ p ^ (a + b))
    (hE : ∀ j < k, (∑ i, ((curveDeriv Ψ)^[j] (v i)) ^ p ^ a * F i).evalEval a₀ b₀ = 0) :
    (k : ℕ∞) ≤ (branchEval a₀ β (∑ i, v i * W i ^ p ^ b)).order := by
  classical
  have : CharP (PowerSeries K) p :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p
  set ι₀ := branchEval a₀ β
  set ρ := p ^ a
  set q := p ^ (a + b)
  have hρ0 : 0 < ρ := pow_pos (Fact.out : p.Prime).pos a
  have hq : q = p ^ b * ρ := by simp only [q, ρ, pow_add, mul_comm]
  have hconst : ∀ g, PowerSeries.constantCoeff (ι₀ g) = g.evalEval a₀ b₀ :=
    constantCoeff_branchEval hβ0
  set fr := iterateFrobeniusEquiv K p a
  have hfr : ∀ x : K, (fr.symm x) ^ ρ = x := pow_iterateFrobeniusEquiv_symm p a
  set c : ι → K := fun i => (W i).evalEval a₀ b₀ ^ q
  set γ : ι → K := fun i => fr.symm (c i)
  set G : PowerSeries K := ∑ i, γ i • ι₀ (v i)
  -- `(ι₀ g) ^ ρ = ∑ ι₀ (v i) ^ ρ * ι₀ (W i) ^ q`
  have h1 : (ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ = ∑ i, ι₀ (v i) ^ ρ * ι₀ (W i) ^ q := by
    rw [← map_pow, sum_pow_char_pow, map_sum]
    refine 𝒩                rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, map_mul, map_pow, map_pow, hq, mul_comm (p ^ b)]
  -- `G ^ ρ = ∑ ι₀ (v i) ^ ρ * C (c i)`
  have h3 : G ^ ρ = ∑ i, ι₀ (v i) ^ ρ * PowerSeries.C (c i) := by
    rw [sum_pow_char_pow]
    refine 𝒩                rfl fun i _ => ?_
    rw [PowerSeries.smul_eq_C_mul, mul_pow, ← map_pow, hfr, mul_comm]
  -- the difference has order at least `q`
  have hdiff : (q : ℕ∞) ≤ ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ - G ^ ρ).order := by
    rw [h1, h3, ← 𝓘                     ]
    refine PowerSeries.nat_le_order _ _ fun d hd => ?_
    have hdvd : (PowerSeries.X : PowerSeries K) ^ q ∣
        ∑ i, (ι₀ (v i) ^ ρ * ι₀ (W i) ^ q - ι₀ (v i) ^ ρ * PowerSeries.C (c i)) := by
      refine Ŀ              fun i _ => ?_
      rw [← mul_sub]
      refine Dvd.dvd.mul_left ?_ _
      have hX : (PowerSeries.X : PowerSeries K) ∣ ι₀ (W i) - PowerSeries.C ((W i).evalEval a₀ b₀) :=
        PowerSeries.X_dvd_iff.mpr (by simp [hconst])
      rw [show PowerSeries.C (c i) = (PowerSeries.C ((W i).evalEval a₀ b₀)) ^ q by
        simp [c, map_pow], ← sub_pow_char_pow]
      exact pow_dvd_pow_of_dvd hX q
    exact PowerSeries.X_pow_dvd_iff.mp hdvd d hd
  -- `G` vanishes to order `k`
  have hG : (k : ℕ∞) ≤ G.order := by
    refine PowerSeries.nat_le_order_of_constantCoeff_iterate_eq_zero
      (u := ι₀ (derivative Ψ)) (by rw [hconst]; exact hP) G (fun t ht htk => ?_) fun j hj => ?_
    · intro h0
      rw [CharP.cast_eq_zero_iff K p] at h0
      exact absurd (Nat.le_of_dvd ht h0) (by omega)
    · have hit : (fun G => ι₀ (derivative Ψ) * PowerSeries.derivative K G)^[j] G =
          ∑ i, γ i • ι₀ ((curveDeriv Ψ)^[j] (v i)) := by
        rw [iterate_twistedDerivative, map_sum]
        refine 𝒩                rfl fun i _ => ?_
        rw [map_smul, ← iterate_twistedDerivative, ← branchEval_iterate_curveDeriv hβ]
      rw [hit, map_sum]
      simp only [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, hconst]
      set s := ∑ i, γ i * ((curveDeriv Ψ)^[j] (v i)).evalEval a₀ b₀
      have hs : lam * s ^ ρ = 0 := by
        rw [sum_pow_char_pow, 𝓉             ]
        have := hE j hj
        simp only [evalEval_finsetSum, evalEval_mul, evalEval_pow, hF] at this
        rw [← this]
        refine 𝒩                rfl fun i _ => ?_
        rw [mul_pow, hfr]
        ring
      exact pow_eq_zero_iff (n := ρ) hρ0.ne' |>.mp
        ((mul_eq_zero.mp hs).resolve_left hlam)
  -- conclude
  have hGρ : ((k * ρ : ℕ) : ℕ∞) ≤ (G ^ ρ).order := by
    rw [PowerSeries.order_pow, nsmul_eq_mul, mul_comm]
    push_cast
    exact mul_le_mul_right hG _
  have hsum : ((k * ρ : ℕ) : ℕ∞) ≤ ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ).order := by
    have := PowerSeries.min_order_le_order_add (G ^ ρ)
      ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ - G ^ ρ)
    rw [add_sub_cancel] at this
    refine le_trans (le_min hGρ (le_trans (by exact_mod_cast hkq) hdiff)) this
  rw [PowerSeries.order_pow, nsmul_eq_mul] at hsum
  generalize (ι₀ (∑ i, v i * W i ^ p ^ b)).order = o at hsum ⊢
  cases o with
  | top => exact le_top
  | coe n =>
    have : k * ρ ≤ ρ * n := by exact_mod_cast hsum
    exact_mod_cast Nat.le_of_mul_le_mul_left (by linarith) hρ0


section Auxiliary

/-- Elements of the span of monomials `Xⁱ Yʲ` with `j < m` and `i + w j ≤ n` have `Y`-degree
`< m` and weighted degree `≤ n`. -/
theorem degree_lt_and_weightedDegreeLE_of_mem_span {ι : Type*} {f : ι → ℕ × ℕ} {m w n : ℕ}
    (hf : ∀ i, (f i).2 < m ∧ (f i).1 + w * (f i).2 ≤ n) {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (𝓶         fun i => (monomialXY (f i) : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w n h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨?_, WeightedDegreeLE.monomialXY (hf i).2⟩
    simp only [monomialXY]
    rw [degree_C_mul_X_pow _ (pow_ne_zero _ X_ne_zero)]
    exact_mod_cast (hf i).1
  | zero => exact ⟨by simp, WeightedDegreeLE.zero⟩
  | add x y _ _ hx hy => exact ⟨(degree_add_le _ _).trans_lt (max_lt hx.1 hy.1), hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨(degree_smul_le _ _).trans_lt hx.1, hx.2.smul c⟩

/-- Monomials attached to an injective family of exponents are linearly independent. -/
theorem eq_zero_of_sum_smul_monomialXY_eq_zero' {ι : Type*} [Fintype ι] {f : ι → ℕ × ℕ}
    (hf : 𝒦                  f) {c : ι → K}
    (h : ∑ i, c i • (monomialXY (f i) : K[X][Y]) = 0) (i : ι) : c i = 0 := by
  classical
  have := congrArg (fun g : K[X][Y] => (g.coeff (f i).2).coeff (f i).1) h
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, Prod.mk.eta,
    mul_ite, mul_one, mul_zero, 𝔪                    ] at this
  rwa [𝓓                    i (fun j _ hj => if_neg (hf.ne hj)) (by simp), if_pos rfl] at this

/-- A monic irreducible `Ψ ∈ K[X][Y]` with `∂Ψ/∂Y ≠ 0` over an algebraically closed field has a
point where `∂Ψ/∂Y` does not vanish. -/
theorem exists_simple_point [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic) (hirr : Irreducible Ψ)
    (hder : derivative Ψ ≠ 0) :
    ∃ a b : K, Ψ.evalEval a b = 0 ∧ (derivative Ψ).evalEval a b ≠ 0 := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hres := resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hndvd
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (resultant Ψ (derivative Ψ)).roots.toFinset
  have hra : (resultant Ψ (derivative Ψ)).eval a ≠ 0 := fun h0 =>
    ha (𝒸.mpr                     ((mem_roots hres).mpr h0))
  have hmon : (Ψ.map (evalRingHom a)).Monic := hΨ.map _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Ψ.map (evalRingHom a))
    (by rw [degree_eq_natDegree hmon.ne_zero, hΨ.natDegree_map]; exact_mod_cast hdeg)
  have hb' : Ψ.evalEval a b = 0 := by rwa [IsRoot, map_evalRingHom_eval] at hb
  refine ⟨a, b, hb', fun h1 => hra ?_⟩
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant Ψ (derivative Ψ) le_rfl le_rfl
    (Or.inl hdeg)
  have := congrArg (evalEval a b) huv
  simpa [evalEval_add, evalEval_mul, evalEval_C, hb', h1] using this.symm

/-- Along a branch of `Ψ = 0`, a polynomial `g` with `Res_Y(Ψ, g) ≠ 0` vanishes to order at most
`deg Res_Y(Ψ, g)`. -/
theorem order_branchEval_le {Ψ g : K[X][Y]} (hΨ : Ψ.Monic) {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (hβ : branchEval a β Ψ = 0)
    (hres : resultant Ψ g ≠ 0) :
    (branchEval a β g).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  have := sum_order_le_natDegree_resultant hΨ {(a, b)} (fun _ => β)
    (fun P hP => by
      rw [𝕊                   ] at hP
      subst hP
      exact ⟨hβ0, by rw [← branchEval_apply]; exact hβ⟩) hres
  simpa [branchEval_apply] using this

end Auxiliary


section Construction

/-- The monomial `Xⁱ Yʲ` indexed by `(i, j) ∈ Fin (A + 1) × Fin m`. -/
noncomputable abbrev monoFin {A m : ℕ} (x : Fin (A + 1) × Fin m) : K[X][Y] :=
  monomialXY ((x.1 : ℕ), (x.2 : ℕ))

/-- The map `Fin (A + 1) × Fin m → ℕ × ℕ` taking `(i, j)` to `((i : ℕ), (j : ℕ))` is injective. -/
theorem injective_val_prod {A m : ℕ} :
    𝒦                  fun x : Fin (A + 1) × Fin m => ((x.1 : ℕ), (x.2 : ℕ)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The exponents of a `monoFin` monomial satisfy `i + w j ≤ A + w (m - 1)`. -/
private theorem fin_add_mul_le {A m : ℕ} (w : ℕ) (x : Fin (A + 1) × Fin m) :
    (x.1 : ℕ) + w * (x.2 : ℕ) ≤ A + w * (m - 1) := by
  have := x.1.2; have := x.2.2
  have : w * (x.2 : ℕ) ≤ w * (m - 1) := 𝒳                   _ (by omega)
  omega

/-- Elements of the span of the `monoFin` monomials have `Y`-degree `< m` and weighted degree
`≤ A + w (m - 1)`. -/
private theorem degree_lt_and_weightedDegreeLE_of_mem_span_monoFin {A m : ℕ} (w : ℕ)
    {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (𝓶         fun x : Fin (A + 1) × Fin m => (monoFin x : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w (A + w * (m - 1)) h :=
  degree_lt_and_weightedDegreeLE_of_mem_span (f := fun x : Fin (A + 1) × Fin m => (x.1.1, x.2.1))
    (fun x => ⟨x.2.2, fin_add_mul_le w x⟩) hh

/-- The polynomial `Xⁱ Rʲ D^{m-1-j}`, whose value at a twisted Frobenius point `P` is
`D(P)^{m-1} (Xⁱ Yʲ)(P)^q`. -/
noncomputable def frobModel (R D : K[X][Y]) (m : ℕ) (x : ℕ × ℕ) : K[X][Y] :=
  C (X ^ x.1) * R ^ x.2 * D ^ (m - 1 - x.2)

/-- If `R` and `D` have weighted degree at most `r`, `x.2 < m` and `x.1 ≤ A`, then
`frobModel R D m x` has weighted degree at most `A + r (m - 1)`. -/
theorem WeightedDegreeLE.frobModel {R D : K[X][Y]} {w r m : ℕ} (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {x : ℕ × ℕ} (hx : x.2 < m) {A : ℕ} (hA : x.1 ≤ A) :
    WeightedDegreeLE w (A + r * (m - 1)) (frobModel R D m x) := by
  have h1 : WeightedDegreeLE w A (𝓁            (X ^ x.1) : K[X][Y]) :=
    WeightedDegreeLE.C ((natDegree_X_pow_le _).trans hA)
  refine ((h1.mul (hR.pow x.2)).mul (hD.pow (m - 1 - x.2))).mono (le_of_eq ?_)
  rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 2000000 in
/-- **The auxiliary polynomial.** If the number of unknowns exceeds the number of linear
conditions, there are `v ι` in the span of the monomials `Xⁱ Yʲ` (`i ≤ aV`, `j < m`), not all
zero, such that `Ψ` divides `∑ (δ_Ψ ^ j v ι) ^ ρ · Xⁱ Rʲ D^{m-1-j}` for every `j < k`. -/
theorem exists_auxiliary {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hm0 : 0 < m) (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a k aV aW : ℕ}
    (hcount : k * (m * (p ^ a * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
      (m * (aW + 1)) * (m * (aV + 1))) :
    ∃ v : Fin (aW + 1) × Fin m → K[X][Y],
      (∀ ι, v ι ∈ Submodule.span K (𝓶         fun β : Fin (aV + 1) × Fin m => monoFin β)) ∧
      (∃ ι, v ι ≠ 0) ∧
      ∀ j < k, Ψ ∣ ∑ ι, ((curveDeriv Ψ)^[j] (v ι)) ^ p ^ a *
        frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ)) := by
  classical
  set nV := aV + w * (m - 1)
  set N := p ^ a * (nV + (k - 1) * (w * m)) + (aW + r * (m - 1))
  let vec : ℕ → (Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K[X][Y] := fun j x =>
    ((curveDeriv Ψ)^[j] (monoFin x.2)) ^ p ^ a * frobModel R D m ((x.1.1 : ℕ), (x.1.2 : ℕ))
  let M : Submodule K K[X][Y] := Submodule.span K
    (((𝓫            (N + 1) ×ˢ 𝓫            m).image (monomialXY (R := K)) : Finset K[X][Y]) :
      Set K[X][Y])
  let Lj : ℕ → ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) →ₗ[K] K[X][Y] := fun j =>
    ((modByMonicHom Ψ).restrictScalars K) ∘ₗ ∑ x, (LinearMap.proj x).smulRight (vec j x)
  have hLj : ∀ j d, Lj j d = (∑ x, d x • vec j x) %ₘ Ψ := by
    intro j d
    simp [Lj, modByMonicHom]
  have hΨw' : WeightedDegreeLE w (w * Ψ.natDegree) Ψ := hm ▸ hΨw
  have hvec : ∀ j < k, ∀ x, WeightedDegreeLE w N (vec j x) := by
    intro j hj x
    have h1 : WeightedDegreeLE w nV (monoFin x.2 : K[X][Y]) :=
      WeightedDegreeLE.monomialXY (fin_add_mul_le w x.2)
    have h2 := (WeightedDegreeLE.iterate_curveDeriv hΨw h1 j).pow (p ^ a)
    have h3 := WeightedDegreeLE.frobModel (K := K) hR hD (m := m) (x := ((x.1.1 : ℕ), (x.1.2 : ℕ)))
      x.1.2.2 (A := aW) (by have := x.1.1.2; simp only; omega)
    refine (h2.mul h3).mono (𝓇                    (𝒳                   _ ?_) _)
    exact Nat.add_le_add_left (𝒯                    _ (by omega)) _
  have hmem : ∀ j < k, ∀ d, Lj j d ∈ M := by
    intro j hj d
    rw [hLj]
    have hsum : WeightedDegreeLE w N (∑ x, d x • vec j x) :=
      WeightedDegreeLE.sum _ fun x _ => (hvec j hj x).smul _
    have hred := WeightedDegreeLE.modByMonic hΨ hΨw' hsum
    refine mem_span_monomialXY_of_natDegree_lt ?_ hred.coeff_natDegree_le
    have hΨ1 : Ψ ≠ 1 := fun h => by rw [h, natDegree_one] at hm; omega
    exact (natDegree_modByMonic_lt _ hΨ hΨ1).trans_eq hm
  let L : ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) →ₗ[K] (Fin k → M) :=
    LinearMap.pi fun j => (Lj j).codRestrict M (hmem j j.2)
  letI : Module.Free K M := Module.Free.of_divisionRing K M
  letI : Module.Finite K M := Module.Finite.span_finset K _
  have hfin : Module.finrank K (Fin k → M) <
      Module.finrank K ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) := by
    rw [Module.finrank_pi_fintype (R := K) (M := fun _ : Fin k => M),
      Module.finrank_fintype_fun_eq_card]
    simp only [𝓐               , 𝒲               , 𝒶               , smul_eq_mul,
      ę                ]
    have hM : Module.finrank K M ≤ (N + 1) * m := by
      refine (finrank_span_finset_le_card _).trans (ŋ.trans                    ?_)
      simp
    calc k * Module.finrank K M ≤ k * ((N + 1) * m) := 𝒳                   _ hM
      _ = k * (m * (N + 1)) := by ring
      _ < (m * (aW + 1)) * (m * (aV + 1)) := hcount
      _ = (aW + 1) * m * ((aV + 1) * m) := by ring
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt (K := K)
      (V := ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K))
      (V₂ := Fin k → M) (f := L)
    exact hfin
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hdvd : ∀ j < k, Ψ ∣ ∑ x, d x • vec j x := by
    intro j hj
    have h0 := congrArg (fun f : Fin k → M => ((f ⟨j, hj⟩ : M) : K[X][Y]))
      (LinearMap.mem_ker.mp hd)
    have h1 : Lj j d = 0 := by simpa [L] using h0
    rw [hLj] at h1
    exact (modByMonic_eq_zero_iff_dvd hΨ).mp h1
  set fr := iterateFrobeniusEquiv K p a
  have hfr : ∀ x : K, (fr.symm x) ^ p ^ a = x := pow_iterateFrobeniusEquiv_symm p a
  let v : Fin (aW + 1) × Fin m → K[X][Y] := fun ι => ∑ β, fr.symm (d (ι, β)) • monoFin β
  refine ⟨v, fun ι => Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), ?_, fun j hj => ?_⟩
  · obtain ⟨x, hx⟩ := Ē.mp               hd0
    refine ⟨x.1, fun h0 => hx ?_⟩
    have := eq_zero_of_sum_smul_monomialXY_eq_zero' (K := K) injective_val_prod h0 x.2
    rwa [Prod.mk.eta, map_eq_zero_iff _ fr.symm.injective] at this
  · convert hdvd j hj using 1
    rw [show (∑ x, d x • vec j x) = ∑ ι, ∑ β, d (ι, β) • vec j (ι, β) from
      Ĕ                     _]
    refine 𝒩                rfl fun ι _ => ?_
    simp only [v, vec, ← Module.End.coe_pow, map_sum, map_smul, sum_pow_char_pow, _root_.smul_pow, hfr,
      𝔅             , smul_mul_assoc]


/-- **The auxiliary function is nonzero on the curve.** If the `v ι` lie in the span of the
monomials `Xⁱ Yʲ` (`i ≤ aV`, `j < m`), are not all zero, and `m (aV + w (m - 1)) < σ = p ^ b`,
then `Ψ` does not divide `∑ v ι · (Xⁱ Yʲ) ^ σ`, so their resultant is nonzero. This is
Bombieri's independence argument at a simple point of the curve. -/
theorem resultant_ne_zero_auxiliary [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) {b aV aW : ℕ} (hV : m * (aV + w * (m - 1)) < p ^ b)
    (v : Fin (aW + 1) × Fin m → K[X][Y])
    (hv : ∀ ι, v ι ∈ Submodule.span K (𝓶         fun β : Fin (aV + 1) × Fin m => monoFin β))
    (hv0 : ∃ ι, v ι ≠ 0) :
    resultant Ψ (∑ ι, v ι * monoFin ι ^ p ^ b) ≠ 0 := by
  classical
  obtain ⟨a₀, b₀, h0, h1⟩ := exists_simple_point hΨ hirr hder
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_powerSeries_root_of_simple_root hΨ h0 h1
  have hβ' : branchEval a₀ β₀ Ψ = 0 := by rw [branchEval_apply]; exact hβ
  set ι₀ := branchEval a₀ β₀
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have key : ∀ h : K[X][Y], h ≠ 0 → h.degree < m →
      ι₀ h ≠ 0 ∧ (ι₀ h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := by
    intro h hh hlt
    have hres : resultant Ψ h ≠ 0 := by
      refine resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg fun hd => ?_
      have h1 := natDegree_le_of_dvd hd hh
      have h2 := (natDegree_lt_iff_degree_lt hh).mpr hlt
      omega
    have hord := order_branchEval_le hΨ hβ₀ hβ' hres
    refine ⟨fun h0' => ?_, hord⟩
    rw [h0', PowerSeries.order_zero] at hord
    exact absurd hord (by simp)
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  let ι₀L : K[X][Y] →ₗ[K] PowerSeries K :=
    { toFun := ι₀, map_add' := map_add ι₀, map_smul' := branchEval_smul a₀ β₀ }
  set V := Submodule.span K (𝓶         fun β : Fin (aV + 1) × Fin m => (monoFin β : K[X][Y]))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set U := V.map ι₀L
  have hspanV : ∀ h ∈ V, h.degree < m ∧ WeightedDegreeLE w (aV + w * (m - 1)) h :=
    fun h hh => degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w hh
  have hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ b : ℕ) := by
    intro u hu hu0
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hu
    have hh0 : h ≠ 0 := by rintro rfl; exact hu0 (map_zero _)
    obtain ⟨hlt, hw⟩ := hspanV h hh
    have hb : (resultant Ψ h).natDegree ≤ m * (aV + w * (m - 1)) :=
      (natDegree_resultant_le_of_weightedDegree_le hΨ hΨw' hw).trans_eq (by rw [hm])
    calc (ι₀L h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := (key h hh0 hlt).2
      _ ≤ ((m * (aV + w * (m - 1)) : ℕ) : ℕ∞) := by exact_mod_cast hb
      _ < ((p ^ b : ℕ) : ℕ∞) := by exact_mod_cast hV
  have hy : LinearIndependent K fun ι : Fin (aW + 1) × Fin m => ι₀ (monoFin ι) := by
    refine 𝔙.mpr                             fun c hc i => ?_
    have hc' : ι₀ (∑ ι, c ι • monoFin ι) = 0 := by
      rw [map_sum, 𝒩                rfl fun i _ => branchEval_smul a₀ β₀ (c i) (monoFin i)]
      exact hc
    by_cases hz : ∑ ι, c ι • (monoFin ι : K[X][Y]) = 0
    · exact eq_zero_of_sum_smul_monomialXY_eq_zero' injective_val_prod hz i
    · have hlt := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w
        (h := ∑ ι, c ι • monoFin ι) (Submodule.sum_mem _ fun ι _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩))).1
      exact absurd hc' (key _ hz hlt).1
  intro hres0
  have hdvd : Ψ ∣ ∑ ι, v ι * monoFin ι ^ p ^ b := by
    by_contra hnd
    exact resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hnd hres0
  have hzero : ∑ ι, ι₀ (v ι) * ι₀ (monoFin ι) ^ p ^ b = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    have := congrArg ι₀ ht
    simpa [map_sum, map_mul, map_pow, hβ'] using this
  obtain ⟨ι, hι⟩ := hv0
  have := PowerSeries.eq_zero_of_sum_mul_pow_eq_zero p b U hU hy
    (u := fun ι => ι₀ (v ι)) (fun ι => Submodule.mem_map_of_mem (hv ι)) hzero ι
  exact (key _ hι (hspanV _ (hv ι)).1).1 this

/-- **Stepanov's bound, in counting form.** With the parameters `ρ = p ^ a`, `σ = p ^ b`,
`q = ρ σ`, `k ≤ p`, `k ρ ≤ q`, the degree bounds `aV`, `aW` subject to `m (aV + w (m-1)) < σ`
and to the dimension count `hcount`, every finite set `S` of twisted Frobenius points of `Ψ = 0`
at which `∂Ψ/∂Y ≠ 0` satisfies `k · #S ≤ m (aV + w (m - 1) + σ (aW + w (m - 1)))`. -/
theorem card_mul_le_of_stepanov [IsAlgClosed K] {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a b k aV aW : ℕ} (hk : k ≤ p)
    (hkq : k * p ^ a ≤ p ^ (a + b)) (hV : m * (aV + w * (m - 1)) < p ^ b)
    (hcount : k * (m * (p ^ a * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
      (m * (aW + 1)) * (m * (aV + 1)))
    (S : Finset (K × K))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      P.1 ^ p ^ (a + b) = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
      D.evalEval P.1 P.2 * P.2 ^ p ^ (a + b) = R.evalEval P.1 P.2) :
    k * S.card ≤ m * (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hm0 : 0 < m := by omega
  obtain ⟨v, hv, hv0, hE⟩ := exists_auxiliary p hΨ hm hm0 hΨw hR hD hcount
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ ι, v ι * monoFin ι ^ p ^ b := ⟨_, rfl⟩
  have hres : resultant Ψ g ≠ 0 :=
    hg ▸ resultant_ne_zero_auxiliary p hΨ hirr hder hm hΨw hV v hv hv0
  choose! βf hβf using fun P (hP : P ∈ S) =>
    exists_powerSeries_root_of_simple_root hΨ (hS P hP).1 (hS P hP).2.1
  have hord : ∀ P ∈ S, (k : ℕ∞) ≤ (branchEval P.1 (βf P) g).order := by
    intro P hP
    obtain ⟨h0, h1, hq, hD0, hRD⟩ := hS P hP
    have hβ : branchEval P.1 (βf P) Ψ = 0 := by rw [branchEval_apply]; exact (hβf P hP).2
    rw [hg]
    refine le_order_branchEval_sum_mul_pow p (hβf P hP).1 hβ h1 v (fun ι => monoFin ι)
      (fun ι => frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ))) hk hkq
      (lam := D.evalEval P.1 P.2 ^ (m - 1)) (pow_ne_zero _ hD0) (fun ι => ?_) (fun j hj => ?_)
    · have hl : (ι.2 : ℕ) + (m - 1 - ι.2) = m - 1 := by have := ι.2.2; omega
      simp only [frobModel, monoFin, monomialXY, evalEval_mul, evalEval_pow, evalEval_C,
        eval_pow, eval_X, evalEval_X, ← hRD, mul_pow, ← pow_mul]
      have hD' : D.evalEval P.1 P.2 ^ (m - 1) =
          D.evalEval P.1 P.2 ^ (ι.2 : ℕ) * D.evalEval P.1 P.2 ^ (m - 1 - ι.2) := by
        rw [← pow_add, hl]
      rw [pow_mul' P.1, hq, mul_comm (ι.2 : ℕ) (p ^ (a + b)), hD']
      ring
    · obtain ⟨t, ht⟩ := hE j hj
      rw [ht, evalEval_mul, h0, zero_mul]
  have hsum := sum_order_le_natDegree_resultant hΨ S βf hβf hres
  simp only [← branchEval_apply] at hsum
  have hlow : (S.card • (k : ℕ∞)) ≤ ∑ P ∈ S, (branchEval P.1 (βf P) g).order :=
    ņ                        S _ _ hord
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  have hgw : WeightedDegreeLE w (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) g := by
    rw [hg]
    refine WeightedDegreeLE.sum _ fun ι _ => ?_
    have h1 := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w (hv ι)).2
    have h2 : WeightedDegreeLE w (aW + w * (m - 1)) (monoFin ι : K[X][Y]) :=
      WeightedDegreeLE.monomialXY (fin_add_mul_le w ι)
    exact h1.mul (h2.pow _)
  have hdegR : (resultant Ψ g).natDegree ≤
      m * (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) :=
    (natDegree_resultant_le_of_weightedDegree_le hΨ hΨw' hgw).trans_eq (by rw [hm])
  have h1 : ((S.card * k : ℕ) : ℕ∞) ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
    refine le_trans (le_of_eq ?_) (hlow.trans hsum)
    simp [nsmul_eq_mul]
  have h2 : S.card * k ≤ (resultant Ψ g).natDegree := ENat.coe_le_coe.mp h1
  rw [mul_comm k]
  exact h2.trans hdegR

end Construction

end Polynomial.Bivariate

end CurveSource12

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurvePointUpperBound.lean
section CurveSource13
/-!
# The upper bound `q + O(√q)` for the Frobenius points of a plane curve

Let `K` be an algebraically closed field of characteristic `p`, `q = p ^ e` with `e ≥ 1`, and
`Ψ ∈ K[X][Y]` monic irreducible of `Y`-degree `m` and weight `w` (that is, the coefficient of
`Yⁱ` has degree `≤ w (m - i)`), with `∂Ψ/∂Y ≠ 0`. For `R, D` of weighted degree `≤ r`, the points
`P = (a, b)` of `Ψ = 0` with `∂Ψ/∂Y(P) ≠ 0`, `a ^ q = a`, `D(P) ≠ 0` and `D(P) b ^ q = R(P)`
number at most `q + C √q`, where `C` depends only on `m`, `w` and `r`.

This is `Polynomial.Bivariate.card_mul_le_of_stepanov` with the parameters
`ρ = p ^ ⌊e/2⌋`, `σ = p ^ ⌈e/2⌉`, `k = 1` if `e` is even and `k = ⌊√p⌋` if `e` is odd, and
`aV ≈ σ/m`, `aW ≈ kρ/m`; small `q` are covered by the trivial bound `m q`.

## Main results

* `Polynomial.Bivariate.card_le_mul_of_frobenius`: the trivial bound `#S ≤ q m`.
* `Polynomial.Bivariate.exists_card_le_add_mul_sqrt`: the bound `#S ≤ q + C √q`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- **The trivial bound.** Points of `Ψ = 0` whose first coordinate satisfies `a ^ q = a`
(`q ≥ 2`) number at most `q · deg_Y Ψ`. -/
theorem card_le_mul_of_frobenius {Ψ : K[X][Y]} (hΨ : Ψ.Monic) {q : ℕ} (hq : 1 < q)
    (S : Finset (K × K)) (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ P.1 ^ q = P.1) :
    S.card ≤ q * Ψ.natDegree := by
  classical
  have hX : (X ^ q - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  refine (card_le_card_mul_of_fibres (X ^ q - X : K[X]).roots.toFinset S
    (fun a => Ψ.map (evalRingHom a)) (D := Ψ.natDegree) (fun P hP => ⟨?_, ?_, ?_⟩)
    (fun a _ => natDegree_map_le)).trans (𝒯                    _ ?_)
  · refine 𝒸.mpr                     ((mem_roots hX).mpr ?_)
    simp [(hS P hP).2]
  · exact (hΨ.map _).ne_zero
  · rw [IsRoot, map_evalRingHom_eval]
    exact (hS P hP).1
  · exact (𝓑                         _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hq).le)

/-- Floor division by `m > 0` is sandwiched: `m * (n / m) ≤ n < m * (n / m) + m`. -/
private theorem mul_div_bounds {m : ℕ} (hm : 0 < m) (n : ℕ) :
    m * (n / m) ≤ n ∧ n < m * (n / m) + m :=
  ⟨Nat.mul_div_le _ _, by simpa [mul_add_one] using Nat.lt_mul_div_succ n hm⟩

/-- The arithmetic behind the choice of parameters: for `σ` large and `k² ρ ≤ σ`, suitable
`aV`, `aW` exist. -/
theorem exists_stepanov_parameters (m w r : ℕ) (hm : 0 < m) :
    ∃ σ₀ C₀ : ℕ, ∀ ρ σ k : ℕ, 1 ≤ k → 1 ≤ ρ → k ^ 2 * ρ ≤ σ → σ₀ ≤ σ → ∃ aV aW : ℕ,
      m * (aV + w * (m - 1)) < σ ∧
      k * (m * (ρ * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
        (m * (aW + 1)) * (m * (aV + 1)) ∧
      m * (aV + w * (m - 1) + σ * (aW + w * (m - 1))) ≤ k * ρ * σ + σ * C₀ := by
  set A := m * (w * (m - 1) + 1)
  set c := A + w * m ^ 2 + 1
  set B := c + m * (r * m + 1)
  refine ⟨max (2 * (A * (c + 1)) + 1) (4 * B ^ 2), 1 + c + m * (w * (m - 1)), ?_⟩
  intro ρ σ k hk hρ1 hkρ hσ
  obtain ⟨hσ1, hσ2⟩ := max_le_iff.mp hσ
  have hk2 : k ^ 2 ≤ σ := le_trans (𝕆                       _ hρ1) hkρ
  have hkk : k ≤ k ^ 2 := 𝕣               two_ne_zero k
  have hρ : k * ρ ≤ σ := le_trans (𝒯                    _ hkk) hkρ
  have hAc : A ≤ A * (c + 1) := 𝕆                       _ (Nat.succ_pos _)
  obtain ⟨hmt1, hmt2⟩ := mul_div_bounds hm (σ - 1)
  set t := (σ - 1) / m
  have ht3 : w * (m - 1) + 1 ≤ t := (Nat.le_div_iff_mul_le hm).mpr (by
    have : (w * (m - 1) + 1) * m = A := by
      simp only [A]
      ring
    omega)
  obtain ⟨hmw1, hmw2⟩ := mul_div_bounds hm (k * ρ + c)
  set aW := (k * ρ + c) / m
  have htu : t - w * (m - 1) + w * (m - 1) = t := 𝓪                  (by omega)
  refine ⟨t - w * (m - 1), aW, ?_, ?_, ?_⟩
  · rw [htu]
    omega
  · rw [htu]
    have hkB : 2 * (k * B) ≤ σ := by
      have : (2 * (k * B)) ^ 2 ≤ σ ^ 2 := by
        calc (2 * (k * B)) ^ 2 = k ^ 2 * (4 * B ^ 2) := by ring
          _ ≤ σ * σ := 𝕥              hk2 hσ2
          _ = σ ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    set Yv := m * (t - w * (m - 1) + 1)
    have hY : σ ≤ Yv + A := by
      have hu : (t - w * (m - 1) + 1) + (w * (m - 1) + 1) = t + 2 := by omega
      have h' : Yv + A = m * t + 2 * m := by
        simp only [Yv, A]
        rw [← mul_add, hu]
        ring
      omega
    have hwm : (k - 1) * (w * m) * (k * m * ρ) ≤ σ * (w * m ^ 2) := by
      calc (k - 1) * (w * m) * (k * m * ρ) ≤ k * (w * m) * (k * m * ρ) :=
            𝒯                    _ (𝒯                    _ (𝔄          _ _))
        _ = (k ^ 2 * ρ) * (w * m ^ 2) := by ring
        _ ≤ σ * (w * m ^ 2) := 𝒯                    _ hkρ
    have hrm : k * m * (r * (m - 1)) ≤ k * m * (r * m) :=
      𝒳                   _ (𝒳                   _ (𝔄          _ _))
    have e1 : k * ρ * (m * t) + k * ρ ≤ k * ρ * σ := by
      have := 𝒳                   (k * ρ) (show m * t + 1 ≤ σ by omega)
      rwa [mul_add, mul_one] at this
    have e2 : k * (m * aW) ≤ k * (k * ρ) + k * c := by
      have := 𝒳                   k hmw1
      rwa [mul_add] at this
    have e3 : k * (k * ρ) ≤ σ := by
      have : k * (k * ρ) = k ^ 2 * ρ := by ring
      omega
    have expand : k * (m * (ρ * (t + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) =
        k * ρ * (m * t) + (k - 1) * (w * m) * (k * m * ρ) + k * (m * aW) +
          k * m * (r * (m - 1)) + k * m := by ring
    have hrhs : k * ρ * σ + c * σ + σ ≤ (k * ρ + c + 1) * Yv + (k * ρ * A + c * A + A) := by
      have h := 𝒳                   (k * ρ + c + 1) hY
      have e : (k * ρ + c + 1) * (Yv + A) = (k * ρ + c + 1) * Yv + (k * ρ * A + c * A + A) := by
        ring
      have e' : (k * ρ + c + 1) * σ = k * ρ * σ + c * σ + σ := by ring
      omega
    have h1 : k * ρ * A ≤ σ * A := 𝒯                    _ hρ
    have hB : k * B = k * c + k * m * (r * m) + k * m := by simp only [B]; ring
    have hcA : A * (c + 1) = c * A + A := by ring
    have hcσ : c * σ = σ * A + σ * (w * m ^ 2) + σ := by simp only [c]; ring
    rw [expand]
    calc _ < (k * ρ + c + 1) * Yv := by omega
      _ ≤ m * (aW + 1) * Yv := 𝒯                    _ hmw2
  · rw [htu]
    have hmt : m * t ≤ σ := by omega
    calc m * (t + σ * (aW + w * (m - 1))) = m * t + σ * (m * aW) + σ * (m * (w * (m - 1))) := by
          ring
      _ ≤ σ + σ * (k * ρ + c) + σ * (m * (w * (m - 1))) := by
          gcongr
      _ = k * ρ * σ + σ * (1 + c + m * (w * (m - 1))) := by ring

/-- The choice `k = 1` (`e` even) or `k = ⌊√p⌋` (`e` odd), with `ρ = p ^ ⌊e/2⌋`,
`σ = p ^ (e - ⌊e/2⌋)`: then `k ≤ p`, `k² ρ ≤ σ ≤ 4 k² ρ`. -/
theorem exists_stepanov_k (p e : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧ k ^ 2 * p ^ (e / 2) ≤ p ^ (e - e / 2) ∧
      p ^ (e - e / 2) ≤ 4 * k ^ 2 * p ^ (e / 2) := by
  have hp2 := hp.two_le
  rcases Nat.even_or_odd e with he | he
  · have h : e - e / 2 = e / 2 := by
      obtain ⟨j, rfl⟩ := he
      omega
    rw [h]
    exact ⟨1, le_rfl, by omega, by simp, by nlinarith [𝔊              (e / 2) p (by omega)]⟩
  · have hb : e - e / 2 = e / 2 + 1 := by
      obtain ⟨j, rfl⟩ := he
      omega
    rw [hb, pow_succ]
    have hk1 : 1 ≤ 𝔉        p := Nat.sqrt_pos.mpr (by omega)
    have hk2 : 𝔉        p ^ 2 ≤ p := Nat.sqrt_le' p
    have hk3 : p < (𝔉        p + 1) ^ 2 := Nat.lt_succ_sqrt' p
    refine ⟨𝔉        p, hk1, Nat.sqrt_le_self p, ?_, ?_⟩
    · rw [mul_comm]
      exact 𝒳                   _ hk2
    · have : p ≤ 4 * 𝔉        p ^ 2 := by nlinarith
      calc p ^ (e / 2) * p ≤ p ^ (e / 2) * (4 * 𝔉        p ^ 2) := 𝒳                   _ this
        _ = 4 * 𝔉        p ^ 2 * p ^ (e / 2) := by ring

/-- **The upper bound `q + C √q`.** For given `m`, `w`, `r` there is a constant `C` such that,
over every algebraically closed field `K` of characteristic `p` and for every `q = p ^ e` with
`e ≥ 1`, every finite set `S` of twisted Frobenius points of a monic irreducible `Ψ` of
`Y`-degree `m` and weight `w` with `∂Ψ/∂Y ≠ 0`, at which `∂Ψ/∂Y` does not vanish, has
`#S ≤ q + C √q`. -/
theorem exists_card_le_add_mul_sqrt (m w r : ℕ) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ),
      0 < e → ∀ Ψ R D : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE w (w * m) Ψ → WeightedDegreeLE w r R →
      WeightedDegreeLE w r D → ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        P.1 ^ p ^ e = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
        D.evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e) := by
  rcases 𝔖                  m with rfl | hm
  · refine ⟨0, fun K _ _ p _ _ e he Ψ R D hΨ hirr _ hm _ _ _ S hS => ?_⟩
    simpa [eq_one_of_monic_natDegree_zero hΨ hm] using hirr.not_isUnit
  obtain ⟨σ₀, C₀, hpar⟩ := exists_stepanov_parameters m w r hm
  refine ⟨max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀), fun K _ _ p _ _ e he Ψ R D hΨ hirr hder hmΨ
    hΨw hR hD S hS => ?_⟩
  have : PerfectRing K p := PerfectField.toPerfectRing p
  have hp := (Fact.out : p.Prime)
  set a := e / 2
  set b := e - e / 2
  have hab : e = a + b := by omega
  obtain ⟨k, hk1, hkp, hkρ, hkσ⟩ := exists_stepanov_k p e hp
  set ρ := p ^ a
  set σ := p ^ b
  have hρ1 : 1 ≤ ρ := 𝔊              _ _ hp.pos
  have hq : (p : ℝ) ^ e = (ρ : ℝ) * σ := by
    rw [hab, pow_add]
    simp [ρ, σ]
  by_cases hσ : σ₀ ≤ σ
  · obtain ⟨aV, aW, hV, hcount, hfin⟩ := hpar ρ σ k hk1 hρ1 hkρ hσ
    have hkq : k * p ^ a ≤ p ^ (a + b) := by
      rw [pow_add]
      calc k * p ^ a ≤ k ^ 2 * p ^ a := 𝒯                    _ (𝕣               two_ne_zero k)
        _ ≤ σ := hkρ
        _ ≤ p ^ a * σ := Nat.le_mul_of_pos_left _ hρ1
    have hmain : k * S.card ≤ k * ρ * σ + σ * C₀ :=
      (card_mul_le_of_stepanov p hΨ hirr hder hmΨ hΨw hR hD hkp hkq hV hcount S
        (by rwa [← hab])).trans hfin
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    -- `σ ≤ 2 k √q`
    have hσk : (σ : ℝ) ≤ 2 * k * √((p : ℝ) ^ e) := by
      rw [show (2 * k * √((p : ℝ) ^ e) : ℝ) = √((2 * k) ^ 2 * (p : ℝ) ^ e) by
        rw [Œ             (by positivity), 𝕀            (by positivity)]]
      refine Ŕ                     ?_
      rw [hq]
      have h1 : (σ : ℝ) ≤ 4 * k ^ 2 * ρ := by exact_mod_cast hkσ
      have h2 : (0 : ℝ) ≤ σ := by positivity
      nlinarith
    have hcard : (S.card : ℝ) ≤ ρ * σ + C₀ * (σ / k) := by
      have h : (k : ℝ) * S.card ≤ k * ρ * σ + σ * C₀ := by exact_mod_cast hmain
      have e : (ρ : ℝ) * σ + C₀ * (σ / k) = (k * ρ * σ + σ * C₀) / k := by
        field_simp
      rw [e, le_div_iff₀ hk0]
      linarith
    calc (S.card : ℝ) ≤ ρ * σ + C₀ * (σ / k) := hcard
      _ ≤ ρ * σ + C₀ * (2 * √((p : ℝ) ^ e)) := by
          gcongr
          rw [div_le_iff₀ hk0]
          linarith
      _ = (p : ℝ) ^ e + (2 * C₀) * √((p : ℝ) ^ e) := by rw [hq]; ring
      _ ≤ (p : ℝ) ^ e + max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀) * √((p : ℝ) ^ e) := by
          gcongr
          exact le_max_left _ _
  · push Not at hσ
    have hq1 : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
    have htriv := card_le_mul_of_frobenius hΨ hq1 S fun P hP => ⟨(hS P hP).1, (hS P hP).2.2.1⟩
    rw [hmΨ] at htriv
    have hρσ : ρ ≤ σ := Nat.pow_le_pow_right hp.pos (by omega)
    have hsq : (p : ℝ) ^ e ≤ σ₀ * √((p : ℝ) ^ e) := by
      have hσ0 : (0 : ℝ) ≤ σ := by positivity
      have h1 : (p : ℝ) ^ e ≤ (σ : ℝ) ^ 2 := by
        rw [hq, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hρσ) hσ0
      have h2 : √((p : ℝ) ^ e) ≤ σ₀ :=
        ((𝔗                 h1).trans_eq (𝕀            hσ0)).trans (by exact_mod_cast hσ.le)
      calc (p : ℝ) ^ e = √((p : ℝ) ^ e) * √((p : ℝ) ^ e) :=
            (𝓷                  (by positivity)).symm
        _ ≤ σ₀ * √((p : ℝ) ^ e) := mul_le_mul_of_nonneg_right h2 (𝒾                _)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc (S.card : ℝ) ≤ (p : ℝ) ^ e * m := by exact_mod_cast htriv
      _ = (p : ℝ) ^ e + (m - 1) * (p : ℝ) ^ e := by ring
      _ ≤ (p : ℝ) ^ e + (m - 1) * (σ₀ * √((p : ℝ) ^ e)) := by
          gcongr
      _ = (p : ℝ) ^ e + ((m - 1) * σ₀) * √((p : ℝ) ^ e) := by ring
      _ ≤ (p : ℝ) ^ e + max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀) * √((p : ℝ) ^ e) := by
          gcongr
          exact le_max_right _ _

end Polynomial.Bivariate

end CurveSource13

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurvePointLowerBound.lean
section CurveSource14
/-!
# The lower bound `q - C √q` for the points of an absolutely irreducible plane curve

Let `g ∈ 𝔽_q[X][Y]` be monic of `Y`-degree `m` and total degree `m`, with `∂g/∂Y ≠ 0`, and
absolutely irreducible. Over `Ω = 𝔽̄_q`, label the roots `b₁, …, b_m` of `g(a, Y)` at a good
`a ∈ 𝔽_q`; Frobenius permutes them by some `π_a`, and the number of `𝔽_q`-points of `g` over `a`
is the number of fixed points of `π_a`. The Galois resolvent `Φ(a, T) = ∏_π (T - Σ cᵢ b_{π i})`
factors over `Polynomial Ω` into absolutely irreducible `Ψ`, and for each `τ ∈ S_m` the points
`(a, t)` of `Ψ` with `Δ(a) t^q = R_τ(a, t)` are counted by Stepanov's upper bound when the twisted
Frobenius preserves `Ψ`, and by Bézout otherwise. The twisted orbit counts of the Galois group
turn these upper bounds into the lower bound.

## Main results

* `Polynomial.Bivariate.exists_card_ge_of_monic`: the lower bound `#C(𝔽_q) ≥ q - c √q`, with `c`
  depending only on the degree `m`, for every finite field.
* `Polynomial.Bivariate.fiber_twisted_count`, `Polynomial.Bivariate.global_twisted_count`: the
  counting identities over the fibres.
* `Polynomial.Bivariate.card_le_of_twisted_points`: the stable/unstable dichotomy for one factor
  of the resolvent and one twist.
* `Polynomial.Bivariate.le_of_twisted_counts`: the inequality bookkeeping.
-/


open Polynomial Finset
open scoped Polynomial.Bivariate Nat

namespace Polynomial.Bivariate

/-- **The bookkeeping.** Let `sᵢ ≤ eᵢ q + U` (`i ∈ I`), with `∑ sᵢ = M · n` and `q - D ≤ n`,
`∑ eᵢ = M`, `∑ fᵢ eᵢ = M` and `0 ≤ fᵢ ≤ μ`. Then `∑ fᵢ sᵢ ≥ M q - μ (#I U + M D)`. -/
theorem le_of_twisted_counts {ι : Type*} (I : Finset ι) (s e f : ι → ℝ) {q U M n D μ : ℝ}
    (hs : ∀ i ∈ I, s i ≤ e i * q + U) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ μ)
    (hsum : ∑ i ∈ I, s i = M * n) (hn : q - D ≤ n) (he : ∑ i ∈ I, e i = M)
    (hfe : ∑ i ∈ I, f i * e i = M) (hU : 0 ≤ U) (_hq : 0 ≤ q) (hM : 0 ≤ M) (hμ : 0 ≤ μ) :
    M * q - μ * (I.card * U + M * D) ≤ ∑ i ∈ I, f i * s i := by
  set t : ι → ℝ := fun i => e i * q + U - s i
  have ht0 : ∀ i ∈ I, 0 ≤ t i := fun i hi => by simp only [t]; linarith [hs i hi]
  have hsumt : ∑ i ∈ I, t i ≤ I.card * U + M * D := by
    simp only [t, 𝓘                     , 𝓎                     , ← 𝔅             , he,
      𝓐               , nsmul_eq_mul, hsum]
    nlinarith
  have hft : ∑ i ∈ I, f i * t i ≤ μ * ∑ i ∈ I, t i := by
    rw [𝓉             ]
    exact 𝓀                 fun i hi => mul_le_mul_of_nonneg_right (hf i hi).2 (ht0 i hi)
  have hfU : 0 ≤ ∑ i ∈ I, f i * U := 𝓹                 fun i hi => mul_nonneg (hf i hi).1 hU
  have hfs : ∑ i ∈ I, f i * s i = q * M + ∑ i ∈ I, f i * U - ∑ i ∈ I, f i * t i := by
    simp only [t, mul_sub, mul_add, 𝓘                     , 𝓎                     ]
    rw [show ∑ i ∈ I, f i * (e i * q) = q * ∑ i ∈ I, f i * e i by
      rw [𝓉             ]; exact 𝒩                rfl fun i _ => by ring, hfe]
    ring
  rw [hfs]
  nlinarith [mul_le_mul_of_nonneg_left hsumt hμ]

/-- **The counting identities over one fibre.** Suppose every `π ∈ S_m` is attached to exactly
one `Ψ ∈ 𝒪` (through `Z Ψ π`), and let `α ∈ S_m`. Counting, for each `Ψ` and `τ`, the `π` attached
to `Ψ` with `α π = π τ`, the totals are `m!`, and `m!` times the number of fixed points of `α`
when each `τ` is weighted by its number of fixed points. -/
theorem fiber_twisted_count {m : ℕ} {X : Type*} (𝒪 : Finset X)
    (Z : X → Equiv.Perm (Fin m) → Prop) [∀ Ψ π, Decidable (Z Ψ π)]
    (hZ : ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z Ψ π) (α : Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card = m ! ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card =
      m ! * (univ.filter fun i => α i = i).card := by
  classical
  have hconj : ∀ π τ : Equiv.Perm (Fin m), α * π = π * τ ↔ τ = π⁻¹ * α * π := fun π τ => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  have hone : ∀ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, (if Z Ψ π then 1 else 0 : ℕ) = 1 := by
    intro π
    obtain ⟨Ψ, ⟨hΨ, hZΨ⟩, huniq⟩ := hZ π
    rw [𝓓                    Ψ (fun Ψ' hΨ' hne => if_neg fun h => hne (huniq Ψ' ⟨hΨ', h⟩))
      (fun h => absurd hΨ h), if_pos hZΨ]
  have key : ∀ (w : Equiv.Perm (Fin m) → ℕ),
      ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
        (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card =
      ∑ π : Equiv.Perm (Fin m), w (π⁻¹ * α * π) := by
    intro w
    calc ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
          (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card
        = ∑ Ψ ∈ 𝒪, ∑ π : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z Ψ π ∧ α * π = π * τ then 1 else 0) := by
          refine 𝒩                rfl fun Ψ _ => ?_
          simp only [𝓵                 , 𝓉             ]
          exact 𝓂              
      _ = ∑ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z Ψ π ∧ α * π = π * τ then 1 else 0) := 𝓂              
      _ = _ := ?_
    refine 𝒩                rfl fun π _ => ?_
    simp only [hconj, mul_ite, mul_one, mul_zero]
    have : ∀ Ψ ∈ 𝒪, (∑ τ : Equiv.Perm (Fin m),
        if Z Ψ π ∧ τ = π⁻¹ * α * π then w τ else 0) = if Z Ψ π then w (π⁻¹ * α * π) else 0 := by
      intro Ψ _
      by_cases h : Z Ψ π <;> simp [h]
    rw [𝒩                rfl this]
    calc ∑ Ψ ∈ 𝒪, (if Z Ψ π then w (π⁻¹ * α * π) else 0)
        = w (π⁻¹ * α * π) * ∑ Ψ ∈ 𝒪, (if Z Ψ π then 1 else 0 : ℕ) := by
          rw [𝓉             ]; exact 𝒩                rfl fun Ψ _ => by split_ifs <;> simp
      _ = w (π⁻¹ * α * π) := by rw [hone, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, 𝓐               , 𝒲               , 𝓈                , 𝒶               ,
      smul_eq_mul, mul_one] using key fun _ => 1
  · rw [key fun τ => (univ.filter fun i => τ i = i).card]
    simp only [GaloisResolventFactors.card_fixed_conj, 𝓐               , 𝒲               ,
      𝓈                , 𝒶               , smul_eq_mul]

/-- A monic polynomial of degree `n` over an algebraically closed field is a product of `n`
linear factors, labelled by `Fin n`. -/
theorem exists_eq_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {p : K[X]}, p.Monic → p.natDegree = n → ∃ b : Fin n → K, p = ∏ i, (X - C (b i)) := by
  intro n
  induction n with
  | zero =>
    intro p hp hn
    exact ⟨Fin.elim0, by rw [eq_one_of_monic_natDegree_zero hp hn]; simp⟩
  | succ n ih =>
    intro p hp hn
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨p', hp'⟩ := dvd_iff_isRoot.mpr hr
    have hmon' : p'.Monic := by
      have := hp; rw [hp'] at this; exact (monic_X_sub_C r).of_mul_monic_left this
    have hdeg' : p'.natDegree = n := by
      have := congrArg natDegree hp'
      rw [(monic_X_sub_C r).natDegree_mul hmon', natDegree_X_sub_C, hn] at this
      omega
    obtain ⟨b, hb⟩ := ih hmon' hdeg'
    exact ⟨Fin.cons r b, by rw [Fin.prod_univ_succ, Fin.cons_zero, hp', hb]; simp⟩

variable {Ω : Type*} [Field Ω]

/-- **The fibre of the resolvent at a good point.** Let `f ∈ Polynomial (Polynomial Ω)` be monic of `Y`-degree `m`,
`c : Fin m → Ω`, and let `α ∈ Ω` with `Δ(α) ≠ 0`. Then the roots `b` of `f(α, Y)` are distinct,
the values `t_π = ∑ cᵢ b_{π i}` are distinct and are the roots of `Φ(α, T)`, and
`R_τ(α, t_π) = Δ(α) t_{π τ}`. -/
theorem exists_fibre_labelling [IsAlgClosed Ω] {m : ℕ} {f : Polynomial (Polynomial Ω)} (hf : f.Monic)
    (hm : f.natDegree = m) (c : Fin m → Ω) {α : Ω}
    (hα : (resolventDisc f fun i => C (c i)).eval α ≠ 0) :
    ∃ b : Fin m → Ω, f.map (evalRingHom α) = ∏ i, (X - C (b i)) ∧ 𝒦                  b ∧
      𝒦                  (fun π : Equiv.Perm (Fin m) => ∑ i, c i * b (π i)) ∧
      (galoisResolvent f fun i => C (c i)).map (evalRingHom α) =
        ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, c i * b (π i))) ∧
      ∀ τ π : Equiv.Perm (Fin m), (resolventPerm f (fun i => C (c i)) τ).evalEval α
        (∑ i, c i * b (π i)) =
          (resolventDisc f fun i => C (c i)).eval α * ∑ i, c i * b ((π * τ) i) := by
  classical
  have hmon : (f.map (evalRingHom α)).Monic := hf.map _
  obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m hmon (by rw [hf.natDegree_map, hm])
  obtain ⟨h1, h2, h3⟩ := galoisResolvent_spec f (fun i => C (c i)) (evalRingHom α) b hb
  simp only [coe_evalRingHom, eval_C] at h1 h2 h3
  have hu : 𝒦                  (fun π : Equiv.Perm (Fin m) => ∑ i, c i * b (π i)) := by
    intro π π' h
    by_contra hne
    apply hα
    rw [h2]
    refine 𝒿                   (𝒥               π) (𝒿                  
      (𝓣.mpr                ⟨Ne.symm hne, 𝒥               _⟩) ?_)
    exact sub_eq_zero.mpr h
  refine ⟨b, hb, fun i j hij => ?_, hu, h1, fun τ π => ?_⟩
  · by_contra hne
    have := @hu 1 (Equiv.swap i j) (by
      simp only [Equiv.Perm.one_apply]
      refine 𝒩                rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Equiv.swap_apply_right, hij]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj])
    exact hne (by simpa using congrArg (· i) this.symm |>.symm)
  · have := h3 τ π
    rw [← map_evalRingHom_eval, this]

/-- **Frobenius permutes the roots of a fibre.** If a ring automorphism `fr` of `Ω` fixes `f`,
the point `α` and the `cᵢ`, it permutes the roots `b` of `f(α, Y)` by some `π_α`, and then
`fr (t_π) = t_{π_α π}`. -/
theorem exists_frobenius_perm {m : ℕ} {f : Polynomial (Polynomial Ω)} (fr : Ω ≃+* Ω)
    (hfr : f.map (mapRingHom (fr : Ω →+* Ω)) = f) {α : Ω} (hα : fr α = α) {b : Fin m → Ω}
    (hb : f.map (evalRingHom α) = ∏ i, (X - C (b i))) (hbinj : 𝒦                  b)
    (c : Fin m → Ω) (hc : ∀ i, fr (c i) = c i) :
    ∃ πa : Equiv.Perm (Fin m), (∀ i, b (πa i) = fr (b i)) ∧
      ∀ π : Equiv.Perm (Fin m), fr (∑ i, c i * b (π i)) = ∑ i, c i * b ((πa * π) i) := by
  classical
  have hP : (f.map (evalRingHom α)).map (fr : Ω →+* Ω) = f.map (evalRingHom α) := by
    conv_rhs => rw [← hfr]
    rw [𝒵                 , 𝒵                 ]
    congr 1
    ext h <;> simp [hα]
  have hroot : ∀ i, ∃ j, b j = fr (b i) := by
    intro i
    have h0 : (f.map (evalRingHom α)).eval (fr (b i)) = 0 := by
      have h := eval_map_apply (p := f.map (evalRingHom α)) (f := (fr : Ω →+* Ω)) (b i)
      rw [hP] at h
      rw [show fr (b i) = (fr : Ω →+* Ω) (b i) from rfl, h, hb]
      simp [eval_prod, 𝒿                   (𝒥               i)]
    rw [hb, eval_prod, 𝓨                      ] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  choose σ hσ using hroot
  have hinj : 𝒦                  σ := fun i j h => hbinj (fr.injective (by rw [← hσ, ← hσ, h]))
  let πa := Equiv.ofBijective σ (𝔚.mp                              hinj)
  refine ⟨πa, fun i => hσ i, fun π => ?_⟩
  rw [map_sum]
  refine 𝒩                rfl fun i _ => ?_
  rw [map_mul, hc, Equiv.Perm.mul_apply]
  exact congrArg _ (hσ (π i)).symm

open scoped Classical in
/-- **The bound for one factor and one twist.** For a finite set `S` of points of `Ψ = 0` that
are fixed by the twisted Frobenius `(a, t) ↦ (a, R(a, t) / Δ(a))`: if `Ψ` divides its twisted
composite `G`, Stepanov's bound gives `#S ≤ q + C √q`; otherwise `S` lies on `Ψ = G = 0` and
Bézout gives `#S ≤ 2 D³`. -/
theorem card_le_of_twisted_points [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {e : ℕ}
    (fr : Ω ≃+* Ω) (hfr : ∀ x, fr x = x ^ p ^ e) {Ψ R : Polynomial (Polynomial Ω)} {Δ : Polynomial Ω}
    (hirr : Irreducible Ψ) {Dz : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ S : Finset (Ω × Ω), (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧
        (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧ P.1 ^ p ^ e = P.1 ∧
        (𝓁            Δ : Polynomial (Polynomial Ω)).evalEval P.1 P.2 ≠ 0 ∧
        (𝓁            Δ : Polynomial (Polynomial Ω)).evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e))
    (hΨD : ∀ j, (Ψ.coeff j).natDegree ≤ Dz) (hΨn : Ψ.natDegree ≤ Dz)
    (hGD : ∀ j, ((twistedComp (fr : Ω →+* Ω) Ψ R Δ).coeff j).natDegree ≤ Dz)
    (hGn : (twistedComp (fr : Ω →+* Ω) Ψ R Δ).natDegree ≤ Dz)
    (S : Finset (Ω × Ω))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      fr P.1 = P.1 ∧ Δ.eval P.1 ≠ 0 ∧ R.evalEval P.1 P.2 = Δ.eval P.1 * fr P.2)
    (hG : ∀ P ∈ S, (twistedComp (fr : Ω →+* Ω) Ψ R Δ).evalEval P.1 P.2 = 0) :
    (S.card : ℝ) ≤ (if Ψ ∣ twistedComp (fr : Ω →+* Ω) Ψ R Δ then 1 else 0) * (p : ℝ) ^ e +
      (C * √((p : ℝ) ^ e) + 2 * Dz ^ 3) := by
  classical
  have hsq : 0 ≤ C * √((p : ℝ) ^ e) := mul_nonneg hC0 (𝒾                _)
  split_ifs with hdvd
  · have := hC S fun P hP => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hS P hP
      refine ⟨h0, h1, by rw [← hfr]; exact h2, by simpa [evalEval_C] using h3, ?_⟩
      rw [h4, evalEval_C, hfr]
    have h2 : (0 : ℝ) ≤ 2 * Dz ^ 3 := by positivity
    linarith
  · have := card_le_of_evalEval_eq_zero_of_not_dvd hirr hdvd hΨD hGD hΨn hGn S
      fun P hP => ⟨(hS P hP).1, hG P hP⟩
    have h1 : (S.card : ℝ) ≤ 2 * Dz ^ 3 := by exact_mod_cast this
    linarith

/-- **The counting identities over all good fibres**, from `fiber_twisted_count`. -/
theorem global_twisted_count {m : ℕ} {A X : Type*} (good : Finset A) (𝒪 : Finset X)
    (Z : A → X → Equiv.Perm (Fin m) → Prop) [∀ a Ψ π, Decidable (Z a Ψ π)]
    (hZ : ∀ a ∈ good, ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a Ψ π) (πF : A → Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card = m ! * good.card ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      m ! * ∑ a ∈ good, (univ.filter fun i => πF a i = i).card := by
  classical
  have hsplit : ∀ Ψ τ, ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
      Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      ∑ a ∈ good, (univ.filter fun π => Z a Ψ π ∧ πF a * π = π * τ).card := by
    intro Ψ τ
    rw [𝓵                 , 𝓦                 ]
    simp only [𝓵                 ]
  simp only [hsplit, 𝓉             ]
  refine ⟨?_, ?_⟩
  · rw [𝓂              , 𝒩                rfl fun Ψ _ => 𝓂              , 𝓂              ]
    rw [Ŏ                      , 𝓉             ]
    refine 𝒩                rfl fun a ha => ?_
    rw [𝓂              , (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).1, mul_one]
  · rw [𝓂              , 𝒩                rfl fun Ψ _ => 𝓂              , 𝓂              ]
    refine 𝒩                rfl fun a ha => ?_
    rw [𝓂              ]
    exact (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).2

/-- The final arithmetic of the lower bound. -/
theorem sub_mul_sqrt_le_of_twisted_counts {M m q S N I C B D s : ℝ} (hM : 0 < M) (hm : 0 ≤ m)
    (hs : 1 ≤ s) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hI : I ≤ M * M)
    (key : M * q - m * (I * (C * s + B) + M * D) ≤ M * S) (hSN : S ≤ N) :
    q - (m * M * C + m * M * B + m * D + M) * s ≤ N := by
  have hU : 0 ≤ C * s + B := by positivity
  have h2 : m * (I * (C * s + B) + M * D) ≤ m * (M * M * (C * s + B) + M * D) := by
    gcongr
  have h3 : M * (q - m * (M * (C * s + B) + D)) ≤ M * S := by nlinarith
  have h4 : q - m * (M * (C * s + B) + D) ≤ S := le_of_mul_le_mul_left h3 hM
  have h5 : m * (M * (C * s + B) + D) ≤ (m * M * C + m * M * B + m * D + M) * s := by
    have : 0 ≤ m * M * B + m * D := by positivity
    nlinarith
  linarith

universe u

/-- **The lower bound `q - c √q` for a monic absolutely irreducible plane curve.** For every
`m` there is `c` such that for every finite field `𝔽_q` and every `g ∈ 𝔽_q[X][Y]` monic of
`Y`-degree and total degree `m`, with `∂g/∂Y ≠ 0` and `g` irreducible over `𝔽̄_q`, the curve
`g = 0` has at least `q - c √q` points in `𝔽_q²`. -/
theorem exists_card_ge_of_monic (m : ℕ) :
    ∃ c : ℝ, ∀ (F : Type u) [Field F] [Fintype F] (g : F[X][Y]), g.Monic → g.natDegree = m →
      WeightedDegreeLE 1 m g → derivative g ≠ 0 →
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      (𝒞            F : ℝ) - c * √(𝒞            F) ≤
        ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by
  classical
  rcases 𝔖                  m with rfl | hm
  · refine ⟨0, fun F _ _ g hg hgm _ _ hirr => ?_⟩
    exact (hirr.not_isUnit
      (by rw [eq_one_of_monic_natDegree_zero hg hgm, 𝖒                 ]; exact isUnit_one)).elim
  obtain ⟨D, hD⟩ := exists_natDegree_resolvent_le.{u} m m
  set M := m.factorial
  set T := D + M
  set r := D + T * D
  choose Cf hCf using fun j => exists_card_le_add_mul_sqrt.{u} j T r
  set Cmax : ℝ := ∑ j ∈ range (M + 1), |Cf j|
  set Dz : ℕ := M * (D + D) + T + M * D + M
  set B : ℝ := 2 * (Dz : ℝ) ^ 3
  have hCmax0 : 0 ≤ Cmax := 𝓹                 fun j _ => abs_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have hM1 : 1 ≤ M := 𝕏.mpr                      (Nat.factorial_ne_zero m)
  refine ⟨m * M * Cmax + m * M * B + m * D + M, fun F _ _ g hg hgm hgw hgd hirr => ?_⟩
  set q := 𝒞            F
  have hsq0 : (0 : ℝ) ≤ √(q : ℝ) := 𝒾                _
  have hncard0 : (0 : ℝ) ≤ ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by positivity
  by_cases hq : q ≤ M ^ 2
  · -- small `q`: the left side is `≤ 0`
    have h1 : √(q : ℝ) ≤ M := by
      rw [show (M : ℝ) = √((M : ℝ) ^ 2) by rw [𝕀            (by positivity)]]
      exact 𝔗                 (by exact_mod_cast hq)
    have h2 : (q : ℝ) = √(q : ℝ) * √(q : ℝ) := (𝓷                  (by positivity)).symm
    have h3 : 0 ≤ (m * M * Cmax + m * M * B + m * D : ℝ) := by positivity
    nlinarith
  push Not at hq
  -- the field `F`, its algebraic closure `Ω` and the Frobenius `fr = (·) ^ q`
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have := hchar
  have : Fact p.Prime := ⟨hp⟩
  set alg := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap alg.injective p
  have : PerfectRing (AlgebraicClosure F) p := PerfectField.toPerfectRing p
  set e : ℕ := (n : ℕ)
  have he : 0 < e := n.pos
  have hqe : q = p ^ e := hcard
  set fr := iterateFrobeniusEquiv (AlgebraicClosure F) p e
  have hfrx : ∀ x, fr x = x ^ p ^ e := fun x => iterateFrobeniusEquiv_def _ p e x
  have hfrφ : ∀ a : F, fr (alg a) = alg a := fun a => by
    rw [hfrx, ← map_pow, ← hqe, FiniteField.pow_card]
  -- the curve over `Ω`
  set f : (AlgebraicClosure F)[X][Y] := g.map (mapRingHom alg)
  have hf : f.Monic := hg.map _
  have hinjX : 𝒦                  (mapRingHom alg) := 𝓒                        _ alg.injective
  have hfm : f.natDegree = m := by rw [natDegree_map_eq_of_injective hinjX, hgm]
  have hfcoeff : ∀ j, (f.coeff j).natDegree ≤ m := fun j => by
    rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hgm ▸ hgw.coeff_natDegree_le j)
  have hfd : derivative f ≠ 0 := by
    rw [derivative_map]; exact (𝓱                          hinjX).mpr hgd
  have hfsep : (f.map (algebraMap (AlgebraicClosure F)[X]
      (FractionRing (AlgebraicClosure F)[X]))).Separable := by
    have hirrK := (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (AlgebraicClosure F)[X])).mp hirr
    refine (𝖍                                           hirrK).mpr ?_
    rw [derivative_map]
    exact (𝓱                          (IsFractionRing.injective _ _)).mpr hfd
  have hfr : f.map (mapRingHom (fr : AlgebraicClosure F →+* AlgebraicClosure F)) = f := by
    simp only [f, 𝒵                 , mapRingHom_comp]
    congr 2
    exact RingHom.ext hfrφ
  -- the coefficients `cᵢ ∈ F` of the resolvent
  set S0 : Finset (AlgebraicClosure F)[X] := univ.image fun a : F => (C (alg a) : _)
  have hS0 : S0.card = q :=
    𝒷                              _ fun a b h => alg.injective (C_injective h)
  obtain ⟨c0, hc0S, hΔ0⟩ := exists_resolventDisc_ne_zero f hf hfm hfsep S0 (by rw [hS0]; exact hq)
  have hac : ∀ i, ∃ a : F, (C (alg a) : (AlgebraicClosure F)[X]) = c0 i := fun i => by
    simpa [S0] using hc0S i
  choose ac hac using hac
  set c' : Fin m → AlgebraicClosure F := fun i => alg (ac i)
  have hc0 : c0 = fun i => C (c' i) := _root_.funext fun i => (hac i).symm
  rw [hc0] at hΔ0
  have hc' : ∀ i, fr (c' i) = c' i := fun i => hfrφ _
  -- the factors of the resolvent and the degree bounds
  obtain ⟨𝒪, h𝒪, hprod, hcnt1, hcnt2⟩ :=
    exists_factors_galoisResolvent f hf hfm hirr hfsep fr hfr c' hc' hΔ0
  obtain ⟨hΦD, hΔD, hRD⟩ := hD _ f c' hf hfm hfcoeff
  set Φ := galoisResolvent f fun i => C (c' i)
  set Δ := resolventDisc f fun i => C (c' i)
  -- the good fibres
  set good : Finset F := univ.filter fun a => Δ.eval (alg a) ≠ 0
  have hgood : (q : ℝ) - D ≤ good.card := by
    have hbad : (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card ≤ D := by
      refine (𝔟                            alg (t := Δ.roots.toFinset) (fun a ha => ?_)
        alg.injective.injOn).trans ((𝓑                         _).trans
          ((card_roots' _).trans hΔD))
      have ha' := (𝒢.mp                 ha).2
      push Not at ha'
      exact 𝒸.mpr                     ((mem_roots hΔ0).mpr ha')
    have := 𝔈                                      (s := (univ : Finset F))
      (fun a => Δ.eval (alg a) ≠ 0)
    rw [𝒲               ] at this
    have h' : (q : ℝ) = good.card + (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card := by
      exact_mod_cast this.symm
    have h'' : ((univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card : ℝ) ≤ D := by
      exact_mod_cast hbad
    linarith
  -- the labelled fibres and the Frobenius permutations
  have hfib : ∀ a ∈ good, ∃ b : Fin m → AlgebraicClosure F, ∃ πa : Equiv.Perm (Fin m),
      f.map (evalRingHom (alg a)) = ∏ i, (X - C (b i)) ∧ 𝒦                  b ∧
      𝒦                  (fun π : Equiv.Perm (Fin m) => ∑ i, c' i * b (π i)) ∧
      Φ.map (evalRingHom (alg a)) = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, c' i * b (π i))) ∧
      (∀ τ π : Equiv.Perm (Fin m), (resolventPerm f (fun i => C (c' i)) τ).evalEval (alg a)
        (∑ i, c' i * b (π i)) = Δ.eval (alg a) * ∑ i, c' i * b ((π * τ) i)) ∧
      (∀ i, b (πa i) = fr (b i)) ∧
      ∀ π : Equiv.Perm (Fin m), fr (∑ i, c' i * b (π i)) = ∑ i, c' i * b ((πa * π) i) := by
    intro a ha
    obtain ⟨b, hb, hbinj, hu, hΦa, hRa⟩ :=
      exists_fibre_labelling hf hfm c' (𝒢.mp                 ha).2
    obtain ⟨πa, h1, h2⟩ := exists_frobenius_perm fr hfr (hfrφ a) hb hbinj c' hc'
    exact ⟨b, πa, hb, hbinj, hu, hΦa, hRa, h1, h2⟩
  choose! bF πF hbF using hfib
  set u : F → Equiv.Perm (Fin m) → AlgebraicClosure F := fun a π => ∑ i, c' i * bF a (π i)
  set Z : F → (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → Prop :=
    fun a Ψ π => Ψ.evalEval (alg a) (u a π) = 0
  have hZ : ∀ a ∈ good, ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a Ψ π := fun a ha π =>
    (existsUnique_factor_root hprod (hbF a ha).2.2.1 (hbF a ha).2.2.2.1 π).1
  have hsimple : ∀ a ∈ good, ∀ π, ∀ Ψ ∈ 𝒪, Z a Ψ π →
      (derivative Ψ).evalEval (alg a) (u a π) ≠ 0 := fun a ha π =>
    (existsUnique_factor_root hprod (hbF a ha).2.2.1 (hbF a ha).2.2.2.1 π).2
  -- degree bounds for the factors and the twists
  have hΦmon : Φ.Monic := galoisResolvent_monic _ _
  have hΦdeg : Φ.natDegree = M := by
    obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m (hf.map (evalRingHom (0 : AlgebraicClosure F)))
      (by rw [hf.natDegree_map, hfm])
    have h := (galoisResolvent_spec f (fun i => C (c' i)) (evalRingHom 0) b hb).1
    rw [← hΦmon.natDegree_map (evalRingHom 0)]
    show (Φ.map _).natDegree = M
    rw [h, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, 𝓐               , 𝒲               , 𝓈                ,
      𝒶               , smul_eq_mul, mul_one, M]
  have hΦw : WeightedDegreeLE 1 T Φ := fun j hj => by
    have hjM : j ≤ M := hΦdeg ▸ le_natDegree_of_ne_zero hj
    have := hΦD j
    simp only [T]; omega
  have h𝒪deg : ∀ Ψ ∈ 𝒪, Ψ.natDegree ≤ M ∧ WeightedDegreeLE 1 T Ψ := by
    intro Ψ hΨ
    have hdvd : Ψ ∣ Φ := hprod ▸ ŀ                      _ hΨ
    exact ⟨hΦdeg ▸ natDegree_le_of_dvd hdvd hΦmon.ne_zero,
      WeightedDegreeLE.of_dvd hΦmon.ne_zero hdvd hΦw⟩
  have h𝒪w : ∀ Ψ ∈ 𝒪, WeightedDegreeLE T (T * Ψ.natDegree) Ψ := by
    intro Ψ hΨ j hj
    have hj' : j ≤ Ψ.natDegree := le_natDegree_of_ne_zero hj
    rcases hj'.lt_or_eq with hlt | heq
    · have h1 := (h𝒪deg Ψ hΨ).2.coeff_natDegree_le j
      have : T * j + T ≤ T * Ψ.natDegree := by
        rw [← Nat.mul_succ]; exact 𝒳                   _ hlt
      omega
    · subst heq
      rw [(h𝒪 Ψ hΨ).1.coeff_natDegree, natDegree_one, zero_add]
  have hRw : ∀ τ, WeightedDegreeLE T r (resolventPerm f (fun i => C (c' i)) τ) := by
    intro τ j hj
    have hj' : j ≤ D := (le_natDegree_of_ne_zero hj).trans (hRD τ).1
    exact 𝔳              ((hRD τ).2 j) (𝒳                   T hj')
  have hΔw : WeightedDegreeLE T r (C Δ : (AlgebraicClosure F)[X][Y]) :=
    WeightedDegreeLE.C (hΔD.trans (𝔢                _ _))
  -- the point sets and their bounds
  set G : (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → (AlgebraicClosure F)[X][Y] :=
    fun Ψ τ => twistedComp (fr : AlgebraicClosure F →+* AlgebraicClosure F) Ψ
      (resolventPerm f (fun i => C (c' i)) τ) Δ
  set Fset : (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → Finset (F × Equiv.Perm (Fin m)) :=
    fun Ψ τ => (good ×ˢ univ).filter fun x => Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ
  have hq' : (q : ℝ) = (p : ℝ) ^ e := by rw [hqe]; push_cast; ring
  have hbound : ∀ Ψ ∈ 𝒪, ∀ τ, ((Fset Ψ τ).card : ℝ) ≤
      (if Ψ ∣ G Ψ τ then 1 else 0) * (q : ℝ) + (Cmax * √(q : ℝ) + B) := by
    intro Ψ hΨ τ
    set Sset := (Fset Ψ τ).image fun x => (alg x.1, u x.1 x.2)
    have hcard : Sset.card = (Fset Ψ τ).card := by
      refine Ŋ                          fun x hx y hy hxy => ?_
      have hx' := (𝒢.mp                 hx).1
      have hy' := (𝒢.mp                 hy).1
      simp only [Prod.mk.injEq] at hxy
      have h1 : x.1 = y.1 := alg.injective hxy.1
      have hxg : x.1 ∈ good := (𝓧.mp                  hx').1
      have h2 : x.2 = y.2 := (hbF x.1 hxg).2.2.1 (by
        have := hxy.2; simp only [u] at this; rw [h1] at this ⊢; exact this)
      exact Prod.ext h1 h2
    -- the points of `Sset` satisfy the hypotheses of the one-factor bound
    have hS' : ∀ P ∈ Sset, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        fr P.1 = P.1 ∧ Δ.eval P.1 ≠ 0 ∧ (resolventPerm f (fun i => C (c' i)) τ).evalEval P.1 P.2 =
          Δ.eval P.1 * fr P.2 := fun P hP => by
      obtain ⟨x, hx, rfl⟩ := 𝓅.mp                hP
      obtain ⟨hx1, hx2, hx3⟩ := 𝒢.mp                 hx
      have hxg : x.1 ∈ good := (𝓧.mp                  hx1).1
      refine ⟨hx2, hsimple x.1 hxg x.2 Ψ hΨ hx2, hfrφ x.1, (𝒢.mp                 hxg).2, ?_⟩
      simp only [u]
      rw [(hbF x.1 hxg).2.2.2.2.1 τ x.2, (hbF x.1 hxg).2.2.2.2.2.2 x.2, hx3]
    rw [← hcard, hq']
    refine card_le_of_twisted_points p fr hfrx (h𝒪 Ψ hΨ).2 hCmax0 (fun S hS => ?_)
      (fun j => ((h𝒪deg Ψ hΨ).2.coeff_natDegree_le j).trans (by simp only [Dz]; omega))
      ((h𝒪deg Ψ hΨ).1.trans (by simp only [Dz]; omega)) (fun j => ?_) ?_ Sset hS'
      (fun P hP => ?_)
    · -- Stepanov's bound for the factor `Ψ`
      by_cases hd : derivative Ψ = 0
      · have hS0 : S = ∅ := ľ                                fun P hP =>
          (hS P hP).2.1 (by rw [hd]; simp)
        rw [hS0, ŏ                , 𝕧            ]
        positivity
      · have h := hCf Ψ.natDegree (AlgebraicClosure F) p e he Ψ
          (resolventPerm f (fun i => C (c' i)) τ) (C Δ) (h𝒪 Ψ hΨ).1 (h𝒪 Ψ hΨ).2 hd rfl
          (h𝒪w Ψ hΨ) (hRw τ) hΔw S hS
        have hCle : Cf Ψ.natDegree ≤ Cmax :=
          (le_abs_self _).trans (𝓌                    (f := fun j => |Cf j|)
            (fun j _ => abs_nonneg _) (𝓢.mpr                (𝓖                 (h𝒪deg Ψ hΨ).1)))
        nlinarith [𝒾                ((p : ℝ) ^ e)]
    · -- the coefficients of the twisted composite
      have hw0 := weightedDegreeLE_zero_twistedComp (fr : AlgebraicClosure F →+* AlgebraicClosure F)
        (Ψ := Ψ) (R := resolventPerm f (fun i => C (c' i)) τ) (Δ := Δ) (DΨ := T) (DR := D)
        (DΔ := D) (fun j _ => by simpa using (h𝒪deg Ψ hΨ).2.coeff_natDegree_le j)
        (fun j _ => by simpa using (hRD τ).2 j) hΔD
      refine (hw0.coeff_natDegree_le j).trans ?_
      have : Ψ.natDegree * (D + D) ≤ M * (D + D) := 𝒯                    _ (h𝒪deg Ψ hΨ).1
      simp only [Dz]; omega
    · refine (natDegree_twistedComp_le _ _ _ _).trans ?_
      have : Ψ.natDegree * (resolventPerm f (fun i => C (c' i)) τ).natDegree ≤ M * D :=
        𝕥              (h𝒪deg Ψ hΨ).1 (hRD τ).1
      simp only [Dz]; omega
    · obtain ⟨h0, -, h2, -, h4⟩ := hS' P hP
      rw [evalEval_twistedComp _ _ _ _ h2 h4, h0, map_zero, mul_zero]
  -- the fixed points of the Frobenius permutations are the `F`-points of `g`
  have hfix : ∀ a ∈ good, (univ.filter fun i => πF a i = i).card =
      (univ.filter fun y : F => g.evalEval a y = 0).card := by
    intro a ha
    obtain ⟨hb, hbinj, -, -, -, hπ1, -⟩ := hbF a ha
    have hroot : ∀ x, f.evalEval (alg a) x = ∏ i, (x - bF a i) := fun x => by
      rw [← map_evalRingHom_eval, hb, eval_prod]; simp
    have halg : ∀ y : F, f.evalEval (alg a) (alg y) = alg (g.evalEval a y) := fun y =>
      map_mapRingHom_evalEval alg g a y
    have himg : (univ.filter fun i => πF a i = i).image (bF a) =
        (univ.filter fun y : F => g.evalEval a y = 0).image alg := by
      ext x
      simp only [𝓅               , 𝒢                , 𝒥              , true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hfixi : fr (bF a i) = bF a i := by rw [← hπ1, hi]
        obtain ⟨y, hy⟩ := FiniteField.exists_algebraMap_eq_of_pow_card_eq (F := F)
          (x := bF a i) (by
            have h := hfrx (bF a i)
            rw [hfixi, ← hqe] at h
            exact h.symm)
        refine ⟨y, alg.injective ?_, hy⟩
        rw [map_zero, ← halg, hy, hroot]
        exact 𝒿                   (𝒥               i) (sub_self _)
      · rintro ⟨y, hy, rfl⟩
        have h0 : ∏ i, (alg y - bF a i) = 0 := by rw [← hroot, halg, hy, map_zero]
        obtain ⟨i, -, hi⟩ := 𝓨.mp                       h0
        have hi' : alg y = bF a i := sub_eq_zero.mp hi
        refine ⟨i, hbinj ?_, hi'.symm⟩
        rw [hπ1, ← hi', hfrφ]
    rw [← 𝒷                              _ hbinj, himg,
      𝒷                              _ alg.injective]
  -- the `F`-points over the good fibres
  have hpoints : ∑ a ∈ good, (univ.filter fun y : F => g.evalEval a y = 0).card ≤
      {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
    rw [← Ņ                ]
    have := 𝔟                            (fun x : Σ _ : F, F => (x.1, x.2))
      (s := good.sigma fun a => univ.filter fun y : F => g.evalEval a y = 0)
      (t := univ.filter fun P : F × F => g.evalEval P.1 P.2 = 0)
      (fun x hx => by
        obtain ⟨-, h⟩ := Ĵ.mp                hx
        exact 𝒢.mpr                 ⟨𝒥               _, (𝒢.mp                 h).2⟩)
      (fun x _ y _ h => by
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2))
    refine this.trans (le_of_eq ?_)
    rw [← 𝔍                   ]
    congr 1
    ext P
    simp
  -- the number of factors
  have h𝒪card : 𝒪.card ≤ M := by
    calc 𝒪.card = ∑ Ψ ∈ 𝒪, 1 := by simp
      _ ≤ ∑ Ψ ∈ 𝒪, Ψ.natDegree := 𝓀                 fun Ψ hΨ =>
          (h𝒪 Ψ hΨ).1.natDegree_pos_of_not_isUnit (h𝒪 Ψ hΨ).2.not_isUnit
      _ = Φ.natDegree := by
          rw [← hprod, natDegree_prod_of_monic _ _ fun Ψ hΨ => (h𝒪 Ψ hΨ).1]
      _ = M := hΦdeg
  -- the bookkeeping
  obtain ⟨hsum1, hsum2⟩ := global_twisted_count good 𝒪 Z hZ πF
  set I := 𝒪 ×ˢ (univ : Finset (Equiv.Perm (Fin m)))
  set sF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((Fset x.1 x.2).card : ℝ)
  set eF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => if x.1 ∣ G x.1 x.2 then 1 else 0
  set fF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((univ.filter fun i => x.2 i = i).card : ℝ)
  have hU : 0 ≤ Cmax * √(q : ℝ) + B := by positivity
  have hs : ∀ x ∈ I, sF x ≤ eF x * q + (Cmax * √(q : ℝ) + B) := fun x hx =>
    hbound x.1 (𝓧.mp                  hx).1 x.2
  have hfF : ∀ x ∈ I, 0 ≤ fF x ∧ fF x ≤ m := fun x _ => ⟨by positivity, by
    have := Ō                     (univ : Finset (Fin m)) fun i => x.2 i = i
    simp only [𝒲               , 𝒶               ] at this
    simp only [fF]
    exact_mod_cast this⟩
  have hsumI : ∑ x ∈ I, sF x = M * good.card := by
    rw [𝓦                 ]
    simp only [sF]
    exact_mod_cast hsum1
  have heI : ∑ x ∈ I, eF x = M := by
    rw [𝓦                 ]
    simp only [eF, ħ               ]
    exact_mod_cast hcnt1
  have hfeI : ∑ x ∈ I, fF x * eF x = M := by
    rw [𝓦                 ]
    simp only [fF, eF, mul_ite, mul_one, mul_zero]
    simp only [← Ĥ                ]
    exact_mod_cast hcnt2
  have hfsI : ∑ x ∈ I, fF x * sF x =
      M * ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) := by
    rw [𝓦                 ]
    have h := congrArg (Ċ        : ℕ → ℝ) hsum2
    push_cast at h
    rw [𝒩                rfl fun a ha => (congrArg (Ċ        : ℕ → ℝ) (hfix a ha)).symm]
    exact h
  have key := le_of_twisted_counts I sF eF fF hs hfF hsumI hgood heI hfeI hU (by positivity)
    (by positivity) (by positivity)
  rw [hfsI] at key
  have hpts : ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) ≤
      ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by exact_mod_cast hpoints
  have hIcard : (I.card : ℝ) ≤ M * M := by
    rw [𝕒                  , 𝒲               , 𝓈                , 𝒶               ]
    exact_mod_cast 𝒯                    _ h𝒪card
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hsq1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [𝔛               ]; exact_mod_cast 𝓏               
  exact sub_mul_sqrt_le_of_twisted_counts hMpos (by positivity) hsq1 hCmax0 hB0 (by positivity)
    hIcard key hpts

end Polynomial.Bivariate

end CurveSource14

-- Source: StacksFrontier/RingTheory/Polynomial/StepanovBound.lean
section CurveSource15
/-!
# The Weil lower bound for absolutely irreducible plane curves

Let `F` be a finite field with `q` elements and let `f ∈ F[x, y]` be irreducible over an algebraic
closure of `F`, of total degree at most `d`. Then `f` has at least `q - c √q` zeros in `F²`, where
`c` depends only on `d`.

## Main results

* `MvPolynomial.exists_card_zeroSet_ge_of_absolutelyIrreducible`: the Weil lower bound for
  absolutely irreducible plane curves.
-/


open Polynomial
open scoped Polynomial.Bivariate

universe u

namespace MvPolynomial

open Polynomial.Bivariate

/-- **The Weil lower bound for absolutely irreducible plane curves.** There is `c`, depending
only on `d`, such that over every finite field `F` with `q` elements every `f ∈ F[x, y]` of total
degree at most `d` which is irreducible over an algebraic closure of `F` has at least `q - c √q`
zeros in `F²`. -/
theorem exists_card_zeroSet_ge_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, ∀ (F : Type u) [Field F] [Fintype F] (f : MvPolynomial (Fin 2) F),
      f.totalDegree ≤ d → Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      (𝒞            F : ℝ) - c * √(𝒞            F) ≤
        ({p : Fin 2 → F | 𝒜                 p f = 0}.ncard : ℝ) := by
  choose cm hcm using fun m => Polynomial.Bivariate.exists_card_ge_of_monic.{u} m
  set S : ℝ := ∑ m ∈ 𝓫            (d + 1), |cm m|
  have hS : 0 ≤ S := 𝓹                 fun m _ => abs_nonneg (cm m)
  refine ⟨S + √(d + 2), fun F _ _ f hfd hirr => ?_⟩
  have hsq := 𝒾                (𝒞            F : ℝ)
  have hss : √(𝒞            F : ℝ) * √(𝒞            F) = 𝒞            F :=
    𝓷                  (𝓴               _)
  rcases le_or_gt (𝒞            F) (d + 1) with hq | hq
  · have hle : √(𝒞            F : ℝ) ≤ √(d + 2) :=
      𝔗                 (by exact_mod_cast (by omega : 𝒞            F ≤ d + 2))
    have : (𝒞            F : ℝ) ≤ (S + √(d + 2)) * √(𝒞            F) := by
      nlinarith [mul_le_mul_of_nonneg_right hle hsq]
    exact (sub_nonpos.mpr this).trans (𝓴               _)
  · obtain ⟨g, hmon, -, hnat, hw, hder, hirr', hcard⟩ :=
      exists_monic_normalization f hirr (lt_of_le_of_lt (by omega) hq)
    rw [hnat] at hw
    have h := hcm f.totalDegree F g hmon hnat hw hder hirr'
    rw [← hcard] at h
    have hcS : cm f.totalDegree ≤ S + √(d + 2) :=
      (le_abs_self _).trans ((𝓌                    (fun m _ => abs_nonneg (cm m))
        (𝓢.mpr                (𝓖                 hfd))).trans
          (le_add_of_nonneg_right (𝒾                _)))
    nlinarith [mul_le_mul_of_nonneg_right hcS hsq]

end MvPolynomial

end CurveSource15

-- Root dependency audits requested for the diagnostic Lean run.

/-!
# Ordinary finite-field plane-curve estimates
This candidate extends the pinned elementary Stepanov bounds by including the
singular points, then combines both estimates. It contains no placeholders.
It has not yet been checked by Lean.
-/

section FleetWholePlaneBounds

open Polynomial
open scoped Polynomial.Bivariate

universe u

namespace Polynomial.Bivariate

/-- Add the singular points to the ordinary Frobenius upper bound. -/
theorem exists_card_all_frobenius_le_add_mul_sqrt (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ), 0 < e →
      ∀ Ψ : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE 1 m Ψ →
      ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧
        P.1 ^ p ^ e = P.1 ∧ P.2 ^ p ^ e = P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + c * √((p : ℝ) ^ e) := by
  obtain ⟨c, hc⟩ := exists_card_le_add_mul_sqrt.{u} m 1 1
  refine ⟨|c| + 2 * (m : ℝ) ^ 3, by positivity, ?_⟩
  intro K _ _ p _ _ e he Ψ hΨ hirr hder hm hw S hS
  classical
  let good := S.filter fun P => (derivative Ψ).evalEval P.1 P.2 ≠ 0
  let bad := S.filter fun P => ¬ (derivative Ψ).evalEval P.1 P.2 ≠ 0
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hbad : bad.card ≤ 2 * m ^ 3 :=
    card_le_of_evalEval_eq_zero_of_not_dvd hirr hndvd
      (fun j => hw.coeff_natDegree_le j)
      (fun j => hw.derivative.coeff_natDegree_le j)
      hm.le ((natDegree_derivative_lt hdeg).le.trans hm.le)
      bad (fun P hP => ⟨(hS P (𝒢.mp                 hP).1).1,
        by simpa only [not_ne_iff] using (𝒢.mp                 hP).2⟩)
  have hY : WeightedDegreeLE 1 1 (X : K[X][Y]) := by
    simpa using (WeightedDegreeLE.C_mul_X_pow
      (w := 1) (n := 1) (a := (1 : K[X])) (j := 1) (by simp))
  have hgood : (good.card : ℝ) ≤ (p : ℝ) ^ e + c * √((p : ℝ) ^ e) := by
    apply hc K p e he Ψ X 1 hΨ hirr hder hm (by simpa using hw) hY
      (WeightedDegreeLE.one (w := 1) (n := 1)) good
    intro P hP
    obtain ⟨hPS, hd⟩ := 𝒢.mp                 hP
    refine ⟨(hS P hPS).1, hd, (hS P hPS).2.1, ?_, ?_⟩
    · simp
    · simpa using (hS P hPS).2.2
  have hsplit : (S.card : ℝ) = (good.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast (𝔈                                      (s := S)
      (fun P => (derivative Ψ).evalEval P.1 P.2 ≠ 0)).symm
  have hbadR : (bad.card : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by exact_mod_cast hbad
  have hsq : (1 : ℝ) ≤ √((p : ℝ) ^ e) := by
    rw [𝔛               ]
    exact_mod_cast (𝔊              e p (Fact.out : p.Prime).pos)
  have hcmul := mul_le_mul_of_nonneg_right (le_abs_self c)
    (𝒾                ((p : ℝ) ^ e))
  have hbmul : 2 * (m : ℝ) ^ 3 ≤ 2 * (m : ℝ) ^ 3 * √((p : ℝ) ^ e) := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * (m : ℝ) ^ 3 by positivity) (sub_nonneg.mpr hsq)]
  rw [hsplit]
  nlinarith

/-- The upper estimate for every point of a monic absolutely irreducible plane curve. -/
theorem exists_card_le_of_monic (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type u) [Field F] [Fintype F] (g : F[X][Y]),
      g.Monic → g.natDegree = m → WeightedDegreeLE 1 m g → derivative g ≠ 0 →
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) ≤
        (𝒞            F : ℝ) + c * √(𝒞            F) := by
  obtain ⟨c, hc0, hc⟩ := exists_card_all_frobenius_le_add_mul_sqrt.{u} m
  refine ⟨c, hc0, ?_⟩
  intro F _ _ g hg hgm hgw hgd hirr
  classical
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  letI : CharP F p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  let alg := algebraMap F (AlgebraicClosure F)
  letI : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap alg.injective p
  let f : Polynomial (Polynomial (AlgebraicClosure F)) := g.map (mapRingHom alg)
  have hf : f.Monic := hg.map _
  have hinjX : 𝒦                  (mapRingHom alg) := 𝓒                        _ alg.injective
  have hfm : f.natDegree = m := by
    rw [natDegree_map_eq_of_injective hinjX, hgm]
  have hfw : WeightedDegreeLE 1 m f := by
    intro j hj
    rw [coeff_map, coe_mapRingHom] at hj ⊢
    have hgj : g.coeff j ≠ 0 := by
      intro hz
      apply hj
      simp [hz]
    exact (𝓇                    natDegree_map_le _).trans (hgw j hgj)
  have hfd : derivative f ≠ 0 := by
    rw [derivative_map]
    exact (𝓱                          hinjX).mpr hgd
  let T := 𝒰.filter           fun P : F × F => g.evalEval P.1 P.2 = 0
  let embed : F × F → AlgebraicClosure F × AlgebraicClosure F :=
    fun P => (alg P.1, alg P.2)
  have hembed : 𝒦                  embed := by
    intro P Q h
    exact Prod.ext (alg.injective (congrArg Prod.fst h))
      (alg.injective (congrArg Prod.snd h))
  let S := T.image embed
  have hScard : S.card = T.card := 𝒷                              T hembed
  have hS : ∀ P ∈ S, f.evalEval P.1 P.2 = 0 ∧
      P.1 ^ p ^ (n : ℕ) = P.1 ∧ P.2 ^ p ^ (n : ℕ) = P.2 := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := 𝓅.mp                hP
    have hQ0 := (𝒢.mp                 hQ).2
    refine ⟨?_, ?_, ?_⟩
    · change (g.map (mapRingHom alg)).evalEval (alg Q.1) (alg Q.2) = 0
      rw [map_mapRingHom_evalEval, hQ0, map_zero]
    · change (alg Q.1) ^ p ^ (n : ℕ) = alg Q.1
      rw [← map_pow, ← hcard, FiniteField.pow_card]
    · change (alg Q.2) ^ p ^ (n : ℕ) = alg Q.2
      rw [← map_pow, ← hcard, FiniteField.pow_card]
  have h := hc (AlgebraicClosure F) p n n.pos f hf hirr hfd hfm hfw S hS
  have hqR : (p : ℝ) ^ (n : ℕ) = (𝒞            F : ℝ) := by exact_mod_cast hcard.symm
  rw [hScard, hqR] at h
  have hset : {P : F × F | g.evalEval P.1 P.2 = 0} = (T : Set (F × F)) := by
    ext P
    simp [T]
  simpa only [hset, 𝔍                   ] using h

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

/-- A uniform upper bound depending only on the total degree. -/
theorem exists_card_zeroSet_le_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type u) [Field F] [Fintype F]
      (f : MvPolynomial (Fin 2) F), f.totalDegree ≤ d →
      Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      ({p : Fin 2 → F | 𝒜                 p f = 0}.ncard : ℝ) ≤
        (𝒞            F : ℝ) + c * √(𝒞            F) := by
  choose cm hcm0 hcm using fun m => Polynomial.Bivariate.exists_card_le_of_monic.{u} m
  let S : ℝ := ∑ m ∈ 𝓫            (d + 1), cm m
  have hS : 0 ≤ S := 𝓹                 fun m _ => hcm0 m
  refine ⟨S + ((d : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro F _ _ f hfd hirr
  have hsq : 0 ≤ √(𝒞            F : ℝ) := 𝒾                _
  have hsq1 : (1 : ℝ) ≤ √(𝒞            F : ℝ) := by
    rw [𝔛               ]
    exact_mod_cast (Nat.succ_le_of_lt (𝓏                (α := F)))
  rcases le_or_gt (𝒞            F) (d + 1) with hq | hq
  · have hn : {p : Fin 2 → F | 𝒜                 p f = 0}.ncard ≤ (𝒞            F) ^ 2 := by
      simpa only [𝒻                       , Ĝ               , 𝒶               ] using
        Set.ncard_le_card {p : Fin 2 → F | 𝒜                 p f = 0}
    have hnR : ({p : Fin 2 → F | 𝒜                 p f = 0}.ncard : ℝ) ≤
        (𝒞            F : ℝ) ^ 2 := by exact_mod_cast hn
    have hqd : (𝒞            F : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
      gcongr
      exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ 𝒞            F := 𝓴               _
    have hb := mul_nonneg (sq_nonneg ((d : ℝ) + 1)) (sub_nonneg.mpr hsq1)
    have hs := mul_nonneg hS hsq
    nlinarith
  · obtain ⟨g, hmon, -, hnat, hw, hder, hirr', hcard⟩ :=
      exists_monic_normalization f hirr (lt_of_le_of_lt (by omega) hq)
    rw [hnat] at hw
    have h := hcm f.totalDegree F g hmon hnat hw hder hirr'
    rw [← hcard] at h
    have hcS : cm f.totalDegree ≤ S := 𝓌                   
      (fun m _ => hcm0 m) (𝓢.mpr                (𝓖                 hfd))
    have hmul := mul_le_mul_of_nonneg_right hcS hsq
    have hsquare := mul_nonneg (sq_nonneg ((d : ℝ) + 1)) hsq
    nlinarith

/-- The absolute point-count error is bounded by a degree-dependent multiple of sqrt(q). -/
theorem exists_abs_card_zeroSet_sub_card_le_sqrt_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type u) [Field F] [Fintype F]
      (f : MvPolynomial (Fin 2) F), f.totalDegree ≤ d →
      Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      |({p : Fin 2 → F | 𝒜                 p f = 0}.ncard : ℝ) - 𝒞            F| ≤
        c * √(𝒞            F) := by
  obtain ⟨cl, hl⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible.{u} d
  obtain ⟨cu, hcu0, hu⟩ := exists_card_zeroSet_le_of_absolutelyIrreducible.{u} d
  refine ⟨|cl| + cu, by positivity, ?_⟩
  intro F _ _ f hfd hirr
  have hlo := hl F f hfd hirr
  have hup := hu F f hfd hirr
  have hs := 𝒾                (𝒞            F : ℝ)
  have hcl : cl ≤ |cl| + cu := (le_abs_self cl).trans (le_add_of_nonneg_right hcu0)
  have hcu : cu ≤ |cl| + cu := by linarith [abs_nonneg cl]
  have hlmul := mul_le_mul_of_nonneg_right hcl hs
  have humul := mul_le_mul_of_nonneg_right hcu hs
  apply abs_le.mpr
  constructor <;> linarith

end MvPolynomial
end FleetWholePlaneBounds



namespace ProfiniteDomain.PointBounds

/-- The actual generic-line family, retaining nonzero denominator parameters. -/
def scaledLineCoordinates {K : Type*} [Field K] {n : ℕ}
    (c : Fin n → Kˣ) (a b : Fin n → K) (t : K) : Fin (n + 1) → K :=
  Fin.cons t (fun i => (a i + b i * t) / (c i : K))

theorem scaledLineCoordinates_recover {K : Type*} [Field K] {n : ℕ}
    (x : Fin (n + 1) → K) (c : Fin n → Kˣ) (b : Fin n → K) :
    scaledLineCoordinates c (fun i => (c i : K) * x i.succ - b i * x 0) b (x 0) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [scaledLineCoordinates, Fin.cons_succ]
    field_simp [Units.ne_zero] <;> ring

/-- Every point lies on exactly one line for each choice of denominators and slopes. -/
noncomputable def scaledLineIncidenceEquiv {K : Type*} [Field K] {n : ℕ}
    (P : (Fin (n + 1) → K) × K → Prop) :
    (Σ v : (Fin n → Kˣ) × ((Fin n → K) × (Fin n → K)),
      {z : K × K // P (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}) ≃
    ({z : (Fin (n + 1) → K) × K // P z} × ((Fin n → Kˣ) × (Fin n → K))) where
  toFun v :=
    (⟨(scaledLineCoordinates v.1.1 v.1.2.1 v.1.2.2 v.2.1.1, v.2.1.2), v.2.2⟩,
      (v.1.1, v.1.2.2))
  invFun v :=
    ⟨(v.2.1, ((fun i => (v.2.1 i : K) * v.1.1.1 i.succ -
        v.2.2 i * v.1.1.1 0), v.2.2)),
      ⟨(v.1.1.1 0, v.1.1.2), by
        simpa only [scaledLineCoordinates_recover] using v.1.2⟩⟩
  left_inv v := by
    rcases v with ⟨⟨c, a, b⟩, ⟨⟨t, y⟩, h⟩⟩
    have ha : (fun i => (c i : K) * scaledLineCoordinates c a b t i.succ -
        b i * scaledLineCoordinates c a b t 0) = a := by
      funext i
      simp only [scaledLineCoordinates, Fin.cons_succ, Fin.cons_zero]
      field_simp [Units.ne_zero] <;> ring
    refine Sigma.ext (Prod.ext rfl (Prod.ext ha rfl)) ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro z
      change P (scaledLineCoordinates c
        (fun i => (c i : K) * scaledLineCoordinates c a b t i.succ -
          b i * scaledLineCoordinates c a b t 0) b z.1, z.2) ↔
        P (scaledLineCoordinates c a b z.1, z.2)
      rw [ha]
    · rfl
  right_inv v := by
    rcases v with ⟨⟨⟨x, y⟩, h⟩, c, b⟩
    simp only [scaledLineCoordinates_recover]

open scoped Classical in
theorem sum_card_scaledLineFibers {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (P : (Fin (n + 1) → K) × K → Prop) :
    (∑ v : (Fin n → Kˣ) × ((Fin n → K) × (Fin n → K)),
      𝒴        {z : K × K // P (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}) =
    𝒴        {z : (Fin (n + 1) → K) × K // P z} *
      (𝒴        Kˣ ^ n * 𝒴        K ^ n) := by
  rw [← Nat.card_sigma, 𝔲              (scaledLineIncidenceEquiv P),
    𝔾            , 𝔾            , 𝕍           , 𝕎           , 𝕍           , 𝕎           ]

/-- Incidence normalization with separate base size A and incidence multiplicity L. -/
theorem relative_error_of_general_incidence
    (N A L q B ε δ D : ℝ) (hA : 0 < A) (hL : 0 < L) (hq : 0 < q) (hD : 0 ≤ D)
    (hB : B ≤ δ * (A * L))
    (bound : |N * L - (A * L) * q| ≤ (A * L) * (ε * q) + B * (D * q)) :
    |N / (A * q) - 1| ≤ ε + D * δ := by
  have hAq : 0 < A * q := mul_pos hA hq
  have hfactor : N * L - (A * L) * q = (N - A * q) * L := by ring
  rw [hfactor, abs_mul, abs_of_pos hL] at bound
  have hm := mul_le_mul_of_nonneg_right hB (mul_nonneg hD hq.le)
  have hs : |N - A * q| * L ≤ ((ε + D * δ) * (A * q)) * L := by
    calc
      _ ≤ (A * L) * (ε * q) + (δ * (A * L)) * (D * q) :=
        bound.trans (add_le_add le_rfl hm)
      _ = _ := by ring
  have hr : |N - A * q| ≤ (ε + D * δ) * (A * q) := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hL
    nlinarith [hs]
  calc
    _ = |N - A * q| / (A * q) := by
      rw [div_sub_one hAq.ne', abs_div, abs_of_pos hAq]
    _ ≤ ε + D * δ := (div_le_iff₀ hAq).mpr hr

/-- A uniform lower bound on coordinate-set sizes controls the exceptional fraction.
For denominator coordinates take nonzero elements, and for other coordinates take the full field. -/
theorem schwartzZippel_of_card_lower_bound {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Fin n → Finset R) (q : ℕ) (hq : 0 < q)
    (hS : ∀ i, q ≤ (S i).card) :
    ((𝒽                S).filter (fun x => 𝒜                 x p = 0)).card /
      (∏ i, ((S i).card : ℚ≥0)) ≤ (∑ i, (p.degreeOf i : ℚ≥0)) / q := by
  classical
  have hq' : (0 : ℚ≥0) < q := by exact_mod_cast hq
  calc
    _ ≤ ∑ i, (p.degreeOf i / (S i).card : ℚ≥0) :=
      𝕶                                         hp S
    _ ≤ ∑ i, (p.degreeOf i / q : ℚ≥0) := by
      apply 𝓀                
      intro i hi
      exact div_le_div_of_nonneg_left (by positivity) hq' (by exact_mod_cast hS i)
    _ = _ := by rw [Ħ             ]

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.PointBounds

theorem sum_error_le_good_bad {I : Type*} [Fintype I]
    (bad : Finset I) (N : I → ℝ) (q E D : ℝ)
    (hE : 0 ≤ E)
    (good : ∀ i, i ∉ bad → |N i - q| ≤ E)
    (exceptional : ∀ i ∈ bad, |N i - q| ≤ D) :
    |(∑ i, N i) - 𝒞            I * q| ≤
      𝒞            I * E + bad.card * D := by
  classical
  have hb : (∑ i ∈ bad, |N i - q|) ≤ bad.card * D := by
    calc
      _ ≤ ∑ i ∈ bad, D := 𝓀                 exceptional
      _ = _ := by simp
  have hg : (∑ i ∈ badᶜ, |N i - q|) ≤ (badᶜ.card : ℝ) * E := by
    calc
      _ ≤ ∑ i ∈ badᶜ, E := 𝓀                 fun i hi =>
        good i (ķ.mp                hi)
      _ = _ := by simp
  have hcard : (badᶜ.card : ℝ) ≤ 𝒞            I := by
    exact_mod_cast Ň                   (s := badᶜ)
  calc
    _ = |∑ i, (N i - q)| := by simp [𝓘                     ]
    _ ≤ ∑ i, |N i - q| := ő                         _ _
    _ = (∑ i ∈ bad, |N i - q|) + ∑ i ∈ badᶜ, |N i - q| := by
      rw [Ĩ                       ]
    _ ≤ bad.card * D + (badᶜ.card : ℝ) * E := add_le_add hb hg
    _ ≤ 𝒞            I * E + bad.card * D := by
      nlinarith [mul_le_mul_of_nonneg_right hcard hE]

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

/-- Every line fiber of a monic hypersurface has at most degree times field size points.
This applies to every parameter, including exceptional parameters. -/
theorem card_monic_scaledLineFiber_le
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (c : Fin n → Fˣ) (a b : Fin n → F) :
    𝒴        {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} ≤
      P.natDegree * 𝒴        F := by
  classical
  let ev (t : F) : MvPolynomial (Fin (n + 1)) k →+* F :=
    MvPolynomial.eval₂Hom (algebraMap k F) (scaledLineCoordinates c a b t)
  let Q (t : F) : Polynomial F := P.map (ev t)
  let T : Finset (F × F) := 𝒰.filter           fun z =>
    P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
      (scaledLineCoordinates c a b z.1)) z.2 = 0
  have hbound : T.card ≤ (𝒰           : Finset F).card * P.natDegree := by
    apply Polynomial.Bivariate.card_le_card_mul_of_fibres 𝒰           T Q
    · intro z hz
      refine ⟨𝒥               _, (hP.map (ev z.1)).ne_zero, ?_⟩
      change (Q z.1).eval z.2 = 0
      simpa only [Q, 𝔴                  ] using (𝒢.mp                 hz).2
    · intro t ht
      exact 𝖏                          
  have hcard : 𝒴        {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} = T.card := by
    rw [𝒻                       , Ę                   ]
  calc
    _ = T.card := hcard
    _ ≤ (𝒰           : Finset F).card * P.natDegree := hbound
    _ = P.natDegree * 𝒴        F := by
      simp only [𝒲               , 𝒻                       , Nat.mul_comm]

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

open scoped Classical
noncomputable section

/-- The Schwartz--Zippel grid bound with an arbitrary finite variable index. -/
theorem schwartzZippel_fintype_card_lower_bound
    {R ι : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι R} (hp : p ≠ 0)
    (S : ι → Finset R) (q : ℕ) (hq : 0 < q)
    (hS : ∀ i, q ≤ (S i).card) :
    ((𝒽                S).filter (fun x => 𝒜                 x p = 0)).card /
      (∏ i, ((S i).card : ℚ≥0)) ≤ (∑ i, (p.degreeOf i : ℚ≥0)) / q := by
  let e := Ė                ι
  let p' := 𝓋                   e p
  let S' : Fin (𝒞            ι) → Finset R := fun j => S (e.symm j)
  let E : (ι → R) ≃ (Fin (𝒞            ι) → R) :=
    { toFun := fun x j => x (e.symm j)
      invFun := fun y i => y (e i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro y; funext j; simp }
  have hp' : p' ≠ 0 := by
    intro h
    apply hp
    apply 𝕸                             e e.injective
    simpa only [map_zero] using h
  have heval (x : ι → R) :
      𝒜                 (E x) p' = 𝒜                 x p := by
    simp only [p', 𝕿                       ]
    have hx : E x ∘ e = x := by
      funext i
      exact congrArg x (e.symm_apply_apply i)
    rw [hx]
  have hgrid (x : ι → R) :
      x ∈ 𝒽                S ↔ E x ∈ 𝒽                S' := by
    simp only [𝓮                   ]
    constructor
    · intro h j
      exact h (e.symm j)
    · intro h i
      have hi := h (e i)
      change x (e.symm (e i)) ∈ S (e.symm (e i)) at hi
      simpa only [Equiv.symm_apply_apply] using hi
  have hz :
      ((𝒽                S).filter (fun x => 𝒜                 x p = 0)).card =
      ((𝒽                S').filter (fun x => 𝒜                 x p' = 0)).card := by
    apply ō                 E
    intro x
    simp only [𝒢                , heval, ← hgrid]
  have hprod : (∏ j, ((S' j).card : ℚ≥0)) = ∏ i, ((S i).card : ℚ≥0) := by
    exact 𝓥                  e.symm _ _ (fun _ => rfl)
  have hdeg : (∑ j, (p'.degreeOf j : ℚ≥0)) = ∑ i, (p.degreeOf i : ℚ≥0) := by
    refine 𝕕                 e.symm _ _ ?_
    intro j
    congr 1
    simpa only [p', Equiv.apply_symm_apply] using
      𝖂                                         (p := p) e.injective (e.symm j)
  have h := schwartzZippel_of_card_lower_bound hp' S' q hq (fun j => hS (e.symm j))
  rwa [← hz, hprod, hdeg] at h

abbrev ScaledLineParameters (F : Type*) [Field F] (n : ℕ) :=
  (Fin n → Fˣ) × ((Fin n → F) × (Fin n → F))

/-- Bertini coordinates are ordered (denominator, slope, intercept). -/
def scaledParameterVector {F : Type*} [Field F] {n : ℕ}
    (v : ScaledLineParameters F n) : (Fin n × Fin 3) → F :=
  fun i => ![(v.1 i.1 : F), v.2.2 i.1, v.2.1 i.1] i.2

def scaledParameterCoordinateSet (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (i : Fin n × Fin 3) : Finset F :=
  if i.2 = 0 then 𝒰.erase           0 else 𝒰          

theorem scaledParameterVector_mem {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (v : ScaledLineParameters F n) :
    scaledParameterVector v ∈ 𝒽                (scaledParameterCoordinateSet F n) := by
  apply 𝓮.mpr                   
  rintro ⟨i, j⟩
  fin_cases j <;> simp [scaledParameterVector, scaledParameterCoordinateSet, Units.ne_zero]

/-- Exact parametrization of the mixed product grid, including nonzero denominators. -/
def scaledParameterEquiv (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ScaledLineParameters F n ≃
      {p : (Fin n × Fin 3) → F //
        p ∈ 𝒽                (scaledParameterCoordinateSet F n)} where
  toFun v := ⟨scaledParameterVector v, scaledParameterVector_mem v⟩
  invFun p :=
    ((fun i => Units.mk0 (p.1 (i, 0)) (by
      have h := 𝓮.mp                    p.2 (i, 0)
      simpa [scaledParameterCoordinateSet] using h)),
      (fun i => p.1 (i, 2)), (fun i => p.1 (i, 1)))
  left_inv v := by
    rcases v with ⟨c, a, b⟩
    apply Prod.ext
    · funext i
      apply Units.ext
      rfl
    · exact Prod.ext rfl rfl
  right_inv p := by
    apply Subtype.ext
    funext ij
    rcases ij with ⟨i, j⟩
    fin_cases j <;> rfl

/-- A nonzero polynomial cuts out at most degree-sum/(q-1) of the scaled line parameters. -/
theorem scaledParameter_bad_fraction
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0) :
    ((𝒰.filter           fun v : ScaledLineParameters F n =>
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0).card : ℝ) /
      𝒞            (ScaledLineParameters F n) ≤
      (∑ i, (B.degreeOf i : ℝ)) / ((𝒞            F : ℝ) - 1) := by
  let BF := B.map (algebraMap k F)
  let S := scaledParameterCoordinateSet F n
  let e := scaledParameterEquiv F n
  have hBF : BF ≠ 0 := by
    intro h
    apply hB
    apply 𝕻                          (algebraMap k F) (algebraMap k F).injective
    simpa only [map_zero] using h
  have hdegree (i : Fin n × Fin 3) : BF.degreeOf i = B.degreeOf i := by
    simp only [BF, 𝖃                        ,
      𝖁                                     B (algebraMap k F).injective]
  have htotal : 𝒞            (ScaledLineParameters F n) = ∏ i, (S i).card := by
    calc
      _ = 𝒞            {p : (Fin n × Fin 3) → F // p ∈ 𝒽                S} :=
        ĝ                  e
      _ = _ := by rw [Ğ               , ě                    ]
  have hbad :
      (𝒰.filter           fun v : ScaledLineParameters F n =>
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0).card =
      ((𝒽                S).filter (fun p => 𝒜                 p BF = 0)).card := by
    refine 𝔞               (fun v _ => scaledParameterVector v) ?_ ?_ ?_
    · intro v hv
      refine 𝒢.mpr                 ⟨scaledParameterVector_mem v, ?_⟩
      simpa only [BF, 𝓺                    ] using (𝒢.mp                 hv).2
    · intro v hv w hw h
      exact e.injective (Subtype.ext h)
    · intro p hp
      let v := e.symm ⟨p, (𝒢.mp                 hp).1⟩
      have hv : scaledParameterVector v = p :=
        congrArg Subtype.val (e.apply_symm_apply ⟨p, (𝒢.mp                 hp).1⟩)
      refine ⟨v, 𝒢.mpr                 ⟨𝒥               _, ?_⟩, hv⟩
      rw [hv]
      simpa only [BF, 𝓺                    ] using (𝒢.mp                 hp).2
  have hq : 0 < 𝒞            F - 1 := by
    rw [← ė                 ]
    exact 𝓏               
  have hS (i : Fin n × Fin 3) : 𝒞            F - 1 ≤ (S i).card := by
    by_cases h : i.2 = 0
    · simp [S, scaledParameterCoordinateSet, h]
    · simpa [S, scaledParameterCoordinateSet, h] using
        𝔄          (𝒞            F) 1
  have hz := schwartzZippel_fintype_card_lower_bound hBF S (𝒞            F - 1) hq hS
  have hprod : (∏ i, ((S i).card : ℚ≥0)) =
      (𝒞            (ScaledLineParameters F n) : ℚ≥0) := by
    exact_mod_cast htotal.symm
  rw [← hbad, hprod] at hz
  simp_rw [hdegree] at hz
  have hpQ : (0 : ℚ≥0) < 𝒞            (ScaledLineParameters F n) := by
    exact_mod_cast (𝓏                : 0 < 𝒞            (ScaledLineParameters F n))
  have hqQ : (0 : ℚ≥0) < (𝒞            F - 1 : ℕ) := by exact_mod_cast hq
  have hcross := (div_le_div_iff₀ hpQ hqQ).mp hz
  have hr :
      ((𝒰.filter           fun v : ScaledLineParameters F n =>
          MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0).card : ℝ) /
        𝒞            (ScaledLineParameters F n) ≤
        (∑ i, (B.degreeOf i : ℝ)) / (𝒞            F - 1 : ℕ) := by
    have hpR : (0 : ℝ) < 𝒞            (ScaledLineParameters F n) := by
      exact_mod_cast (𝓏                : 0 < 𝒞            (ScaledLineParameters F n))
    have hqR : (0 : ℝ) < (𝒞            F - 1 : ℕ) := by exact_mod_cast hq
    apply (div_le_div_iff₀ hpR hqR).mpr
    exact_mod_cast hcross
  simpa only [Nat.cast_sub (show 1 ≤ 𝒞            F from 𝓏               ),
    𝕬           ] using hr

end
end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

open scoped Classical
noncomputable section

/-- The actual point count of a monic hypersurface, from good scaled-line curve estimates.
The exceptional polynomial uses the Bertini parameter order (c,b,a). -/
theorem monic_hypersurface_relative_error_of_scaled_lines
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ (c : Fin n → Fˣ) (a b : Fin n → F),
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
      |(𝒴        {z : F × F //
          P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
            (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - 𝒴        F| ≤
        C * 𝓍         (𝒴        F)) :
    |(𝒴        {z : (Fin (n + 1) → F) × F //
        P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0} : ℝ) /
          (𝒴        F : ℝ) ^ (n + 1) - 1| ≤
      C / 𝓍         (𝒴        F) +
        (P.natDegree + 1 : ℕ) * (∑ i, (B.degreeOf i : ℝ)) /
          ((𝒴        F : ℝ) - 1) := by
  let Z (z : (Fin (n + 1) → F) × F) : Prop :=
    P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0
  let q : ℝ := 𝒴        F
  let u : ℝ := 𝒴        Fˣ
  let A : ℝ := q ^ n
  let L : ℝ := u ^ n * q ^ n
  let N : ℝ := 𝒴        {z : (Fin (n + 1) → F) × F // Z z}
  let Nv (v : ScaledLineParameters F n) : ℝ :=
    𝒴        {z : F × F // Z (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}
  let bad : Finset (ScaledLineParameters F n) :=
    𝒰.filter           fun v =>
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0
  let d : ℝ := (P.natDegree + 1 : ℕ)
  let bdeg : ℝ := ∑ i, (B.degreeOf i : ℝ)
  have hq : 0 < q := by
    dsimp [q]
    rw [𝒻                       ]
    exact_mod_cast (𝓏                : 0 < 𝒞            F)
  have hu : 0 < u := by
    dsimp [u]
    rw [𝒻                       ]
    exact_mod_cast (𝓏                : 0 < 𝒞            Fˣ)
  have hA : 0 < A := pow_pos hq _
  have hL : 0 < L := mul_pos (pow_pos hu _) (pow_pos hq _)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcard : (𝒞            (ScaledLineParameters F n) : ℝ) = A * L := by
    rw [← 𝒻                       ]
    simp only [ScaledLineParameters, 𝔾            , 𝕍           , 𝕎           ,
      Nat.cast_mul, 𝕫           ]
    dsimp [A, L, q, u]
    ring
  have hsum : (∑ v, Nv v) = N * L := by
    dsimp [Nv, N, L, u, q]
    exact_mod_cast sum_card_scaledLineFibers Z
  have hbad : (bad.card : ℝ) ≤ (bdeg / (q - 1)) * (A * L) := by
    rw [← hcard]
    apply (div_le_iff₀ (by rw [hcard]; exact mul_pos hA hL)).mp
    simpa only [bad, bdeg, q, 𝒻                       ] using
      scaledParameter_bad_fraction (F := F) B hB
  have good : ∀ v, v ∉ bad → |Nv v - q| ≤ C * 𝓍         q := by
    intro v hv
    have hvB :
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B ≠ 0 := by
      simpa only [bad, 𝒢                , 𝒥              , true_and] using hv
    simpa only [Nv, Z, q] using hgood v.1 v.2.1 v.2.2 hvB
  have all_lines (v : ScaledLineParameters F n) : |Nv v - q| ≤ d * q := by
    have hNv : 0 ≤ Nv v := by dsimp [Nv]; positivity
    have hupper : Nv v ≤ (P.natDegree : ℝ) * q := by
      dsimp [Nv, Z, q]
      exact_mod_cast card_monic_scaledLineFiber_le P hP v.1 v.2.1 v.2.2
    have hmq : 0 ≤ (P.natDegree : ℝ) * q :=
      mul_nonneg (𝓴               _) hq.le
    have hd' : d = (P.natDegree : ℝ) + 1 := by simp only [d, Nat.cast_add, 𝕬           ]
    rw [hd']
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hbound := sum_error_le_good_bad bad Nv q (C * 𝓍         q) (d * q)
    (mul_nonneg hC (𝒾                q)) good (fun v _ => all_lines v)
  rw [hsum, hcard] at hbound
  have hsqrt : C / 𝓍         q * q = C * 𝓍         q := by
    calc
      _ = (C / 𝓍         q) * (𝓍         q * 𝓍         q) := by
        rw [𝓷                  hq.le]
      _ = _ := by
        rw [← mul_assoc, div_mul_cancel₀ C (𝕤.mpr             hq).ne']
  have hfinal := relative_error_of_general_incidence N A L q (bad.card : ℝ)
    (C / 𝓍         q) (bdeg / (q - 1)) d hA hL hq hd hbad
    (by simpa only [hsqrt] using hbound)
  simpa only [N, Z, A, q, d, bdeg, pow_succ, mul_div_assoc] using hfinal

end
end ProfiniteDomain.PointBounds



namespace ProfiniteDomain.GenericLine
open Polynomial
noncomputable def genericLinePolynomialCoordinates {E : Type*} [Field E] {n : ℕ}
    (p : Fin n → Fin 3 → E) : Fin (n + 1) → E[X] :=
  Fin.cons X fun i => C (p i 2 / p i 0) + C (p i 1 / p i 0) * X
end ProfiniteDomain.GenericLine


namespace ProfiniteDomain.PointBounds

universe u

open Polynomial ProfiniteDomain.GenericLine
open scoped Classical
noncomputable section

/-- The literal plane polynomial associated to one scaled line. -/
def scaledLinePlanePolynomial {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) : MvPolynomial (Fin 2) F :=
  Bivariate.equivMvPolynomial F
    (P.map (𝒬                  (genericLinePolynomialCoordinates
      (fun i j => scaledParameterVector (c, a, b) (i, j)))).toRingHom)

/-- Evaluation of that plane equation agrees with the actual line fiber equation. -/
theorem eval_scaledLinePlanePolynomial {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) (z : Fin 2 → F) :
    𝒜                 z (scaledLinePlanePolynomial P c a b) =
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b (z 0))) (z 1) := by
  let Λ := genericLinePolynomialCoordinates
    (fun i j => scaledParameterVector (c, a, b) (i, j))
  have hcoeff :
      ((𝓠                (z 0) : F[X] →ₐ[F] F).restrictScalars k).comp
          (𝒬                  Λ) =
        𝒬                  (scaledLineCoordinates c a b (z 0)) := by
    apply 𝓔                      
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Λ, genericLinePolynomialCoordinates, scaledLineCoordinates]
    · simp [Λ, genericLinePolynomialCoordinates, scaledParameterVector, scaledLineCoordinates,
        div_mul_eq_mul_div, add_div]
  have hcoeff' :
      (𝔦                      (z 0)).comp (𝒬                  Λ).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap k F) (scaledLineCoordinates c a b (z 0)) :=
    congrArg AlgHom.toRingHom hcoeff
  rw [scaledLinePlanePolynomial, Bivariate.eval_equivMvPolynomial,
    ← Polynomial.eval₂_evalRingHom, Polynomial.eval₂_map]
  change P.eval₂ ((𝔦                      (z 0)).comp
    (𝒬                  Λ).toRingHom) (z 1) = _
  rw [hcoeff']

/-- A cardinality-preserving identification of the actual line fiber with the
zero set of the literal plane polynomial. -/
def scaledLineFiber_equiv_planeZeros
    {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (c : Fin n → Fˣ) (a b : Fin n → F) :
    {z : F × F //
      P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
        (scaledLineCoordinates c a b z.1)) z.2 = 0} ≃
    {z : Fin 2 → F // 𝒜                 z (scaledLinePlanePolynomial P c a b) = 0} where
  toFun z := ⟨![z.1.1, z.1.2], by
    rw [eval_scaledLinePlanePolynomial]
    simpa using z.2⟩
  invFun z := ⟨(z.1 0, z.1 1), by
    rw [← eval_scaledLinePlanePolynomial]
    exact z.2⟩
  left_inv z := Subtype.ext rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

/-- A degree-only constant for the actual good line-fiber error, over every finite
target field. This is the curve estimate in the exact incidence-counting interface. -/
theorem exists_scaledLineFiber_error_of_absolutelyIrreducible (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k F : Type u) [Field k] [Field F] [Fintype F] [Algebra k F]
        (n : ℕ) (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
        (c : Fin n → Fˣ) (a b : Fin n → F),
        (scaledLinePlanePolynomial P c a b).totalDegree ≤ d →
        Irreducible ((scaledLinePlanePolynomial P c a b).map
          (algebraMap F (AlgebraicClosure F))) →
        |(𝒴        {z : F × F //
            P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
              (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - 𝒴        F| ≤
          C * 𝓍         (𝒴        F) := by
  obtain ⟨C, hC, hbound⟩ :=
    MvPolynomial.exists_abs_card_zeroSet_sub_card_le_sqrt_of_absolutelyIrreducible d
  refine ⟨C, hC, fun k F _ _ _ _ n P c a b hdeg hirr => ?_⟩
  have hcard :
      𝒴        {z : F × F //
        P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
          (scaledLineCoordinates c a b z.1)) z.2 = 0} =
      {z : Fin 2 → F | 𝒜                 z (scaledLinePlanePolynomial P c a b) = 0}.ncard := by
    rw [𝔲              (scaledLineFiber_equiv_planeZeros P c a b),
      𝒻                       ]
    exact Set.fintypeCard_eq_ncard
      {z : Fin 2 → F | 𝒜                 z (scaledLinePlanePolynomial P c a b) = 0}
  rw [hcard, 𝒻                       ]
  exact hbound F (scaledLinePlanePolynomial P c a b) hdeg hirr

end
end ProfiniteDomain.PointBounds



/-! Polynomial irreducibility specialization prerequisite from AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125, Apache-2.0. The parameter specialization theorem below is new; two elementary coefficient-map proofs are adapted from its PlaneCurveSpecialization.lean under the same license. -/
-- Source: StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/PolynomialIrreducibility.lean
section PortModule14
section

universe u v w x y

namespace MvPolynomial

noncomputable local instance : type_of% @𝔇                                := @𝔇                               

private lemma exists_nonzero_constant_mem
    (A K L τ : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [IsAlgClosed L] [Finite τ]
    (I : Ideal (MvPolynomial τ A))
    (h : ∀ x : τ → L, ¬ ∀ p ∈ I,
      eval₂Hom ((algebraMap K L).comp (algebraMap A K)) x p = 0) :
    ∃ f : A, f ≠ 0 ∧ C f ∈ I := by
  classical
  let J := I.map (algebraMap (MvPolynomial τ A) (MvPolynomial τ K))
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hm
    apply h x
    intro p hp
    have hp' := hJm (Ideal.mem_map_of_mem
      (algebraMap (MvPolynomial τ A) (MvPolynomial τ K)) hp)
    rw [hx, mem_vanishingIdeal_singleton_iff] at hp'
    simpa only [𝖊                          , aeval_eq_eval₂Hom, eval₂Hom_map_hom] using hp'
  have h1 : algebraMap (MvPolynomial τ A) (MvPolynomial τ K) 1 ∈ J := by simp [hJ]
  obtain ⟨m, hm, hmI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((nonZeroDivisors A).map (C (σ := τ))) (MvPolynomial τ K) I 1).mp h1
  obtain ⟨f, hf, rfl⟩ := hm
  exact ⟨f, mem_nonZeroDivisors_iff_ne_zero.mp hf, by simpa using hmI⟩

private lemma exists_nonzero_coeff_of_not_isUnit
    {R ι : Type*} [Field R] {p : MvPolynomial ι R}
    (hp : p ≠ 0) (hu : ¬ IsUnit p) :
    ∃ d : ι →₀ ℕ, d ≠ 0 ∧ p.coeff d ≠ 0 := by
  classical
  by_contra! h
  have he : p = C (p.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · simp [hd]
    · simp [coeff_C_of_ne_zero hd, h d hd]
  apply hu
  rw [he]
  apply IsUnit.map C
  apply isUnit_iff_ne_zero.mpr
  intro hc
  apply hp
  rw [he, hc, map_zero]

private lemma not_isUnit_of_coeff_ne_zero
    {R ι : Type*} [CommRing R] [IsReduced R]
    {p : MvPolynomial ι R} {d : ι →₀ ℕ}
    (hd : d ≠ 0) (hc : p.coeff d ≠ 0) : ¬ IsUnit p := by
  intro hu
  obtain ⟨a, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact hc (coeff_C_of_ne_zero hd a)

private lemma support_subset_Iic_of_totalDegree_le
    {R ι : Type*} [CommSemiring R] [Finite ι] [DecidableEq ι]
    (p : MvPolynomial ι R) {N : ℕ} (hp : p.totalDegree ≤ N) :
    p.support ⊆ 𝕨          (Finsupp.equivFunOnFinite.symm fun _ : ι => N) := by
  intro d hd
  rw [ĸ             ]
  exact fun i => (le_degreeOf_of_mem_support i hd).trans
    ((degreeOf_le_totalDegree p i).trans hp)

private noncomputable def genericPolynomial
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i : β) :
    MvPolynomial ι (MvPolynomial (β × s) R) :=
  ∑ d : s, monomial d.val (X (i, d))

private lemma coeff_genericPolynomial
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i : β) (d : s) :
    (genericPolynomial R s i).coeff d.val = X (i, d) := by
  classical
  simp [genericPolynomial, coeff_sum, coeff_monomial]

private lemma map_genericPolynomial
    {R S ι β : Type*} [CommSemiring R] [CommSemiring S]
    (s : Finset (ι →₀ ℕ)) (i : β) (φ : R →+* S)
    (x : β × s → S) :
    (genericPolynomial R s i).map (eval₂Hom φ x) =
      ∑ d : s, monomial d.val (x (i, d)) := by
  classical
  simp [genericPolynomial, map_sum, map_monomial]

private lemma sum_monomial_subtype_coeff
    {R ι : Type*} [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (p : MvPolynomial ι R) (hp : p.support ⊆ s) :
    ∑ d : s, monomial d.val (p.coeff d.val) = p := by
  classical
  calc
    _ = ∑ d ∈ s, monomial d (p.coeff d) :=
      (ġ                  s (fun _ => Iff.rfl) (fun d => monomial d (p.coeff d))).symm
    _ = ∑ d ∈ p.support, monomial d (p.coeff d) := by
      symm
      apply 𝕚                 hp
      intro d _ hd
      simp [notMem_support_iff.mp hd]
    _ = p := support_sum_monomial_coeff p

private lemma map_genericPolynomial_eq
    {R S ι β : Type*} [CommSemiring R] [CommSemiring S]
    (s : Finset (ι →₀ ℕ)) (i : β) (φ : R →+* S) (x : β × s → S)
    (p : MvPolynomial ι S) (hp : p.support ⊆ s) (hx : ∀ d : s, x (i, d) = p.coeff d.val) :
    (genericPolynomial R s i).map (eval₂Hom φ x) = p := by
  rw [map_genericPolynomial]
  simpa [hx] using sum_monomial_subtype_coeff s p hp

private noncomputable def nonconstantCertificate
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i j : β) :
    MvPolynomial (β × s) R := by
  classical
  exact ∑ d : s, if d.val = 0 then 0 else X (j, d) * X (i, d)

private lemma not_isUnit_map_genericPolynomial
    {R S ι β : Type*} [CommSemiring R] [CommRing S] [IsReduced S] [Nontrivial S]
    (s : Finset (ι →₀ ℕ)) (i j : β) (φ : R →+* S)
    (x : β × s → S)
    (h : eval₂Hom φ x (nonconstantCertificate R s i j) = 1) :
    ¬ IsUnit ((genericPolynomial R s i).map (eval₂Hom φ x)) := by
  classical
  intro hu
  obtain ⟨a, _, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hx (d : s) (hd : d.val ≠ 0) : x (i, d) = 0 := by
    have he := congrArg (coeff d.val) ha
    simpa [coeff_map, coeff_genericPolynomial, coeff_C_of_ne_zero hd] using he
  have hz : eval₂Hom φ x (nonconstantCertificate R s i j) = 0 := by
    unfold nonconstantCertificate
    rw [map_sum]
    apply 𝔎                 
    intro d _
    by_cases hd : d.val = 0
    · simp [hd]
    · simp [hd, hx d hd]
  exact zero_ne_one (hz.symm.trans h)

private lemma eval_nonconstantCertificate
    {R S ι β : Type*} [CommSemiring R] [Field S] [DecidableEq ι]
    (s : Finset (ι →₀ ℕ)) (i j : β) (φ : R →+* S)
    (x : β × s → S) (d : s) (hd : d.val ≠ 0)
    (hc : x (i, d) ≠ 0)
    (hx : ∀ e : s, x (j, e) = if e = d then (x (i, d))⁻¹ else 0) :
    eval₂Hom φ x (nonconstantCertificate R s i j) = 1 := by
  classical
  simp only [nonconstantCertificate, map_sum, apply_ite, map_zero, map_mul,
    eval₂Hom_X', hx]
  rw [𝓓                    d]
  · simp [hd, hc]
  · intro e _ he
    simp [he]
  · simp

private noncomputable def factorizationIdeal
    {A ι : Type*} [CommRing A] (P : MvPolynomial ι A) (s : Finset (ι →₀ ℕ)) :
    Ideal (MvPolynomial (Fin 4 × s) A) :=
  Ideal.span (𝓶         (fun d =>
      (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).coeff d) ∪
    {nonconstantCertificate A s (0 : Fin 4) 2 - 1, nonconstantCertificate A s (1 : Fin 4) 3 - 1})

private lemma not_forall_eval_factorizationIdeal
    {A L ι : Type*} [CommRing A] [Field L] (P : MvPolynomial ι A) (c : A →+* L)
    (hP : Irreducible (P.map c)) (s : Finset (ι →₀ ℕ)) (x : Fin 4 × s → L) :
    ¬ ∀ p ∈ factorizationIdeal P s, eval₂Hom c x p = 0 := by
  intro hx
  let F := eval₂Hom c x
  have hFC : F.comp C = c := by ext a; simp [F]
  have hE : (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).map F = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    exact hx _ (Ideal.subset_span (Or.inl ⟨d, rfl⟩))
  have hfac : P.map c =
      (genericPolynomial A s (0 : Fin 4)).map F * (genericPolynomial A s 1).map F := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_map, hFC] using hE
  have hone (p : MvPolynomial (Fin 4 × s) A) (hp : p - 1 ∈ factorizationIdeal P s) : F p = 1 := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_one] using hx _ hp
  have hU := hone _ (Ideal.subset_span (Or.inr (Set.mem_insert _ _)))
  have hV := hone _ (Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl)))
  rcases hP.isUnit_or_isUnit hfac with hQ | hR
  · exact not_isUnit_map_genericPolynomial s 0 2 c x hU hQ
  · exact not_isUnit_map_genericPolynomial s 1 3 c x hV hR

private lemma exists_factorizationIdeal_le_ker
    {A S ι : Type*} [CommRing A] [Field S] (P : MvPolynomial ι A) (s : Finset (ι →₀ ℕ))
    (φ : A →+* S) {q r : MvPolynomial ι S} (hqs : q.support ⊆ s) (hrs : r.support ⊆ s)
    (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hq : ¬ IsUnit q) (hr : ¬ IsUnit r) (hqr : P.map φ = q * r) :
    ∃ x, factorizationIdeal P s ≤ RingHom.ker (eval₂Hom φ x) := by
  classical
  obtain ⟨d, hd, hqd⟩ := exists_nonzero_coeff_of_not_isUnit hq0 hq
  obtain ⟨e, he, hre⟩ := exists_nonzero_coeff_of_not_isUnit hr0 hr
  let d' : s := ⟨d, hqs (mem_support_iff.mpr hqd)⟩
  let e' : s := ⟨e, hrs (mem_support_iff.mpr hre)⟩
  let x : Fin 4 × s → S := fun z =>
    if z.1 = 0 then q.coeff z.2.val else
    if z.1 = 1 then r.coeff z.2.val else
    if z.1 = 2 then (if z.2 = d' then (q.coeff d)⁻¹ else 0) else
      (if z.2 = e' then (r.coeff e)⁻¹ else 0)
  let F := eval₂Hom φ x
  have hFC : F.comp C = φ := by ext a; simp [F]
  have hQ : (genericPolynomial A s (0 : Fin 4)).map F = q :=
    map_genericPolynomial_eq s 0 φ x q hqs fun _ => by simp [x]
  have hR : (genericPolynomial A s (1 : Fin 4)).map F = r :=
    map_genericPolynomial_eq s 1 φ x r hrs fun _ => by simp [x]
  have hU : F (nonconstantCertificate A s (0 : Fin 4) 2) = 1 := by
    apply eval_nonconstantCertificate s 0 2 φ x d' hd
    · simpa [x, d'] using hqd
    · exact fun a => by simp [x, d']
  have hV : F (nonconstantCertificate A s (1 : Fin 4) 3) = 1 := by
    apply eval_nonconstantCertificate s 1 3 φ x e' he
    · simpa [x, e'] using hre
    · exact fun a => by simp [x, e']
  have hE : (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).map F = 0 := by
    simp only [map_sub, map_mul, map_map, hFC, hQ, hR, hqr, sub_self]
  refine ⟨x, ?_⟩
  unfold factorizationIdeal
  apply Ideal.span_le.mpr
  rintro a (⟨d, rfl⟩ | rfl | rfl)
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, coeff_map, coeff_zero] using
      congrArg (coeff d) hE
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] using hU
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] using hV

private lemma exists_nonzero_no_bounded_factorization
    (A K L ι : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [IsAlgClosed L]
    (P : MvPolynomial ι A)
    (hP : Irreducible (P.map ((algebraMap K L).comp (algebraMap A K))))
    (s : Finset (ι →₀ ℕ)) :
    ∃ f : A, f ≠ 0 ∧ ∀ (S : Type*) [Field S] (φ : A →+* S), φ f ≠ 0 →
      ∀ q r : MvPolynomial ι S, q.support ⊆ s → r.support ⊆ s →
        q ≠ 0 → r ≠ 0 → P.map φ = q * r → IsUnit q ∨ IsUnit r := by
  obtain ⟨f, hf, hfI⟩ := exists_nonzero_constant_mem A K L (Fin 4 × s) (factorizationIdeal P s)
    (not_forall_eval_factorizationIdeal P _ hP s)
  refine ⟨f, hf, fun S _ φ hφ q r hqs hrs hq0 hr0 hqr => ?_⟩
  by_contra! hu
  obtain ⟨x, hx⟩ := exists_factorizationIdeal_le_ker P s φ hqs hrs hq0 hr0 hu.1 hu.2 hqr
  exact hφ (by simpa only [RingHom.mem_ker, eval₂Hom_C] using hx hfI)

theorem exists_away_irreducible_map
    (A : Type u) [CommRing A] [IsDomain A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (Kbar : Type w) [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    (ι : Type x) [Finite ι] (P : MvPolynomial ι A)
    (hP : Irreducible (P.map ((algebraMap K Kbar).comp (algebraMap A K)))) :
    ∃ f : A, f ≠ 0 ∧
      ∀ (κ : Type y) [Field κ] (φ : Localization.Away f →+* κ),
        Irreducible (P.map (φ.comp (algebraMap A (Localization.Away f)))) := by
  classical
  obtain ⟨d, hd, hPd⟩ := exists_nonzero_coeff_of_not_isUnit hP.ne_zero hP.not_isUnit
  have hPdA : P.coeff d ≠ 0 := fun h => hPd (by simp [coeff_map, h])
  let s := 𝕨          (Finsupp.equivFunOnFinite.symm fun _ : ι => P.totalDegree)
  obtain ⟨f, hf, hspecialize⟩ :=
    exists_nonzero_no_bounded_factorization A K Kbar ι P hP s
  refine ⟨f * P.coeff d, mul_ne_zero hf hPdA, fun κ _ φ => ?_⟩
  let ψ := φ.comp (algebraMap A (Localization.Away (f * P.coeff d)))
  have hψ : ψ (f * P.coeff d) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * P.coeff d))
      (f * P.coeff d)).map φ).ne_zero
  rw [map_mul] at hψ
  obtain ⟨hψf, hψd⟩ := mul_ne_zero_iff.mp hψ
  have hcoeff : (P.map ψ).coeff d ≠ 0 := by simpa only [coeff_map] using hψd
  have hzero : P.map ψ ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  refine ⟨not_isUnit_of_coeff_ne_zero hd hcoeff, fun q r hqr => ?_⟩
  obtain ⟨hq, hr⟩ := mul_ne_zero_iff.mp (hqr ▸ hzero : q * r ≠ 0)
  have hdegree : q.totalDegree + r.totalDegree ≤ P.totalDegree := by
    rw [← totalDegree_mul_of_isDomain hq hr, ← hqr]
    exact 𝕟               (support_map_subset ψ P)
  exact hspecialize κ ψ hψf q r
    (support_subset_Iic_of_totalDegree_le q (by omega))
    (support_subset_Iic_of_totalDegree_le r (by omega)) hq hr hqr

end MvPolynomial

end
end PortModule14






namespace ProfiniteDomain.GenericLine
open Polynomial

universe w

/-- Mapping coefficients commutes with the bivariate coordinate identification. -/
theorem map_planePolynomial {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (p : A[X][X]) :
    (Bivariate.equivMvPolynomial A p).map ψ =
      Bivariate.equivMvPolynomial B (p.map (mapRingHom ψ)) := by
  have h : (𝓜                ψ).comp (Bivariate.equivMvPolynomial A).toRingEquiv.toRingHom =
      (Bivariate.equivMvPolynomial B).toRingEquiv.toRingHom.comp
        (mapRingHom (mapRingHom ψ)) := by
    apply 𝖎                     
    · intro a
      induction a using 𝓊                        with
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    · simp
  exact RingHom.congr_fun h p

theorem totalDegree_map_le {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (ψ : A →+* B) (p : MvPolynomial σ A) :
    (p.map ψ).totalDegree ≤ p.totalDegree :=
  𝕟               (𝕳                               ψ p)

/-- The generic polynomial coordinates satisfy their literal scaled-line equation. -/
theorem genericLinePolynomialCoordinates_scaled
    {E : Type*} [Field E] {n : ℕ} (p : Fin n → Fin 3 → E)
    (hp : ∀ i, p i 0 ≠ 0) (i : Fin n) :
    C (p i 0) * genericLinePolynomialCoordinates p i.succ =
      C (p i 2) + C (p i 1) * X := by
  have ha : p i 0 * (p i 2 / p i 0) = p i 2 := by
    field_simp [hp i]
  have hb : p i 0 * (p i 1 / p i 0) = p i 1 := by
    field_simp [hp i]
  simp only [genericLinePolynomialCoordinates, Fin.cons_succ, mul_add, ← mul_assoc,
    ← C_mul, ha, hb]

/-- A single nonzero coefficient-ring element excludes all bad specializations of
the entire generic line equation. The degree bound is uniform over every target
field and every specialization of the parameter ring. -/
theorem exists_away_genericLine_absolutelyIrreducible
    {k D E : Type*} [Field k] [CommRing D] [IsDomain D] [Algebra k D]
    [Field E] [Algebra k E] [Algebra D E] [IsScalarTower k D E] [IsFractionRing D E]
    {n : ℕ} (p : Fin n → Fin 3 → D) (hp : ∀ i, p i 0 ≠ 0)
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (habs : Irreducible
      ((Bivariate.equivMvPolynomial E
        (P.map (𝒬                 
          (genericLinePolynomialCoordinates (fun i j => algebraMap D E (p i j)))).toRingHom)).map
            (algebraMap E (AlgebraicClosure E)))) :
    ∃ B : D, B ≠ 0 ∧ ∃ d : ℕ,
      ∀ (F : Type w) [Field F] [Algebra k F] (φ : D →ₐ[k] F),
        φ B ≠ 0 → (∀ i, φ (p i 0) ≠ 0) →
          let R := Bivariate.equivMvPolynomial F
            (P.map (𝒬                 
              (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom)
          R.totalDegree ≤ d ∧
            Irreducible (R.map (algebraMap F (AlgebraicClosure F))) := by
  classical
  let Λ := genericLinePolynomialCoordinates (fun i j => algebraMap D E (p i j))
  let Z : Finset E := 𝒰.biUnion           fun i => (Λ i).coeffs
  obtain ⟨⟨Δ, hΔ⟩, hZ⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D) Z
  have hΔ0 : Δ ≠ 0 := nonZeroDivisors.ne_zero hΔ
  have hΔE : algebraMap D E Δ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hΔ
  let S := Localization.Away Δ
  letI : Algebra S E :=
    (IsLocalization.Away.lift Δ (isUnit_iff_ne_zero.mpr hΔE)).toAlgebra
  haveI : IsScalarTower D S E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq Δ (isUnit_iff_ne_zero.mpr hΔE) a).symm
  have hpow : Submonoid.powers Δ ≤ nonZeroDivisors D :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hΔ0
  haveI : IsFractionRing S E :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers Δ) S E hpow
  haveI : IsDomain S := IsLocalization.isDomain_localization hpow
  have hinj : 𝒦                  (algebraMap S E) := IsFractionRing.injective S E
  have hZS : ∀ a ∈ Z, a ∈ 𝓶         (algebraMap S E) := by
    intro a ha
    obtain ⟨r, hr⟩ := hZ a ha
    refine ⟨IsLocalization.mk' S r
      (⟨Δ, 1, pow_one Δ⟩ : Submonoid.powers Δ), ?_⟩
    show IsLocalization.lift _ _ = a
    rw [IsLocalization.lift_mk'_spec, hr, 𝓻               ]
  have hΛS : ∀ i, ∃ q : Polynomial S, q.map (algebraMap S E) = Λ i := by
    intro i
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun m => ?_)
    by_cases hm : (Λ i).coeff m = 0
    · rw [hm]
      exact ⟨0, map_zero _⟩
    · exact hZS _ (𝕗.mpr                 
        ⟨i, 𝒥               _, coeff_mem_coeffs hm⟩)
  choose ΛS hΛS using hΛS
  haveI : IsScalarTower k S E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k D S, ← IsScalarTower.algebraMap_apply D S E,
      ← IsScalarTower.algebraMap_apply k D E]
  let lamS : MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial S := 𝒬                  ΛS
  have hlam :
      (mapRingHom (algebraMap S E)).comp lamS.toRingHom =
        (𝒬                  Λ).toRingHom := by
    have h : (𝔭                    (IsScalarTower.toAlgHom k S E)).comp lamS =
        𝒬                  Λ := by
      apply 𝓔                      
      intro i
      simp [lamS, hΛS]
    exact congrArg AlgHom.toRingHom h
  let RS := Bivariate.equivMvPolynomial S (P.map lamS.toRingHom)
  have hRS : RS.map (algebraMap S E) =
      Bivariate.equivMvPolynomial E (P.map (𝒬                  Λ).toRingHom) := by
    dsimp only [RS]
    rw [map_planePolynomial, 𝒵                 , hlam]
  have hΛzero : ΛS 0 = X := by
    apply 𝓒                        (algebraMap S E) hinj
    rw [hΛS]
    simp [Λ, genericLinePolynomialCoordinates]
  have hΛscaled (i : Fin n) :
      C (algebraMap D S (p i 0)) * ΛS i.succ =
        C (algebraMap D S (p i 2)) + C (algebraMap D S (p i 1)) * X := by
    apply 𝓒                        (algebraMap S E) hinj
    simp only [𝓰                 , 𝔷                 , 𝕂               , 𝕁               ,
      hΛS, ← IsScalarTower.algebraMap_apply D S E]
    have hpE (j : Fin n) : algebraMap D E (p j 0) ≠ 0 := by
      intro h
      exact hp j ((IsFractionRing.injective D E) (h.trans (map_zero _).symm))
    exact genericLinePolynomialCoordinates_scaled (E := E) (n := n)
      (fun i j => algebraMap D E (p i j)) hpE i
  obtain ⟨f, hf0, hf⟩ := MvPolynomial.exists_away_irreducible_map.{_, _, _, _, w}
    S E (AlgebraicClosure E) (Fin 2) RS (by
      rwa [← 𝔨                   , hRS])
  obtain ⟨⟨f₀, sf⟩, hf₀⟩ := IsLocalization.mk'_surjective (Submonoid.powers Δ) f
  change IsLocalization.mk' S f₀ sf = f at hf₀
  have hf₀0 : f₀ ≠ 0 := by
    intro h
    subst f₀
    simp only [IsLocalization.mk'_zero] at hf₀
    exact hf0 hf₀.symm
  refine ⟨Δ * f₀, mul_ne_zero hΔ0 hf₀0, RS.totalDegree, fun F _ _ φ hφ hden => ?_⟩
  obtain ⟨hφΔ, hφf⟩ := mul_ne_zero_iff.mp (show φ Δ * φ f₀ ≠ 0 by rwa [← map_mul])
  let φS : S →ₐ[k] F :=
    IsLocalization.Away.liftAlgHom Δ (f := φ) (isUnit_iff_ne_zero.mpr hφΔ)
  have hφS (a : D) : φS (algebraMap D S a) = φ a := by
    exact IsLocalization.Away.lift_eq Δ (isUnit_iff_ne_zero.mpr hφΔ) a
  have hφSf : φS f ≠ 0 := by
    intro h
    have hh : φ f₀ = φ sf * φS (IsLocalization.mk' S f₀ sf) :=
      (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
    rw [hf₀, h, mul_zero] at hh
    exact hφf hh
  have hΛF : ∀ i, (ΛS i).map φS.toRingHom =
      genericLinePolynomialCoordinates (fun i j => φ (p i j)) i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hΛzero]
      simp [genericLinePolynomialCoordinates]
    · apply mul_left_cancel₀ (𝓭.mpr                    (hden j))
      have hh := congrArg (𝖔              φS.toRingHom) (hΛscaled j)
      simp only [𝓰                 , 𝔷                 , 𝕂               ,
        𝕁               ] at hh
      change C (φS (algebraMap D S (p j 0))) * (ΛS j.succ).map φS.toRingHom =
        C (φS (algebraMap D S (p j 2))) + C (φS (algebraMap D S (p j 1))) * X at hh
      simp only [hφS] at hh
      rw [hh]
      exact (genericLinePolynomialCoordinates_scaled (E := F) (n := n)
        (fun i j => φ (p i j)) hden j).symm
  have hlamF :
      (mapRingHom φS.toRingHom).comp lamS.toRingHom =
        (𝒬                 
          (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom := by
    have h : (𝔭                    φS).comp lamS =
        𝒬                 
          (genericLinePolynomialCoordinates (fun i j => φ (p i j))) := by
      apply 𝓔                      
      intro i
      simpa only [AlgHom.comp_apply, lamS, 𝓬                   ,
        ā                       , AlgHom.toRingHom_eq_coe] using hΛF i
    exact congrArg AlgHom.toRingHom h
  have hRF : RS.map φS.toRingHom =
      Bivariate.equivMvPolynomial F
        (P.map (𝒬                 
          (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom) := by
    dsimp only [RS]
    rw [map_planePolynomial, 𝒵                 , hlamF]
  refine ⟨by rw [← hRF]; exact totalDegree_map_le _ _, ?_⟩
  have hunit : IsUnit ((algebraMap F (AlgebraicClosure F)).comp φS.toRingHom f) :=
    isUnit_iff_ne_zero.mpr (by simpa using hφSf)
  have hi := hf (AlgebraicClosure F) (IsLocalization.Away.lift f hunit)
  rw [IsLocalization.Away.lift_comp, ← 𝔨                   , hRF] at hi
  exact hi

end ProfiniteDomain.GenericLine


namespace ProfiniteDomain.PointBounds

/-- A uniform numerical threshold for the explicit curve-plus-exceptional error. -/
theorem exists_nat_threshold_sqrt_error (C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ q : ℕ, M ≤ q →
      C / 𝓍         (q : ℝ) + D / ((q : ℝ) - 1) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)))
  refine ⟨M, fun q hMq => ?_⟩
  have hlarge : max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) < (q : ℝ) :=
    hM.trans_le (by exact_mod_cast hMq)
  have hq2 : 2 < (q : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hx : (2 * C / ε) ^ 2 ≤ (q : ℝ) := by
    calc
      _ ≤ max ((2 * C / ε) ^ 2) (2 * D / ε + 1) := le_max_left _ _
      _ ≤ max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) := le_max_right _ _
      _ ≤ _ := hlarge.le
  have hy : 2 * D / ε + 1 ≤ (q : ℝ) := by
    calc
      _ ≤ max ((2 * C / ε) ^ 2) (2 * D / ε + 1) := le_max_right _ _
      _ ≤ max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) := le_max_right _ _
      _ ≤ _ := hlarge.le
  have hq : 0 ≤ (q : ℝ) := 𝓴               q
  have hsqrt : 0 < 𝓍         (q : ℝ) := 𝕤.mpr             (by linarith)
  have hcdiv : 0 ≤ 2 * C / ε := by positivity
  have hs : 2 * C / ε ≤ 𝓍         (q : ℝ) := by
    nlinarith [œ            hq, 𝒾                (q : ℝ)]
  have hfirst : C / 𝓍         (q : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hsqrt).mpr
    have hmul := (div_le_iff₀ hε).mp hs
    nlinarith
  have hsecond : D / ((q : ℝ) - 1) ≤ ε / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
    have hdiv : 2 * D / ε ≤ (q : ℝ) - 1 := by linarith
    have hmul := (div_le_iff₀ hε).mp hdiv
    nlinarith
  linarith

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.PointBounds

open scoped Classical

/-- The actual hypersurface count is uniformly within epsilon once the finite field is large. -/
theorem exists_monic_hypersurface_relative_error_threshold
    {k : Type*} [Field k] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0)
    (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type*) [Field F] [Fintype F] [Algebra k F],
      M ≤ 𝒴        F →
      (∀ (c : Fin n → Fˣ) (a b : Fin n → F),
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
        |(𝒴        {z : F × F //
            P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
              (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - 𝒴        F| ≤
          C * 𝓍         (𝒴        F)) →
      |(𝒴        {z : (Fin (n + 1) → F) × F //
          P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0} : ℝ) /
            (𝒴        F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_threshold_sqrt_error C
    ((P.natDegree + 1 : ℕ) * (∑ i, (B.degreeOf i : ℝ))) hC (by positivity) hε
  refine ⟨M, ?_⟩
  intro F _ _ _ hcard hgood
  exact (monic_hypersurface_relative_error_of_scaled_lines P hP B hB C hC hgood).trans
    (hM (𝒴        F) hcard)

end ProfiniteDomain.PointBounds



/-! Exact field-valued points of a primitive affine hypersurface.
All declarations below are new proofs using the pinned Mathlib quotient API. -/

namespace ProfiniteDomain.PointBounds

open Polynomial

variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
variable {ι : Type*}

/-- The evaluations of the coefficient variables and the adjoined root satisfy
the defining polynomial for every algebra homomorphism out of its quotient. -/
theorem hypersurface_hom_relation (P : Polynomial (MvPolynomial ι k))
    (φ : AdjoinRoot P →ₐ[k] F) :
    Polynomial.eval₂
      (MvPolynomial.eval₂Hom (algebraMap k F)
        (fun i => φ (AdjoinRoot.of P (𝒱              i))))
      (φ (AdjoinRoot.root P)) P = 0 := by
  have hcoeff :
      (𝒬                  (fun i => φ (AdjoinRoot.of P (𝒱              i))) :
        MvPolynomial ι k →ₐ[k] F) =
      φ.comp (AdjoinRoot.ofAlgHom k P) := by
    apply 𝓔                      
    intro i
    simp
  change Polynomial.eval₂
    (𝒬                  (fun i => φ (AdjoinRoot.of P (𝒱              i)))).toRingHom
    (φ (AdjoinRoot.root P)) P = 0
  rw [hcoeff]
  change Polynomial.eval₂ (φ.toRingHom.comp (AdjoinRoot.of P))
    (φ (AdjoinRoot.root P)) P = 0
  exact (Polynomial.hom_eval₂ P (AdjoinRoot.of P) φ.toRingHom
    (AdjoinRoot.root P)).symm.trans (by rw [AdjoinRoot.eval₂_root, map_zero])

/-- Actual algebra maps from the hypersurface quotient correspond bijectively
to its full coordinate/root zero set. No field-size or smoothness assumption is needed. -/
noncomputable def hypersurface_hom_equiv_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    (AdjoinRoot P →ₐ[k] F) ≃
      {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} where
  toFun φ := ⟨((fun i => φ (AdjoinRoot.of P (𝒱              i))),
    φ (AdjoinRoot.root P)), hypersurface_hom_relation P φ⟩
  invFun xy := AdjoinRoot.liftAlgHom P (𝒬                  xy.1.1) xy.1.2 xy.2
  left_inv φ := by
    apply AdjoinRoot.algHom_ext'
    · apply 𝓔                      
      intro i
      change Polynomial.eval₂
        (𝒬                  (fun j => φ (AdjoinRoot.of P (𝒱              j)))).toRingHom
        (φ (AdjoinRoot.root P)) (C (𝒱              i)) =
          φ (AdjoinRoot.of P (𝒱              i))
      simp
    · change Polynomial.eval₂
        (𝒬                  (fun j => φ (AdjoinRoot.of P (𝒱              j)))).toRingHom
        (φ (AdjoinRoot.root P)) X = φ (AdjoinRoot.root P)
      rw [Polynomial.eval₂_X]
  right_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change Polynomial.eval₂ (𝒬                  xy.1.1).toRingHom
        xy.1.2 (C (𝒱              i)) = xy.1.1 i
      simp
    · change Polynomial.eval₂ (𝒬                  xy.1.1).toRingHom xy.1.2 X = xy.1.2
      rw [Polynomial.eval₂_X]

/-- The coordinate count used by the line-incidence estimate is exactly the
field-valued algebra-hom count of the affine hypersurface. -/
theorem card_hypersurface_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    𝒴        (AdjoinRoot P →ₐ[k] F) =
      𝒴        {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  𝔲              (hypersurface_hom_equiv_zeroSet P)

/-- The same equality in the literal quotient notation used by the primitive
principal-open chart. -/
theorem card_hypersurface_quotient_hom_eq_zeroSet
    (P : Polynomial (MvPolynomial ι k)) :
    𝒴        ((Polynomial (MvPolynomial ι k) ⧸ Ideal.span {P}) →ₐ[k] F) =
      𝒴        {xy : (ι → F) × F //
        Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) xy.1) xy.2 P = 0} :=
  card_hypersurface_hom_eq_zeroSet P

end ProfiniteDomain.PointBounds



namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

universe u
noncomputable section

/-- A monic hypersurface has the expected number of field-valued points up to
any prescribed relative error whenever all line sections outside one proper
parameter locus are absolutely irreducible of uniformly bounded degree. -/
theorem exists_monic_quotient_point_threshold_of_good_lines
    {k : Type u} [Field k] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0) (d : ℕ)
    (hsections : ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F]
      (c : Fin n → Fˣ) (a b : Fin n → F),
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
      (scaledLinePlanePolynomial P c a b).totalDegree ≤ d ∧
      Irreducible ((scaledLinePlanePolynomial P c a b).map
        (algebraMap F (AlgebraicClosure F))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ 𝒴        F →
      |(𝒴        ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (𝒴        F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨C, hC, hcurve⟩ := exists_scaledLineFiber_error_of_absolutelyIrreducible.{u} d
  obtain ⟨M, hM⟩ := exists_monic_hypersurface_relative_error_threshold
    P hP B hB C hC hε
  refine ⟨M, ?_⟩
  intro F _ _ _ hq
  rw [card_hypersurface_quotient_hom_eq_zeroSet]
  apply hM F hq
  intro c a b hgood
  obtain ⟨hdeg, hirr⟩ := hsections F c a b hgood
  exact hcurve k F n P c a b hdeg hirr

/-- Spread the generic plane section out over the polynomial ring on its actual
Bertini parameters and apply the point-count theorem over every large finite
extension. The hypotheses on the parameters themselves identify their fraction
field, so no separate integral model or exceptional-locus data are required. -/
theorem exists_monic_quotient_point_threshold_of_generic_plane
    {k E : Type u} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hgen : IntermediateField.adjoin k
      (𝓶         fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (𝒬                  (genericLinePolynomialCoordinates p)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ 𝒴        F →
      |(𝒴        ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (𝒴        F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  classical
  let D := MvPolynomial (Fin n × Fin 3) k
  let ev : D →ₐ[k] E := 𝒬                  fun q => p q.1 q.2
  letI : Algebra D E := ev.toRingHom.toAlgebra
  haveI : IsScalarTower k D E := IsScalarTower.of_algebraMap_eq fun c => (ev.commutes c).symm
  let e : FractionRing D ≃ₐ[k] E :=
    (hind.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans IntermediateField.topEquiv
  let eD : FractionRing D ≃ₐ[D] E :=
    { e.toRingEquiv with
      commutes' := fun a => hind.aevalEquivField_algebraMap_apply_coe a }
  haveI : IsFractionRing D E := IsFractionRing.of_algEquiv eD
  let Xp : Fin n → Fin 3 → D := fun i j => 𝒱              (i, j)
  have hmap (i : Fin n) (j : Fin 3) : algebraMap D E (Xp i j) = p i j := by
    change ev (𝒱              (i, j)) = _
    exact 𝓬                    (fun q : Fin n × Fin 3 => p q.1 q.2) (i, j)
  have hgeneric : (fun i j => algebraMap D E (Xp i j)) = p :=
    funext fun i => funext (hmap i)
  obtain ⟨B, hB, d, hspecial⟩ :=
    exists_away_genericLine_absolutelyIrreducible (E := E) Xp
      (fun i => 𝖋                      (i, 0)) P (by rwa [hgeneric])
  refine exists_monic_quotient_point_threshold_of_good_lines P hP B hB d ?_ hε
  intro F _ _ _ c a b hgood
  let v := scaledParameterVector (c, a, b)
  let φ : D →ₐ[k] F := 𝒬                  v
  have hφ (i : Fin n) (j : Fin 3) : φ (Xp i j) = v (i, j) := by
    exact 𝓬                    v (i, j)
  have hden (i : Fin n) : φ (Xp i 0) ≠ 0 := by
    rw [hφ]
    simpa [v, scaledParameterVector] using (c i).ne_zero
  have hs := hspecial F φ hgood hden
  simpa only [hφ, scaledLinePlanePolynomial, v] using hs

end
end ProfiniteDomain.PointBounds


end

theorem OMA.solution : OMA.R_mo_361229_R1_H2_R1.H2 := by
  intro k E _ _ _ n P hP p hind hparams hirr ε hε
  exact ProfiniteDomain.PointBounds.exists_monic_quotient_point_threshold_of_generic_plane P hP p hind hparams hirr hε

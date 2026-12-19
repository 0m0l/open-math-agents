import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
open ArithmeticFunction renaming mul_apply → 𝒩,ofPowerSeries_apply_pow → 𝒱,ofPowerSeries_apply → 𝓇,one_apply_ne → 𝓎,tendsTo_eulerProduct_of_tendsTo → 𝔆
open Finset renaming mem_filter → 𝒜,Icc → 𝒝,mem_univ → 𝒞,sum_congr → 𝒡,range → 𝒣,univ → 𝒤,mem_insert_of_mem → 𝒪,mem_Icc → 𝒰,mul_sum → 𝒵,sum_le_sum_of_subset_of_nonneg → 𝒷,sum_eq_zero → 𝒸,prod_insert → 𝒹,sum_le_sum → 𝒼,mem_insert_self → 𝒽,sum_const → 𝓁,disjoint_left → 𝓂,induction_on → 𝓅,mem_image → 𝓍,sum_add_distrib → 𝓐,sum_range_succ → 𝓑,sum_eq_single → 𝓓,card_le_card → 𝓔,card_eq_sum_card_fiberwise → 𝓖,mem_insert → 𝓗,mem_range → 𝓛,card_union_of_disjoint → 𝓢,disjoint_union_right → 𝓦,filter_eq_empty_iff → 𝓨,sum_range_succ' → 𝓯,sum_range_one → 𝓵,mem_singleton → 𝓶,sum_nonneg → 𝓻,prod_empty → 𝓼,sum_union → 𝓽,card_univ → 𝓾,card_pair → 𝓿,sum_mul → 𝔄,mem_val → 𝔅,union_sdiff_of_subset → 𝔳,sum_subset → 𝔴,sum_singleton → 𝔵,sum_range_add → 𝔶,sum_product → 𝔷,sum_insert → 𝔸,sum_image → 𝔹,sum_fiberwise_of_maps_to → 𝔺,sum_empty → 𝔾,sum_div → 𝔿,sum_biUnion → 𝕀,subset_union_right → 𝕁,subset_union_left → 𝕂,prod_union → 𝕃,prod_le_prod' → 𝕄,prod_le_prod → 𝕅,prod_const → 𝕆,mem_union → 𝕇,mem_sdiff → 𝕈,mem_product → 𝕉,mem_inter → 𝕊,mem_image_of_mem → 𝕌,mem_biUnion → 𝕍,inter_subset_right → 𝕎,inter_subset_left → 𝕏,finite_toSet → 𝕐,exists_ne_zero_of_sum_ne_zero → 𝕑,eq_of_subset_of_card_le → 𝕒,card_singleton → 𝕓,card_erase_of_mem → 𝕔,card_eq_zero → 𝕕,card_bij → 𝕖,card → 𝕗,abs_sum_le_sum_abs → 𝕘
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝓈,antidiagonal_zero → 𝔧
open Fintype renaming card → 𝒧,card_fin → 𝓌,ofFinite → 𝓙,one_lt_card → 𝓳,card_option → 𝓴,card_prod → 𝓸,card_subtype → 𝔬,card_sigma → 𝔭,card_coe → 𝔮,bijective_iff_injective_and_card → 𝔯
open Function renaming iterate_succ_apply' → 𝒦,iterate_succ_apply → 𝓡,extend_apply' → 𝓪,Injective → 𝓲,onFun → 𝔪,Surjective → 𝔫
open Int renaming cast_mul → 𝓷
open Multiset renaming le_iff_subset → 𝓩,card_le_card → 𝓭,toFinset_card_le → 𝔨,mem_toFinset → 𝔩
open Nat renaming card → 𝒥,mem_divisorsAntidiagonal → 𝒨,card_eq_fintype_card → 𝒬,sqrt → 𝒭,le_of_dvd → 𝒯,mul_le_mul_right → 𝓄,prime_dvd_prime_iff_eq → 𝓊,pos_of_ne_zero → 𝓘,cast_mul → 𝓠,mod_eq_of_lt → 𝓣,minFac_prime → 𝓥,card_congr → 𝓫,add_mul_mod_self_right → 𝓬,pow_le_pow_iff_right → 𝓰,strong_induction_on → 𝓱,div_lt_of_lt_mul → 𝓺,eq_zero_or_pos → 𝔁,lt_succ_sqrt → 𝔇,le_self_pow → 𝔈,div_add_mod → 𝔉,mul_le_mul → 𝔋,minFac_dvd → 𝔌,cast_ofNat → 𝔍,cast_one → 𝔏,cast_add → 𝔐,sqrt_le → 𝔑,le_sqrt → 𝔒
open Polynomial renaming C → 𝒠,X → 𝒢,coeff_X_pow → 𝒺,coeff_C_mul → 𝒻,coeff_sub → 𝒾,coeff_one → 𝒿,coeff_add → 𝓀,coeff_X → 𝓃,natDegree_X_pow → 𝓜,natDegree_C → 𝓧,natDegree_sub_le → 𝔕,natDegree_mul_le → 𝔖,natDegree_add_eq_left_of_natDegree_lt → 𝔗,natDegree_X → 𝔘,monic_X_pow → 𝔙,mem_roots → 𝔚,eval_sub → 𝔛,eval_pow → 𝔜,eval_mul → 𝔝,eval_add → 𝔞,eval_X → 𝔟,eval_C → 𝔡,eq_C_of_natDegree_eq_zero → 𝔢,dvd_iff_isRoot → 𝔣,degree_lt_degree → 𝔤,coeff_coe → 𝔥,card_roots' → 𝔦
open Real renaming rpow_le_rpow_of_exponent_le → 𝒳,rpow_pos_of_pos → 𝒶,rpow_le_rpow → 𝓋,exp → 𝓏,exp_le_exp → 𝓒,rpow_natCast → 𝓚,rpow_mul → 𝓮,add_one_le_exp → 𝓹,rpow_add → 𝔊,summable_nat_rpow_inv → 𝕞,one_le_rpow → 𝕟,exp_sum → 𝕠
open Set renaming mem_ofPred_eq → 𝔃
open Set.Finite renaming mem_toFinset → 𝒲,subset → 𝔓,preimage → 𝔔
open ZMod renaming natCast_eq_zero_iff → 𝒴,pow_card_sub_one_eq_one → 𝓆,natCast_self → 𝔀,card → 𝔂,castHom → 𝔎,pow_card → 𝕝


/-!
# Quadratic Number Field `s = 2` Absolute Summability of Elliptic L-Functions via Stepanov's Method

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.H1`:
for every elliptic curve `E` over a quadratic number field `K` (`Module.finrank ℚ K = 2`),
the Dirichlet series `∑ ‖(E.LFunction n : ℂ)‖ / n^2` converges absolutely.

The proof combines three self-contained layers:
1. `StepanovCore`: Stepanov's (1969) elementary polynomial method over `ZMod ℓ` (`ℓ ≥ 4096`),
   proving `|{x : ZMod ℓ | f(x)^((ℓ-1)/2) = ε}| ≤ ℓ/2 + 6 ℓ^{3/4}` for `f(X) = X^3 + A X + B`.
2. `StepanovBound`: Canonical isomorphism `ZMod ℓ ≃+* F`, short Weierstrass reduction, and
   Euler-criterion point counting, yielding `|ℓ + 1 - #E(𝔽_ℓ)| ≤ 13 ℓ^{3/4}` for prime `ℓ ≥ 4096`.
3. `QuadS2Conv`: Quadratic prime-ideal norm dichotomy (`absNorm v ∈ {ℓ, ℓ^2}`), Stepanov-upgraded
   and elementary local `s = 2` exponential Euler-factor bounds, and Dirichlet convolution
   product bounds yielding `Summable (fun n ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ)^2)`.
-/

/-
# Stepanov's (1969) Elementary Polynomial Method over `ZMod ℓ`

For any prime `ℓ ≥ 4096`, `A, B : ZMod ℓ`, and `ε ∈ {1, -1}`, we prove via Stepanov's
auxiliary polynomial `P(X) = ∑_{j<J} (u_j(X) + v_j(X) f(X)^((ℓ-1)/2)) X^{jℓ}` that
the set `S_ε = {x : ZMod ℓ | f(x)^((ℓ-1)/2) = ε}` (where `f(X) = X^3 + A X + B`) satisfies
`(S_ε.card : ℝ) ≤ (ℓ : ℝ) / 2 + 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ)`.
-/

namespace StepanovCore

open Polynomial

section Multiplicity

/-- If `P` and its first `m` derivatives vanish at `x` in `ZMod ℓ` with `m ≤ ℓ` (`ℓ` prime),
then `(X - C x) ^ m ∣ P`. -/
lemma pow_sub_dvd_of_iterate_derivative_eval_zero {ℓ : ℕ} [Fact ℓ.Prime]
    (m : ℕ) (hm : m ≤ ℓ) (x : ZMod ℓ) :
    ∀ P : (ZMod ℓ)[X], (∀ k < m, (derivative^[k] P).eval x = 0) →
      (X - C x) ^ m ∣ P := by
  induction m with
  | zero => intro P _; simp
  | succ m ih =>
    intro P hP
    have hP0 : P.eval x = 0 := hP 0 (by omega)
    obtain ⟨Q, hQ⟩ := 𝔣.mpr hP0
    have hQ_deriv : ∀ k < m, (derivative^[k] Q).eval x = 0 := by
      intro k hk
      have h1 : (derivative^[k + 1] P).eval x = 0 := hP (k + 1) (by omega)
      rw [hQ] at h1
      have hleib : ∀ n : ℕ, ∀ R : (ZMod ℓ)[X],
          (derivative^[n + 1] ((X - C x) * R)).eval x =
            ((n + 1 : ℕ) : ZMod ℓ) * (derivative^[n] R).eval x := by
        intro n
        induction n with
        | zero =>
          intro R
          simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
        | succ n ihn =>
          intro R
          rw [𝓡]
          have hstep : derivative ((X - C x) * R) = R + (X - C x) * derivative R := by
            simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
          have hadd : ∀ t : ℕ, ∀ p q : (ZMod ℓ)[X],
              derivative^[t] (p + q) = derivative^[t] p + derivative^[t] q := by
            intro t
            induction t with
            | zero => intros; rfl
            | succ t iht =>
              intro p q
              rw [𝒦, 𝒦, 𝒦, iht, map_add]
          rw [hstep, hadd, eval_add, ihn (derivative R)]
          rw [← 𝓡 derivative n R]
          push_cast; ring
      rw [hleib k Q] at h1
      have hkne : ((k + 1 : ℕ) : ZMod ℓ) ≠ 0 := by
        rw [Ne, 𝒴]
        intro hdvd
        have := 𝒯 (by omega) hdvd
        omega
      exact (mul_eq_zero.mp h1).resolve_left hkne
    obtain ⟨R, hR⟩ := ih (by omega) Q hQ_deriv
    refine ⟨R, ?_⟩
    rw [hQ, hR, pow_succ']
    ring

/-- Product of `(X - C x) ^ m` over a finset `S` divides `P` if each `(X - C x) ^ m ∣ P`. -/
lemma prod_pow_sub_dvd {F : Type*} [Field F] [DecidableEq F] (S : Finset F) (m : ℕ)
    (P : F[X]) (h : ∀ x ∈ S, (X - C x) ^ m ∣ P) :
    (∏ x ∈ S, (X - C x) ^ m) ∣ P := by
  induction S using 𝓅 with
  | empty => simp
  | @insert a s has ih =>
    rw [𝒹 has]
    have h1 : (X - C a) ^ m ∣ P := h a (𝒽 a s)
    have h2 : (∏ x ∈ s, (X - C x) ^ m) ∣ P :=
      ih fun x hx => h x (𝒪 hx)
    have hcop : IsCoprime ((X - C a) ^ m) (∏ x ∈ s, (X - C x) ^ m) := by
      apply IsCoprime.prod_right
      intro b hb
      apply IsCoprime.pow
      have hab : a ≠ b := fun h => has (h ▸ hb)
      have hinv : a - b ≠ 0 := sub_ne_zero.mpr hab
      refine ⟨C (-(a - b)⁻¹), C ((a - b)⁻¹), ?_⟩
      have : C (-(a - b)⁻¹) * (X - C a) + C ((a - b)⁻¹) * (X - C b) =
          C ((a - b)⁻¹ * (a - b)) := by
        simp only [map_neg, map_mul, map_sub]
        ring
      rw [this, inv_mul_cancel₀ hinv, map_one]
    exact hcop.mul_dvd h1 h2

end Multiplicity

section StepanovOp

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- One step of the `u`-part differential operator: `g ↦ 2 * f * g' - (2 * k) * f' * g`. -/
private noncomputable def stepU (f : (ZMod ℓ)[X]) (k : ℕ) : (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
  (LinearMap.mulLeft (ZMod ℓ) (2 * f)).comp derivative -
    LinearMap.mulLeft (ZMod ℓ) (C ((2 * k : ℕ) : ZMod ℓ) * derivative f)

/-- One step of the `v`-part differential operator: `h ↦ 2 * f * h' - (2 * k + 1) * f' * h`. -/
private noncomputable def stepV (f : (ZMod ℓ)[X]) (k : ℕ) : (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
  (LinearMap.mulLeft (ZMod ℓ) (2 * f)).comp derivative -
    LinearMap.mulLeft (ZMod ℓ) (C ((2 * k + 1 : ℕ) : ZMod ℓ) * derivative f)

/-- Iterated `u`-part differential operator `U_op f k`. -/
private noncomputable def U_op (f : (ZMod ℓ)[X]) : ℕ → (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X]
  | 0 => LinearMap.id
  | k + 1 => (stepU f k).comp (U_op f k)

/-- Iterated `v`-part differential operator `V_op f k`. -/
private noncomputable def V_op (f : (ZMod ℓ)[X]) : ℕ → (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X]
  | 0 => LinearMap.id
  | k + 1 => (stepV f k).comp (V_op f k)

private lemma natDegree_step_lt {f g : (ZMod ℓ)[X]} {d : ℕ} (c : ZMod ℓ)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree < d ∨ g = 0) :
    (2 * f * derivative g - C c * derivative f * g).natDegree < d + 2 ∨
      2 * f * derivative g - C c * derivative f * g = 0 := by
  by_cases h0 : 2 * f * derivative g - C c * derivative f * g = 0
  · exact Or.inr h0
  · left
    rcases hg with hgd | rfl
    · have h1 : (2 * f * derivative g).natDegree < d + 2 ∨ 2 * f * derivative g = 0 := by
        by_cases hz : 2 * f * derivative g = 0
        · exact Or.inr hz
        · left
          by_cases hd0 : g.natDegree = 0
          · exfalso
            rw [𝔢 hd0, derivative_C, mul_zero] at hz
            exact hz rfl
          · have hlt := natDegree_derivative_lt hd0
            have h2f : (2 * f).natDegree ≤ 3 :=
              le_trans natDegree_mul_le (by simp only [natDegree_ofNat, zero_add]; exact hf)
            have := natDegree_mul_le (p := 2 * f) (q := derivative g)
            omega
      have h2 : (C c * derivative f * g).natDegree < d + 2 ∨ C c * derivative f * g = 0 := by
        by_cases hz : C c * derivative f * g = 0
        · exact Or.inr hz
        · left
          have hdf : (derivative f).natDegree ≤ 2 := by
            have := natDegree_derivative_le f; omega
          have hc : (C c * derivative f).natDegree ≤ 2 :=
            le_trans natDegree_mul_le (by simp only [natDegree_C, zero_add]; exact hdf)
          have := natDegree_mul_le (p := C c * derivative f) (q := g)
          omega
      have hsub := natDegree_sub_le (2 * f * derivative g) (C c * derivative f * g)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · rw [h2, sub_zero]; exact h1
      · rw [h1, zero_sub, natDegree_neg]; exact h2
      · exfalso; exact h0 (by rw [h1, h2, sub_zero])
    · exfalso; apply h0; simp

private lemma natDegree_U_op_lt {f g : (ZMod ℓ)[X]} {d : ℕ} (k : ℕ)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree < d ∨ g = 0) :
    (U_op f k g).natDegree < d + 2 * k ∨ U_op f k g = 0 := by
  induction k with
  | zero => simpa [U_op] using hg
  | succ k ih =>
    have h := natDegree_step_lt ((2 * k : ℕ) : ZMod ℓ) hf ih
    have heq : U_op f (k + 1) g = 2 * f * derivative (U_op f k g) -
        C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k g := by
      simp [U_op, stepU, mul_assoc]
    rw [heq, show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega]
    exact h

private lemma natDegree_V_op_lt {f h : (ZMod ℓ)[X]} {d : ℕ} (k : ℕ)
    (hf : f.natDegree ≤ 3) (hh : h.natDegree < d ∨ h = 0) :
    (V_op f k h).natDegree < d + 2 * k ∨ V_op f k h = 0 := by
  induction k with
  | zero => simpa [V_op] using hh
  | succ k ih =>
    have h' := natDegree_step_lt ((2 * k + 1 : ℕ) : ZMod ℓ) hf ih
    have heq : V_op f (k + 1) h = 2 * f * derivative (V_op f k h) -
        C ((2 * k + 1 : ℕ) : ZMod ℓ) * derivative f * V_op f k h := by
      simp [V_op, stepV, mul_assoc]
    rw [heq, show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega]
    exact h'

/-- Derivative of `X ^ (j * ℓ)` vanishes in `(ZMod ℓ)[X]`. -/
private lemma derivative_X_pow_mul_char (j : ℕ) :
    derivative ((X : (ZMod ℓ)[X]) ^ (j * ℓ)) = 0 := by
  rw [derivative_X_pow, 𝓠, 𝔀, mul_zero, map_zero, zero_mul]

/-- Key derivative identity: for odd prime `ℓ`, `e = (ℓ - 1) / 2`, and any `u, v : (ZMod ℓ)[X]`,
`(2 * f)^k * derivative^[k] ((u + v * f^e) * X^(j*ℓ)) = (U_op f k u + V_op f k v * f^e) * X^(j*ℓ)`. -/
private lemma iterate_derivative_term (hℓ_odd : ℓ % 2 = 1) (f u v : (ZMod ℓ)[X]) (j k : ℕ) :
    let e := (ℓ - 1) / 2
    (2 * f) ^ k * derivative^[k] ((u + v * f ^ e) * X ^ (j * ℓ)) =
      (U_op f k u + V_op f k v * f ^ e) * X ^ (j * ℓ) := by
  intro e
  have hℓ_gt : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have he2 : 2 * e + 1 = ℓ := by omega
  have h2e : ((2 * e : ℕ) : ZMod ℓ) = -1 := by
    have h0 : ((2 * e + 1 : ℕ) : ZMod ℓ) = 0 := by rw [he2, 𝔀]
    rw [𝔐, 𝔏] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hfe_deriv : 2 * f * derivative (f ^ e) = -(derivative f * f ^ e) := by
    rw [derivative_pow]
    have he_pos : 0 < e := by omega
    have hpow : f * f ^ (e - 1) = f ^ e := by
      conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hC2e : C ((2 * e : ℕ) : ZMod ℓ) = 2 * C (e : ZMod ℓ) := by
      rw [𝓠, map_mul, 𝔍, map_ofNat]
    calc 2 * f * (C (e : ZMod ℓ) * f ^ (e - 1) * derivative f)
        = (2 * C (e : ZMod ℓ)) * (f * f ^ (e - 1)) * derivative f := by ring
      _ = C ((2 * e : ℕ) : ZMod ℓ) * f ^ e * derivative f := by rw [← hC2e, hpow]
      _ = C (-1 : ZMod ℓ) * f ^ e * derivative f := by rw [h2e]
      _ = -(derivative f * f ^ e) := by simp; ring
  induction k with
  | zero => simp [U_op, V_op]
  | succ k ih =>
    set P := (u + v * f ^ e) * X ^ (j * ℓ)
    have hdiff := congrArg derivative ih
    rw [derivative_mul, derivative_pow, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_mul, derivative_X_pow_mul_char, mul_zero, add_zero, derivative_add,
      derivative_mul] at hdiff
    have hmul := congrArg (fun q => 2 * f * q) hdiff
    have hlhs : 2 * f * (C (k : ZMod ℓ) * (2 * f) ^ (k - 1) * (2 * derivative f) *
          derivative^[k] P + (2 * f) ^ k * derivative (derivative^[k] P)) =
        C ((2 * k : ℕ) : ZMod ℓ) * derivative f * ((2 * f) ^ k * derivative^[k] P) +
          (2 * f) ^ (k + 1) * derivative^[k + 1] P := by
      rw [𝒦]
      rcases 𝔁 k with rfl | hk_pos
      · simp
      · have hkp : (2 * f) * (2 * f) ^ (k - 1) = (2 * f) ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hkp1 : (2 * f) * (2 * f) ^ k = (2 * f) ^ (k + 1) := by rw [pow_succ']
        have hC2k : C ((2 * k : ℕ) : ZMod ℓ) = 2 * C (k : ZMod ℓ) := by
          rw [𝓠, map_mul, 𝔍, map_ofNat]
        calc 2 * f * (C (k : ZMod ℓ) * (2 * f) ^ (k - 1) * (2 * derivative f) *
              derivative^[k] P + (2 * f) ^ k * derivative (derivative^[k] P))
            = (2 * C (k : ZMod ℓ)) * derivative f *
                ((2 * f * (2 * f) ^ (k - 1)) * derivative^[k] P) +
                (2 * f * (2 * f) ^ k) * derivative (derivative^[k] P) := by ring
          _ = C ((2 * k : ℕ) : ZMod ℓ) * derivative f * ((2 * f) ^ k * derivative^[k] P) +
                (2 * f) ^ (k + 1) * derivative (derivative^[k] P) := by
              rw [← hC2k, hkp, hkp1]
    rw [hlhs, ih] at hmul
    have hrhs : 2 * f * ((derivative (U_op f k u) +
          (derivative (V_op f k v) * f ^ e + V_op f k v * derivative (f ^ e))) * X ^ (j * ℓ)) -
        C ((2 * k : ℕ) : ZMod ℓ) * derivative f *
          ((U_op f k u + V_op f k v * f ^ e) * X ^ (j * ℓ)) =
        (U_op f (k + 1) u + V_op f (k + 1) v * f ^ e) * X ^ (j * ℓ) := by
      simp only [U_op, V_op, LinearMap.comp_apply, stepU, stepV, LinearMap.sub_apply,
        LinearMap.mulLeft_apply]
      have hterm : 2 * f * (V_op f k v * derivative (f ^ e)) =
          -(V_op f k v * derivative f * f ^ e) := by
        calc 2 * f * (V_op f k v * derivative (f ^ e))
            = V_op f k v * (2 * f * derivative (f ^ e)) := by ring
          _ = V_op f k v * -(derivative f * f ^ e) := by rw [hfe_deriv]
          _ = -(V_op f k v * derivative f * f ^ e) := by ring
      have hC2k1 : C ((2 * k + 1 : ℕ) : ZMod ℓ) = C ((2 * k : ℕ) : ZMod ℓ) + 1 := by
        rw [𝔐, 𝔏, map_add, map_one]
      calc 2 * f * ((derivative (U_op f k u) +
              (derivative (V_op f k v) * f ^ e + V_op f k v * derivative (f ^ e))) * X ^ (j * ℓ)) -
            C ((2 * k : ℕ) : ZMod ℓ) * derivative f *
              ((U_op f k u + V_op f k v * f ^ e) * X ^ (j * ℓ))
          = (2 * f * derivative (U_op f k u) + 2 * f * derivative (V_op f k v) * f ^ e +
              2 * f * (V_op f k v * derivative (f ^ e)) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * V_op f k v * f ^ e) * X ^ (j * ℓ) := by ring
        _ = (2 * f * derivative (U_op f k u) + 2 * f * derivative (V_op f k v) * f ^ e +
              -(V_op f k v * derivative f * f ^ e) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * V_op f k v * f ^ e) * X ^ (j * ℓ) := by
            rw [hterm]
        _ = ((2 * f * derivative (U_op f k u) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u) +
              (2 * f * derivative (V_op f k v) -
              (C ((2 * k : ℕ) : ZMod ℓ) + 1) * derivative f * V_op f k v) * f ^ e) * X ^ (j * ℓ) := by
            ring
        _ = ((2 * f * derivative (U_op f k u) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u) +
              (2 * f * derivative (V_op f k v) -
              C ((2 * k + 1 : ℕ) : ZMod ℓ) * derivative f * V_op f k v) * f ^ e) * X ^ (j * ℓ) := by
            rw [← hC2k1]
    linear_combination hmul + hrhs

/-- Existence of a nonzero coefficient vector `(c, d)` in the kernel of Stepanov's linear map,
parameterized by opaque dimensions `(I J m : ℕ)` to avoid `whnf` blow-up. -/
private lemma exists_stepanov_coeffs (f : (ZMod ℓ)[X]) (ε : ZMod ℓ) (I J m : ℕ)
    (hf : f.natDegree ≤ 3) (hdim : m * (I + J + 2 * m) < 2 * (J * I)) :
    ∃ (c d : Fin J → Fin I → ZMod ℓ), (c, d) ≠ 0 ∧
      ∀ k < m,
        ∑ j : Fin J,
          (U_op f k (∑ i : Fin I, C (c j i) * X ^ (i : ℕ)) +
            C ε * V_op f k (∑ i : Fin I, C (d j i) * X ^ (i : ℕ))) * X ^ (j : ℕ) = 0 := by
  let mkPoly : (Fin I → ZMod ℓ) →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
    { toFun := fun c => ∑ i : Fin I, C (c i) * X ^ (i : ℕ)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, 𝓐]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul, 𝒵, mul_assoc] }
  let evalPoly (k : ℕ) :
      ((Fin J × Fin I → ZMod ℓ) × (Fin J × Fin I → ZMod ℓ)) →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
    { toFun := fun cd => ∑ j : Fin J,
        (U_op f k (mkPoly (fun i => cd.1 (j, i))) +
          C ε * V_op f k (mkPoly (fun i => cd.2 (j, i)))) * X ^ (j : ℕ)
      map_add' := fun cd₁ cd₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [← 𝓐]
        refine 𝒡 rfl fun j _ => ?_
        have h1 : mkPoly (fun i => cd₁.1 (j, i) + cd₂.1 (j, i)) =
            mkPoly (fun i => cd₁.1 (j, i)) + mkPoly (fun i => cd₂.1 (j, i)) := mkPoly.map_add _ _
        have h2 : mkPoly (fun i => cd₁.2 (j, i) + cd₂.2 (j, i)) =
            mkPoly (fun i => cd₁.2 (j, i)) + mkPoly (fun i => cd₂.2 (j, i)) := mkPoly.map_add _ _
        rw [h1, h2, map_add, map_add]
        ring
      map_smul' := fun r cd => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, 𝒵]
        refine 𝒡 rfl fun j _ => ?_
        have h1 : mkPoly (fun i => r • cd.1 (j, i)) =
            r • mkPoly (fun i => cd.1 (j, i)) := mkPoly.map_smul r _
        have h2 : mkPoly (fun i => r • cd.2 (j, i)) =
            r • mkPoly (fun i => cd.2 (j, i)) := mkPoly.map_smul r _
        rw [h1, h2, map_smul, map_smul, smul_eq_C_mul, smul_eq_C_mul]
        ring }
  let Φ : ((Fin J × Fin I → ZMod ℓ) × (Fin J × Fin I → ZMod ℓ)) →ₗ[ZMod ℓ]
      (Fin m × Fin (I + J + 2 * m) → ZMod ℓ) :=
    { toFun := fun cd kr => (evalPoly kr.1 cd).coeff kr.2
      map_add' := fun cd₁ cd₂ => by ext kr; simp [map_add]
      map_smul' := fun s cd => by ext kr; simp [map_smul] }
  have hfinrank_lt :
      Module.finrank (ZMod ℓ) (Fin m × Fin (I + J + 2 * m) → ZMod ℓ) <
      Module.finrank (ZMod ℓ) ((Fin J × Fin I → ZMod ℓ) × (Fin J × Fin I → ZMod ℓ)) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, 𝓸, 𝓸, 𝓌, 𝓌, 𝓌, 𝓌]
    omega
  have hker : ∃ cd, cd ≠ 0 ∧ Φ cd = 0 := by
    by_contra hall
    push Not at hall
    have hinj : 𝓲 Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro cd hcd
      by_contra hne
      exact hall cd hne hcd
    exact not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfinrank_lt
  obtain ⟨cd, hcd_ne, hΦ_zero⟩ := hker
  refine ⟨fun j i => cd.1 (j, i), fun j i => cd.2 (j, i), ?_, ?_⟩
  · intro h0
    apply hcd_ne
    ext ⟨j, i⟩
    · exact congrFun (congrFun (congrArg Prod.fst h0) j) i
    · exact congrFun (congrFun (congrArg Prod.snd h0) j) i
  · intro k hk
    have hmk_deg : ∀ v : Fin I → ZMod ℓ, (mkPoly v).natDegree < I ∨ mkPoly v = 0 := by
      intro v
      by_cases h0 : mkPoly v = 0
      · exact Or.inr h0
      · left
        have hle : ∀ r, I ≤ r → (mkPoly v).coeff r = 0 := fun r hr => by
          simp only [mkPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul,
            coeff_X_pow]
          refine 𝒸 fun i _ => ?_
          have : r ≠ (i : ℕ) := by omega
          simp [this]
        by_contra hge
        push Not at hge
        exact leadingCoeff_ne_zero.mpr h0 (hle _ hge)
    ext r
    simp only [coeff_zero]
    by_cases hr : r < I + J + 2 * m
    · have := congrFun hΦ_zero (⟨k, hk⟩, ⟨r, hr⟩)
      simpa [Φ, evalPoly, mkPoly] using this
    · change (evalPoly k cd).coeff r = 0
      simp only [evalPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
      refine 𝒸 fun j _ => ?_
      rw [coeff_mul_X_pow']
      split_ifs with hge
      · rw [coeff_add]
        have hu := natDegree_U_op_lt k hf (hmk_deg (fun i => cd.1 (j, i)))
        have hv := natDegree_V_op_lt k hf (hmk_deg (fun i => cd.2 (j, i)))
        have h1 : (U_op f k (mkPoly (fun i => cd.1 (j, i)))).coeff (r - j) = 0 := by
          rcases hu with hu | hu
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
          · rw [hu, coeff_zero]
        have h2 : (C ε * V_op f k (mkPoly (fun i => cd.2 (j, i)))).coeff (r - j) = 0 := by
          rw [coeff_C_mul]
          rcases hv with hv | hv
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          · rw [hv, coeff_zero, mul_zero]
        rw [h1, h2, add_zero]
      · rfl

/-- Stepanov's core upper bound on `S_ε = {x : ZMod ℓ | f(x)^((ℓ-1)/2) = ε}` for `ε ∈ {1, -1}`
and `f(X) = X^3 + A X + B` over `ZMod ℓ` (`ℓ ≥ 4096` prime). -/
theorem stepanov_card_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_ge : 4096 ≤ ℓ)
    (A B ε : ZMod ℓ) (hε : ε = 1 ∨ ε = -1) :
    let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
    let S : Finset (ZMod ℓ) := 𝒤.filter fun x => (f.eval x) ^ ((ℓ - 1) / 2) = ε
    (S.card : ℝ) ≤ (ℓ : ℝ) / 2 + 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
  intro f S
  have hℓ_prime : ℓ.Prime := Fact.out
  have hℓ_odd : ℓ % 2 = 1 := by
    have := hℓ_prime.eq_two_or_odd; omega
  set e := (ℓ - 1) / 2
  set m := 𝒭 (𝒭 ℓ)
  have hm_ge : 8 ≤ m := by
    have h1 : 64 ≤ 𝒭 ℓ := (𝔒).mpr (by omega)
    exact (𝔒).mpr (by omega)
  have hm4_le : m ^ 4 ≤ ℓ := by
    have h1 : m * m ≤ 𝒭 ℓ := 𝔑 (𝒭 ℓ)
    have h2 : 𝒭 ℓ * 𝒭 ℓ ≤ ℓ := 𝔑 ℓ
    have h3 : (m * m) * (m * m) ≤ 𝒭 ℓ * 𝒭 ℓ := 𝔋 h1 h1
    calc m ^ 4 = (m * m) * (m * m) := by ring
      _ ≤ ℓ := le_trans h3 h2
  have hℓ_lt_m14 : ℓ < (m + 1) ^ 4 := by
    have h1 : 𝒭 ℓ < (m + 1) * (m + 1) := 𝔇 (𝒭 ℓ)
    have h2 : ℓ < (𝒭 ℓ + 1) * (𝒭 ℓ + 1) := 𝔇 ℓ
    have h3 : 𝒭 ℓ + 1 ≤ (m + 1) * (m + 1) := h1
    have h4 : (𝒭 ℓ + 1) * (𝒭 ℓ + 1) ≤ ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) := 𝔋 h3 h3
    calc ℓ < (𝒭 ℓ + 1) * (𝒭 ℓ + 1) := h2
      _ ≤ ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) := h4
      _ = (m + 1) ^ 4 := by ring
  set I := m ^ 3
  set J := m / 2 + 4
  have hI_lt : 4 * I + 3 < ℓ := by
    have : 4 * m ^ 3 + 3 < m ^ 4 := by nlinarith
    omega
  have hf_deg : f.natDegree = 3 := by
    have h1 : (C A * X + C B).natDegree ≤ 1 := by
      calc (C A * X + C B).natDegree
          ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
        _ = 1 := by decide
    have hX3 : (X ^ 3 : (ZMod ℓ)[X]).natDegree = 3 := natDegree_X_pow 3
    have : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
    rw [this, natDegree_add_eq_left_of_natDegree_lt (by omega), hX3]
  have hf_monic : f.Monic := by
    have h1 : (C A * X + C B).natDegree < (X ^ 3 : (ZMod ℓ)[X]).natDegree := by
      have : (C A * X + C B).natDegree ≤ 1 := by
        calc (C A * X + C B).natDegree
            ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
          _ = 1 := by decide
      rw [natDegree_X_pow]; omega
    have : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
    rw [this]
    exact (monic_X_pow 3).add_of_left (degree_lt_degree h1)
  have hdim : m * (I + J + 2 * m) < 2 * (J * I) := by
    have h2J : m + 7 ≤ 2 * J := by omega
    have hJle : J ≤ m + 4 := by omega
    have hm2 : J + 2 * m < 7 * m ^ 2 := by nlinarith
    have hmul : m * (J + 2 * m) < 7 * I := by
      calc m * (J + 2 * m) < m * (7 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hm2 (by omega)
        _ = 7 * I := by simp only [I]; ring
    have h2JI : (m + 7) * I ≤ 2 * (J * I) := by
      calc (m + 7) * I ≤ (2 * J) * I := 𝓄 I h2J
        _ = 2 * (J * I) := by ring
    nlinarith
  obtain ⟨c, d, hcd_ne, heval_zero⟩ := exists_stepanov_coeffs f ε I J m (by omega) hdim
  let mk (v : Fin I → ZMod ℓ) : (ZMod ℓ)[X] := ∑ i : Fin I, C (v i) * X ^ (i : ℕ)
  have hmk_coeff : ∀ (v : Fin I → ZMod ℓ) (r : ℕ), I ≤ r → (mk v).coeff r = 0 := fun v r hr => by
    simp only [mk, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine 𝒸 fun i _ => ?_
    have : r ≠ (i : ℕ) := by omega
    simp [this]
  let U : (ZMod ℓ)[X] := ∑ j : Fin J, mk (c j) * X ^ ((j : ℕ) * ℓ)
  let V : (ZMod ℓ)[X] := ∑ j : Fin J, mk (d j) * X ^ ((j : ℕ) * ℓ)
  let P : (ZMod ℓ)[X] := U + V * f ^ e
  have hI_lt_ℓ : I < ℓ := by omega
  have hm_le_ℓ : m ≤ ℓ := by
    have : m ≤ m ^ 4 := by nlinarith
    omega
  have hcoeff_block : ∀ (a : Fin J → Fin I → ZMod ℓ) (j : Fin J) (i : Fin I),
      (∑ j' : Fin J, mk (a j') * X ^ ((j' : ℕ) * ℓ)).coeff ((i : ℕ) + (j : ℕ) * ℓ) = a j i := by
    intro a j i
    rw [finsetSum_coeff, 𝓓 j]
    · rw [coeff_mul_X_pow']
      have hge : (j : ℕ) * ℓ ≤ (i : ℕ) + (j : ℕ) * ℓ := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel, mk, finsetSum_coeff]
      rw [𝓓 i]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro i' _ hi'
        have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hi' (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne]
      · intro hi; exact absurd (𝒞 i) hi
    · intro j' _ hj'
      by_cases hge : (j' : ℕ) * ℓ ≤ (i : ℕ) + (j : ℕ) * ℓ
      · rw [coeff_mul_X_pow', if_pos hge]
        have hlt_j : (j' : ℕ) < (j : ℕ) := by
          by_contra hnot
          have hle_j : (j : ℕ) + 1 ≤ (j' : ℕ) := by
            have hne : (j' : ℕ) ≠ (j : ℕ) := fun h => hj' (Fin.ext h)
            omega
          have hmul : ((j : ℕ) + 1) * ℓ ≤ (j' : ℕ) * ℓ := 𝓄 ℓ hle_j
          rw [add_mul, one_mul] at hmul
          have : (i : ℕ) < ℓ := lt_trans i.isLt hI_lt_ℓ
          omega
        have hbig : I ≤ (i : ℕ) + (j : ℕ) * ℓ - (j' : ℕ) * ℓ := by
          have hmul : ((j' : ℕ) + 1) * ℓ ≤ (j : ℕ) * ℓ := 𝓄 ℓ hlt_j
          rw [add_mul, one_mul] at hmul
          omega
        exact hmk_coeff (a j') _ hbig
      · rw [coeff_mul_X_pow', if_neg hge]
    · intro hj; exact absurd (𝒞 j) hj
  have hdeg_mod_lt : ∀ (a : Fin J → Fin I → ZMod ℓ),
      let Q := ∑ j' : Fin J, mk (a j') * X ^ ((j' : ℕ) * ℓ)
      Q ≠ 0 → Q.natDegree % ℓ < I ∧ Q.natDegree < J * ℓ := by
    intro a Q hQ
    have hcoeff_ne : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    rw [finsetSum_coeff] at hcoeff_ne
    obtain ⟨j', _, hj'ne⟩ := 𝕑 hcoeff_ne
    by_cases hge : (j' : ℕ) * ℓ ≤ Q.natDegree
    · rw [coeff_mul_X_pow', if_pos hge] at hj'ne
      have hlt_I : Q.natDegree - (j' : ℕ) * ℓ < I := by
        by_contra hbig
        push Not at hbig
        exact hj'ne (hmk_coeff (a j') _ hbig)
      have hQ_eq : Q.natDegree = (Q.natDegree - (j' : ℕ) * ℓ) + (j' : ℕ) * ℓ := by omega
      have hmod : Q.natDegree % ℓ = Q.natDegree - (j' : ℕ) * ℓ := by
        conv_lhs => rw [hQ_eq]
        rw [𝓬, 𝓣 (lt_trans hlt_I hI_lt_ℓ)]
      refine ⟨by omega, ?_⟩
      have hmul : ((j' : ℕ) + 1) * ℓ ≤ J * ℓ := 𝓄 ℓ j'.isLt
      rw [add_mul, one_mul] at hmul
      omega
    · rw [coeff_mul_X_pow', if_neg hge] at hj'ne
      exact absurd rfl hj'ne
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hcd_ne
      ext j i
      · have := hcoeff_block c j i
        simpa [U, hboth.1] using this.symm
      · have := hcoeff_block d j i
        simpa [V, hboth.2] using this.symm
    have hfe_monic : (f ^ e).Monic := hf_monic.pow e
    have hfe_ne : f ^ e ≠ 0 := hfe_monic.ne_zero
    have hfe_deg : (f ^ e).natDegree = 3 * e := by
      rw [hf_monic.natDegree_pow, hf_deg]; ring
    have hU_eq : U = -(V * f ^ e) := eq_neg_of_add_eq_zero_left hP0
    have hU_ne : U ≠ 0 := by
      rcases hUV_ne with hU | hV
      · exact hU
      · rw [hU_eq, neg_ne_zero]; exact mul_ne_zero hV hfe_ne
    have hV_ne : V ≠ 0 := by
      intro hV0; rw [hV0, zero_mul, neg_zero] at hU_eq; exact hU_ne hU_eq
    have hdeg_eq : U.natDegree = V.natDegree + 3 * e := by
      rw [hU_eq, natDegree_neg, natDegree_mul hV_ne hfe_ne, hfe_deg]
    have hU_mod : U.natDegree % ℓ < I := (hdeg_mod_lt c hU_ne).1
    have hV_mod : V.natDegree % ℓ < I := (hdeg_mod_lt d hV_ne).1
    have h3e : 3 * e = ℓ + (ℓ - 3) / 2 := by omega
    have hmod_rhs : (V.natDegree + 3 * e) % ℓ = V.natDegree % ℓ + (ℓ - 3) / 2 := by
      have hsum_lt : V.natDegree % ℓ + (ℓ - 3) / 2 < ℓ := by omega
      rw [h3e, show V.natDegree + (ℓ + (ℓ - 3) / 2) = (V.natDegree + (ℓ - 3) / 2) + 1 * ℓ by omega, 𝓬, Nat.add_mod, 𝓣 (by omega : (ℓ - 3) / 2 < ℓ), 𝓣 hsum_lt]
    rw [hdeg_eq, hmod_rhs] at hU_mod
    omega
  have hdvd_S : ∀ x ∈ S, (X - C x) ^ m ∣ P := by
    intro x hx
    simp only [S, 𝒜, 𝒞, true_and] at hx
    apply pow_sub_dvd_of_iterate_derivative_eval_zero m hm_le_ℓ x P
    intro k hk
    have hP_sum : P = ∑ j : Fin J, (mk (c j) + mk (d j) * f ^ e) * X ^ ((j : ℕ) * ℓ) := by
      simp only [P, U, V, 𝔄, ← 𝓐]
      refine 𝒡 rfl fun j _ => ?_; ring
    have hderiv_P : (2 * f) ^ k * derivative^[k] P =
        ∑ j : Fin J, (U_op f k (mk (c j)) + V_op f k (mk (d j)) * f ^ e) *
          X ^ ((j : ℕ) * ℓ) := by
      have hlin : ∀ t : ℕ, derivative^[t] P =
          ∑ j : Fin J, derivative^[t] ((mk (c j) + mk (d j) * f ^ e) * X ^ ((j : ℕ) * ℓ)) := by
        intro t
        rw [hP_sum]
        induction t with
        | zero => simp
        | succ t iht =>
          rw [𝒦, iht, map_sum]
          refine 𝒡 rfl fun j _ => ?_
          rw [𝒦]
      rw [hlin k, 𝒵]
      refine 𝒡 rfl fun j _ => iterate_derivative_term hℓ_odd f _ _ j k
    have heval_eq : ((2 * f) ^ k * derivative^[k] P).eval x =
        (∑ j : Fin J, (U_op f k (mk (c j)) + C ε * V_op f k (mk (d j))) * X ^ (j : ℕ)).eval x := by
      rw [hderiv_P]
      simp only [eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_C]
      refine 𝒡 rfl fun j _ => ?_
      have hxpow : x ^ ((j : ℕ) * ℓ) = x ^ (j : ℕ) := by
        rw [mul_comm, pow_mul, 𝕝]
      rw [hxpow, hx]
      ring
    rw [heval_zero k hk, eval_zero, eval_mul, eval_pow, eval_mul, eval_ofNat] at heval_eq
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, 𝒴]
      intro h; have := 𝒯 (by omega) h; omega
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : e ≠ 0)] at hx
      rcases hε with rfl | rfl
      · exact zero_ne_one hx
      · exact zero_ne_one (neg_eq_zero.mp hx.symm).symm
    exact (mul_eq_zero.mp heval_eq).resolve_left (pow_ne_zero k (mul_ne_zero h2ne hfx_ne))
  have hprod_dvd : (∏ x ∈ S, (X - C x) ^ m) ∣ P := prod_pow_sub_dvd S m P hdvd_S
  have hprod_deg : (∏ x ∈ S, (X - C x) ^ m).natDegree = m * S.card := by
    have hmonic : ∀ x ∈ S, ((X - C x) ^ m).Monic := fun x _ => (monic_X_sub_C x).pow m
    rw [natDegree_prod_of_monic _ _ hmonic]
    simp only [Monic.natDegree_pow (monic_X_sub_C _), natDegree_X_sub_C, mul_one, 𝓁, smul_eq_mul, mul_comm]
  have hmS_le : m * S.card ≤ P.natDegree := by
    rw [← hprod_deg]
    exact natDegree_le_of_dvd hprod_dvd hP_ne
  have hP_deg_le : P.natDegree ≤ (J - 1) * ℓ + I + 3 * e := by
    have hU_le : U.natDegree ≤ (J - 1) * ℓ + I := by
      by_cases hU0 : U = 0
      · simp [hU0]
      · have h1 := hdeg_mod_lt c hU0
        have : U.natDegree = ℓ * (U.natDegree / ℓ) + U.natDegree % ℓ := (𝔉 _ _).symm
        have hdiv : U.natDegree / ℓ ≤ J - 1 := by
          have : U.natDegree / ℓ < J := 𝓺 (by linarith [h1.2])
          omega
        nlinarith [h1.1]
    have hV_le : V.natDegree ≤ (J - 1) * ℓ + I := by
      by_cases hV0 : V = 0
      · simp [hV0]
      · have h1 := hdeg_mod_lt d hV0
        have : V.natDegree = ℓ * (V.natDegree / ℓ) + V.natDegree % ℓ := (𝔉 _ _).symm
        have hdiv : V.natDegree / ℓ ≤ J - 1 := by
          have : V.natDegree / ℓ < J := 𝓺 (by linarith [h1.2])
          omega
        nlinarith [h1.1]
    have hfe_deg : (f ^ e).natDegree = 3 * e := by
      rw [hf_monic.natDegree_pow, hf_deg]; ring
    have hVfe_le : (V * f ^ e).natDegree ≤ (J - 1) * ℓ + I + 3 * e := by
      have := natDegree_mul_le (p := V) (q := f ^ e)
      omega
    calc P.natDegree = (U + V * f ^ e).natDegree := rfl
      _ ≤ max U.natDegree (V * f ^ e).natDegree := natDegree_add_le _ _
      _ ≤ (J - 1) * ℓ + I + 3 * e := max_le (by omega) hVfe_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hbound_nat : m * S.card ≤ (m / 2) * ℓ + 5 * ℓ := by
    have : (J - 1) * ℓ + I + 3 * e ≤ (m / 2) * ℓ + 5 * ℓ := by
      have hJ1 : J - 1 = m / 2 + 3 := by omega
      have h2e : 2 * e ≤ ℓ := by omega
      have h4I : 4 * I ≤ ℓ := by omega
      rw [hJ1]
      nlinarith
    omega
  have hbound_real : (m : ℝ) * (S.card : ℝ) ≤ ((m : ℝ) / 2) * (ℓ : ℝ) + 5 * (ℓ : ℝ) := by
    have h1 : ((m * S.card : ℕ) : ℝ) ≤ (((m / 2) * ℓ + 5 * ℓ : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    have hdiv2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    push_cast at h1
    nlinarith
  have hS_le : (S.card : ℝ) ≤ (ℓ : ℝ) / 2 + 5 * (ℓ : ℝ) / (m : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hbound_real (le_of_lt hm_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hm_pos)] at h1
    calc (S.card : ℝ) ≤ ((m : ℝ) / 2 * (ℓ : ℝ) + 5 * (ℓ : ℝ)) / (m : ℝ) := h1
      _ = (ℓ : ℝ) / 2 + 5 * (ℓ : ℝ) / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
  have h5_le_6 : 5 * (ℓ : ℝ) / (m : ℝ) ≤ 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
    have hℓ_rpow : (ℓ : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) + 1 := by
      have hlt_R : (ℓ : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := by
        have : (ℓ : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hℓ_lt_m14
        push_cast at this; linarith
      have h1 := 𝓋 (le_of_lt hℓ_pos) hlt_R (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← 𝓚 ((m : ℝ) + 1) 4, ← 𝓮 (by positivity)] at h1
      simpa using h1
    have hm1_le : (m : ℝ) + 1 ≤ (9 / 8 : ℝ) * (m : ℝ) := by
      have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hℓ14_le : (ℓ : ℝ) ^ (1 / 4 : ℝ) ≤ (9 / 8 : ℝ) * (m : ℝ) := le_trans hℓ_rpow hm1_le
    have hprod : (ℓ : ℝ) ^ (1 / 4 : ℝ) * (ℓ : ℝ) ^ (3 / 4 : ℝ) = (ℓ : ℝ) := by
      rw [← 𝔊 hℓ_pos]; norm_num
    rw [div_le_iff₀ hm_pos]
    calc 5 * (ℓ : ℝ) = 5 * ((ℓ : ℝ) ^ (1 / 4 : ℝ) * (ℓ : ℝ) ^ (3 / 4 : ℝ)) := by rw [hprod]
      _ ≤ 5 * (((9 / 8 : ℝ) * (m : ℝ)) * (ℓ : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
      _ = (45 / 8 : ℝ) * (ℓ : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) := by ring
      _ ≤ 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) := by
          have : (0 : ℝ) ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) := by positivity
          nlinarith
  linarith

end StepanovOp

end StepanovCore

/-
# Stepanov's Bound for Elliptic Curves over Prime Fields `𝔽_ℓ` (`ℓ ≥ 4096`)

Wraps `StepanovCore.stepanov_card_le` with:
1. Canonical ring isomorphism `ZMod ℓ ≃+* F` for any finite field `F` of prime cardinality `ℓ`.
2. Reduction of any elliptic Weierstrass curve `W / ZMod ℓ` (`ℓ ≥ 4096`) to short Weierstrass
   form `y^2 = x^3 + A x + B`.
3. Elementary Euler-criterion point count `Nat.card W.toAffine.Point = 1 + 2|S_+| + |S_0|`.
4. Final bound `|(ℓ : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ 13 * (ℓ : ℝ) ^ (3 / 4 : ℝ)`.
-/

namespace StepanovBound

open Polynomial

/-- Any finite field `F` of prime cardinality `ℓ` has characteristic `ℓ`. -/
private lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : 𝒧 F = ℓ) : CharP F ℓ := by
  have hadd : addOrderOf (1 : F) ∣ ℓ := hcard ▸ addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h => by
    have h0 := addOrderOf_nsmul_eq_zero (1 : F)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : F) = ℓ := (hℓ.eq_one_or_self_of_dvd _ hadd).resolve_left hne1
  exact ⟨fun n => by rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]⟩

/-- Canonical ring isomorphism `ZMod ℓ ≃+* F` for a finite field `F` of prime cardinality `ℓ`. -/
private noncomputable def ringEquivZMod {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : 𝒧 F = ℓ) : ZMod ℓ ≃+* F := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : CharP F ℓ := charP_of_card_prime hℓ hcard
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine RingEquiv.ofBijective (𝔎 (dvd_refl ℓ) F) ?_
  rw [𝔯]
  exact ⟨(𝔎 (dvd_refl ℓ) F).injective, by rw [𝔂, hcard]⟩

/-- Elementary Euler's criterion over `ZMod ℓ` (odd prime `ℓ`): for `a ≠ 0`,
`a ^ ((ℓ - 1) / 2) = 1 ↔ ∃ y : ZMod ℓ, y ^ 2 = a`. -/
private lemma euler_criterion {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : ℓ % 2 = 1)
    {a : ZMod ℓ} (ha : a ≠ 0) :
    a ^ ((ℓ - 1) / 2) = 1 ↔ ∃ y : ZMod ℓ, y ^ 2 = a := by
  set e := (ℓ - 1) / 2
  have hℓ_gt : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have he2 : 2 * e = ℓ - 1 := by omega
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, 𝒴]
    intro h; have := 𝒯 (by omega) h; omega
  constructor
  · intro hpow
    -- Count nonzero squares vs roots of `X ^ e - 1`
    let S_sq : Finset (ZMod ℓ) := (𝒤.filter (fun y : ZMod ℓ => y ≠ 0)).image (fun y => y ^ 2)
    let S_rt : Finset (ZMod ℓ) := 𝒤.filter (fun x : ZMod ℓ => x ^ e = 1)
    have hsub : S_sq ⊆ S_rt := by
      intro x hx
      simp only [S_sq, 𝓍, 𝒜, 𝒞, true_and] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [S_rt, 𝒜, 𝒞, true_and]
      rw [← pow_mul, he2, 𝓆 hy]
    have hrt_le : S_rt.card ≤ e := by
      let g : (ZMod ℓ)[X] := X ^ e - 1
      have hg_ne : g ≠ 0 := by
        intro h0
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff e) h0
        simp only [g, coeff_sub, coeff_X_pow, ↓reduceIte, coeff_one, coeff_zero] at this
        have he0 : e ≠ 0 := by omega
        simp [he0] at this
      have hg_deg : g.natDegree ≤ e := by
        calc g.natDegree ≤ max (X ^ e : (ZMod ℓ)[X]).natDegree (1 : (ZMod ℓ)[X]).natDegree :=
              natDegree_sub_le _ _
          _ ≤ max e 0 := max_le_max (by simp) (by simp)
          _ = e := by omega
      have hsub_roots : S_rt.val ⊆ g.roots := by
        intro x hx
        rw [𝔅] at hx
        simp only [S_rt, 𝒜, 𝒞, true_and] at hx
        rw [mem_roots hg_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hx, sub_self]
      calc S_rt.card = S_rt.val.card := rfl
        _ ≤ g.roots.card := 𝓭 (𝓩 S_rt.nodup |>.mpr hsub_roots)
        _ ≤ g.natDegree := card_roots' g
        _ ≤ e := hg_deg
    have hsq_eq : 2 * S_sq.card = ℓ - 1 := by
      let nz : Finset (ZMod ℓ) := 𝒤.filter (fun y : ZMod ℓ => y ≠ 0)
      have hnz_card : nz.card = ℓ - 1 := by
        have : nz = 𝒤.erase (0 : ZMod ℓ) := by
          ext y; simp [nz]
        rw [this, 𝕔 (𝒞 _), 𝓾, 𝔂]
      have hfib : ∀ x ∈ S_sq, (nz.filter (fun y => y ^ 2 = x)).card = 2 := by
        intro x hx
        simp only [S_sq, 𝓍, 𝒜, 𝒞, true_and] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hpair : nz.filter (fun z => z ^ 2 = y ^ 2) = {y, -y} := by
          ext z
          simp only [nz, 𝒜, 𝒞, true_and, 𝓗, 𝓶]
          constructor
          · intro ⟨_, hz⟩
            exact sq_eq_sq_iff_eq_or_eq_neg.mp hz
          · rintro (rfl | rfl)
            · exact ⟨hy, rfl⟩
            · exact ⟨neg_ne_zero.mpr hy, neg_sq y⟩
        rw [hpair, 𝓿]
        intro heq
        have h2y : (2 : ZMod ℓ) * y = 0 := by
          calc (2 : ZMod ℓ) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy
      have hsum := 𝓖 (f := fun y : ZMod ℓ => y ^ 2)
        (s := nz) (t := S_sq) (fun y hy => 𝕌 _ hy)
      rw [hnz_card] at hsum
      have hsum2 : ∑ x ∈ S_sq, (nz.filter (fun y => y ^ 2 = x)).card = 2 * S_sq.card := by
        rw [𝒡 rfl hfib, 𝓁, smul_eq_mul, mul_comm]
      omega
    have hcard_eq : S_sq.card = S_rt.card := by
      have hle : S_sq.card ≤ S_rt.card := 𝓔 hsub
      omega
    have heq : S_sq = S_rt := 𝕒 hsub (by omega)
    have ha_mem : a ∈ S_sq := by
      rw [heq]
      simp [S_rt, hpow]
    simp only [S_sq, 𝓍, 𝒜, 𝒞, true_and] at ha_mem
    obtain ⟨y, _, hy⟩ := ha_mem
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := fun h0 => ha (by rw [h0, zero_pow (by norm_num)])
    rw [← pow_mul, he2, 𝓆 hy]

/-- Main Stepanov point-count bound for any elliptic Weierstrass curve over a finite field `F`
of prime cardinality `ℓ ≥ 4096`. -/
theorem card_weierstrass_sub_bound {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_ge : 4096 ≤ ℓ)
    (hcard : 𝒧 F = ℓ) :
    |((ℓ : ℤ) + 1 - (𝒥 W.toAffine.Point : ℤ))| ≤ 13 * ((ℓ : ℝ) ^ (3 / 4 : ℝ)) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_odd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, 𝒴]
    intro h; have := 𝒯 (by omega) h; omega
  have h3ne : (3 : ZMod ℓ) ≠ 0 := by
    rw [show (3 : ZMod ℓ) = ((3 : ℕ) : ZMod ℓ) by norm_num, Ne, 𝒴]
    intro h; have := 𝒯 (by omega) h; omega
  -- Step 1: Transport `W` from `F` to `ZMod ℓ` via `e : ZMod ℓ ≃+* F`.
  let e : ZMod ℓ ≃+* F := ringEquivZMod hℓ hcard
  let W0 : WeierstrassCurve (ZMod ℓ) := W.map e.symm.toRingHom
  have hcard_map : 𝒥 W.toAffine.Point = 𝒥 W0.toAffine.Point := by
    refine 𝓫 ?_
    refine
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (e.symm x) (e.symm y) <|
              (W.toAffine.map_nonsingular e.symm.injective x y).mpr h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (e x) (e y) <| by
              have h1 : (W.toAffine.map e.symm.toRingHom).Nonsingular (e.symm (e x)) (e.symm (e y)) := by
                simpa [W0, WeierstrassCurve.Affine.map] using h
              exact (W.toAffine.map_nonsingular e.symm.injective (e x) (e y)).mp h1
        left_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp
        right_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp }
  rw [hcard_map]
  -- Step 2: Every solution of `W0.toAffine.Equation` is nonsingular because `W0` is elliptic.
  have : W0.IsElliptic := by
    have hΔ : W0.Δ = e.symm W.Δ := by
      simp [W0, WeierstrassCurve.map_Δ]
    exact ⟨by rw [hΔ]; exact IsUnit.map e.symm.toRingHom ⟨W.Δ', W.coe_Δ'⟩⟩
  -- Step 3: Bijection between `W0.toAffine.Point` and `Option {(x, y) | y^2 = x^3 + A x + B}`.
  let c₂ : ZMod ℓ := W0.a₂ + W0.a₁ ^ 2 / 4
  let c₄ : ZMod ℓ := W0.a₄ + W0.a₁ * W0.a₃ / 2
  let c₆ : ZMod ℓ := W0.a₆ + W0.a₃ ^ 2 / 4
  let r : ZMod ℓ := c₂ / 3
  let A : ZMod ℓ := c₄ - 3 * r ^ 2
  let B : ZMod ℓ := c₆ - c₄ * r + 2 * r ^ 3
  let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
  have hshort_iff : ∀ x y : ZMod ℓ,
      W0.toAffine.Equation x y ↔
        (y + (W0.a₁ * x + W0.a₃) / 2) ^ 2 = f.eval (x + r) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    have h4ne : (4 : ZMod ℓ) ≠ 0 := by
      have : (4 : ZMod ℓ) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2ne h2ne
    have hid : (y + (W0.a₁ * x + W0.a₃) / 2) ^ 2 - f.eval (x + r) =
        (y ^ 2 + W0.a₁ * x * y + W0.a₃ * y) - (x ^ 3 + W0.a₂ * x ^ 2 + W0.a₄ * x + W0.a₆) := by
      simp only [f, eval_add, eval_pow, eval_mul, eval_X, eval_C, A, B, r, c₂, c₄, c₆]
      field_simp [h2ne, h3ne, h4ne]
      ring
    rw [← sub_eq_zero, ← sub_eq_zero (b := f.eval (x + r)), hid]
  let Sol : Finset (ZMod ℓ × ZMod ℓ) :=
    𝒤.filter (fun p : ZMod ℓ × ZMod ℓ => p.2 ^ 2 = f.eval p.1)
  have hpoint_card : 𝒥 W0.toAffine.Point = 1 + Sol.card := by
    have heq : W0.toAffine.Point ≃ Option {p : ZMod ℓ × ZMod ℓ // p ∈ Sol} :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h =>
            some ⟨(x + r, y + (W0.a₁ * x + W0.a₃) / 2), by
              simp only [Sol, 𝒜, 𝒞, true_and]
              exact (hshort_iff x y).mp h.left⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(u, v), hu⟩ =>
            .some (u - r) (v - (W0.a₁ * (u - r) + W0.a₃) / 2) <| by
              have heq_uv : W0.toAffine.Equation (u - r) (v - (W0.a₁ * (u - r) + W0.a₃) / 2) := by
                rw [hshort_iff]
                simp only [Sol, 𝒜, 𝒞, true_and] at hu
                simpa [sub_add_cancel] using hu
              exact W0.toAffine.equation_iff_nonsingular.mp heq_uv
        left_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp
        right_inv := fun o => by
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨⟨u, v⟩, hu⟩
            simp }
    rw [𝓫 heq, 𝒬, 𝓴, 𝔮]
    omega
  -- Step 4: Partition `ZMod ℓ` into `S0`, `Sp`, `Sm` and relate `Sol.card` to `Sp`, `Sm`.
  set e_exp := (ℓ - 1) / 2
  let S0 : Finset (ZMod ℓ) := 𝒤.filter (fun x : ZMod ℓ => f.eval x = 0)
  let Sp : Finset (ZMod ℓ) := 𝒤.filter (fun x : ZMod ℓ => f.eval x ^ e_exp = 1)
  let Sm : Finset (ZMod ℓ) := 𝒤.filter (fun x : ZMod ℓ => f.eval x ^ e_exp = -1)
  have he_ne0 : e_exp ≠ 0 := by omega
  have hdisj_0p : Disjoint S0 Sp := by
    rw [𝓂]
    intro x hx0 hxp
    simp only [S0, Sp, 𝒜, 𝒞, true_and] at hx0 hxp
    rw [hx0, zero_pow he_ne0] at hxp
    exact zero_ne_one hxp
  have hdisj_0m : Disjoint S0 Sm := by
    rw [𝓂]
    intro x hx0 hxm
    simp only [S0, Sm, 𝒜, 𝒞, true_and] at hx0 hxm
    rw [hx0, zero_pow he_ne0] at hxm
    exact zero_ne_one (neg_eq_zero.mp hxm.symm).symm
  have hdisj_pm : Disjoint Sp Sm := by
    rw [𝓂]
    intro x hxp hxm
    simp only [Sp, Sm, 𝒜, 𝒞, true_and] at hxp hxm
    have h20 : (2 : ZMod ℓ) = 0 := by linear_combination hxm - hxp
    exact h2ne h20
  have hunion : S0 ∪ (Sp ∪ Sm) = 𝒤 := by
    ext x
    simp only [𝕇, 𝒞, iff_true, S0, Sp, Sm, 𝒜,
      true_and]
    by_cases h0 : f.eval x = 0
    · exact Or.inl h0
    · right
      have hsq : (f.eval x ^ e_exp) ^ 2 = 1 := by
        rw [← pow_mul, show e_exp * 2 = ℓ - 1 by omega, 𝓆 h0]
      exact sq_eq_one_iff.mp hsq
  have hpart_card : S0.card + Sp.card + Sm.card = ℓ := by
    have h1 := congrArg 𝕗 hunion
    rw [𝓢 (𝓦.mpr ⟨hdisj_0p, hdisj_0m⟩), 𝓢 hdisj_pm, 𝓾, 𝔂] at h1
    omega
  have hSol_card : Sol.card = 2 * Sp.card + S0.card := by
    have hfib := 𝓖 (f := Prod.fst) (s := Sol)
      (t := (𝒤 : Finset (ZMod ℓ))) (fun _ _ => 𝒞 _)
    have hfib_eq : ∀ x : ZMod ℓ, (Sol.filter (fun p => p.1 = x)).card =
        (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card := by
      intro x
      refine 𝕖 (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Sol, 𝒜, 𝒞, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [𝒜] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro y hy
        simp only [𝒜, 𝒞, true_and] at hy
        exact ⟨(x, y), by simp [Sol, hy], rfl⟩
    rw [hfib, 𝒡 rfl (fun x _ => hfib_eq x)]
    have hsplit : ∑ x : ZMod ℓ, (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
        ∑ x ∈ S0 ∪ (Sp ∪ Sm), (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card := by
      rw [hunion]
    rw [hsplit, 𝓽 (𝓦.mpr ⟨hdisj_0p, hdisj_0m⟩), 𝓽 hdisj_pm]
    have hsum0 : ∑ x ∈ S0, (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
        S0.card := by
      have : ∀ x ∈ S0, (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 1 := by
        intro x hx
        simp only [S0, 𝒜, 𝒞, true_and] at hx
        have : 𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x) = {0} := by
          ext y; simp [hx]
        rw [this, 𝕓]
      rw [𝒡 rfl this, 𝓁, smul_eq_mul, mul_one]
    have hsump : ∑ x ∈ Sp, (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
        2 * Sp.card := by
      have : ∀ x ∈ Sp, (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 2 := by
        intro x hx
        simp only [Sp, 𝒜, 𝒞, true_and] at hx
        have hfx_ne : f.eval x ≠ 0 := by
          intro h0; rw [h0, zero_pow he_ne0] at hx; exact zero_ne_one hx
        obtain ⟨y, hy⟩ := (euler_criterion hℓ_odd hfx_ne).mp hx
        have hy_ne : y ≠ 0 := fun h0 => hfx_ne (by rw [← hy, h0, zero_pow (by norm_num)])
        have hpair : 𝒤.filter (fun z : ZMod ℓ => z ^ 2 = f.eval x) = {y, -y} := by
          ext z
          simp only [𝒜, 𝒞, true_and, 𝓗, 𝓶, ← hy]
          exact sq_eq_sq_iff_eq_or_eq_neg
        rw [hpair, 𝓿]
        intro heq
        have h2y : (2 : ZMod ℓ) * y = 0 := by
          calc (2 : ZMod ℓ) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy_ne
      rw [𝒡 rfl this, 𝓁, smul_eq_mul, mul_comm]
    have hsumm : ∑ x ∈ Sm, (𝒤.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 0 := by
      refine 𝒸 fun x hx => ?_
      simp only [Sm, 𝒜, 𝒞, true_and] at hx
      have hfx_ne : f.eval x ≠ 0 := by
        intro h0; rw [h0, zero_pow he_ne0] at hx
        exact zero_ne_one (neg_eq_zero.mp hx.symm).symm
      rw [𝕕, 𝓨]
      intro y _ hy
      have h1 := (euler_criterion hℓ_odd hfx_ne).mpr ⟨y, hy⟩
      have h20 : (2 : ZMod ℓ) = 0 := by linear_combination hx - h1
      exact h2ne h20
    rw [hsum0, hsump, hsumm]
    omega
  have hS0_le : S0.card ≤ 3 := by
    have hf_deg : f.natDegree = 3 := by
      have h1 : (C A * X + C B).natDegree ≤ 1 := by
        calc (C A * X + C B).natDegree
            ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
          _ = 1 := by decide
      have : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
      rw [this, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
        natDegree_X_pow]
    have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
    have hsub_roots : S0.val ⊆ f.roots := by
      intro x hx
      rw [𝔅] at hx
      simp only [S0, 𝒜, 𝒞, true_and] at hx
      rw [mem_roots hf_ne, IsRoot.def]
      exact hx
    calc S0.card = S0.val.card := rfl
      _ ≤ f.roots.card := 𝓭 (𝓩 S0.nodup |>.mpr hsub_roots)
      _ ≤ f.natDegree := card_roots' f
      _ = 3 := hf_deg
  -- Step 5: Apply Stepanov's upper bound to both `Sp` (`ε = 1`) and `Sm` (`ε = -1`).
  have hp_le : (Sp.card : ℝ) ≤ (ℓ : ℝ) / 2 + 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ) :=
    StepanovCore.stepanov_card_le hℓ_ge A B 1 (Or.inl rfl)
  have hm_le : (Sm.card : ℝ) ≤ (ℓ : ℝ) / 2 + 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ) :=
    StepanovCore.stepanov_card_le hℓ_ge A B (-1) (Or.inr rfl)
  have h3_le : (3 : ℝ) ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
    have h4096 : (4096 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
    have h1 : (4096 : ℝ) ^ (3 / 4 : ℝ) ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) := 𝓋 (by norm_num) h4096 (by norm_num)
    have h2 : (3 : ℝ) ≤ (4096 : ℝ) ^ (3 / 4 : ℝ) := by
      have : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← 𝓚 (8 : ℝ) 4, ← 𝓮 (by norm_num)]
      norm_num
    linarith
  have hS0_real : (S0.card : ℝ) ≤ 3 := by exact_mod_cast hS0_le
  have hpart_real : (S0.card : ℝ) + (Sp.card : ℝ) + (Sm.card : ℝ) = (ℓ : ℝ) := by
    exact_mod_cast hpart_card
  have hN_real : (𝒥 W0.toAffine.Point : ℝ) = 1 + 2 * (Sp.card : ℝ) + (S0.card : ℝ) := by
    rw [hpoint_card, hSol_card]
    push_cast; ring
  have habs_cast :
      ((|((ℓ : ℤ) + 1 - (𝒥 W0.toAffine.Point : ℤ))| : ℤ) : ℝ) =
        |(ℓ : ℝ) + 1 - (𝒥 W0.toAffine.Point : ℝ)| := by
    push_cast; rfl
  rw [habs_cast, hN_real, abs_le]
  constructor <;> linarith

end StepanovBound

/-
# Quadratic Number Field `s = 2` Absolute Summability of Elliptic L-Functions

Using Stepanov's `O(ℓ^{3/4})` point-count bound over prime fields `𝔽_ℓ` (`ℓ ≥ 4096`) together
with elementary point-counting for prime-square and small-prime norms, proves absolute
summability `Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2)` for every elliptic
curve `E` over a quadratic number field `K` (`Module.finrank ℚ K = 2`).
-/

namespace QuadS2Conv

open NumberField IsDedekindDomain Ideal ArithmeticFunction Filter

/- ## Section 1: Elementary Point-Counting and Good-Reduction Ellipticity -/

/-- Over a finite field `F`, any affine Weierstrass curve has between `1` and `2 * |F| + 1` points. -/
theorem weierstrass_point_card_bounds {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ 𝒥 W.Point ∧ 𝒥 W.Point ≤ 2 * 𝒥 F + 1 := by
  classical
  let P (x : F) : Polynomial F := 𝒢 ^ 2 + 𝒠 (W.a₁ * x + W.a₃) * 𝒢 - 𝒠 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg1 : ∀ x : F,
      (𝒠 (W.a₁ * x + W.a₃) * 𝒢 - 𝒠 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree <
      (𝒢 ^ 2 : Polynomial F).natDegree := by
    intro x
    rw [𝓜]
    calc (𝒠 (W.a₁ * x + W.a₃) * 𝒢 - 𝒠 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree
        ≤ max (𝒠 (W.a₁ * x + W.a₃) * 𝒢).natDegree
            (𝒠 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree := 𝔕 _ _
      _ ≤ max 1 0 := max_le_max (by
          calc (𝒠 (W.a₁ * x + W.a₃) * 𝒢).natDegree
              ≤ (𝒠 (W.a₁ * x + W.a₃)).natDegree +
                  (𝒢 : Polynomial F).natDegree := 𝔖
            _ ≤ 0 + 1 := by rw [𝓧, 𝔘])
          (by rw [𝓧])
      _ < 2 := by norm_num
  have hP_eq : ∀ x : F, P x = 𝒢 ^ 2 +
      (𝒠 (W.a₁ * x + W.a₃) * 𝒢 - 𝒠 (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
    intro x
    simp [P, add_sub_assoc]
  have hP_monic : ∀ x : F, (P x).Monic := by
    intro x
    rw [hP_eq x]
    exact (𝔙 2).add_of_left (𝔤 (hdeg1 x))
  have hP_ne : ∀ x : F, P x ≠ 0 := fun x => (hP_monic x).ne_zero
  have hP_deg : ∀ x : F, (P x).natDegree = 2 := by
    intro x
    rw [hP_eq x, 𝔗 (hdeg1 x), 𝓜]
  have hP_eval : ∀ x y : F, W.Equation x y → (P x).eval y = 0 := by
    intro x y heq
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [P, 𝔛, 𝔞, 𝔝, 𝔜, 𝔡, 𝔟]
    linear_combination heq
  let T := Option (Σ x : F, {y : F // (P x).eval y = 0})
  let f : W.Point → T := fun pt =>
    match pt with
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨x, ⟨y, hP_eval x y h.left⟩⟩
  have hf_inj : 𝓲 f := by
    intro p₁ p₂ hp
    cases p₁ with
    | zero =>
      cases p₂ with
      | zero => rfl
      | some _ => simp [f] at hp
    | some h₁ =>
      cases p₂ with
      | zero => simp [f] at hp
      | some h₂ =>
        dsimp only [f] at hp
        injection hp with hp'
        injection hp' with hx hy
        subst hx
        have hy' := eq_of_heq hy
        injection hy' with hy''
        subst hy''
        rfl
  have hT_card : 𝒧 T ≤ 2 * 𝒧 F + 1 := by
    simp only [T, 𝓴, 𝔭]
    have hfiber : ∀ x : F, 𝒧 {y : F // (P x).eval y = 0} ≤ 2 := by
      intro x
      have hsub : (𝒤.filter (fun y : F => (P x).eval y = 0)) ⊆ (P x).roots.toFinset := by
        intro y hy
        rw [𝔩, 𝔚 (hP_ne x)]
        exact (𝒜.mp hy).2
      calc 𝒧 {y : F // (P x).eval y = 0}
          = (𝒤.filter (fun y : F => (P x).eval y = 0)).card := 𝔬 _
        _ ≤ (P x).roots.toFinset.card := 𝓔 hsub
        _ ≤ (P x).roots.card := 𝔨 _
        _ ≤ (P x).natDegree := 𝔦 (P x)
        _ = 2 := hP_deg x
    calc (∑ x : F, 𝒧 {y : F // (P x).eval y = 0}) + 1
        ≤ (∑ _x : F, 2) + 1 := Nat.add_le_add_right (𝒼 fun x _ => hfiber x) 1
      _ = 2 * 𝒧 F + 1 := by simp [mul_comm]
  have hfin : Finite W.Point := Finite.of_injective f hf_inj
  have hne : Nonempty W.Point := ⟨.zero⟩
  constructor
  · exact Nat.card_pos
  · calc 𝒥 W.Point
        ≤ 𝒥 T := Nat.card_le_card_of_injective f hf_inj
      _ = 𝒧 T := 𝒬
      _ ≤ 2 * 𝒧 F + 1 := hT_card
      _ = 2 * 𝒥 F + 1 := by rw [𝒬]

/-- Good reduction implies the reduced Weierstrass curve over the residue field is elliptic. -/
lemma isElliptic_reduction_of_hasGoodReduction (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hgood : W.HasGoodReduction R] :
    (W.reduction R).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  change IsUnit ((W.integralModel R).map (IsLocalRing.residue R)).Δ
  rw [WeierstrassCurve.map_Δ, isUnit_iff_ne_zero, ne_eq, IsLocalRing.residue_eq_zero_iff]
  intro hmem
  have hval_lt : (IsDiscreteValuationRing.maximalIdeal R).intValuation (W.integralModel R).Δ < 1 := by
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hmem
  have hbase : W = (W.integralModel R).baseChange K :=
    (inferInstance : W.IsIntegral R).integral.choose_spec
  have hΔ_eq : W.Δ = algebraMap R K (W.integralModel R).Δ := by
    conv_lhs => rw [hbase]
    exact WeierstrassCurve.map_Δ _ (algebraMap R K)
  have hval_eq : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ =
      (IsDiscreteValuationRing.maximalIdeal R).intValuation (W.integralModel R).Δ := by
    rw [hΔ_eq, HeightOneSpectrum.valuation_of_algebraMap]
  have h1 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = 1 := hgood.goodReduction
  rw [hval_eq] at h1
  exact absurd h1 hval_lt.ne

/- ## Section 2: Power-Series Inverse Coefficient Bounds -/

private lemma invOfUnit_quadratic_recurrence (a b : ℤ) :
    let P : Polynomial ℤ := 1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2
    let S : PowerSeries ℤ := (P : PowerSeries ℤ).invOfUnit 1
    PowerSeries.coeff 0 S = 1 ∧
    PowerSeries.coeff 1 S = a ∧
    ∀ r : ℕ, PowerSeries.coeff (r + 2) S =
      a * PowerSeries.coeff (r + 1) S - b * PowerSeries.coeff r S := by
  intro P S
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simp [S, PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hP0]
  have hP_coeff : ∀ j : ℕ, PowerSeries.coeff j (P : PowerSeries ℤ) =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then b else 0 := by
    intro j
    rw [𝔥]
    rcases j with _ | _ | _ | j
    · simp only [P, 𝓀, 𝒾, 𝒿, 𝒻, 𝓃, 𝒺]; norm_num
    · simp only [P, 𝓀, 𝒾, 𝒿, 𝒻, 𝓃, 𝒺]; norm_num
    · simp only [P, 𝓀, 𝒾, 𝒿, 𝒻, 𝓃, 𝒺]; norm_num
    · simp only [P, 𝓀, 𝒾, 𝒿, 𝒻, 𝓃, 𝒺,
        if_neg (show j + 3 ≠ 0 by omega), if_neg (show j + 3 ≠ 1 by omega),
        if_neg (show j + 3 ≠ 2 by omega)]
      simp
  have h0 : PowerSeries.coeff 0 S = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hmul
    rw [PowerSeries.coeff_mul, 𝔧, 𝔵, hP_coeff 0] at h
    simpa using h
  have h1 : PowerSeries.coeff 1 S = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, 𝓈
        (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S), 𝓑, 𝓵] at h
    simp [hP_coeff, h0] at h
    linarith
  refine ⟨h0, h1, fun r => ?_⟩
  have h := congrArg (PowerSeries.coeff (r + 2)) hmul
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega)] at h
  rw [𝓈
    (fun i j => PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff j S)] at h
  have hsum_eq : ∑ i ∈ 𝒣 (r + 3),
      PowerSeries.coeff i (P : PowerSeries ℤ) * PowerSeries.coeff (r + 2 - i) S =
      PowerSeries.coeff (r + 2) S - a * PowerSeries.coeff (r + 1) S + b * PowerSeries.coeff r S := by
    have h3 : r + 3 = 3 + r := by omega
    rw [h3, 𝔶]
    have htail : ∑ x ∈ 𝒣 r,
        PowerSeries.coeff (3 + x) (P : PowerSeries ℤ) * PowerSeries.coeff (r + 2 - (3 + x)) S = 0 := by
      apply 𝒸
      intro x _
      rw [hP_coeff (3 + x)]
      simp [show 3 + x ≠ 1 by omega, show 3 + x ≠ 2 by omega]
    rw [htail, add_zero, 𝓑, 𝓑, 𝓵]
    simp [hP_coeff]
    ring
  rw [hsum_eq] at h
  linarith

/-- If `|a| ≤ q` and `|b| ≤ q`, then `|coeff r S| ≤ (q + 1) ^ r`. -/
lemma invOfUnit_quadratic_coeff_bound_add_one (a b : ℤ) (q : ℕ)
    (ha : |a| ≤ (q : ℤ)) (hb : |b| ≤ (q : ℤ)) :
    let P : Polynomial ℤ := 1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2
    let S : PowerSeries ℤ := (P : PowerSeries ℤ).invOfUnit 1
    PowerSeries.coeff 0 S = 1 ∧
    ∀ r : ℕ, |PowerSeries.coeff r S| ≤ ((q : ℤ) + 1) ^ r := by
  intro P S
  obtain ⟨h0, h1, hrec⟩ := invOfUnit_quadratic_recurrence a b
  refine ⟨h0, fun r => ?_⟩
  induction r using 𝓱 with
  | h r ih =>
    rcases r with _ | _ | r
    · rw [h0]; norm_num
    · rw [h1, pow_one]; omega
    · rw [hrec r]
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      have hbase : (0 : ℤ) ≤ ((q : ℤ) + 1) ^ r := by positivity
      calc |a * PowerSeries.coeff (r + 1) S - b * PowerSeries.coeff r S|
          ≤ |a * PowerSeries.coeff (r + 1) S| + |b * PowerSeries.coeff r S| := abs_sub _ _
        _ = |a| * |PowerSeries.coeff (r + 1) S| + |b| * |PowerSeries.coeff r S| := by
            rw [abs_mul, abs_mul]
        _ ≤ (q : ℤ) * ((q : ℤ) + 1) ^ (r + 1) + (q : ℤ) * ((q : ℤ) + 1) ^ r := by
            apply add_le_add
            · exact mul_le_mul ha ih1 (abs_nonneg _) hq0
            · exact mul_le_mul hb ih0 (abs_nonneg _) hq0
        _ = ((q : ℤ) ^ 2 + 2 * (q : ℤ)) * ((q : ℤ) + 1) ^ r := by
            rw [pow_succ]; ring
        _ ≤ ((q : ℤ) + 1) ^ 2 * ((q : ℤ) + 1) ^ r := by
            apply mul_le_mul_of_nonneg_right _ hbase
            nlinarith
        _ = ((q : ℤ) + 1) ^ (r + 2) := by
            rw [pow_succ, pow_succ]; ring

/-- If `|(a : ℝ)| ≤ A` and `|(b : ℝ)| ≤ A ^ 2` with `0 ≤ A`, then `|(coeff r S : ℝ)| ≤ (2 * A) ^ r`. -/
lemma invOfUnit_quadratic_coeff_bound_real (a b : ℤ) {A : ℝ} (hA : 0 ≤ A)
    (ha : |(a : ℝ)| ≤ A) (hb : |(b : ℝ)| ≤ A ^ 2) :
    let P : Polynomial ℤ := 1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2
    let S : PowerSeries ℤ := (P : PowerSeries ℤ).invOfUnit 1
    PowerSeries.coeff 0 S = 1 ∧
    ∀ r : ℕ, |((PowerSeries.coeff r S : ℤ) : ℝ)| ≤ (2 * A) ^ r := by
  intro P S
  obtain ⟨h0, h1, hrec⟩ := invOfUnit_quadratic_recurrence a b
  refine ⟨h0, fun r => ?_⟩
  induction r using 𝓱 with
  | h r ih =>
    rcases r with _ | _ | r
    · rw [h0]; norm_num
    · rw [h1, pow_one]; linarith
    · rw [hrec r, Int.cast_sub, 𝓷, 𝓷]
      have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hbase : (0 : ℝ) ≤ (2 * A) ^ r := by positivity
      calc |(a : ℝ) * ((PowerSeries.coeff (r + 1) S : ℤ) : ℝ) - (b : ℝ) * ((PowerSeries.coeff r S : ℤ) : ℝ)|
          ≤ |(a : ℝ) * ((PowerSeries.coeff (r + 1) S : ℤ) : ℝ)| +
              |(b : ℝ) * ((PowerSeries.coeff r S : ℤ) : ℝ)| := abs_sub _ _
        _ = |(a : ℝ)| * |((PowerSeries.coeff (r + 1) S : ℤ) : ℝ)| +
              |(b : ℝ)| * |((PowerSeries.coeff r S : ℤ) : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ A * (2 * A) ^ (r + 1) + A ^ 2 * (2 * A) ^ r := by
            apply add_le_add
            · exact mul_le_mul ha ih1 (abs_nonneg _) hA
            · exact mul_le_mul hb ih0 (abs_nonneg _) (sq_nonneg A)
        _ = (3 * A ^ 2) * (2 * A) ^ r := by rw [pow_succ]; ring
        _ ≤ (4 * A ^ 2) * (2 * A) ^ r := by
            apply mul_le_mul_of_nonneg_right _ hbase
            nlinarith
        _ = (2 * A) ^ (r + 2) := by rw [pow_succ, pow_succ]; ring

/- ## Section 3: Local Euler Factor `s = 2` Partial-Sum Exponential Bounds -/

private lemma localEulerFactor_s2_sum_le_pow (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (N : ℕ) :
    let q := 𝒥 (IsLocalRing.ResidueField R)
    ∑ m ∈ 𝒝 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2 ≤
      ∑ r ∈ 𝒣 (N + 1),
        |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 2 := by
  classical
  intro q
  have : Fintype (IsLocalRing.ResidueField R) := 𝓙 _
  have hq_gt1 : 1 < q := by
    change 1 < 𝒥 (IsLocalRing.ResidueField R)
    rw [𝒬]
    exact 𝓳
  have heval_nonpow : ∀ m : ℕ, (∀ r : ℕ, m ≠ q ^ r) → WeierstrassCurve.localEulerFactor R W m = 0 := by
    intro m hm
    rw [WeierstrassCurve.localEulerFactor, 𝓇 hq_gt1]
    exact 𝓪 _ _ _ (fun ⟨r, hr⟩ => hm r hr.symm)
  have h1 :
      ∑ m ∈ 𝒝 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2 =
        ∑ m ∈ 𝒝 1 N ∩ (𝒣 (N + 1)).image (fun r => q ^ r),
          |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2 := by
    symm
    apply 𝔴 𝕏
    intro m hm hnot
    have hno : ∀ r : ℕ, m ≠ q ^ r := by
      intro r hr
      apply hnot
      rw [𝕊]
      refine ⟨hm, 𝓍.mpr ⟨r, ?_, hr.symm⟩⟩
      rw [𝓛]
      have hmle : m ≤ N := (𝒰.mp hm).2
      have hrle : r < q ^ r := Nat.lt_pow_self hq_gt1
      omega
    rw [heval_nonpow m hno]; simp
  rw [h1]
  calc ∑ m ∈ 𝒝 1 N ∩ (𝒣 (N + 1)).image (fun r => q ^ r),
          |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2
      ≤ ∑ m ∈ (𝒣 (N + 1)).image (fun r => q ^ r),
          |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2 := 𝒷 𝕎 (fun _ _ _ => by positivity)
    _ = ∑ r ∈ 𝒣 (N + 1),
          |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 2 := 𝔹 (fun a _ b _ hab => Nat.pow_right_injective hq_gt1 hab)

/-- Trivial local `s = 2` exponential bound valid for every residue field cardinality `q ≥ 2`. -/
theorem localEulerFactor_s2_sum_le_trivial (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (N : ℕ) :
    let q := 𝒥 (IsLocalRing.ResidueField R)
    ∑ m ∈ 𝒝 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2 ≤ 𝓏 (4 * ((q : ℝ) + 1) / (q : ℝ) ^ 2) := by
  classical
  intro q
  have : Fintype (IsLocalRing.ResidueField R) := 𝓙 _
  have hq2 : 2 ≤ q := by
    change 2 ≤ 𝒥 (IsLocalRing.ResidueField R)
    rw [𝒬]
    exact 𝓳
  have hq_gt1 : 1 < q := by omega
  have hquad : ∃ a b : ℤ, |a| ≤ (q : ℤ) ∧ |b| ≤ (q : ℤ) ∧
      WeierstrassCurve.localPolynomial R W =
        1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs with hgood hsplit hmult
    · refine ⟨(q : ℤ) + 1 -
          (𝒥 (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point : ℤ),
        (q : ℤ), ?_, by simp, rfl⟩
      obtain ⟨hlo, hhi⟩ := weierstrass_point_card_bounds
        (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine
      rw [abs_le]; constructor <;> omega
    · refine ⟨1, 0, by norm_num; omega, by norm_num, ?_⟩; simp
    · refine ⟨-1, 0, by norm_num; omega, by norm_num, ?_⟩; simp [sub_neg_eq_add]
    · refine ⟨0, 0, by norm_num, by norm_num, ?_⟩; simp
  obtain ⟨a, b, ha, hb, hpoly_eq⟩ := hquad
  have hps := invOfUnit_quadratic_coeff_bound_add_one a b q ha hb
  dsimp only at hps
  have hS_eq : WeierstrassCurve.localPowerSeries R W =
      ((1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ).invOfUnit 1 := by
    simp [WeierstrassCurve.localPowerSeries, hpoly_eq]
  rw [← hS_eq] at hps
  have heval_pow : ∀ r : ℕ, WeierstrassCurve.localEulerFactor R W (q ^ r) =
      PowerSeries.coeff r (WeierstrassCurve.localPowerSeries R W) :=
    fun r => 𝒱 hq_gt1 _ r
  set ρ : ℝ := ((q : ℝ) + 1) / (q : ℝ) ^ 2
  have hρ_le : ρ ≤ 3 / 4 := by
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hgeom : ∑ r ∈ 𝒣 (N + 1),
      |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 2 ≤
      1 + 4 * ρ := by
    rw [𝓯]
    have h0 : |(WeierstrassCurve.localEulerFactor R W (q ^ 0) : ℝ)| / ((q ^ 0 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [heval_pow 0, hps.1]; simp
    rw [h0, add_comm]
    apply add_le_add_right
    have hterm : ∀ r : ℕ,
        |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| /
          ((q ^ (r + 1) : ℕ) : ℝ) ^ 2 ≤ ρ * (3 / 4 : ℝ) ^ r := by
      intro r
      rw [heval_pow (r + 1)]
      have hbd : |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| ≤
          ((q : ℝ) + 1) ^ (r + 1) := by
        exact_mod_cast hps.2 (r + 1)
      calc |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 2
          ≤ ((q : ℝ) + 1) ^ (r + 1) / ((q : ℝ) ^ (r + 1)) ^ 2 := by
            push_cast
            exact div_le_div_of_nonneg_right hbd (by positivity)
        _ = ρ ^ (r + 1) := by
            dsimp only [ρ]
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (r + 1) 2]
        _ = ρ * ρ ^ r := by rw [pow_succ']
        _ ≤ ρ * (3 / 4 : ℝ) ^ r := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hρ_le r
    have hsum_34 : ∑ r ∈ 𝒣 N, (3 / 4 : ℝ) ^ r ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
      have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
      have hden : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
      rw [hden, div_neg]
      linarith
    calc ∑ r ∈ 𝒣 N,
            |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 2
        ≤ ∑ r ∈ 𝒣 N, ρ * (3 / 4 : ℝ) ^ r := 𝒼 fun r _ => hterm r
      _ = ρ * ∑ r ∈ 𝒣 N, (3 / 4 : ℝ) ^ r := by rw [← 𝒵]
      _ ≤ ρ * 4 := mul_le_mul_of_nonneg_left hsum_34 (by positivity)
      _ = 4 * ρ := by ring
  have hexp : 1 + 4 * ρ ≤ 𝓏 (4 * ((q : ℝ) + 1) / (q : ℝ) ^ 2) := by
    have h1 := 𝓹 (4 * ((q : ℝ) + 1) / (q : ℝ) ^ 2)
    have h2 : 4 * ρ = 4 * ((q : ℝ) + 1) / (q : ℝ) ^ 2 := by dsimp only [ρ]; ring
    linarith
  exact (localEulerFactor_s2_sum_le_pow R W N).trans (hgeom.trans hexp)

/-- Stepanov-upgraded local `s = 2` exponential bound for prime residue field cardinality `q ≥ 4096`. -/
theorem localEulerFactor_s2_sum_le_stepanov
    (hstep : ∀ {F : Type} [Field F] [Fintype F]
      (W : WeierstrassCurve F) [W.IsElliptic] {ℓ : ℕ}, ℓ.Prime → 4096 ≤ ℓ →
      𝒧 F = ℓ →
      |((ℓ : ℤ) + 1 - (𝒥 W.toAffine.Point : ℤ))| ≤ 13 * ((ℓ : ℝ) ^ (3 / 4 : ℝ)))
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (N : ℕ)
    (hq_prime : (𝒥 (IsLocalRing.ResidueField R)).Prime)
    (hq_ge : 4096 ≤ 𝒥 (IsLocalRing.ResidueField R)) :
    let q := 𝒥 (IsLocalRing.ResidueField R)
    ∑ m ∈ 𝒝 1 N, |(WeierstrassCurve.localEulerFactor R W m : ℝ)| / (m : ℝ) ^ 2 ≤ 𝓏 (52 / (q : ℝ) ^ (5 / 4 : ℝ)) := by
  classical
  intro q
  have : Fintype (IsLocalRing.ResidueField R) := 𝓙 _
  have hq_gt1 : 1 < q := hq_prime.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  set A : ℝ := 13 * (q : ℝ) ^ (3 / 4 : ℝ)
  have hA_nonneg : 0 ≤ A := by positivity
  have hA_ge1 : (1 : ℝ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) := 𝕟 hq_ge1 (by norm_num)
    dsimp only [A]; linarith
  have hq_le_Asq : (q : ℝ) ≤ A ^ 2 := by
    have h1 : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (q : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← 𝓚 ((q : ℝ) ^ (3 / 4 : ℝ)) 2, ← 𝓮 hq_pos.le]
      norm_num
    have h2 : (q : ℝ) ≤ (q : ℝ) ^ (3 / 2 : ℝ) := by
      simpa using 𝒳 hq_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    dsimp only [A]
    rw [mul_pow, h1]
    nlinarith
  have hquad : ∃ a b : ℤ, |(a : ℝ)| ≤ A ∧ |(b : ℝ)| ≤ A ^ 2 ∧
      WeierstrassCurve.localPolynomial R W =
        1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs with hgood hsplit hmult
    · have : (WeierstrassCurve.minimal R W).HasGoodReduction R := hgood
      have : ((WeierstrassCurve.minimal R W).reduction R).IsElliptic :=
        isElliptic_reduction_of_hasGoodReduction R (WeierstrassCurve.minimal R W)
      have hcard : 𝒧 (IsLocalRing.ResidueField R) = q :=
        (𝒬).symm
      have hbd := hstep ((WeierstrassCurve.minimal R W).reduction R) hq_prime hq_ge hcard
      refine ⟨(q : ℤ) + 1 -
          (𝒥 (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point : ℤ),
        (q : ℤ), ?_, ?_, rfl⟩
      · exact_mod_cast hbd
      · rw [Int.cast_natCast, abs_of_nonneg hq_pos.le]
        exact hq_le_Asq
    · refine ⟨1, 0, by simpa using hA_ge1, by simp; positivity, ?_⟩; simp
    · refine ⟨-1, 0, by simpa using hA_ge1, by simp; positivity, ?_⟩; simp [sub_neg_eq_add]
    · refine ⟨0, 0, by simpa using hA_nonneg, by simp; positivity, ?_⟩; simp
  obtain ⟨a, b, ha, hb, hpoly_eq⟩ := hquad
  have hps := invOfUnit_quadratic_coeff_bound_real a b hA_nonneg ha hb
  dsimp only at hps
  have hS_eq : WeierstrassCurve.localPowerSeries R W =
      ((1 - 𝒠 a * 𝒢 + 𝒠 b * 𝒢 ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ).invOfUnit 1 := by
    simp [WeierstrassCurve.localPowerSeries, hpoly_eq]
  rw [← hS_eq] at hps
  have heval_pow : ∀ r : ℕ, WeierstrassCurve.localEulerFactor R W (q ^ r) =
      PowerSeries.coeff r (WeierstrassCurve.localPowerSeries R W) :=
    fun r => 𝒱 hq_gt1 _ r
  set ρ : ℝ := (2 * A) / (q : ℝ) ^ 2
  have hρ_eq : ρ = 26 / (q : ℝ) ^ (5 / 4 : ℝ) := by
    dsimp only [ρ, A]
    have hqpow : (q : ℝ) ^ 2 = (q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← 𝔊 hq_pos]
      norm_num
    rw [hqpow]
    have h1 : (q : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (𝒶 hq_pos _).ne'
    have h2 : (q : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := (𝒶 hq_pos _).ne'
    field_simp [h1, h2]
    ring
  have hρ_le : ρ ≤ 1 / 2 := by
    rw [hρ_eq]
    have hq4096 : (4096 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have h54 : (52 : ℝ) ≤ (q : ℝ) ^ (5 / 4 : ℝ) := by
      have h1 : (4096 : ℝ) ^ (5 / 4 : ℝ) ≤ (q : ℝ) ^ (5 / 4 : ℝ) := 𝓋 (by norm_num) hq4096 (by norm_num)
      have h2 : (52 : ℝ) ≤ (4096 : ℝ) ^ (5 / 4 : ℝ) := by
        have h3 : (4096 : ℝ) ≤ (4096 : ℝ) ^ (5 / 4 : ℝ) := by
          simpa using 𝒳 (by norm_num : (1 : ℝ) ≤ 4096)
            (by norm_num : (1 : ℝ) ≤ 5 / 4)
        linarith
      exact h2.trans h1
    rw [div_le_div_iff₀ (𝒶 hq_pos _) (by norm_num)]
    linarith
  have hgeom : ∑ r ∈ 𝒣 (N + 1),
      |(WeierstrassCurve.localEulerFactor R W (q ^ r) : ℝ)| / ((q ^ r : ℕ) : ℝ) ^ 2 ≤
      1 + 2 * ρ := by
    rw [𝓯]
    have h0 : |(WeierstrassCurve.localEulerFactor R W (q ^ 0) : ℝ)| / ((q ^ 0 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [heval_pow 0, hps.1]; simp
    rw [h0, add_comm]
    apply add_le_add_right
    have hterm : ∀ r : ℕ,
        |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| /
          ((q ^ (r + 1) : ℕ) : ℝ) ^ 2 ≤ ρ * (1 / 2 : ℝ) ^ r := by
      intro r
      rw [heval_pow (r + 1)]
      have hbd := hps.2 (r + 1)
      calc |((PowerSeries.coeff (r + 1) (WeierstrassCurve.localPowerSeries R W) : ℤ) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 2
          ≤ (2 * A) ^ (r + 1) / ((q : ℝ) ^ (r + 1)) ^ 2 := by
            push_cast
            exact div_le_div_of_nonneg_right hbd (by positivity)
        _ = ρ ^ (r + 1) := by
            dsimp only [ρ]
            rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (r + 1) 2]
        _ = ρ * ρ ^ r := by rw [pow_succ']
        _ ≤ ρ * (1 / 2 : ℝ) ^ r := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hρ_le r
    have hsum_half : ∑ r ∈ 𝒣 N, (1 / 2 : ℝ) ^ r ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hden, div_neg]
      linarith
    calc ∑ r ∈ 𝒣 N,
            |(WeierstrassCurve.localEulerFactor R W (q ^ (r + 1)) : ℝ)| /
              ((q ^ (r + 1) : ℕ) : ℝ) ^ 2
        ≤ ∑ r ∈ 𝒣 N, ρ * (1 / 2 : ℝ) ^ r := 𝒼 fun r _ => hterm r
      _ = ρ * ∑ r ∈ 𝒣 N, (1 / 2 : ℝ) ^ r := by rw [← 𝒵]
      _ ≤ ρ * 2 := mul_le_mul_of_nonneg_left hsum_half (by positivity)
      _ = 2 * ρ := by ring
  have hexp : 1 + 2 * ρ ≤ 𝓏 (52 / (q : ℝ) ^ (5 / 4 : ℝ)) := by
    have h1 := 𝓹 (52 / (q : ℝ) ^ (5 / 4 : ℝ))
    have h2 : 2 * ρ = 52 / (q : ℝ) ^ (5 / 4 : ℝ) := by rw [hρ_eq]; ring
    linarith
  exact (localEulerFactor_s2_sum_le_pow R W N).trans (hgeom.trans hexp)

/- ## Section 4: Dirichlet Convolution Partial-Sum Product Inequality at `s = 2` -/

lemma sum_Icc_mul_div_sq_le (f g : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ 𝒝 1 N, (|((f * g) n : ℝ)|) / (n : ℝ) ^ 2 ≤
      (∑ d ∈ 𝒝 1 N, (|(f d : ℝ)|) / (d : ℝ) ^ 2) *
      (∑ m ∈ 𝒝 1 N, (|(g m : ℝ)|) / (m : ℝ) ^ 2) := by
  classical
  have h1 : ∀ n ∈ 𝒝 1 N,
      |((f * g) n : ℝ)| / (n : ℝ) ^ 2 ≤
        ∑ p ∈ n.divisorsAntidiagonal, (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 2) *
          (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 2) := by
    intro n _
    rw [𝒩, Int.cast_sum]
    calc |∑ p ∈ n.divisorsAntidiagonal, ((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ 2
        ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (𝕘 _ _) (by positivity)
      _ = ∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ 2 := 𝔿 _ _ _
      _ = ∑ p ∈ n.divisorsAntidiagonal,
            (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 2) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 2) := by
          refine 𝒡 rfl fun p hp => ?_
          have hmul : p.1 * p.2 = n := (𝒨.mp hp).1
          rw [𝓷, abs_mul, ← hmul, 𝓠, mul_pow, mul_div_mul_comm]
  calc ∑ n ∈ 𝒝 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ 2
      ≤ ∑ n ∈ 𝒝 1 N, ∑ p ∈ n.divisorsAntidiagonal,
          (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ 2) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ 2) := 𝒼 h1
    _ = ∑ x ∈ (𝒝 1 N).biUnion Nat.divisorsAntidiagonal,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ 2) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ 2) := by
        symm
        apply 𝕀
        intro n₁ _ n₂ _ hne
        dsimp only [𝔪]
        rw [𝓂]
        intro p hp1 hp2
        exact hne ((𝒨.mp hp1).1.symm.trans
          (𝒨.mp hp2).1)
    _ ≤ ∑ x ∈ 𝒝 1 N ×ˢ 𝒝 1 N,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ 2) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ 2) := by
        apply 𝒷
        · intro p hp
          rw [𝕍] at hp
          obtain ⟨n, hn, hpn⟩ := hp
          obtain ⟨hmul, hn0⟩ := 𝒨.mp hpn
          have hnle : n ≤ N := (𝒰.mp hn).2
          have hp1_pos : 1 ≤ p.1 := 𝓘 (fun h => hn0 (by rw [← hmul, h, zero_mul]))
          have hp2_pos : 1 ≤ p.2 := 𝓘 (fun h => hn0 (by rw [← hmul, h, mul_zero]))
          have hp1_le : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul.le.trans hnle)
          have hp2_le : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 hp1_pos).trans (hmul.le.trans hnle)
          exact 𝕉.mpr
            ⟨𝒰.mpr ⟨hp1_pos, hp1_le⟩, 𝒰.mpr ⟨hp2_pos, hp2_le⟩⟩
        · intro _ _ _; positivity
    _ = (∑ d ∈ 𝒝 1 N, |(f d : ℝ)| / (d : ℝ) ^ 2) *
        (∑ m ∈ 𝒝 1 N, |(g m : ℝ)| / (m : ℝ) ^ 2) := by
        rw [𝔷, 𝔄]
        refine 𝒡 rfl fun d _ => ?_
        rw [𝒵]

theorem sum_Icc_finset_prod_div_sq_le {ι : Type*} (T : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ 𝒝 1 N, (|((∏ v ∈ T, g v) n : ℝ)|) / (n : ℝ) ^ 2 ≤
      ∏ v ∈ T, ∑ m ∈ 𝒝 1 N, (|(g v m : ℝ)|) / (m : ℝ) ^ 2 := by
  classical
  induction T using 𝓅 with
  | empty =>
    rw [𝓼, 𝓼]
    by_cases hN : 1 ≤ N
    · rw [𝓓 1]
      · simp
      · intro n _ hn1; simp [hn1]
      · intro h; exact absurd (𝒰.mpr ⟨le_rfl, hN⟩) h
    · have hN0 : N = 0 := by omega
      subst hN0; simp
  | insert v T hv ih =>
    rw [𝒹 hv, 𝒹 hv]
    calc ∑ n ∈ 𝒝 1 N, |((g v * ∏ w ∈ T, g w) n : ℝ)| / (n : ℝ) ^ 2
        ≤ (∑ d ∈ 𝒝 1 N, |(g v d : ℝ)| / (d : ℝ) ^ 2) *
          (∑ m ∈ 𝒝 1 N, |((∏ w ∈ T, g w) m : ℝ)| / (m : ℝ) ^ 2) :=
          sum_Icc_mul_div_sq_le (g v) (∏ w ∈ T, g w) N
      _ ≤ (∑ d ∈ 𝒝 1 N, |(g v d : ℝ)| / (d : ℝ) ^ 2) *
          (∏ w ∈ T, ∑ m ∈ 𝒝 1 N, |(g w m : ℝ)| / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (𝓻 fun _ _ => by positivity)

/- ## Section 5: Residue Fields, Places, and Quadratic Norm Dichotomy -/

section ResidueFieldAndPlaces

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ y : v.adicCompletionIntegers K,
      y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v y.1 < 1 := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v y.1 ≤ 1 := y.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hval : Valued.v (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) =
        v.intValuation a := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      calc Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K))
          = v.valuation K (algebraMap (𝓞 K) K a) :=
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)
        _ = v.intValuation a := HeightOneSpectrum.valuation_of_algebraMap v a
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : 𝔫 φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      have h1 : IsOpen {w : v.adicCompletion K | Valued.v w < 1} := by
        simpa using (Valued.isOpen_ball (v.adicCompletion K) 1)
      exact h1.preimage (continuous_id.sub continuous_const)
    have hz_mem : z.1 ∈ {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by simp
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).exists_mem_open
      hopen ⟨z.1, hz_mem⟩
    have hx_le : v.valuation K x ≤ 1 := by
      have h1 : Valued.v (algebraMap K (v.adicCompletion K) x - z.1) < 1 := hx
      have h2 : Valued.v z.1 ≤ 1 := z.2
      have h3 : Valued.v (x : v.adicCompletion K) ≤ 1 := by
        change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1
        calc Valued.v (algebraMap K (v.adicCompletion K) x)
            = Valued.v ((algebraMap K (v.adicCompletion K) x - z.1) + z.1) := by ring_nf
          _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - z.1)) (Valued.v z.1) :=
              Valued.v.map_add _ _
          _ ≤ 1 := max_le h1.le h2
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
    have hx_mem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx_le
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl
        (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have hs_not_mem : (s : 𝓞 K) ∉ v.asIdeal := s.2
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hcop : Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      have heq : v.asIdeal = Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := hmax.eq_of_le hne le_sup_right
      have hmem : (s : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal :=
        (le_sup_left : Ideal.span {(s : 𝓞 K)} ≤ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq] at hmem
      exact hs_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := by rw [hcop]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨u, hu, w, hw, huw⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨a * t, ?_⟩
    apply sub_eq_zero.mp
    dsimp only [φ]
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub_eq : (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) - z : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K (a * t) - x : K) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) x - z.1) := by
      change (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t))) - z.1 =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) +
        (algebraMap K (v.adicCompletion K) x - z.1)
      rw [map_sub]; ring
    change Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) : v.adicCompletion K) - z.1) < 1
    rw [hsub_eq]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hx)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxs : x * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congr_arg Subtype.val has
      simpa [IsScalarTower.algebraMap_apply (𝓞 K) (HeightOneSpectrum.valuationSubringAtPrime K v) K] using h
    have hdiff : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K w) := by
      have hw' : (s : 𝓞 K) * t - 1 = -w := by
        have : (s : 𝓞 K) * t + w = 1 := huw
        linear_combination this
      have : algebraMap (𝓞 K) K (a * t) = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) := by
        rw [map_mul, ← hxs, map_mul]; ring
      rw [this]
      calc x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - x
          = x * (algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - 1) := by ring
        _ = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t - 1) := by rw [map_sub, map_one]
        _ = x * algebraMap (𝓞 K) K (-w) := by rw [hw']
        _ = -(x * algebraMap (𝓞 K) K w) := by rw [map_neg]; ring
    rw [hdiff, Valuation.map_neg, map_mul]
    have hw_lt : v.valuation K (algebraMap (𝓞 K) K w) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hw
    calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K w)
        ≤ 1 * v.valuation K (algebraMap (𝓞 K) K w) := mul_le_mul_of_nonneg_right hx_le zero_le
      _ = v.valuation K (algebraMap (𝓞 K) K w) := one_mul _
      _ < 1 := hw_lt
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem finite_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (residueFieldEquiv v).toEquiv

theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    𝒥 (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← 𝓫 (residueFieldEquiv v).toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

theorem one_lt_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact one_lt_pow₀ hp.one_lt hn.ne'

theorem finite_heightOne_absNorm_le (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N} ⊆
      (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) ⁻¹'
        (⋃ k ∈ 𝒣 (N + 1), {I : Ideal (𝓞 K) | Ideal.absNorm I = k}) := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_iUnion, 𝓛, 𝔃]
    exact ⟨Ideal.absNorm v.asIdeal, Nat.lt_succ_of_le hv, rfl⟩
  refine 𝔓 ?_ hsub
  refine 𝔔 ?_ ((𝕐 _).biUnion fun k _ =>
    Ideal.finite_setOfPred_absNorm_eq k)
  intro v₁ _ v₂ _ h
  exact HeightOneSpectrum.ext h

theorem finite_heightOne_dvd_absNorm {p : ℕ} (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal} ⊆
      {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℤ (𝓞 K)} := by
    intro v hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, _, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hv' : p ∣ Ideal.absNorm v.asIdeal := hv
    have hpq : p = q :=
      (𝓊 hp hq).mp (hp.dvd_of_dvd_pow (hnorm ▸ hv'))
    subst hpq
    have hle : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal :=
      (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact 𝒯 (pow_pos hp.pos _) hdvd
  exact (finite_heightOne_absNorm_le (K := K) (p ^ Module.finrank ℤ (𝓞 K))).subset hsub

theorem card_heightOne_dvd_absNorm_le {p : ℕ} (hp : p.Prime) :
    (finite_heightOne_dvd_absNorm (K := K) hp).toFinset.card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (finite_heightOne_dvd_absNorm (K := K) hp).toFinset
  have hmem_p : ∀ v ∈ S, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal := by
    intro v hv
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv; rwa [𝒲] at hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, _, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hpq : p = q :=
      (𝓊 hp hq).mp (hp.dvd_of_dvd_pow (hnorm ▸ hdv))
    subst hpq
    exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
  have hprod_le : Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ S, v.asIdeal := by
    have hcop : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → IsCoprime v.asIdeal w.asIdeal := by
      intro v _ w _ hne
      rw [Ideal.isCoprime_iff_sup_eq]
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : w.asIdeal.IsMaximal := w.isMaximal
      exact Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› (fun h => hne (HeightOneSpectrum.ext h))
    have hprod_eq_inf : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ v ∈ T, ∀ w ∈ T, v ≠ w → IsCoprime v.asIdeal w.asIdeal) →
        (∀ v ∈ T, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal) →
        Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ T, v.asIdeal := by
      intro T
      induction T using 𝓅 with
      | empty => intro _ _; simp
      | insert a T ha ih =>
        intro hcopT hleT
        rw [𝒹 ha]
        have hcop_a : IsCoprime a.asIdeal (∏ v ∈ T, v.asIdeal) :=
          IsCoprime.prod_right fun v hv =>
            hcopT a (𝒽 _ _) v (𝒪 hv)
              (fun h => ha (h ▸ hv))
        rw [Ideal.mul_eq_inf_of_isCoprime hcop_a]
        exact le_inf (hleT a (𝒽 _ _))
          (ih (fun v hv w hw => hcopT v (𝒪 hv) w (𝒪 hw))
              (fun v hv => hleT v (𝒪 hv)))
    exact hprod_eq_inf S hcop hmem_p
  have hdvd : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hprod_le
  rw [map_prod, Ideal.absNorm_span_natCast] at hdvd
  have hle_prod : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
    rw [← 𝕆]
    refine 𝕄 fun v hv => ?_
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv; rwa [𝒲] at hv
    have hpos : 0 < Ideal.absNorm v.asIdeal := 𝓘 (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    exact 𝒯 hpos hdv
  have hle_pow : p ^ S.card ≤ p ^ Module.finrank ℤ (𝓞 K) :=
    hle_prod.trans (𝒯 (pow_pos hp.pos _) hdvd)
  exact (𝓰 hp.one_lt).mp hle_pow

/-- For a quadratic number field `[K : ℚ] = 2`, every prime ideal has norm `ℓ` or `ℓ^2` for a prime `ℓ`. -/
theorem quadratic_absNorm_prime_or_sq (hdeg : Module.finrank ℚ K ≤ 2)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧
      (Ideal.absNorm v.asIdeal = ℓ ∨ Ideal.absNorm v.asIdeal = ℓ ^ 2) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨ℓ, f, hf_pos, hℓ_mem, hℓ_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hle : Ideal.span {(ℓ : 𝓞 K)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hℓ_mem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hnorm, Ideal.absNorm_span_natCast] at hdvd
  have hrank : Module.finrank ℤ (𝓞 K) ≤ 2 := by
    rw [NumberField.RingOfIntegers.rank K]; exact hdeg
  have hf_le_rank : f ≤ Module.finrank ℤ (𝓞 K) :=
    (𝓰 hℓ_prime.one_lt).mp
      (𝒯 (pow_pos hℓ_prime.pos _) hdvd)
  have hf_le : f ≤ 2 := hf_le_rank.trans hrank
  refine ⟨ℓ, hℓ_prime, ?_⟩
  have hf_cases : f = 1 ∨ f = 2 := by omega
  rcases hf_cases with rfl | rfl
  · left; simpa using hnorm
  · right; exact hnorm

/-- Uniform bound on `∑ v ∈ S_N, 1 / (minFac (absNorm v)) ^ (5/4)` independent of `N`. -/
theorem sum_inv_minFac_rpow_le (N : ℕ) :
    ∑ v ∈ (finite_heightOne_absNorm_le (K := K) N).toFinset,
      (1 : ℝ) / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ) ≤
    (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) := by
  classical
  set S_N := (finite_heightOne_absNorm_le (K := K) N).toFinset
  have hmaps : ∀ v ∈ S_N, (Ideal.absNorm v.asIdeal).minFac ∈ 𝒝 1 N := by
    intro v hv
    have hv_le : Ideal.absNorm v.asIdeal ≤ N := by
      dsimp [S_N] at hv; rwa [𝒲] at hv
    have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
    have hp : (Ideal.absNorm v.asIdeal).minFac.Prime := 𝓥 hgt1.ne'
    have hle : (Ideal.absNorm v.asIdeal).minFac ≤ Ideal.absNorm v.asIdeal :=
      Nat.minFac_le (by omega)
    exact 𝒰.mpr ⟨hp.one_lt.le, hle.trans hv_le⟩
  have hfiber := 𝔺 hmaps
    (fun v => (1 : ℝ) / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ))
  rw [← hfiber]
  have hsum54 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by
    simpa [one_div] using (𝕞.mpr (by norm_num : 1 < (5 / 4 : ℝ)))
  calc ∑ p ∈ 𝒝 1 N,
        ∑ v ∈ S_N with (Ideal.absNorm v.asIdeal).minFac = p,
          (1 : ℝ) / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ)
      ≤ ∑ p ∈ 𝒝 1 N, (Module.finrank ℤ (𝓞 K) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ (5 / 4 : ℝ)) := by
        refine 𝒼 fun p _ => ?_
        by_cases hp : p.Prime
        · have hsub : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p) ⊆
              (finite_heightOne_dvd_absNorm (K := K) hp).toFinset := by
            intro v hv
            rw [𝒜] at hv
            rw [𝒲]
            exact hv.2 ▸ 𝔌 (Ideal.absNorm v.asIdeal)
          have hcard : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p).card ≤
              Module.finrank ℤ (𝓞 K) :=
            (𝓔 hsub).trans (card_heightOne_dvd_absNorm_le (K := K) hp)
          calc ∑ v ∈ S_N with (Ideal.absNorm v.asIdeal).minFac = p,
                (1 : ℝ) / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ)
              = ∑ _v ∈ S_N with (Ideal.absNorm _v.asIdeal).minFac = p,
                  (1 : ℝ) / (p : ℝ) ^ (5 / 4 : ℝ) := by
                refine 𝒡 rfl fun v hv => ?_
                rw [(𝒜.mp hv).2]
            _ = ((S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p).card : ℝ) *
                  ((1 : ℝ) / (p : ℝ) ^ (5 / 4 : ℝ)) := by
                rw [𝓁, nsmul_eq_mul]
            _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ (5 / 4 : ℝ)) := by
                gcongr
        · have hempty : (S_N.filter fun v => (Ideal.absNorm v.asIdeal).minFac = p) = ∅ := by
            rw [𝓨]
            intro v _ hEq
            have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOne v
            exact hp (hEq ▸ 𝓥 hgt1.ne')
          rw [hempty, 𝔾]
          positivity
    _ = (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ p ∈ 𝒝 1 N, (1 : ℝ) / (p : ℝ) ^ (5 / 4 : ℝ) := by
        rw [𝒵]
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) := by
        gcongr
        exact hsum54.sum_le_tsum (𝒝 1 N) (fun n _ => by positivity)

end ResidueFieldAndPlaces

/- ## Section 6: Global Quadratic `s = 2` Absolute Summability -/

private lemma finset_prod_eq_one_on_divisors {ι : Type*} (T : Finset ι)
    (g : ι → ArithmeticFunction ℤ) {N : ℕ}
    (hg : ∀ i ∈ T, ∀ m, m ∣ N → g i m = (1 : ArithmeticFunction ℤ) m) :
    ∀ m, m ∣ N → (∏ i ∈ T, g i) m = (1 : ArithmeticFunction ℤ) m := by
  classical
  induction T using 𝓅 with
  | empty => intro m _; simp
  | insert a T ha ih =>
    intro m hm
    rw [𝒹 ha, 𝒩, ← one_mul (1 : ArithmeticFunction ℤ), 𝒩]
    refine 𝒡 rfl fun x hx => ?_
    rw [𝒨] at hx
    have h1 : x.1 ∣ N := dvd_trans ⟨x.2, hx.1.symm⟩ hm
    have h2 : x.2 ∣ N := dvd_trans ⟨x.1, by linarith [hx.1]⟩ hm
    rw [hg a (𝒽 _ _) x.1 h1,
      ih (fun i hi => hg i (𝒪 hi)) x.2 h2]

theorem summable_LFunction_div_sq_of_quadratic
    (hstep : ∀ {F : Type} [Field F] [Fintype F]
      (W : WeierstrassCurve F) [W.IsElliptic] {ℓ : ℕ}, ℓ.Prime → 4096 ≤ ℓ →
      𝒧 F = ℓ →
      |((ℓ : ℤ) + 1 - (𝒥 W.toAffine.Point : ℤ))| ≤ 13 * ((ℓ : ℝ) ^ (3 / 4 : ℝ)))
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hdeg : Module.finrank ℚ K ≤ 2) :
    Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2) := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion K)).localEulerFactor
      (v.adicCompletionIntegers K)
  have hf_supp : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
      f v m ≠ 0 → ∃ r : ℕ, m = (Ideal.absNorm v.asIdeal) ^ r := by
    intro v m hm
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      finite_residueField_adicCompletionIntegers v
    have hq_gt1 : 1 < 𝒥 (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
      rw [card_residueField_adicCompletionIntegers v]
      exact one_lt_absNorm_heightOne v
    by_contra hno
    push Not at hno
    apply hm
    rw [show f v m = WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
        (E.baseChange (v.adicCompletion K)) m from rfl]
    rw [WeierstrassCurve.localEulerFactor, 𝓇 hq_gt1]
    refine 𝓪 _ _ _ (fun ⟨r, hr⟩ => hno r ?_)
    rw [← card_residueField_adicCompletionIntegers v]
    exact hr.symm
  have hone : ∀ (v : HeightOneSpectrum (𝓞 K)), f v 1 = 1 := by
    intro v
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      finite_residueField_adicCompletionIntegers v
    have hq_gt1 : 1 < 𝒥 (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
      rw [card_residueField_adicCompletionIntegers v]
      exact one_lt_absNorm_heightOne v
    have h1 : (1 : ℕ) = (𝒥 (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) ^ 0 :=
      (pow_zero _).symm
    change WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
      (E.baseChange (v.adicCompletion K)) 1 = 1
    rw [h1, WeierstrassCurve.localEulerFactor, 𝒱 hq_gt1]
    simp [WeierstrassCurve.localPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  have hf_tends : ∀ n : ℕ, ∀ᶠ v in cofinite, f v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases 𝔁 n with rfl | hn
    · exact Eventually.of_forall fun v => by simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · exact Eventually.of_forall fun v => by simp [f, hone v]
      · refine Filter.mem_cofinite.mpr ((finite_heightOne_absNorm_le (K := K) n).subset ?_)
        intro v hv
        simp only [Set.mem_compl_iff, 𝔃] at hv
        rw [𝓎 hn1.ne'] at hv
        obtain ⟨r, hr⟩ := hf_supp v n hv
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
        exact hr ▸ 𝔈 hr0 _
  have hL_eq_prod : ∀ (N n : ℕ), n ∈ 𝒝 1 N →
      E.LFunction n = (∏ v ∈ (finite_heightOne_absNorm_le (K := K) N).toFinset, f v) n := by
    intro N n hn
    set S_N := (finite_heightOne_absNorm_le (K := K) N).toFinset
    have hn_le : n ≤ N := (𝒰.mp hn).2
    have hev := 𝔆 f hf_tends n
    rw [Filter.eventually_atTop] at hev
    obtain ⟨s₀, hs₀⟩ := hev
    set s := s₀ ∪ S_N
    have hs_eq : (∏ v ∈ s, f v) n = E.LFunction n := hs₀ s 𝕂
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, f v = (∏ v ∈ S_N, f v) * (∏ v ∈ s \ S_N, f v) := by
      rw [← 𝕃 disjoint_sdiff_self_right, 𝔳 𝕁]
    have hrest_one : ∀ v ∈ s \ S_N, ∀ m, m ∣ n → f v m = (1 : ArithmeticFunction ℤ) m := by
      intro v hv m hm
      have hv_gt : N < Ideal.absNorm v.asIdeal := by
        have h1 := (𝕈.mp hv).2
        dsimp [S_N] at h1
        rw [𝒲] at h1
        exact Nat.lt_of_not_ge h1
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa [f] using hone v
      · rw [𝓎 hm1]
        by_contra hne
        obtain ⟨r, hr⟩ := hf_supp v m hne
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hm1 hr
        have hm_pos : 0 < n := (𝒰.mp hn).1
        have hm_le : m ≤ n := 𝒯 hm_pos hm
        have hq_le : Ideal.absNorm v.asIdeal ≤ m := hr ▸ 𝔈 hr0 _
        omega
    rw [hsplit, 𝒩]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (∏ v ∈ S_N, f v) x.1 * (∏ v ∈ s \ S_N, f v) x.2 =
        (∏ v ∈ S_N, f v) x.1 * (1 : ArithmeticFunction ℤ) x.2 := by
      intro x hx
      rw [𝒨] at hx
      have hx2 : x.2 ∣ n := ⟨x.1, by linarith [hx.1]⟩
      rw [finset_prod_eq_one_on_divisors (s \ S_N) f hrest_one x.2 hx2]
    rw [𝒡 rfl hterm, ← 𝒩, mul_one]
  set C₀ : ℝ := 3 * (4096 : ℝ) ^ 2
  have hlocal_bd : ∀ (v : HeightOneSpectrum (𝓞 K)) (N : ℕ),
      ∑ m ∈ 𝒝 1 N, |(f v m : ℝ)| / (m : ℝ) ^ 2 ≤ 𝓏 (C₀ / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ)) := by
    intro v N
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      finite_residueField_adicCompletionIntegers v
    obtain ⟨ℓ, hℓ_prime, hnorm_cases⟩ := quadratic_absNorm_prime_or_sq hdeg v
    have hcard_eq : 𝒥 (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
        Ideal.absNorm v.asIdeal := card_residueField_adicCompletionIntegers v
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_prime.pos
    have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_prime.two_le
    rcases hnorm_cases with hnorm_p | hnorm_sq
    · have hminFac : (Ideal.absNorm v.asIdeal).minFac = ℓ := by
        rw [hnorm_p, hℓ_prime.minFac_eq]
      rw [hminFac]
      by_cases hbig : 4096 ≤ ℓ
      · have hbd := localEulerFactor_s2_sum_le_stepanov hstep (v.adicCompletionIntegers K)
          (E.baseChange (v.adicCompletion K)) N
          (by rwa [hcard_eq, hnorm_p]) (by rwa [hcard_eq, hnorm_p])
        dsimp only at hbd
        rw [hcard_eq, hnorm_p] at hbd
        refine hbd.trans (𝓒.mpr ?_)
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [C₀]; norm_num
      · have hbd := localEulerFactor_s2_sum_le_trivial (v.adicCompletionIntegers K)
          (E.baseChange (v.adicCompletion K)) N
        dsimp only at hbd
        rw [hcard_eq, hnorm_p] at hbd
        refine hbd.trans (𝓒.mpr ?_)
        have h1 : 4 * ((ℓ : ℝ) + 1) / (ℓ : ℝ) ^ 2 ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hℓ_lt : (ℓ : ℝ) ≤ 4096 := by exact_mod_cast (show ℓ ≤ 4096 by omega)
        have hpow_le : (ℓ : ℝ) ^ (5 / 4 : ℝ) ≤ (4096 : ℝ) ^ 2 := by
          calc (ℓ : ℝ) ^ (5 / 4 : ℝ)
              ≤ (4096 : ℝ) ^ (5 / 4 : ℝ) := 𝓋 hℓ_pos.le hℓ_lt (by norm_num)
            _ ≤ (4096 : ℝ) ^ (2 : ℝ) := 𝒳 (by norm_num) (by norm_num)
            _ = (4096 : ℝ) ^ 2 := by norm_num
        have h2 : (3 : ℝ) ≤ C₀ / (ℓ : ℝ) ^ (5 / 4 : ℝ) := by
          rw [le_div_iff₀ (𝒶 hℓ_pos _)]
          dsimp only [C₀]
          linarith
        exact h1.trans h2
    · have hminFac : (Ideal.absNorm v.asIdeal).minFac = ℓ := by
        rw [hnorm_sq]
        have h1 : (ℓ ^ 2).minFac ∣ ℓ ^ 2 := 𝔌 (ℓ ^ 2)
        have h2 : (ℓ ^ 2).minFac.Prime := 𝓥 (by nlinarith [hℓ_prime.two_le])
        have h3 : (ℓ ^ 2).minFac ∣ ℓ := h2.dvd_of_dvd_pow h1
        exact (𝓊 h2 hℓ_prime).mp h3
      rw [hminFac]
      have hbd := localEulerFactor_s2_sum_le_trivial (v.adicCompletionIntegers K)
        (E.baseChange (v.adicCompletion K)) N
      dsimp only at hbd
      rw [hcard_eq, hnorm_sq] at hbd
      refine hbd.trans (𝓒.mpr ?_)
      push_cast
      have h1 : 4 * ((ℓ : ℝ) ^ 2 + 1) / ((ℓ : ℝ) ^ 2) ^ 2 ≤ 8 / (ℓ : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hℓsq : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (ℓ : ℝ)]
      have h2 : (8 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 8 / (ℓ : ℝ) ^ (5 / 4 : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (𝒶 hℓ_pos _)
        have := 𝒳 (by linarith : (1 : ℝ) ≤ (ℓ : ℝ))
          (by norm_num : (5 / 4 : ℝ) ≤ 2)
        simpa using this
      have h3 : (8 : ℝ) / (ℓ : ℝ) ^ (5 / 4 : ℝ) ≤ C₀ / (ℓ : ℝ) ^ (5 / 4 : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [C₀]; norm_num
      exact h1.trans (h2.trans h3)
  set C : ℝ := 𝓏 (C₀ * (Module.finrank ℤ (𝓞 K) : ℝ) *
    ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ))
  refine summable_of_sum_range_le (fun n => by positivity) (c := C) fun M => ?_
  have hsub : ∑ n ∈ 𝒣 M, ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2 ≤
      ∑ n ∈ 𝒝 1 M, |(E.LFunction n : ℝ)| / (n : ℝ) ^ 2 := by
    have hsub_set : 𝒣 M ⊆ insert 0 (𝒝 1 M) := by
      intro n hn
      rw [𝓛] at hn
      rw [𝓗, 𝒰]
      omega
    calc ∑ n ∈ 𝒣 M, ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2
        ≤ ∑ n ∈ insert 0 (𝒝 1 M), ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2 := 𝒷 hsub_set (fun _ _ _ => by positivity)
      _ = ∑ n ∈ 𝒝 1 M, ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2 := by
          rw [𝔸 (by simp)]
          simp
      _ = ∑ n ∈ 𝒝 1 M, |(E.LFunction n : ℝ)| / (n : ℝ) ^ 2 := by
          refine 𝒡 rfl fun n _ => ?_
          rw [Complex.norm_intCast]
  set S_M := (finite_heightOne_absNorm_le (K := K) M).toFinset
  calc ∑ n ∈ 𝒣 M, ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2
      ≤ ∑ n ∈ 𝒝 1 M, |(E.LFunction n : ℝ)| / (n : ℝ) ^ 2 := hsub
    _ = ∑ n ∈ 𝒝 1 M, |((∏ v ∈ S_M, f v) n : ℝ)| / (n : ℝ) ^ 2 := by
        refine 𝒡 rfl fun n hn => ?_
        rw [hL_eq_prod M n hn]
    _ ≤ ∏ v ∈ S_M, ∑ m ∈ 𝒝 1 M, |(f v m : ℝ)| / (m : ℝ) ^ 2 :=
        sum_Icc_finset_prod_div_sq_le S_M f M
    _ ≤ ∏ v ∈ S_M, 𝓏 (C₀ / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ)) := 𝕅 (fun v _ => 𝓻 fun m _ => by positivity)
          fun v _ => hlocal_bd v M
    _ = 𝓏 (∑ v ∈ S_M, C₀ / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ)) :=
        (𝕠 S_M _).symm
    _ ≤ C := by
        dsimp only [C]
        apply 𝓒.mpr
        have hmul : ∑ v ∈ S_M, C₀ / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ) =
            C₀ * ∑ v ∈ S_M, (1 : ℝ) / ((Ideal.absNorm v.asIdeal).minFac : ℝ) ^ (5 / 4 : ℝ) := by
          rw [𝒵]
          refine 𝒡 rfl fun v _ => by ring
        rw [hmul, mul_assoc C₀]
        exact mul_le_mul_of_nonneg_left (sum_inv_minFac_rpow_le (K := K) M)
          (show (0 : ℝ) ≤ C₀ by dsimp only [C₀]; positivity)

end QuadS2Conv


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro E _
  have hsum : Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 2) :=
    QuadS2Conv.summable_LFunction_div_sq_of_quadratic
      (fun {F} _ _ W _ {ℓ} hℓ hℓ_ge hcard =>
        StepanovBound.card_weierstrass_sub_bound W hℓ hℓ_ge hcard)
      ℚ E (by simp)
  apply Summable.of_norm
  refine hsum.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast, norm_pow,
      Complex.norm_natCast]

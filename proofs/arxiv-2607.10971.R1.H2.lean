import OMAReductions.R_arxiv_2607_10971_R1
import Mathlib
open Filter renaming Tendsto → 𝓁,atTop → 𝓈,eventually_ge_atTop → 𝓦,tendsto_add_atTop_nat → 𝔒
open Filter.Eventually renaming of_forall → 𝓋
open Finset renaming Icc → 𝓎,mem_coe → 𝓶,mem_Icc → 𝓷,sum_Ico_consecutive → 𝔏,finite_toSet → 𝔐,disjoint_left → 𝔑
open Fintype renaming piFinset → 𝓜,card_piFinset_const → 𝓢,mem_piFinset → 𝔎
open Function renaming comp_def → 𝓊,iterate_succ_apply' → 𝔉,iterate_one → 𝔊,comp_apply → 𝔍
open Int renaming fract_nonneg → 𝓂,fract_lt_one → 𝓃,le_self_sq → 𝓖,fract → 𝓪,fract_eq_self → 𝓵,cast_natCast → 𝓹,card_Icc → 𝔃
open MeasureTheory renaming setIntegral_congr_set → 𝓒,Ioo_ae_eq_Ioc → 𝓚,integral_image_eq_integral_abs_deriv_smul → 𝔄
open Nat renaming cast_nonneg → 𝒬,lt_succ_iff → 𝓇,sqrt → 𝓉,mul_le_mul_left → 𝓏,mul_div_le → 𝓔,cast_one → 𝓠,sqrt_le → 𝓥,ceil → 𝓭,cast_le → 𝓮,one_le_two_pow → 𝓳,lt_succ_sqrt → 𝓸,div_add_mod → 𝓺,cast_zero → 𝔁,floor_le → 𝔂,le_sqrt → 𝔇,mod_lt → 𝔈
open Real renaming sqrt → 𝒜,sin → 𝒞,sqrt_pos → 𝒢,cos → 𝒥,continuous_sqrt → 𝒦,sqrt_nonneg → 𝒩,continuous_sin → 𝒪,pi_gt_three → 𝒯,sq_sqrt → 𝒰,sqrt_le_sqrt → 𝒱,abs_sin_le_one → 𝒴,norm_eq_abs → 𝒵,continuous_cos → 𝒷,sqrt_eq_rpow → 𝒹,sqrt_le_iff → 𝒻,sqrt_sq → 𝒽,pi_pos → 𝒾,sqrt_mul → 𝒿,sqrt_lt_sqrt → 𝓀,le_sqrt → 𝓅,rpow_nonneg → 𝓌,rpow_neg → 𝓍,sin_add_nat_mul_two_pi → 𝓐,mul_self_sqrt → 𝓑,hasDerivAt_sin → 𝓘,hasDerivAt_cos → 𝓙,rpow_add → 𝓛,zero_rpow → 𝓧,cos_nonneg_of_mem_Icc → 𝓨,cos_zero → 𝓩,le_sqrt_of_sq_le → 𝓫,sin_pi_div_two → 𝓯,neg_one_le_sin → 𝓰,rpow_natCast → 𝓲,sqrt_div → 𝓼,sin_zero → 𝓽,rpow_one → 𝓾,cos_sub → 𝓿,cos_add → 𝔀,sqrt_lt' → 𝔓,sin_nat_mul_pi → 𝔔,sin_int_mul_pi → 𝔖,sin_add_pi → 𝔗,rpow_pos_of_pos → 𝔘,rpow_mul → 𝔙,rpow_le_rpow → 𝔚,rpow_add_one → 𝔛,pi_lt_d2 → 𝔜,mul_rpow → 𝔞,hasDerivAt_rpow_const → 𝔟,dist_eq → 𝔡,differentiable_sin → 𝔢,differentiable_cos → 𝔣,cos_sub_pi → 𝔤,cos_pi_div_two → 𝔥,cos_add_nat_mul_two_pi → 𝔦,abs_cos_le_one → 𝔧
open Set renaming uIcc_of_le → 𝒲,uIcc → 𝒳,uIoc_of_le → 𝒶,uIoc → 𝓆,Ioo_subset_Icc_self → 𝓓,ncard_coe_finset → 𝓗,univ → 𝓬,ncard_le_ncard → 𝓱,mem_ofPred_eq → 𝓴,finite_Icc → 𝓻,mem_Icc → 𝔅
open Set.Finite renaming mem_toFinset → 𝓣


-- Credit: @longvvy

/-!
# Proof of `arxiv-2607.10971.R1.H2`

We prove that for every `q ≥ 3` and every `κ` with `2 * q - 2 ≤ κ < 2 * q - 1`, the Cygan–Korányi
lattice-point discrepancy is not `O(t ^ κ)`.

Method: Assume `|N(√u) - V * u^(q+1)| ≤ C * u^(κ/2)` for all large `u = t^2`. Integrate against
`Φ(u / U) * sin (2 * π * u)` on `[U, 2 * U]`, where `Φ(x) = (x - 1)^2 * (2 - x)^2`.
- The contradiction hypothesis bounds the integral by `O(U^(κ/2 + 1))` with `κ/2 + 1 < q + 1/2`.
- Two integrations by parts bound the smooth volume term by `O_q(U^q)`.
- Decomposing `2 * ⌊x⌋ + 1 = 2 * x - 2 * ψ(x)` splits the lattice sum into a continuous part and
  a sawtooth part:
  * In the continuous part, terms `k < U` contribute `O(1)` each (two integrations by parts), while
    terms `U ≤ k < 2 * U` produce a coherent positive Fresnel contribution `≥ c_0 * √k * Φ(k / U)`
    plus `O(1)`, summing via an elementary box lower bound to `≥ c(q) * U^(q + 1/2) - O_q(U^q)`.
  * In the sawtooth part, approximating `ψ` by its `N = U^2` partial Fourier sine sum in `L^2([0,1])`
    (via `hasSum_zeta_two`) and applying a first-derivative integration-by-parts bound in the
    nonsingular variable `x = √(u^2 - k^2)` bounds the sum by `O_q(U^q)` via dyadic box bounds.
- Comparing `U^(q + 1/2)` against `O_q(U^q) + O(U^(κ/2 + 1))` for large `U` yields a contradiction.
-/

namespace OMA.P_arxiv_2607_10971_R1_H2

open OMA.S_arxiv_2607_10971 OMA.R_arxiv_2607_10971_R1
open MeasureTheory Real Finset
open scoped BigOperators Topology

/-! ### Section 1: The bump function `Φ(x) = (x - 1)^2 * (2 - x)^2` -/

private def phi (x : ℝ) : ℝ := (x - 1) ^ 2 * (2 - x) ^ 2

private def phi' (x : ℝ) : ℝ := 2 * (x - 1) * (2 - x) * (3 - 2 * x)

private def phi'' (x : ℝ) : ℝ := 12 * x ^ 2 - 36 * x + 26

private lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (phi' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (x - 1)) x := by
    have hd : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
    exact hd.congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (-2 * (2 - x)) x := by
    have hd : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) ((2 : ℕ) * (2 - x) ^ (2 - 1) * (0 - 1)) x :=
      ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).pow 2
    exact hd.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by unfold phi'; ring)

private lemma continuous_phi : Continuous phi := by unfold phi; fun_prop
private lemma continuous_phi' : Continuous phi' := by unfold phi'; fun_prop

private lemma hasDerivAt_phi' (x : ℝ) : HasDerivAt phi' (phi'' x) x := by
  have h : phi' = fun t : ℝ => 4 * t ^ 3 - 18 * t ^ 2 + 26 * t - 12 := by
    ext t; unfold phi'; ring
  rw [h]
  have d1 : HasDerivAt (fun t : ℝ => 4 * t ^ 3) (4 * ((3 : ℕ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
  have d2 : HasDerivAt (fun t : ℝ => 18 * t ^ 2) (18 * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (18 : ℝ)
  have d3 : HasDerivAt (fun t : ℝ => 26 * t) (26 * 1) x :=
    (hasDerivAt_id x).const_mul (26 : ℝ)
  exact (((d1.sub d2).add d3).sub_const 12).congr_deriv (by unfold phi''; norm_num; ring)

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi; positivity

private lemma phi_one : phi 1 = 0 := by unfold phi; norm_num
private lemma phi_two : phi 2 = 0 := by unfold phi; norm_num
private lemma phi'_one : phi' 1 = 0 := by unfold phi'; norm_num
private lemma phi'_two : phi' 2 = 0 := by unfold phi'; norm_num

private lemma phi_le_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : phi x ≤ 1 := by
  unfold phi
  have a : (x - 1) ^ 2 ≤ 1 := by nlinarith
  have b : (2 - x) ^ 2 ≤ 1 := by nlinarith
  nlinarith

private lemma phi_le_sub_one_sq {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : phi x ≤ (x - 1) ^ 2 := by
  unfold phi
  have b : (2 - x) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (x - 1)]

private lemma phi_le_two_sub_sq {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : phi x ≤ (2 - x) ^ 2 := by
  unfold phi
  have a : (x - 1) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (2 - x)]

private lemma phi_ge_on_mid {x : ℝ} (h1 : 5 / 4 ≤ x) (h2 : x ≤ 7 / 4) :
    (1 / 256 : ℝ) ≤ phi x := by
  unfold phi
  have a : (1 / 16 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
  have b : (1 / 16 : ℝ) ≤ (2 - x) ^ 2 := by nlinarith
  nlinarith

private lemma abs_phi'_le_two_mul {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    |phi' x| ≤ 2 * (x - 1) := by
  unfold phi'
  rw [abs_le]
  have h3 : -1 ≤ 3 - 2 * x := by linarith
  have h4 : 3 - 2 * x ≤ 1 := by linarith
  have h5 : 0 ≤ (x - 1) * (2 - x) := by nlinarith
  have h6 : (x - 1) * (2 - x) ≤ x - 1 := by nlinarith
  constructor <;> nlinarith

private lemma abs_phi'_le_two {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : |phi' x| ≤ 2 := by
  have := abs_phi'_le_two_mul h1 h2
  linarith

private lemma abs_phi''_le_four {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : |phi'' x| ≤ 4 := by
  unfold phi''
  rw [abs_le]
  have hsq : 12 * x ^ 2 - 36 * x + 26 = 12 * (x - 3 / 2) ^ 2 - 1 := by ring
  rw [hsq]
  have h : (x - 3 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (x - 3 / 2)]

/-! ### Section 2: Elementary lattice point box bounds on `r(q, k)` -/

private noncomputable def rCount (q k : ℕ) : ℕ :=
  {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard

private lemma rCount_sum_eq_ball (q M : ℕ) :
    ∑ k ∈ range (M + 1), rCount q k =
      {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 ≤ (M : ℤ)}.ncard := by
  have hfin : {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 ≤ (M : ℤ)}.Finite := by
    refine (𝓻              (fun _ : Fin (2 * q) => -(M : ℤ)) (fun _ => (M : ℤ))).subset ?_
    intro v hv
    have hv' : ∑ i, v i ^ 2 ≤ (M : ℤ) := hv
    refine 𝔅.mpr           ⟨fun i => ?_, fun i => ?_⟩
    · have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
        single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)
      nlinarith [𝓖              (-v i)]
    · have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
        single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)
      nlinarith [𝓖              (v i)]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hmaps : ∀ v ∈ hfin.toFinset, (∑ i, v i ^ 2).toNat ∈ range (M + 1) := by
    intro v hv
    have hv' : ∑ i, v i ^ 2 ≤ (M : ℤ) := (𝓣                       hfin).mp hv
    have hnn : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hkM : k ≤ M := 𝓇.mp               (mem_range.mp hk)
  unfold rCount
  rw [← 𝓗                   ]
  congr 1
  ext v
  simp only [coe_filter, 𝓴                , 𝓣                      ]
  have hnn : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩

private lemma rCount_sum_le (q M : ℕ) :
    (∑ k ∈ range (M + 1), (rCount q k : ℝ)) ≤ (3 : ℝ) ^ (2 * q) * (max (M : ℝ) 1) ^ q := by
  rw [← Nat.cast_sum, rCount_sum_eq_ball]
  set s : ℕ := 𝓉        M
  have hsub : {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 ≤ (M : ℤ)} ⊆
      Set.pi 𝓬        (fun _ : Fin (2 * q) => (𝓎          (-(s : ℤ)) (s : ℤ) : Set ℤ)) := by
    intro v hv i _
    have hv' : ∑ j, v j ^ 2 ≤ (M : ℤ) := hv
    have hi : v i ^ 2 ≤ (M : ℤ) :=
      (single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)).trans hv'
    have hnat : (v i).natAbs ^ 2 ≤ M := by
      have hsq : (((v i).natAbs ^ 2 : ℕ) : ℤ) = v i ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      omega
    have hle : (v i).natAbs ≤ s := 𝔇.mpr           (by simpa [sq] using hnat)
    simp only [𝓶             , 𝓷             ]
    omega
  have hbox_eq : Set.pi 𝓬        (fun _ : Fin (2 * q) =>
      (𝓎          (-(s : ℤ)) (s : ℤ) : Set ℤ)) =
      (𝓜                (fun _ : Fin (2 * q) => 𝓎          (-(s : ℤ)) (s : ℤ)) : Set (Fin (2 * q) → ℤ)) := by
    ext v; simp
  have hbox_fin : (Set.pi 𝓬        (fun _ : Fin (2 * q) =>
      (𝓎          (-(s : ℤ)) (s : ℤ) : Set ℤ))).Finite :=
    hbox_eq ▸ 𝔐                   _
  have hcard : {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 ≤ (M : ℤ)}.ncard ≤ (2 * s + 1) ^ (2 * q) := by
    calc {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 ≤ (M : ℤ)}.ncard
        ≤ (Set.pi 𝓬        (fun _ : Fin (2 * q) =>
            (𝓎          (-(s : ℤ)) (s : ℤ) : Set ℤ))).ncard := 𝓱                  hsub hbox_fin
      _ = (𝓜                (fun _ : Fin (2 * q) => 𝓎          (-(s : ℤ)) (s : ℤ))).card := by
            rw [hbox_eq, 𝓗                   ]
      _ = (2 * s + 1) ^ (2 * q) := by
            rw [𝓢                          , 𝔃           ]
            congr 1; omega
  have hcardR : ({v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 ≤ (M : ℤ)}.ncard : ℝ) ≤
      ((2 * s + 1 : ℝ) ^ 2) ^ q := by
    rw [← pow_mul]
    exact_mod_cast hcard
  refine hcardR.trans ?_
  have hs2 : (s : ℝ) ^ 2 ≤ max (M : ℝ) 1 := by
    have h1 : s * s ≤ M := 𝓥           M
    have h2 : (s : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast (by simpa [sq] using h1 : s ^ 2 ≤ M)
    exact h2.trans (le_max_left _ _)
  have h1le : (1 : ℝ) ≤ max (M : ℝ) 1 := le_max_right _ _
  have hs_le : (2 * (s : ℝ) + 1) ^ 2 ≤ 9 * max (M : ℝ) 1 := by
    have hsq : (s : ℝ) ≤ 𝒜         (max (M : ℝ) 1) :=
      𝓫                     hs2
    have h1sq : (1 : ℝ) ≤ 𝒜         (max (M : ℝ) 1) := by
      rw [𝓅            (by norm_num) (by linarith)]; linarith
    have h3 : 2 * (s : ℝ) + 1 ≤ 3 * 𝒜         (max (M : ℝ) 1) := by linarith
    have h3sq := sq_le_sq' (by linarith [𝒬               (α := ℝ) s]) h3
    rw [mul_pow, 𝒰            (by linarith)] at h3sq
    linarith
  calc ((2 * (s : ℝ) + 1) ^ 2) ^ q
      ≤ (9 * max (M : ℝ) 1) ^ q := pow_le_pow_left₀ (sq_nonneg _) hs_le q
    _ = (3 : ℝ) ^ (2 * q) * (max (M : ℝ) 1) ^ q := by
          rw [mul_pow, pow_mul]; norm_num

private lemma dyadic_rCount_div_sq (q : ℕ) (hq : 3 ≤ q) (m : ℕ) :
    ∑ k ∈ Icc 1 (2 ^ m), (rCount q k : ℝ) / (k : ℝ) ^ 2 ≤
      8 * (3 : ℝ) ^ (2 * q) * ((2 ^ m : ℕ) : ℝ) ^ (q - 2) := by
  induction m with
  | zero =>
    simp only [pow_zero, Icc_self, sum_singleton, 𝓠           , one_pow, div_one]
    have h1 : (rCount q 1 : ℝ) ≤ ∑ k ∈ range 2, (rCount q k : ℝ) := by
      rw [sum_range_succ, sum_range_one]
      linarith [𝒬               (α := ℝ) (rCount q 0)]
    have h2 := rCount_sum_le q 1
    simp only [𝓠           , max_self, one_pow, mul_one] at h2
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * q) := by positivity
    linarith
  | succ m ih =>
    have hsplit : Icc 1 (2 ^ (m + 1)) = Icc 1 (2 ^ m) ∪ Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext k; simp only [mem_Icc, mem_union]; have : 1 ≤ 2 ^ m := 𝓳                 ; omega
    have hdisj : Disjoint (Icc 1 (2 ^ m)) (Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [𝔑                   ]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have htail : ∑ k ∈ Icc (2 ^ m + 1) (2 ^ (m + 1)), (rCount q k : ℝ) / (k : ℝ) ^ 2 ≤
        4 * (3 : ℝ) ^ (2 * q) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ (q - 2) := by
      have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ 2 := by positivity
      have hterm : ∀ k ∈ Icc (2 ^ m + 1) (2 ^ (m + 1)),
          (rCount q k : ℝ) / (k : ℝ) ^ 2 ≤ (rCount q k : ℝ) / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
        intro k hk
        have hk1 : 2 ^ m ≤ k := by simp only [mem_Icc] at hk; omega
        exact div_le_div_of_nonneg_left (𝒬               _) hpos
          (pow_le_pow_left₀ (𝒬               _) (𝓮.mpr           hk1) 2)
      calc ∑ k ∈ Icc (2 ^ m + 1) (2 ^ (m + 1)), (rCount q k : ℝ) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Icc (2 ^ m + 1) (2 ^ (m + 1)), (rCount q k : ℝ) / ((2 ^ m : ℕ) : ℝ) ^ 2 :=
            sum_le_sum hterm
        _ = (∑ k ∈ Icc (2 ^ m + 1) (2 ^ (m + 1)), (rCount q k : ℝ)) / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
            rw [sum_div]
        _ ≤ (∑ k ∈ range (2 ^ (m + 1) + 1), (rCount q k : ℝ)) / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ hpos.le
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => 𝒬               _)
            intro k hk; simp only [mem_Icc] at hk; exact mem_range.mpr (by omega)
        _ ≤ ((3 : ℝ) ^ (2 * q) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ q) / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ hpos.le
            have hle := rCount_sum_le q (2 ^ (m + 1))
            have hmax : max (((2 ^ (m + 1) : ℕ) : ℝ)) 1 = ((2 ^ (m + 1) : ℕ) : ℝ) :=
              max_eq_left (by exact_mod_cast (𝓳                  : 1 ≤ 2 ^ (m + 1)))
            rwa [hmax] at hle
        _ = 4 * (3 : ℝ) ^ (2 * q) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ (q - 2) := by
            have h2m : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
              push_cast [pow_succ]; ring
            have hpow_split : ((2 ^ (m + 1) : ℕ) : ℝ) ^ q =
                ((2 ^ (m + 1) : ℕ) : ℝ) ^ (q - 2) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2 := by
              rw [← pow_add, show (q - 2) + 2 = q by omega]
            have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
            rw [hpow_split, h2m]
            field_simp [hne]
            ring
    have hpow2 : ((2 ^ m : ℕ) : ℝ) ^ (q - 2) ≤ (1 / 2 : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ (q - 2) := by
      have h2m : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
        push_cast [pow_succ]; ring
      rw [h2m, mul_pow]
      have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := by
        have : 1 ≤ q - 2 := by omega
        calc (2 : ℝ) = 2 ^ 1 := by ring
          _ ≤ 2 ^ (q - 2) := pow_le_pow_right₀ (by norm_num) this
      nlinarith [pow_nonneg (𝒬               (α := ℝ) (2 ^ m)) (q - 2)]
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * q) := by positivity
    nlinarith [ih, htail, hpow2]

private lemma rCount_div_sq_sum_le (q : ℕ) (hq : 3 ≤ q) (U : ℕ) (hU : 1 ≤ U) :
    ∑ k ∈ Icc 1 (2 * U), (rCount q k : ℝ) / (k : ℝ) ^ 2 ≤
      8 * (3 : ℝ) ^ (2 * q) * (4 * (U : ℝ)) ^ (q - 2) := by
  let m := Nat.clog 2 (2 * U)
  have hle : 2 * U ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) (2 * U)
  have hlt : 2 ^ m ≤ 4 * U := by
    by_cases hm : m = 0
    · simp only [hm, pow_zero]; omega
    · have h1 : 2 ^ (m - 1) < 2 * U := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
  calc ∑ k ∈ Icc 1 (2 * U), (rCount q k : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Icc 1 (2 ^ m), (rCount q k : ℝ) / (k : ℝ) ^ 2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk; simp only [mem_Icc] at hk ⊢; omega
    _ ≤ 8 * (3 : ℝ) ^ (2 * q) * ((2 ^ m : ℕ) : ℝ) ^ (q - 2) := dyadic_rCount_div_sq q hq m
    _ ≤ 8 * (3 : ℝ) ^ (2 * q) * (4 * (U : ℝ)) ^ (q - 2) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (𝒬               _) ?_ _) (by positivity)
        exact_mod_cast hlt

private lemma annulus_rCount_ge (q : ℕ) (hq : 3 ≤ q) (U : ℕ) (hU : 1000 * q ≤ U) :
    (1 / (1000 * (q : ℝ))) ^ q * (U : ℝ) ^ q ≤
      ∑ k ∈ Icc (5 * U / 4 + 1) (7 * U / 4), (rCount q k : ℝ) := by
  let a : ℕ := 𝓉        (5 * U / (8 * q)) + 1
  let b : ℕ := 𝓉        (7 * U / (8 * q))
  have hab : a ≤ b := by
    set s : ℕ := 𝓉        (5 * U / (8 * q))
    have hs2 : 8 * q * (s * s) ≤ 5 * U :=
      (𝓏                   (8 * q) (𝓥           _)).trans (𝓔              (5 * U) (8 * q))
    have h16qs_sq : (16 * q * s) ^ 2 ≤ U ^ 2 := by
      have h1 : (16 * q * s) ^ 2 = 32 * q * (8 * q * (s * s)) := by ring
      rw [h1]
      have h2 : 32 * q * (8 * q * (s * s)) ≤ 32 * q * (5 * U) := 𝓏                   _ hs2
      have h3 : 32 * q * (5 * U) ≤ U * U := by nlinarith
      nlinarith
    have h16qs : 16 * q * s ≤ U := by nlinarith
    have h8a2 : 8 * q * (a * a) ≤ 7 * U := by
      have hexp : 8 * q * (a * a) = 8 * q * (s * s) + 16 * q * s + 8 * q := by
        dsimp only [a, s]; ring
      omega
    have ha2 : a * a ≤ 7 * U / (8 * q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    exact 𝔇.mpr           ha2
  -- Every v ∈ [a, b]^(2q) has 5U/4 + 1 ≤ ∑ v_i^2 ≤ 7U/4
  let box : Finset (Fin (2 * q) → ℤ) :=
    𝓜                (fun _ : Fin (2 * q) => 𝓎          (a : ℤ) (b : ℤ))
  have hbox_mem : ∀ v ∈ box, (∑ i, v i ^ 2).toNat ∈ Icc (5 * U / 4 + 1) (7 * U / 4) := by
    intro v hv
    have hvi : ∀ i, (a : ℤ) ≤ v i ∧ v i ≤ (b : ℤ) := fun i =>
      𝓷.mp              (𝔎.mp                    hv i)
    have hlo : (2 * q : ℤ) * (a : ℤ) ^ 2 ≤ ∑ i : Fin (2 * q), v i ^ 2 := by
      calc (2 * q : ℤ) * (a : ℤ) ^ 2
          = ∑ _i : Fin (2 * q), (a : ℤ) ^ 2 := by simp
        _ ≤ ∑ i : Fin (2 * q), v i ^ 2 :=
            sum_le_sum fun i _ => pow_le_pow_left₀ (𝒬               _) (hvi i).1 2
    have hhi : ∑ i : Fin (2 * q), v i ^ 2 ≤ (2 * q : ℤ) * (b : ℤ) ^ 2 := by
      calc ∑ i : Fin (2 * q), v i ^ 2
          ≤ ∑ _i : Fin (2 * q), (b : ℤ) ^ 2 :=
            sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith [(hvi i).1]) (hvi i).2 2
        _ = (2 * q : ℤ) * (b : ℤ) ^ 2 := by simp
    have ha_gt : 5 * U / (8 * q) < a * a := 𝓸                (5 * U / (8 * q))
    have hb_le : b * b ≤ 7 * U / (8 * q) := 𝓥           _
    have hlo_nat : 5 * U / 4 + 1 ≤ 2 * q * (a * a) := by
      have hdiv := 𝓺               (5 * U) (8 * q)
      have hmod := 𝔈          (5 * U) (show 0 < 8 * q by omega)
      have h1 : 5 * U < 8 * q * (a * a) := by nlinarith
      have h2 : 4 * (5 * U / 4) ≤ 5 * U := 𝓔              (5 * U) 4
      have h3 : 4 * (2 * q * (a * a)) = 8 * q * (a * a) := by ring
      omega
    have hhi_nat : 2 * q * (b * b) ≤ 7 * U / 4 := by
      have h1 : 8 * q * (b * b) ≤ 7 * U :=
        (𝓏                   (8 * q) hb_le).trans (𝓔              (7 * U) (8 * q))
      have h2 : 4 * (2 * q * (b * b)) = 8 * q * (b * b) := by ring
      omega
    have hnn : 0 ≤ ∑ i : Fin (2 * q), v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    rw [mem_Icc]
    have hlo' : (5 * U / 4 + 1 : ℤ) ≤ ∑ i, v i ^ 2 := by
      have : ((2 * q * (a * a) : ℕ) : ℤ) = (2 * q : ℤ) * (a : ℤ) ^ 2 := by push_cast; ring
      omega
    have hhi' : ∑ i, v i ^ 2 ≤ (7 * U / 4 : ℤ) := by
      have : ((2 * q * (b * b) : ℕ) : ℤ) = (2 * q : ℤ) * (b : ℤ) ^ 2 := by push_cast; ring
      omega
    omega
  have hcard_le : box.card ≤ ∑ k ∈ Icc (5 * U / 4 + 1) (7 * U / 4), rCount q k := by
    rw [card_eq_sum_card_fiberwise hbox_mem]
    refine sum_le_sum fun k hk => ?_
    unfold rCount
    rw [← 𝓗                   ]
    refine 𝓱                  ?_ ?_
    · intro v hv
      simp only [𝓶             , mem_filter] at hv
      have hnn : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      show ∑ i, v i ^ 2 = (k : ℤ)
      omega
    · refine (𝓻              (fun _ : Fin (2 * q) => -(k : ℤ)) (fun _ => (k : ℤ))).subset ?_
      intro v hv
      have hv' : ∑ i, v i ^ 2 = (k : ℤ) := hv
      refine 𝔅.mpr           ⟨fun i => ?_, fun i => ?_⟩
      · have hi : v i ^ 2 ≤ (k : ℤ) := hv' ▸ single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
        nlinarith [𝓖              (-v i)]
      · have hi : v i ^ 2 ≤ (k : ℤ) := hv' ▸ single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
        nlinarith [𝓖              (v i)]
  have hbox_card : box.card = (b + 1 - a) ^ (2 * q) := by
    dsimp only [box]
    rw [𝓢                          , 𝔃           ]
    congr 1; omega
  have hba_sq : (U : ℝ) / (1000 * (q : ℝ)) ≤ ((b + 1 - a : ℕ) : ℝ) ^ 2 := by
    have hqpos : (0 : ℝ) < q := by positivity
    have hsub : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      have : a ≤ b + 1 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hsub]
    have hb_ge : 𝒜         (7 * (U : ℝ) / (8 * (q : ℝ))) - 2 ≤ (b : ℝ) := by
      have h1 : 7 * (U : ℝ) / (8 * (q : ℝ)) - 1 ≤ (7 * U / (8 * q) : ℕ) := by
        have hdiv := 𝓺               (7 * U) (8 * q)
        have hmod := 𝔈          (7 * U) (show 0 < 8 * q by omega)
        have hdivR : (8 * (q : ℝ)) * ((7 * U / (8 * q) : ℕ) : ℝ) + ((7 * U % (8 * q) : ℕ) : ℝ) =
            7 * (U : ℝ) := by exact_mod_cast hdiv
        have hmodR : ((7 * U % (8 * q) : ℕ) : ℝ) < 8 * (q : ℝ) := by exact_mod_cast hmod
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * q)]
        linarith
      have h2 : ((7 * U / (8 * q) : ℕ) : ℝ) < ((b : ℝ) + 1) ^ 2 := by
        have := 𝓸                (7 * U / (8 * q))
        have : ((7 * U / (8 * q) : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at this; nlinarith
      have h3 : 𝒜         (7 * (U : ℝ) / (8 * (q : ℝ))) ≤ (b : ℝ) + 2 := by
        rw [𝒻               ]
        constructor
        · positivity
        · nlinarith [𝒬               (α := ℝ) b]
      linarith
    have ha_le : (a : ℝ) ≤ 𝒜         (5 * (U : ℝ) / (8 * (q : ℝ))) + 1 := by
      have h1 : ((𝓉        (5 * U / (8 * q)) : ℕ) : ℝ) ^ 2 ≤ 5 * (U : ℝ) / (8 * (q : ℝ)) := by
        have h2 : (𝓉        (5 * U / (8 * q)) * 𝓉        (5 * U / (8 * q)) : ℕ) ≤ 5 * U / (8 * q) :=
          𝓥           _
        have h3 : (8 * q) * (𝓉        (5 * U / (8 * q)) * 𝓉        (5 * U / (8 * q))) ≤ 5 * U :=
          (𝓏                   (8 * q) h2).trans (𝓔              (5 * U) (8 * q))
        have h3R : (8 * (q : ℝ)) * ((𝓉        (5 * U / (8 * q)) : ℕ) : ℝ) ^ 2 ≤ 5 * (U : ℝ) := by
          have : ((8 * q * (𝓉        (5 * U / (8 * q)) * 𝓉        (5 * U / (8 * q))) : ℕ) : ℝ) ≤
              ((5 * U : ℕ) : ℝ) := by exact_mod_cast h3
          push_cast at this; linarith
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * q)]
        linarith
      have h2 := 𝓫                     h1
      dsimp only [a]; push_cast; linarith
    have hgap : 𝒜         ((U : ℝ) / (1000 * (q : ℝ))) ≤ (b : ℝ) + 1 - (a : ℝ) := by
      set r := 𝒜         ((U : ℝ) / (8 * (q : ℝ)))
      have hr_ge : (11 : ℝ) ≤ r := by
        rw [𝓅            (by norm_num) (by positivity), le_div_iff₀ (by positivity : (0 : ℝ) < 8 * q)]
        have hUR : (1000 * (q : ℝ)) ≤ (U : ℝ) := by exact_mod_cast hU
        linarith
      have h7 : 𝒜         (7 * (U : ℝ) / (8 * (q : ℝ))) = 𝒜         7 * r := by
        rw [← 𝒿             (by norm_num : (0 : ℝ) ≤ 7)]; congr 1; ring
      have h5 : 𝒜         (5 * (U : ℝ) / (8 * (q : ℝ))) = 𝒜         5 * r := by
        rw [← 𝒿             (by norm_num : (0 : ℝ) ≤ 5)]; congr 1; ring
      have h1000 : 𝒜         ((U : ℝ) / (1000 * (q : ℝ))) = 𝒜         (8 / 1000) * r := by
        rw [← 𝒿             (by norm_num : (0 : ℝ) ≤ 8 / 1000)]; congr 1; ring
      have hs7 : (26 / 10 : ℝ) ≤ 𝒜         7 := by
        rw [𝓅            (by norm_num) (by norm_num)]; norm_num
      have hs5 : 𝒜         5 ≤ (225 / 100 : ℝ) := by
        rw [𝒻               ]; constructor <;> norm_num
      have hs8 : 𝒜         (8 / 1000) ≤ (1 / 10 : ℝ) := by
        rw [𝒻               ]; constructor <;> norm_num
      have hr0 : 0 ≤ r := 𝒩                _
      rw [h7] at hb_ge
      rw [h5] at ha_le
      rw [h1000]
      nlinarith
    have hsq := sq_le_sq' (by linarith [𝒩                ((U : ℝ) / (1000 * (q : ℝ)))]) hgap
    rwa [𝒰            (by positivity)] at hsq
  calc (1 / (1000 * (q : ℝ))) ^ q * (U : ℝ) ^ q
      = ((U : ℝ) / (1000 * (q : ℝ))) ^ q := by rw [← mul_pow]; congr 1; ring
    _ ≤ (((b + 1 - a : ℕ) : ℝ) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) hba_sq q
    _ = ((b + 1 - a) ^ (2 * q) : ℕ) := by rw [← pow_mul, mul_comm 2 q]; push_cast; rfl
    _ = (box.card : ℝ) := by rw [hbox_card]
    _ ≤ ∑ k ∈ Icc (5 * U / 4 + 1) (7 * U / 4), (rCount q k : ℝ) := by exact_mod_cast hcard_le

/-! ### Section 3: Analytic helper lemmas (Fresnel lower bound, Sawtooth L² approximation, IBP) -/

private lemma hasDerivAt_sin_mul_const (c x : ℝ) :
    HasDerivAt (fun t : ℝ => 𝒞        (c * t)) (c * 𝒥        (c * x)) x := by
  have hd : HasDerivAt (fun t : ℝ => 𝒞        (c * t)) (𝒥        (c * x) * (c * 1)) x :=
    (𝓘                   (c * x)).comp x ((hasDerivAt_id x).const_mul c)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_cos_mul_const (c x : ℝ) :
    HasDerivAt (fun t : ℝ => 𝒥        (c * t)) (-(c * 𝒞        (c * x))) x := by
  have hd : HasDerivAt (fun t : ℝ => 𝒥        (c * t)) (-𝒞        (c * x) * (c * 1)) x :=
    (𝓙                   (c * x)).comp x ((hasDerivAt_id x).const_mul c)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_phi_div (c x : ℝ) :
    HasDerivAt (fun t : ℝ => phi (t / c)) (phi' (x / c) / c) x := by
  have hd : HasDerivAt (fun t : ℝ => phi (t / c)) (phi' (x / c) * (1 / c)) x := by
    simpa only [𝓊                , id_eq] using
      (hasDerivAt_phi (x / c)).comp x ((hasDerivAt_id x).div_const c)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_phi'_div (c x : ℝ) :
    HasDerivAt (fun t : ℝ => phi' (t / c) / c) (phi'' (x / c) / c ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ => phi' (t / c) / c) (phi'' (x / c) * (1 / c) / c) x := by
    simpa only [𝓊                , id_eq] using
      ((hasDerivAt_phi' (x / c)).comp x ((hasDerivAt_id x).div_const c)).div_const c
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_phi_add_div (k c x : ℝ) :
    HasDerivAt (fun t : ℝ => phi ((k + t) / c)) (phi' ((k + x) / c) / c) x := by
  have hd : HasDerivAt (fun t : ℝ => phi ((k + t) / c)) (phi' ((k + x) / c) * (1 / c)) x := by
    simpa only [𝓊                , id_eq] using
      (hasDerivAt_phi ((k + x) / c)).comp x (((hasDerivAt_id x).const_add k).div_const c)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_phi'_add_div (k c x : ℝ) :
    HasDerivAt (fun t : ℝ => phi' ((k + t) / c) / c) (phi'' ((k + x) / c) / c ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ => phi' ((k + t) / c) / c) (phi'' ((k + x) / c) * (1 / c) / c) x := by
    simpa only [𝓊                , id_eq] using
      ((hasDerivAt_phi' ((k + x) / c)).comp x (((hasDerivAt_id x).const_add k).div_const c)).div_const c
  exact hd.congr_deriv (by ring)

private lemma sin_three_pi_div_two_eq : 𝒞        (3 * π / 2) = -1 := by
  rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, 𝔗              , 𝓯                  ]

private lemma intervalIntegrable_cos_div_sqrt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun v : ℝ => 𝒥        (2 * π * v) / 𝒜         v) volume a b := by
  have hinv : IntervalIntegrable (fun v : ℝ => v ^ (-1 / 2 : ℝ)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm : AEStronglyMeasurable (fun v : ℝ => 𝒥        (2 * π * v) / 𝒜         v)
      (volume.restrict (𝓆        a b)) :=
    ((𝒷.comp                   (continuous_const.mul continuous_id)).measurable.div
      𝒦.measurable                   ).aestronglyMeasurable
  refine hinv.mono_fun' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
  have hv0 : 0 ≤ v := by
    rw [𝒶              hab] at hv; exact ha.trans hv.1.le
  rw [𝒵               , abs_div, abs_of_nonneg (𝒩                v)]
  have hsq : (𝒜         v)⁻¹ = v ^ (-1 / 2 : ℝ) := by
    rw [𝒹                , ← 𝓍             hv0]; ring_nf
  rw [div_eq_mul_inv, hsq]
  exact mul_le_of_le_one_left (𝓌                hv0 _) (𝔧                   _)

/-- Elementary Fresnel lower bound: for every `L ≥ 3/4`,
`∫ v in (0 : ℝ)..L, cos (2 * π * v) / √v ≥ 2/3 - 2/π > 0`. -/
private lemma fresnel_cos_lower {L : ℝ} (hL : (3 / 4 : ℝ) ≤ L) :
    (2 / 3 - 2 / π : ℝ) ≤ ∫ v in (0 : ℝ)..L, 𝒥        (2 * π * v) / 𝒜         v := by
  have h0 : (2 / 3 : ℝ) ≤ ∫ v in (0 : ℝ)..(1 / 4), 𝒥        (2 * π * v) / 𝒜         v := by
    have hcos_ge : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), 1 - 4 * v ≤ 𝒥        (2 * π * v) := by
      have hcc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (π / 2)) 𝒥        := by
        refine concaveOn_of_deriv2_nonpos (convex_Icc 0 (π / 2)) 𝒷.continuousOn                   ?_ ?_ ?_
        · exact 𝔣.differentiableOn                      
        · have hd : deriv 𝒥        = fun x => -𝒞        x := by ext x; exact (𝓙                   x).deriv
          rw [hd]; exact 𝔢.neg.differentiableOn                      
        · intro x hx
          have hd : deriv 𝒥        = fun t => -𝒞        t := by ext t; exact (𝓙                   t).deriv
          rw [𝔉                           , 𝔊                   , hd]
          have hd2 : deriv (fun t => -𝒞        t) x = -𝒥        x := (𝓘                   x).neg.deriv
          rw [hd2]
          rw [interior_Icc] at hx
          have hnn := 𝓨                          ⟨by linarith [hx.1, 𝒾          ], hx.2.le⟩
          linarith
      intro v hv
      have h0m : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨le_rfl, by linarith [𝒾          ]⟩
      have hpm : (π / 2 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨by linarith [𝒾          ], le_rfl⟩
      have hineq := hcc.2 h0m hpm (by linarith [hv.2] : 0 ≤ 1 - 4 * v) (by linarith [hv.1] : 0 ≤ 4 * v) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, 𝓩            , 𝔥                  , mul_one, add_zero] at hineq
      have heq : 4 * v * (π / 2) = 2 * π * v := by ring
      rwa [heq] at hineq
    have hint1 : IntervalIntegrable (fun v : ℝ => v ^ (-1 / 2 : ℝ) - 4 * v ^ (1 / 2 : ℝ)) volume 0 (1 / 4) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4)
    have heval : ∫ v in (0 : ℝ)..(1 / 4), (v ^ (-1 / 2 : ℝ) - 4 * v ^ (1 / 2 : ℝ)) = 2 / 3 := by
      rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 4),
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num)),
        integral_rpow (Or.inl (by norm_num))]
      have h14_half : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
        rw [← 𝒹                ]; norm_num
      have h14_32 : ((1 / 4 : ℝ) ^ (3 / 2 : ℝ)) = 1 / 8 := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, 𝓛             (by norm_num),
          h14_half, 𝓾            ]; norm_num
      norm_num [h14_half, h14_32]
    rw [← heval]
    refine intervalIntegral.integral_mono_on (by norm_num) hint1
      (intervalIntegrable_cos_div_sqrt le_rfl (by norm_num)) ?_
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp [𝓧              (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    · have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      have h1 : v ^ (-1 / 2 : ℝ) - 4 * v ^ (1 / 2 : ℝ) = (1 - 4 * v) / 𝒜         v := by
        rw [𝒹                , div_eq_mul_inv (1 - 4 * v), sub_mul, one_mul,
          show (v ^ (1 / 2 : ℝ))⁻¹ = v ^ (-1 / 2 : ℝ) by rw [← 𝓍             hvpos.le]; ring_nf,
          mul_assoc, mul_comm v (v ^ (-1 / 2 : ℝ)), ← 𝔛                 hvpos.ne']
        norm_num
      rw [h1]
      exact div_le_div_of_nonneg_right (hcos_ge v hv) (𝒩                v)
  have h1 : -(2 / π : ℝ) ≤ ∫ v in (1 / 4 : ℝ)..(3 / 4), 𝒥        (2 * π * v) / 𝒜         v := by
    have heval : ∫ v in (1 / 4 : ℝ)..(3 / 4), 2 * 𝒥        (2 * π * v) = -(2 / π) := by
      have hF : ∀ v ∈ 𝒳        (1 / 4 : ℝ) (3 / 4),
          HasDerivAt (fun x : ℝ => 𝒞        (2 * π * x) / π) (2 * 𝒥        (2 * π * v)) v := by
        intro v _
        exact ((hasDerivAt_sin_mul_const (2 * π) v).div_const π).congr_deriv
          (by field_simp [Real.pi_ne_zero])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun x : ℝ => 2 * 𝒥        (2 * π * x)).intervalIntegrable _ _)]
      have hs1 : 𝒞        (2 * π * (3 / 4)) = -1 := by
        rw [show 2 * π * (3 / 4 : ℝ) = 3 * π / 2 by ring]; exact sin_three_pi_div_two_eq
      have hs2 : 𝒞        (2 * π * (1 / 4)) = 1 := by
        rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring]; exact 𝓯                  
      rw [hs1, hs2]; ring
    rw [← heval]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun x : ℝ => 2 * 𝒥        (2 * π * x)).intervalIntegrable _ _)
      (intervalIntegrable_cos_div_sqrt (by norm_num) (by norm_num)) ?_
    intro v hv
    have hcos_le : 𝒥        (2 * π * v) ≤ 0 := by
      have harg : 2 * π * v ∈ Set.Icc (π / 2) (3 * π / 2) :=
        ⟨by nlinarith [hv.1, 𝒾          ], by nlinarith [hv.2, 𝒾          ]⟩
      have hshift : 𝒥        (2 * π * v) = -𝒥        (2 * π * v - π) := by
        rw [𝔤              ]; ring
      rw [hshift]
      have hge : 0 ≤ 𝒥        (2 * π * v - π) :=
        𝓨                          ⟨by linarith [harg.1], by linarith [harg.2]⟩
      linarith
    have hsq_ge : (1 / 2 : ℝ) ≤ 𝒜         v := by
      rw [𝓅            (by norm_num) (by linarith [hv.1])]; linarith [hv.1]
    have hinv_le : (𝒜         v)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [div_eq_mul_inv]
    nlinarith
  have h2 : (0 : ℝ) ≤ ∫ v in (3 / 4 : ℝ)..L, 𝒥        (2 * π * v) / 𝒜         v := by
    have hpi : (0 : ℝ) < π := 𝒾          
    have hu : ∀ v ∈ 𝒳        (3 / 4 : ℝ) L,
        HasDerivAt (fun x : ℝ => (𝒜         x)⁻¹) (-(1 / 2) * v ^ (-3 / 2 : ℝ)) v := by
      intro v hv
      have hvpos : 0 < v := by rw [𝒲              hL] at hv; linarith [hv.1]
      have heq : (fun x : ℝ => (𝒜         x)⁻¹) =ᶠ[𝓝 v] (fun x : ℝ => x ^ (-1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hvpos] with x hx
        rw [𝒹                , ← 𝓍             hx.le]; ring_nf
      have hd := 𝔟                          (p := (-1 / 2 : ℝ)) (Or.inl hvpos.ne')
      exact (hd.congr_of_eventuallyEq heq).congr_deriv (by norm_num)
    have hF : ∀ v ∈ 𝒳        (3 / 4 : ℝ) L,
        HasDerivAt (fun x : ℝ => (1 + 𝒞        (2 * π * x)) / (2 * π)) (𝒥        (2 * π * v)) v := by
      intro v _
      exact (((hasDerivAt_sin_mul_const (2 * π) v).const_add 1).div_const (2 * π)).congr_deriv
        (by field_simp [hpi.ne'])
    have hint_u' : IntervalIntegrable (fun v : ℝ => -(1 / 2 : ℝ) * v ^ (-3 / 2 : ℝ)) volume (3 / 4) L := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun v hv => Or.inl ?_)
      rw [𝒲              hL] at hv; linarith [hv.1]
    have hint_F' : IntervalIntegrable (fun v : ℝ => 𝒥        (2 * π * v)) volume (3 / 4) L :=
      (by fun_prop : Continuous fun v : ℝ => 𝒥        (2 * π * v)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hF hint_u' hint_F'
    have hrewrite : (∫ v in (3 / 4 : ℝ)..L, 𝒥        (2 * π * v) / 𝒜         v) =
        ∫ v in (3 / 4 : ℝ)..L, (𝒜         v)⁻¹ * 𝒥        (2 * π * v) := by
      congr 1; ext v; rw [div_eq_mul_inv, mul_comm]
    rw [hrewrite, hibp]
    have h34 : 1 + 𝒞        (2 * π * (3 / 4)) = 0 := by
      rw [show 2 * π * (3 / 4 : ℝ) = 3 * π / 2 by ring, sin_three_pi_div_two_eq]; ring
    rw [h34, zero_div, mul_zero, sub_zero]
    have hbd_nn : 0 ≤ (𝒜         L)⁻¹ * ((1 + 𝒞        (2 * π * L)) / (2 * π)) := by
      have hs : -1 ≤ 𝒞        (2 * π * L) := 𝓰                   _
      have : 0 ≤ (1 + 𝒞        (2 * π * L)) / (2 * π) := div_nonneg (by linarith) (by positivity)
      exact mul_nonneg (inv_nonneg.mpr (𝒩                L)) this
    have hint_nonpos : (∫ v in (3 / 4 : ℝ)..L,
        (-(1 / 2 : ℝ) * v ^ (-3 / 2 : ℝ)) * ((1 + 𝒞        (2 * π * v)) / (2 * π))) ≤ 0 := by
      have hnn : 0 ≤ -(∫ v in (3 / 4 : ℝ)..L,
          (-(1 / 2 : ℝ) * v ^ (-3 / 2 : ℝ)) * ((1 + 𝒞        (2 * π * v)) / (2 * π))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hL fun v hv => ?_
        have hvpos : 0 < v := by linarith [hv.1]
        have hs : 0 ≤ (1 + 𝒞        (2 * π * v)) / (2 * π) :=
          div_nonneg (by linarith [𝓰                   (2 * π * v)]) (by positivity)
        have hr : 0 ≤ v ^ (-3 / 2 : ℝ) := 𝓌                hvpos.le _
        nlinarith
      linarith
    linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cos_div_sqrt (a := 0) (b := 1 / 4) le_rfl (by norm_num))
    (intervalIntegrable_cos_div_sqrt (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cos_div_sqrt (a := 0) (b := 3 / 4) le_rfl (by norm_num))
    (intervalIntegrable_cos_div_sqrt (a := 3 / 4) (b := L) (by norm_num) hL)
  linarith

/-! ### Section 3b: Sawtooth L² approximation via finite Fourier sine sum -/

private noncomputable def psi (x : ℝ) : ℝ := 𝓪         x - 1 / 2

private lemma abs_psi_le_one (x : ℝ) : |psi x| ≤ 1 := by
  unfold psi; rw [abs_le]; constructor <;> linarith [𝓂                x, 𝓃                x]

private noncomputable def trigApprox (N : ℕ) (x : ℝ) : ℝ :=
  -∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))

private lemma psi_periodic (x : ℝ) : psi (x + 1) = psi x := by
  unfold psi; simp [Int.fract_add_one]

private lemma trigApprox_periodic (N : ℕ) (x : ℝ) : trigApprox N (x + 1) = trigApprox N x := by
  unfold trigApprox
  congr 1
  refine sum_congr rfl fun n _ => ?_
  congr 1
  rw [show 2 * π * (n : ℝ) * (x + 1) = 2 * π * (n : ℝ) * x + (n : ℝ) * (2 * π) by ring]
  exact 𝓐                           _ n

private lemma integral_sin_mul_sin (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, 𝒞        (2 * π * (m : ℝ) * x) * 𝒞        (2 * π * (n : ℝ) * x) =
      if m = n then 1 / 2 else 0 := by
  have hcos_int : ∀ k : ℤ, k ≠ 0 → ∫ x in (0 : ℝ)..1, 𝒥        (2 * π * (k : ℝ) * x) = 0 := by
    intro k hk
    have hkR : (2 * π * (k : ℝ)) ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)
    have hF : ∀ x ∈ 𝒳        (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => 𝒞        (2 * π * (k : ℝ) * t) / (2 * π * (k : ℝ)))
          (𝒥        (2 * π * (k : ℝ) * x)) x := by
      intro x _
      exact ((hasDerivAt_sin_mul_const (2 * π * (k : ℝ)) x).div_const (2 * π * (k : ℝ))).congr_deriv
        (by field_simp [hkR])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => 𝒥        (2 * π * (k : ℝ) * x)).intervalIntegrable _ _)]
    have h1 : 𝒞        (2 * π * (k : ℝ) * 1) = 0 := by
      rw [show 2 * π * (k : ℝ) * 1 = (2 * k : ℤ) * π by push_cast; ring]
      exact 𝔖                   (2 * k)
    rw [h1, mul_zero, 𝓽            , zero_div, sub_self]
  have htrig : ∀ x : ℝ,
      𝒞        (2 * π * (m : ℝ) * x) * 𝒞        (2 * π * (n : ℝ) * x) =
        (𝒥        (2 * π * ((m : ℝ) - (n : ℝ)) * x) -
         𝒥        (2 * π * ((m : ℝ) + (n : ℝ)) * x)) / 2 := by
    intro x
    have h := 𝓿            (2 * π * (m : ℝ) * x) (2 * π * (n : ℝ) * x)
    have h' := 𝔀            (2 * π * (m : ℝ) * x) (2 * π * (n : ℝ) * x)
    have ha : 2 * π * (m : ℝ) * x - 2 * π * (n : ℝ) * x = 2 * π * ((m : ℝ) - (n : ℝ)) * x := by ring
    have hb : 2 * π * (m : ℝ) * x + 2 * π * (n : ℝ) * x = 2 * π * ((m : ℝ) + (n : ℝ)) * x := by ring
    rw [ha] at h; rw [hb] at h'; linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ => 𝒥        (2 * π * ((m : ℝ) - (n : ℝ)) * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => 𝒥        (2 * π * ((m : ℝ) + (n : ℝ)) * x)).intervalIntegrable _ _)]
  have hsum_zero : ∫ x in (0 : ℝ)..1, 𝒥        (2 * π * ((m : ℝ) + (n : ℝ)) * x) = 0 := by
    have h := hcos_int ((m : ℤ) + (n : ℤ)) (by omega)
    simpa only [Int.cast_add, 𝓹               ] using h
  rw [hsum_zero, sub_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hdiff_zero : ∫ x in (0 : ℝ)..1, 𝒥        (2 * π * ((m : ℝ) - (n : ℝ)) * x) = 0 := by
      have h := hcos_int ((m : ℤ) - (n : ℤ)) (by omega)
      simpa only [Int.cast_sub, 𝓹               ] using h
    rw [hdiff_zero, zero_div, if_neg hmn]

private lemma integral_sub_half_mul_sin (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, (x - 1 / 2) * 𝒞        (2 * π * (n : ℝ) * x) = -(1 / (2 * π * (n : ℝ))) := by
  have hnR : (2 * π * (n : ℝ)) ≠ 0 := by positivity
  have hu : ∀ x ∈ 𝒳        (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := fun x _ =>
    (hasDerivAt_id x).sub_const _
  have hv : ∀ x ∈ 𝒳        (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -𝒥        (2 * π * (n : ℝ) * t) / (2 * π * (n : ℝ)))
        (𝒞        (2 * π * (n : ℝ) * x)) x := by
    intro x _
    exact ((hasDerivAt_cos_mul_const (2 * π * (n : ℝ)) x).neg.div_const (2 * π * (n : ℝ))).congr_deriv
      (by field_simp [hnR])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ => 𝒞        (2 * π * (n : ℝ) * x)).intervalIntegrable _ _)
  rw [hibp]
  have hcos1 : 𝒥        (2 * π * (n : ℝ) * 1) = 1 := by
    rw [show 2 * π * (n : ℝ) * 1 = 0 + (n : ℝ) * (2 * π) by ring, 𝔦                          , 𝓩            ]
  have hint_cos : ∫ x in (0 : ℝ)..1, 1 * (-𝒥        (2 * π * (n : ℝ) * x) / (2 * π * (n : ℝ))) = 0 := by
    have hF : ∀ x ∈ 𝒳        (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -𝒞        (2 * π * (n : ℝ) * t) / (2 * π * (n : ℝ)) ^ 2)
          (1 * (-𝒥        (2 * π * (n : ℝ) * x) / (2 * π * (n : ℝ)))) x := by
      intro x _
      exact ((hasDerivAt_sin_mul_const (2 * π * (n : ℝ)) x).neg.div_const ((2 * π * (n : ℝ)) ^ 2)).congr_deriv
        (by field_simp [hnR])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => 1 * (-𝒥        (2 * π * (n : ℝ) * x) / (2 * π * (n : ℝ)))).intervalIntegrable _ _)]
    have hs1 : 𝒞        (2 * π * (n : ℝ) * 1) = 0 := by
      rw [show 2 * π * (n : ℝ) * 1 = (2 * n : ℕ) * π by push_cast; ring]
      exact 𝔔                   (2 * n)
    rw [hs1, mul_zero, 𝓽            ]; ring
  rw [hint_cos, sub_zero, hcos1, mul_zero, 𝓩            ]
  field_simp [hnR]; ring

private lemma tsum_inv_sq_tail_le (N : ℕ) (hN : 1 ≤ N) :
    π ^ 2 / 6 - ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have hz := hasSum_zeta_two
  have hsum_eq : ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 =
      π ^ 2 / 6 - ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
    have hsplit := hz.summable.sum_add_tsum_nat_add (N + 1)
    rw [hz.tsum_eq] at hsplit
    have hrange : ∑ i ∈ range (N + 1), (1 : ℝ) / (i : ℝ) ^ 2 =
        ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [range_eq_Ico, ← 𝔏                          (f := fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2)
        (Nat.zero_le 1) (by omega : 1 ≤ N + 1)]
      have h0 : ∑ i ∈ Ico (0 : ℕ) 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
      have hset : Ico 1 (N + 1) = Icc 1 N := by ext k; simp only [mem_Ico, mem_Icc]; omega
      rw [h0, zero_add, hset]
    rw [hrange] at hsplit
    linarith
  rw [← hsum_eq]
  have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ))
      (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ M : ℕ, ∑ k ∈ range M, ((1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / ((N + M : ℕ) : ℝ) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [sum_range_succ, ih]
          have : (N + M + 1 : ℕ) = N + (M + 1) := by omega
          rw [this]; ring
      simp_rw [hpart]
      have htend : 𝓁              (fun M : ℕ => (1 : ℝ) / ((N + M : ℕ) : ℝ)) 𝓈            (nhds 0) := by
        have h1 : 𝓁              (fun M : ℕ => ((M + N : ℕ) : ℝ)) 𝓈            𝓈            :=
          tendsto_natCast_atTop_atTop.comp (𝔒                            N)
        have h2 : 𝓁              (fun M : ℕ => (((M + N : ℕ) : ℝ))⁻¹) 𝓈            (nhds 0) :=
          tendsto_inv_atTop_zero.comp h1
        exact h2.congr fun M => by simp [one_div, add_comm]
      simpa using tendsto_const_nhds.sub htend
    · intro k
      have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have hle : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + k ≤ N + k + 1)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)
  rw [← htel.tsum_eq]
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (hz.summable).comp_injective (add_left_injective (N + 1))
  refine Summable.tsum_le_tsum (fun k => ?_) hsumm htel.summable
  have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
  have heq : ((k + (N + 1) : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [heq]
  have hsub : (1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / ((N + k + 1 : ℕ) : ℝ) =
      1 / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) := by
    field_simp [hpos1.ne', hpos2.ne']; push_cast; ring
  rw [hsub, sq]
  exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + k ≤ N + k + 1)) hpos2.le)

private lemma sawtooth_l2_on_unit (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, (psi x - trigApprox N x) ^ 2 ≤ 1 / (2 * π ^ 2 * (N : ℝ)) := by
  have hcongr : ∫ x in (0 : ℝ)..1, (psi x - trigApprox N x) ^ 2 =
      ∫ x in (0 : ℝ)..1, ((x - 1 / 2) - trigApprox N x) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hlt : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      simp [ae_iff]
    filter_upwards [hlt] with x hx hmem
    rw [𝒶              zero_le_one] at hmem
    have hlt1 : x < 1 := lt_of_le_of_ne hmem.2 hx
    have hfr : 𝓪         x = x := 𝓵.mpr                 ⟨hmem.1.le, hlt1⟩
    simp [psi, hfr]
  rw [hcongr]
  have hc1 : Continuous (fun x : ℝ => x - 1 / 2) := by fun_prop
  have hc2 : Continuous (trigApprox N) := by
    unfold trigApprox
    exact continuous_neg.comp (continuous_finsetSum _ fun n _ => by fun_prop)
  have hexp : ∀ x : ℝ, ((x - 1 / 2) - trigApprox N x) ^ 2 =
      (x - 1 / 2) ^ 2 - 2 * ((x - 1 / 2) * trigApprox N x) + (trigApprox N x) ^ 2 := by
    intro x; ring
  simp_rw [hexp]
  have hi_a : IntervalIntegrable (fun x : ℝ => (x - 1 / 2) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => (x - 1 / 2) ^ 2).intervalIntegrable 0 1
  have hi_b : IntervalIntegrable (fun x : ℝ => 2 * ((x - 1 / 2) * trigApprox N x)) volume 0 1 :=
    ((hc1.mul hc2).const_mul 2).intervalIntegrable 0 1
  have hi_c : IntervalIntegrable (fun x : ℝ => (trigApprox N x) ^ 2) volume 0 1 :=
    (hc2.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi_a.sub hi_b) hi_c,
    intervalIntegral.integral_sub hi_a hi_b,
    intervalIntegral.integral_const_mul]
  have hI1 : ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 = 1 / 12 := by
    have hF : ∀ x ∈ 𝒳        (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
      intro x _
      exact ((((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 3).div_const 3).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((hc1.pow 2).intervalIntegrable 0 1)]
    norm_num
  have hI2 : ∫ x in (0 : ℝ)..1, (x - 1 / 2) * trigApprox N x =
      (1 / (2 * π ^ 2)) * ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
    unfold trigApprox
    have hrew : ∀ x : ℝ, (x - 1 / 2) * (-∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))) =
        ∑ n ∈ Icc 1 N, (-(1 / (π * (n : ℝ)))) * ((x - 1 / 2) * 𝒞        (2 * π * (n : ℝ) * x)) := by
      intro x; rw [mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun n _ => by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      rw [intervalIntegral.integral_const_mul, integral_sub_half_mul_sin n hn1]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hpi, hn0]
    · intro n _
      exact ((hc1.mul (𝒪.comp                   (continuous_const.mul continuous_id))).const_mul _).intervalIntegrable 0 1
  have hI3 : ∫ x in (0 : ℝ)..1, (trigApprox N x) ^ 2 =
      (1 / (2 * π ^ 2)) * ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
    unfold trigApprox
    have hrew : ∀ x : ℝ, (-∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))) ^ 2 =
        ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
          ((1 : ℝ) / (π * (m : ℝ) * (π * (n : ℝ)))) *
            (𝒞        (2 * π * (m : ℝ) * x) * 𝒞        (2 * π * (n : ℝ) * x)) := by
      intro x
      rw [neg_sq, sq, sum_mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      rw [intervalIntegral.integral_finsetSum]
      · have hinner : ∑ n ∈ Icc 1 N,
            (∫ x in (0 : ℝ)..1, ((1 : ℝ) / (π * (m : ℝ) * (π * (n : ℝ)))) *
              (𝒞        (2 * π * (m : ℝ) * x) * 𝒞        (2 * π * (n : ℝ) * x))) =
            (1 / (2 * π ^ 2)) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
          have hterm : ∀ n ∈ Icc 1 N,
              ∫ x in (0 : ℝ)..1, ((1 : ℝ) / (π * (m : ℝ) * (π * (n : ℝ)))) *
                (𝒞        (2 * π * (m : ℝ) * x) * 𝒞        (2 * π * (n : ℝ) * x)) =
              if m = n then (1 / (2 * π ^ 2)) * ((1 : ℝ) / (m : ℝ) ^ 2) else 0 := by
            intro n hn
            have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
            rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin m n hm1 hn1]
            split_ifs with hmn
            · subst hmn; field_simp [Real.pi_ne_zero]
            · ring
          rw [sum_congr rfl hterm, sum_ite_eq, if_pos hm]
        exact hinner
      · intro n _
        exact (((𝒪.comp                   (continuous_const.mul continuous_id)).mul
          (𝒪.comp                   (continuous_const.mul continuous_id))).const_mul _).intervalIntegrable 0 1
    · intro m _
      exact (continuous_finsetSum _ fun n _ =>
        (((𝒪.comp                   (continuous_const.mul continuous_id)).mul
          (𝒪.comp                   (continuous_const.mul continuous_id))).const_mul _)).intervalIntegrable 0 1
  rw [hI1, hI2, hI3]
  have htail := tsum_inv_sq_tail_le N hN
  have hpi2 : (0 : ℝ) < 2 * π ^ 2 := by positivity
  have hstep : 1 / 12 - 2 * ((1 / (2 * π ^ 2)) * ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2) +
      (1 / (2 * π ^ 2)) * ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 =
      (1 / (2 * π ^ 2)) * (π ^ 2 / 6 - ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hstep]
  calc (1 / (2 * π ^ 2)) * (π ^ 2 / 6 - ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2)
      ≤ (1 / (2 * π ^ 2)) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 1 / (2 * π ^ 2 * (N : ℝ)) := by ring

private lemma sawtooth_l1_on_interval (M N : ℕ) (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..(M : ℝ), |psi x - trigApprox N x| ≤ (M : ℝ) / (π * 𝒜         N) := by
  have hint_unit : ∀ a : ℝ, IntervalIntegrable (fun x : ℝ => |psi x - trigApprox N x|) volume a (a + 1) := by
    intro a
    have hpsi_m : Measurable psi := measurable_fract.sub measurable_const
    have ht_c : Continuous (trigApprox N) := by
      unfold trigApprox
      refine continuous_neg.comp (continuous_finsetSum _ fun n _ => ?_)
      exact (𝒪.comp                   (continuous_const.mul continuous_id)).div_const _
    have hm : AEStronglyMeasurable (fun x : ℝ => |psi x - trigApprox N x|)
        (volume.restrict (𝓆        a (a + 1))) :=
      (hpsi_m.sub ht_c.measurable).abs.aestronglyMeasurable
    have hbdd : ∀ x : ℝ, ‖|psi x - trigApprox N x|‖ ≤ 1 + (N : ℝ) := by
      intro x
      rw [𝒵               , abs_abs]
      have h1 : |psi x| ≤ 1 := by
        unfold psi
        have hf0 := 𝓂                x
        have hf1 := 𝓃                x
        rw [abs_le]; constructor <;> linarith
      have h2 : |trigApprox N x| ≤ (N : ℝ) := by
        unfold trigApprox
        rw [abs_neg]
        calc |∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))|
            ≤ ∑ n ∈ Icc 1 N, |𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
              refine sum_le_sum fun n hn => ?_
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < π * n)]
              rw [div_le_one (by positivity : (0 : ℝ) < π * n)]
              exact (𝒴                   _).trans (by nlinarith [𝒯               ])
          _ = (N : ℝ) := by simp
      calc |psi x - trigApprox N x| ≤ |psi x| + |trigApprox N x| := abs_sub _ _
        _ ≤ 1 + (N : ℝ) := add_le_add h1 h2
    exact (intervalIntegrable_const (c := (1 + (N : ℝ)))).mono_fun' hm
      (𝓋                           hbdd)
  have hl1_unit : ∫ x in (0 : ℝ)..1, |psi x - trigApprox N x| ≤ 1 / (π * 𝒜         N) := by
    set c := ∫ x in (0 : ℝ)..1, |psi x - trigApprox N x|
    have hc0 : 0 ≤ c := intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _
    have hcs : c ^ 2 ≤ ∫ x in (0 : ℝ)..1, (psi x - trigApprox N x) ^ 2 := by
      have hsq_int : IntervalIntegrable (fun x : ℝ => (psi x - trigApprox N x) ^ 2) volume 0 1 := by
        have hcongr : (fun x : ℝ => (psi x - trigApprox N x) ^ 2) =ᵐ[volume.restrict (𝓆        0 1)]
            (fun x : ℝ => ((x - 1 / 2) - trigApprox N x) ^ 2) := by
          have hlt : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
          filter_upwards [ae_restrict_of_ae hlt, ae_restrict_mem measurableSet_uIoc] with x hx hmem
          rw [𝒶              zero_le_one] at hmem
          have hfr : 𝓪         x = x := 𝓵.mpr                 ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hx⟩
          simp [psi, hfr]
        have hc_cont : Continuous (fun x : ℝ => ((x - 1 / 2) - trigApprox N x) ^ 2) := by
          refine ((continuous_id.sub continuous_const).sub ?_).pow 2
          unfold trigApprox
          refine continuous_neg.comp (continuous_finsetSum _ fun n _ => ?_)
          exact (𝒪.comp                   (continuous_const.mul continuous_id)).div_const _
        exact (hc_cont.intervalIntegrable 0 1).congr_ae hcongr.symm
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (|psi x - trigApprox N x| - c) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
      have hexp : ∀ x : ℝ, (|psi x - trigApprox N x| - c) ^ 2 =
          (psi x - trigApprox N x) ^ 2 - 2 * c * |psi x - trigApprox N x| + c ^ 2 := by
        intro x; rw [sub_sq, sq_abs]; ring
      simp_rw [hexp] at hnn
      have hi1 := hint_unit 0
      simp only [zero_add] at hi1
      rw [intervalIntegral.integral_add (hsq_int.sub (hi1.const_mul (2 * c))) intervalIntegrable_const,
        intervalIntegral.integral_sub hsq_int (hi1.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
      simp only [sub_zero, smul_eq_mul, one_mul] at hnn
      linarith
    have hsq_le : c ^ 2 ≤ (1 / (π * 𝒜         N)) ^ 2 := by
      refine hcs.trans ((sawtooth_l2_on_unit N hN).trans ?_)
      rw [div_pow, one_pow, mul_pow, 𝒰            (𝒬               N)]
      have hpos : (0 : ℝ) < π ^ 2 * (N : ℝ) := by positivity
      exact div_le_div_of_nonneg_left zero_le_one hpos (by linarith)
    have hnn : 0 ≤ 1 / (π * 𝒜         N) := by positivity
    nlinarith
  have hper : ∀ m : ℕ, ∫ x in (0 : ℝ)..(m : ℝ), |psi x - trigApprox N x| =
      (m : ℝ) * ∫ x in (0 : ℝ)..1, |psi x - trigApprox N x| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hint_m : IntervalIntegrable (fun x : ℝ => |psi x - trigApprox N x|) volume 0 (m : ℝ) := by
        clear ih
        induction m with
        | zero => simp
        | succ k ihk =>
          push_cast
          exact ihk.trans (hint_unit (k : ℝ))
      push_cast
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m (hint_unit (m : ℝ)), ih]
      have hshift : ∫ x in (m : ℝ)..((m : ℝ) + 1), |psi x - trigApprox N x| =
          ∫ x in (0 : ℝ)..1, |psi x - trigApprox N x| := by
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun x : ℝ => |psi x - trigApprox N x|) (m : ℝ) (a := 0) (b := 1)
        simp only [add_zero] at hcomp
        rw [← hcomp]
        congr 1; ext x
        have hp : psi ((m : ℝ) + x) = psi x := by
          unfold psi
          rw [add_comm, show x + (m : ℝ) = x + ((m : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast]
        have ht : trigApprox N ((m : ℝ) + x) = trigApprox N x := by
          unfold trigApprox; congr 1
          refine sum_congr rfl fun n _ => ?_
          congr 1
          rw [show 2 * π * (n : ℝ) * ((m : ℝ) + x) = 2 * π * (n : ℝ) * x + ((n * m : ℕ) : ℝ) * (2 * π) by
            push_cast; ring]
          exact 𝓐                           _ (n * m)
        rw [hp, ht]
      rw [hshift]; ring
  rw [hper M]
  calc (M : ℝ) * ∫ x in (0 : ℝ)..1, |psi x - trigApprox N x|
      ≤ (M : ℝ) * (1 / (π * 𝒜         N)) := mul_le_mul_of_nonneg_left hl1_unit (𝒬               M)
    _ = (M : ℝ) / (π * 𝒜         N) := by ring

/-! ### Section 3c: First-derivative oscillatory integration by parts -/

private lemma ibp_oscillatory_cos {a b m Mg : ℝ} (hab : a ≤ b) (hm : 0 < m) (hMg : 0 ≤ Mg)
    {g g' φ φ' φ'' : ℝ → ℝ}
    (hg : ∀ x ∈ 𝒳        a b, HasDerivAt g (g' x) x)
    (hg_int : IntervalIntegrable g' volume a b)
    (hga : g a = 0) (hgb : g b = 0)
    (hg_bdd : ∀ x ∈ Set.Icc a b, |g x| ≤ Mg)
    (hφ : ∀ x ∈ 𝒳        a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ 𝒳        a b, HasDerivAt φ' (φ'' x) x)
    (hφ'_cont : ContinuousOn φ' (𝒳        a b))
    (hφ''_cont : ContinuousOn φ'' (𝒳        a b))
    (hφ'_ge : ∀ x ∈ Set.Icc a b, m ≤ φ' x)
    (hmono : (∀ x ∈ Set.Icc a b, 0 ≤ φ'' x) ∨ (∀ x ∈ Set.Icc a b, φ'' x ≤ 0)) :
    |∫ x in a..b, g x * 𝒥        (2 * π * φ x)| ≤
      (1 / (2 * π * m)) * (∫ x in a..b, |g' x|) + Mg / (2 * π * m) := by
  have hpi : (0 : ℝ) < π := 𝒾          
  have hφ'_pos : ∀ x ∈ 𝒳        a b, 0 < φ' x := by
    intro x hx; rw [𝒲              hab] at hx; exact lt_of_lt_of_le hm (hφ'_ge x hx)
  let H : ℝ → ℝ := fun x => g x / φ' x
  let H' : ℝ → ℝ := fun x => (g' x * φ' x - g x * φ'' x) / (φ' x) ^ 2
  have hH : ∀ x ∈ 𝒳        a b, HasDerivAt H (H' x) x := fun x hx =>
    (hg x hx).div (hφ' x hx) (hφ'_pos x hx).ne'
  let S : ℝ → ℝ := fun x => 𝒞        (2 * π * φ x) / (2 * π)
  let S' : ℝ → ℝ := fun x => φ' x * 𝒥        (2 * π * φ x)
  have hS : ∀ x ∈ 𝒳        a b, HasDerivAt S (S' x) x := by
    intro x hx
    have hd : HasDerivAt S (𝒥        (2 * π * φ x) * (2 * π * φ' x) / (2 * π)) x :=
      ((𝓘                   (2 * π * φ x)).comp x ((hφ x hx).const_mul (2 * π))).div_const (2 * π)
    exact hd.congr_deriv (by dsimp only [S']; field_simp [hpi.ne'])
  have hg_cont : ContinuousOn g (𝒳        a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (𝒳        a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hH'_int : IntervalIntegrable H' volume a b := by
    have h1 : IntervalIntegrable (fun x => g' x / φ' x) volume a b := by
      have hinv : ContinuousOn (fun x => (φ' x)⁻¹) (𝒳        a b) :=
        hφ'_cont.inv₀ fun x hx => (hφ'_pos x hx).ne'
      have := hg_int.mul_continuousOn hinv
      simpa [div_eq_mul_inv] using this
    have h2 : ContinuousOn (fun x => g x * φ'' x / (φ' x) ^ 2) (𝒳        a b) :=
      (hg_cont.mul hφ''_cont).div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_pos x hx).ne'
    have heq : ∀ x ∈ 𝒳        a b, H' x = g' x / φ' x - g x * φ'' x / (φ' x) ^ 2 := by
      intro x hx; have hp := (hφ'_pos x hx).ne'; dsimp only [H']; field_simp [hp]
    refine (h1.sub h2.intervalIntegrable).congr fun x hx => ?_
    exact (heq x (Set.uIoc_subset_uIcc hx)).symm
  have hS'_int : IntervalIntegrable S' volume a b :=
    (hφ'_cont.mul (𝒷.comp_continuousOn                   (continuousOn_const.mul hφ_cont))).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH hS hH'_int hS'_int
  have hrew : ∫ x in a..b, g x * 𝒥        (2 * π * φ x) = ∫ x in a..b, H x * S' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hp := (hφ'_pos x hx).ne'
    dsimp only [H, S']; field_simp [hp]
  rw [hrew, hibp]
  have hHa : H a = 0 := by simp [H, hga]
  have hHb : H b = 0 := by simp [H, hgb]
  rw [hHa, hHb, zero_mul, zero_mul, sub_zero, zero_sub, abs_neg]
  have hS_bdd : ∀ x : ℝ, |S x| ≤ 1 / (2 * π) := by
    intro x
    dsimp only [S]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact div_le_div_of_nonneg_right (𝒴                   _) (by positivity)
  have hint_abs : |∫ x in a..b, H' x * S x| ≤
      ∫ x in a..b, ((1 / (2 * π * m)) * |g' x| + (Mg / (2 * π)) * (|φ'' x| / (φ' x) ^ 2)) := by
    have h1_int : IntervalIntegrable (fun x => (1 / (2 * π * m)) * |g' x|) volume a b :=
      hg_int.abs.const_mul _
    have h2_int : IntervalIntegrable (fun x => (Mg / (2 * π)) * (|φ'' x| / (φ' x) ^ 2)) volume a b :=
      ((hφ''_cont.abs.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_pos x hx).ne').const_mul _).intervalIntegrable
    have hHS_int : IntervalIntegrable (fun x => H' x * S x) volume a b :=
      hH'_int.mul_continuousOn ((𝒪.comp_continuousOn                  
        (continuousOn_const.mul hφ_cont)).div_const (2 * π))
    calc |∫ x in a..b, H' x * S x|
        ≤ ∫ x in a..b, |H' x * S x| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, ((1 / (2 * π * m)) * |g' x| + (Mg / (2 * π)) * (|φ'' x| / (φ' x) ^ 2)) := by
          refine intervalIntegral.integral_mono_on hab hHS_int.abs (h1_int.add h2_int) fun x hx => ?_
          have hxm : m ≤ φ' x := hφ'_ge x hx
          have hxp : 0 < φ' x := lt_of_lt_of_le hm hxm
          rw [abs_mul]
          have hH'_le : |H' x| ≤ |g' x| / m + Mg * (|φ'' x| / (φ' x) ^ 2) := by
            have heq : H' x = g' x / φ' x - g x * φ'' x / (φ' x) ^ 2 := by
              dsimp only [H']; field_simp [hxp.ne']
            rw [heq]
            calc |g' x / φ' x - g x * φ'' x / (φ' x) ^ 2|
                ≤ |g' x / φ' x| + |g x * φ'' x / (φ' x) ^ 2| := abs_sub _ _
              _ = |g' x| / φ' x + |g x| * (|φ'' x| / (φ' x) ^ 2) := by
                  rw [abs_div, abs_of_pos hxp, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hxp), mul_div_assoc]
              _ ≤ |g' x| / m + Mg * (|φ'' x| / (φ' x) ^ 2) := by
                  refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hm hxm)
                    (mul_le_mul_of_nonneg_right (hg_bdd x hx) (by positivity))
          calc |H' x| * |S x|
              ≤ (|g' x| / m + Mg * (|φ'' x| / (φ' x) ^ 2)) * (1 / (2 * π)) :=
                mul_le_mul hH'_le (hS_bdd x) (abs_nonneg _) (by positivity)
            _ = (1 / (2 * π * m)) * |g' x| + (Mg / (2 * π)) * (|φ'' x| / (φ' x) ^ 2) := by ring
  have h1_int : IntervalIntegrable (fun x => (1 / (2 * π * m)) * |g' x|) volume a b :=
    hg_int.abs.const_mul _
  have h2_int : IntervalIntegrable (fun x => (Mg / (2 * π)) * (|φ'' x| / (φ' x) ^ 2)) volume a b :=
    ((hφ''_cont.abs.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_pos x hx).ne').const_mul _).intervalIntegrable
  rw [intervalIntegral.integral_add h1_int h2_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_abs
  have hphi2_int : ∫ x in a..b, |φ'' x| / (φ' x) ^ 2 ≤ 1 / m := by
    have hderiv_inv : ∀ x ∈ 𝒳        a b,
        HasDerivAt (fun t => -(φ' t)⁻¹) (φ'' x / (φ' x) ^ 2) x := by
      intro x hx
      exact ((hφ' x hx).inv (hφ'_pos x hx).ne').neg.congr_deriv (by ring)
    have hint_raw : IntervalIntegrable (fun x => φ'' x / (φ' x) ^ 2) volume a b :=
      (hφ''_cont.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_pos x hx).ne').intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hint_raw
    have ha_ge : m ≤ φ' a := hφ'_ge a ⟨le_rfl, hab⟩
    have hb_ge : m ≤ φ' b := hφ'_ge b ⟨hab, le_rfl⟩
    rcases hmono with hpos | hneg
    · have hcongr : ∫ x in a..b, |φ'' x| / (φ' x) ^ 2 = ∫ x in a..b, φ'' x / (φ' x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [𝒲              hab] at hx
        rw [abs_of_nonneg (hpos x hx)]
      rw [hcongr, hftc]
      have hinv_a : (φ' a)⁻¹ ≤ 1 / m := by rw [one_div]; exact inv_anti₀ hm ha_ge
      have hinv_b : 0 ≤ (φ' b)⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hm hb_ge).le
      linarith
    · have hcongr : ∫ x in a..b, |φ'' x| / (φ' x) ^ 2 = -(∫ x in a..b, φ'' x / (φ' x) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [𝒲              hab] at hx
        rw [abs_of_nonpos (hneg x hx), neg_div]
      rw [hcongr, hftc]
      have hinv_b : (φ' b)⁻¹ ≤ 1 / m := by rw [one_div]; exact inv_anti₀ hm hb_ge
      have hinv_a : 0 ≤ (φ' a)⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hm ha_ge).le
      linarith
  calc |∫ x in a..b, H' x * S x|
      ≤ (1 / (2 * π * m)) * (∫ x in a..b, |g' x|) + (Mg / (2 * π)) * (∫ x in a..b, |φ'' x| / (φ' x) ^ 2) := hint_abs
    _ ≤ (1 / (2 * π * m)) * (∫ x in a..b, |g' x|) + (Mg / (2 * π)) * (1 / m) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hphi2_int (div_nonneg hMg (by linarith [hpi] : (0 : ℝ) ≤ 2 * π)))
    _ = (1 / (2 * π * m)) * (∫ x in a..b, |g' x|) + Mg / (2 * π * m) := by ring

/-! ### Section 4: Smooth volume term bound -/

private lemma volume_term_bound (q : ℕ) (hq : 1 ≤ q) (U : ℕ) (hU : 1 ≤ U) :
    |∫ u in (U : ℝ)..(2 * (U : ℝ)), u ^ (q + 1) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤
      ((q + 1 : ℝ) * q * 2 ^ (q - 1) + 4 * (q + 1 : ℝ) * 2 ^ q + 4 * 2 ^ (q + 1)) * (U : ℝ) ^ q := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hUle : (U : ℝ) ≤ 2 * (U : ℝ) := by linarith
  let P : ℝ → ℝ := fun u => u ^ (q + 1) * phi (u / (U : ℝ))
  let P' : ℝ → ℝ := fun u =>
    ((q + 1 : ℝ) * u ^ q) * phi (u / (U : ℝ)) + u ^ (q + 1) * (phi' (u / (U : ℝ)) / (U : ℝ))
  let P'' : ℝ → ℝ := fun u =>
    ((q + 1 : ℝ) * (q : ℝ) * u ^ (q - 1)) * phi (u / (U : ℝ)) +
    2 * ((q + 1 : ℝ) * u ^ q) * (phi' (u / (U : ℝ)) / (U : ℝ)) +
    u ^ (q + 1) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)
  have hP : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)), HasDerivAt P (P' u) u := by
    intro u _
    have d1 : HasDerivAt (fun t : ℝ => t ^ (q + 1)) ((q + 1 : ℝ) * u ^ q) u :=
      (hasDerivAt_pow (q + 1) u).congr_deriv (by push_cast; simp)
    exact d1.mul (hasDerivAt_phi_div (U : ℝ) u)
  have hP' : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)), HasDerivAt P' (P'' u) u := by
    intro u _
    have d1 : HasDerivAt (fun t : ℝ => (q + 1 : ℝ) * t ^ q) ((q + 1 : ℝ) * (q : ℝ) * u ^ (q - 1)) u :=
      ((hasDerivAt_pow q u).const_mul (q + 1 : ℝ)).congr_deriv (by ring)
    have d3 : HasDerivAt (fun t : ℝ => t ^ (q + 1)) ((q + 1 : ℝ) * u ^ q) u :=
      (hasDerivAt_pow (q + 1) u).congr_deriv (by push_cast; simp)
    exact ((d1.mul (hasDerivAt_phi_div (U : ℝ) u)).add (d3.mul (hasDerivAt_phi'_div (U : ℝ) u))).congr_deriv
      (by dsimp only [P'']; ring)
  have hP'_cont : Continuous P' := by
    unfold P' phi phi'; fun_prop
  have hP''_cont : Continuous P'' := by
    unfold P'' phi phi' phi''; fun_prop
  -- First IBP
  have hs1 : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)),
      HasDerivAt (fun t : ℝ => -𝒥        (2 * π * t) / (2 * π)) (𝒞        (2 * π * u)) u := by
    intro u _
    exact ((hasDerivAt_cos_mul_const (2 * π) u).neg.div_const (2 * π)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hP hs1
    (hP'_cont.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => 𝒞        (2 * π * t)).intervalIntegrable _ _)
  have hPU : P (U : ℝ) = 0 := by simp [P, div_self hUpos.ne', phi_one]
  have hP2U : P (2 * (U : ℝ)) = 0 := by
    simp [P, mul_div_cancel_right₀ (2 : ℝ) hUpos.ne', phi_two]
  rw [hPU, hP2U, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  -- Second IBP
  have hs2 : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)),
      HasDerivAt (fun t : ℝ => -𝒞        (2 * π * t) / (2 * π) ^ 2)
        (-𝒥        (2 * π * u) / (2 * π)) u := by
    intro u _
    exact ((hasDerivAt_sin_mul_const (2 * π) u).neg.div_const ((2 * π) ^ 2)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hP' hs2
    (hP''_cont.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => -𝒥        (2 * π * t) / (2 * π)).intervalIntegrable _ _)
  have hP'U : P' (U : ℝ) = 0 := by simp [P', div_self hUpos.ne', phi_one, phi'_one]
  have hP'2U : P' (2 * (U : ℝ)) = 0 := by
    simp [P', mul_div_cancel_right₀ (2 : ℝ) hUpos.ne', phi_two, phi'_two]
  rw [hP'U, hP'2U, zero_mul, zero_mul, sub_zero, zero_sub] at hibp2
  have hEq : ∫ u in (U : ℝ)..(2 * (U : ℝ)), P u * 𝒞        (2 * π * u) =
      ∫ u in (U : ℝ)..(2 * (U : ℝ)), P'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2) := by
    rw [hibp1, hibp2, neg_neg]
  change |∫ u in (U : ℝ)..(2 * (U : ℝ)), P u * 𝒞        (2 * π * u)| ≤ _
  rw [hEq]
  set M := ((q + 1 : ℝ) * q * 2 ^ (q - 1) + 4 * (q + 1 : ℝ) * 2 ^ q + 4 * 2 ^ (q + 1)) * (U : ℝ) ^ (q - 1)
  have hbd : ∀ u ∈ Set.Icc (U : ℝ) (2 * (U : ℝ)),
      |P'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2)| ≤ M := by
    intro u hu
    have h1 : 1 ≤ u / (U : ℝ) := (one_le_div hUpos).mpr hu.1
    have h2 : u / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu.2
    have hu0 : 0 ≤ u := hUpos.le.trans hu.1
    have hsin : |-𝒞        (2 * π * u) / (2 * π) ^ 2| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ 2)]
      exact (div_le_one (by positivity)).mpr ((𝒴                   _).trans (by nlinarith [𝒯               ]))
    have hP''_le : |P'' u| ≤ M := by
      dsimp only [P'', M]
      have t1 : |((q + 1 : ℝ) * (q : ℝ) * u ^ (q - 1)) * phi (u / (U : ℝ))| ≤
          (q + 1 : ℝ) * q * 2 ^ (q - 1) * (U : ℝ) ^ (q - 1) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (phi_nonneg _)]
        have hp : u ^ (q - 1) ≤ (2 * (U : ℝ)) ^ (q - 1) := pow_le_pow_left₀ hu0 hu.2 _
        rw [mul_pow] at hp
        calc (q + 1 : ℝ) * q * u ^ (q - 1) * phi (u / (U : ℝ))
            ≤ (q + 1 : ℝ) * q * (2 ^ (q - 1) * (U : ℝ) ^ (q - 1)) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) (phi_le_one h1 h2) (phi_nonneg _) (by positivity)
          _ = (q + 1 : ℝ) * q * 2 ^ (q - 1) * (U : ℝ) ^ (q - 1) := by ring
      have t2 : |2 * ((q + 1 : ℝ) * u ^ q) * (phi' (u / (U : ℝ)) / (U : ℝ))| ≤
          4 * (q + 1 : ℝ) * 2 ^ q * (U : ℝ) ^ (q - 1) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos hUpos]
        have hp : u ^ q ≤ 2 ^ q * (U : ℝ) ^ q := by rw [← mul_pow]; exact pow_le_pow_left₀ hu0 hu.2 _
        have hdiv : (U : ℝ) ^ q / (U : ℝ) ≤ (U : ℝ) ^ (q - 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [pow_succ, mul_div_cancel_right₀ _ hUpos.ne']
        calc 2 * ((q + 1 : ℝ) * u ^ q) * (|phi' (u / (U : ℝ))| / (U : ℝ))
            ≤ 2 * ((q + 1 : ℝ) * (2 ^ q * (U : ℝ) ^ q)) * (2 / (U : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by norm_num))
                (div_le_div_of_nonneg_right (abs_phi'_le_two h1 h2) hUpos.le) (by positivity) (by positivity)
          _ = 4 * (q + 1 : ℝ) * 2 ^ q * ((U : ℝ) ^ q / (U : ℝ)) := by ring
          _ ≤ 4 * (q + 1 : ℝ) * 2 ^ q * (U : ℝ) ^ (q - 1) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
      have t3 : |u ^ (q + 1) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)| ≤
          4 * 2 ^ (q + 1) * (U : ℝ) ^ (q - 1) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos (sq_pos_of_pos hUpos)]
        have hp : u ^ (q + 1) ≤ 2 ^ (q + 1) * (U : ℝ) ^ (q + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hu0 hu.2 _
        have hdiv : (U : ℝ) ^ (q + 1) / (U : ℝ) ^ 2 ≤ (U : ℝ) ^ (q - 1) := by
          cases q with
          | zero => omega
          | succ q' =>
            rw [show q' + 1 + 1 = q' + 2 by omega, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 2 hUpos.ne')]
            simp
        calc u ^ (q + 1) * (|phi'' (u / (U : ℝ))| / (U : ℝ) ^ 2)
            ≤ (2 ^ (q + 1) * (U : ℝ) ^ (q + 1)) * (4 / (U : ℝ) ^ 2) :=
              mul_le_mul hp (div_le_div_of_nonneg_right (abs_phi''_le_four h1 h2) (sq_nonneg _))
                (by positivity) (by positivity)
          _ = 4 * 2 ^ (q + 1) * ((U : ℝ) ^ (q + 1) / (U : ℝ) ^ 2) := by ring
          _ ≤ 4 * 2 ^ (q + 1) * (U : ℝ) ^ (q - 1) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
      calc |P'' u|
          ≤ |(q + 1 : ℝ) * (q : ℝ) * u ^ (q - 1) * phi (u / (U : ℝ)) +
              2 * ((q + 1 : ℝ) * u ^ q) * (phi' (u / (U : ℝ)) / (U : ℝ))| +
            |u ^ (q + 1) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)| := abs_add_le _ _
        _ ≤ |(q + 1 : ℝ) * (q : ℝ) * u ^ (q - 1) * phi (u / (U : ℝ))| +
            |2 * ((q + 1 : ℝ) * u ^ q) * (phi' (u / (U : ℝ)) / (U : ℝ))| +
            |u ^ (q + 1) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (q + 1 : ℝ) * (q : ℝ) * 2 ^ (q - 1) * (U : ℝ) ^ (q - 1) +
            4 * (q + 1 : ℝ) * 2 ^ q * (U : ℝ) ^ (q - 1) +
            4 * 2 ^ (q + 1) * (U : ℝ) ^ (q - 1) := add_le_add (add_le_add t1 t2) t3
        _ = M := by dsimp only [M]; ring
    rw [abs_mul]
    exact (mul_le_mul hP''_le hsin (abs_nonneg _) (by positivity)).trans (by linarith)
  have hint_fn : IntervalIntegrable (fun u => P'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2))
      volume (U : ℝ) (2 * (U : ℝ)) :=
    (hP''_cont.mul ((𝒪.comp                   (continuous_const.mul continuous_id)).neg.div_const _)).intervalIntegrable _ _
  calc |∫ u in (U : ℝ)..(2 * (U : ℝ)), P'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2)|
      ≤ ∫ u in (U : ℝ)..(2 * (U : ℝ)), |P'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs hUle
    _ ≤ ∫ _u in (U : ℝ)..(2 * (U : ℝ)), M :=
        intervalIntegral.integral_mono_on hUle hint_fn.abs intervalIntegrable_const hbd
    _ = M * (U : ℝ) := by simp [intervalIntegral.integral_const]; ring
    _ ≤ ((q + 1 : ℝ) * q * 2 ^ (q - 1) + 4 * (q + 1 : ℝ) * 2 ^ q + 4 * 2 ^ (q + 1)) * (U : ℝ) ^ q := by
        dsimp only [M]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        cases q with
        | zero => omega
        | succ q' => simp [pow_succ]

/-! ### Section 5: Continuous lattice-sum terms (`k < U` and `U ≤ k < 2 * U`) -/

/-- Helper: integration by parts on `[0, L]` when `f` is continuous on `[0, L]`, differentiable
on `(0, L]` with integrable derivative `f'` on `[0, L]`, and `g` is `C¹` on `[0, L]`. -/
private lemma ibp_right_open {L : ℝ} (hL : 0 < L) {f f' g g' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 L))
    (hf_deriv : ∀ v ∈ Set.Ioc 0 L, HasDerivAt f (f' v) v)
    (hf'_int : IntervalIntegrable f' volume 0 L)
    (hg_deriv : ∀ v ∈ Set.Icc 0 L, HasDerivAt g (g' v) v)
    (hg'_cont : ContinuousOn g' (Set.Icc 0 L))
    (hg_cont : ContinuousOn g (Set.Icc 0 L)) :
    ∫ v in (0 : ℝ)..L, f v * g' v = f L * g L - f 0 * g 0 - ∫ v in (0 : ℝ)..L, f' v * g v := by
  have h1 : ∀ ε ∈ Set.Ioo (0 : ℝ) L,
      ∫ v in ε..L, f v * g' v = f L * g L - f ε * g ε - ∫ v in ε..L, f' v * g v := by
    intro ε hε
    have hf_sub : ∀ v ∈ 𝒳        ε L, HasDerivAt f (f' v) v := by
      intro v hv
      rw [𝒲              hε.2.le] at hv
      exact hf_deriv v ⟨lt_of_lt_of_le hε.1 hv.1, hv.2⟩
    have hg_sub : ∀ v ∈ 𝒳        ε L, HasDerivAt g (g' v) v := by
      intro v hv
      rw [𝒲              hε.2.le] at hv
      exact hg_deriv v ⟨hε.1.le.trans hv.1, hv.2⟩
    have hf'_sub : IntervalIntegrable f' volume ε L :=
      hf'_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [𝒲              hL.le]; exact ⟨hε.1.le, hε.2.le⟩) Set.right_mem_uIcc)
    have hg'_sub : IntervalIntegrable g' volume ε L :=
      (hg'_cont.mono (by rw [𝒲              hε.2.le]; exact Set.Icc_subset_Icc_left hε.1.le)).intervalIntegrable
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_sub hg_sub hf'_sub hg'_sub
  have hfg'_int : IntervalIntegrable (fun v => f v * g' v) volume 0 L :=
    (hf_cont.mul hg'_cont).intervalIntegrable_of_Icc hL.le
  have hf'g_int : IntervalIntegrable (fun v => f' v * g v) volume 0 L :=
    hf'_int.mul_continuousOn (by rw [𝒲              hL.le]; exact hg_cont)
  have ht1 : 𝓁              (fun ε : ℝ => ∫ v in ε..L, f v * g' v)
      (nhdsWithin 0 (Set.Ioo 0 L)) (nhds (∫ v in (0 : ℝ)..L, f v * g' v)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hfg'_int (a := L)
      (by rw [𝒲              hL.le]; exact ⟨hL.le, le_rfl⟩)
    have hc' : ContinuousOn (fun ε => ∫ v in ε..L, f v * g' v) (𝒳        0 L) := by
      have : (fun ε => ∫ v in ε..L, f v * g' v) = fun ε => -(∫ v in L..ε, f v * g' v) := by
        ext ε; exact intervalIntegral.integral_symm L ε
      rw [this]
      exact hc.neg
    have hmem : (0 : ℝ) ∈ 𝒳        0 L := by rw [𝒲              hL.le]; exact ⟨le_rfl, hL.le⟩
    exact (hc' 0 hmem).mono_left (nhdsWithin_mono 0 (by
      rw [𝒲              hL.le]; exact 𝓓                      ))
  have ht2 : 𝓁              (fun ε : ℝ => f L * g L - f ε * g ε - ∫ v in ε..L, f' v * g v)
      (nhdsWithin 0 (Set.Ioo 0 L))
      (nhds (f L * g L - f 0 * g 0 - ∫ v in (0 : ℝ)..L, f' v * g v)) := by
    have hfe : 𝓁              (fun ε => f ε * g ε) (nhdsWithin 0 (Set.Ioo 0 L)) (nhds (f 0 * g 0)) := by
      have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
      exact ((hf_cont 0 h0).mul (hg_cont 0 h0)).mono_left (nhdsWithin_mono 0 𝓓                      )
    have hie : 𝓁              (fun ε => ∫ v in ε..L, f' v * g v)
        (nhdsWithin 0 (Set.Ioo 0 L)) (nhds (∫ v in (0 : ℝ)..L, f' v * g v)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval' hf'g_int (a := L)
        (by rw [𝒲              hL.le]; exact ⟨hL.le, le_rfl⟩)
      have hc' : ContinuousOn (fun ε => ∫ v in ε..L, f' v * g v) (𝒳        0 L) := by
        have : (fun ε => ∫ v in ε..L, f' v * g v) = fun ε => -(∫ v in L..ε, f' v * g v) := by
          ext ε; exact intervalIntegral.integral_symm L ε
        rw [this]; exact hc.neg
      have hmem : (0 : ℝ) ∈ 𝒳        0 L := by rw [𝒲              hL.le]; exact ⟨le_rfl, hL.le⟩
      exact (hc' 0 hmem).mono_left (nhdsWithin_mono 0 (by
        rw [𝒲              hL.le]; exact 𝓓                      ))
    exact (tendsto_const_nhds.sub hfe).sub hie
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 L)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩)
  exact tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall h1)) ht2

/-- For `k < U`, the continuous term is `O(1)` (bounded by `26`). -/
private lemma cont_term_small_k {U k : ℕ} (hU : 1 ≤ U) (hk : k < U) :
    |∫ u in (U : ℝ)..(2 * (U : ℝ)), 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤ 26 := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hUle : (U : ℝ) ≤ 2 * (U : ℝ) := by linarith
  have hklt : (k : ℝ) < (U : ℝ) := by exact_mod_cast hk
  have hpos_sq : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)), 0 < u ^ 2 - (k : ℝ) ^ 2 := by
    intro u hu; rw [𝒲              hUle] at hu
    nlinarith [hu.1, hklt, 𝒬               (α := ℝ) k]
  let F : ℝ → ℝ := fun u => 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * phi (u / (U : ℝ))
  let F' : ℝ → ℝ := fun u =>
    (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * phi (u / (U : ℝ)) +
    𝒜         (u ^ 2 - (k : ℝ) ^ 2) * (phi' (u / (U : ℝ)) / (U : ℝ))
  let F'' : ℝ → ℝ := fun u =>
    (-(k : ℝ) ^ 2 / (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3) * phi (u / (U : ℝ)) +
    2 * (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi' (u / (U : ℝ)) / (U : ℝ)) +
    𝒜         (u ^ 2 - (k : ℝ) ^ 2) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)
  have hsq_deriv : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)),
      HasDerivAt (fun t : ℝ => 𝒜         (t ^ 2 - (k : ℝ) ^ 2))
        (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) u := by
    intro u hu
    have hp := hpos_sq u hu
    have d1 : HasDerivAt (fun t : ℝ => t ^ 2 - (k : ℝ) ^ 2) (2 * u) u :=
      ((hasDerivAt_pow 2 u).sub_const ((k : ℝ) ^ 2)).congr_deriv (by norm_num)
    exact (d1.sqrt hp.ne').congr_deriv (by field_simp [(𝒢.mpr             hp).ne'])
  have hF : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)), HasDerivAt F (F' u) u := fun u hu =>
    (hsq_deriv u hu).mul (hasDerivAt_phi_div (U : ℝ) u)
  have hF' : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)), HasDerivAt F' (F'' u) u := by
    intro u hu
    have hp := hpos_sq u hu
    have hsp : 0 < 𝒜         (u ^ 2 - (k : ℝ) ^ 2) := 𝒢.mpr             hp
    have d1 : HasDerivAt (fun t : ℝ => t / 𝒜         (t ^ 2 - (k : ℝ) ^ 2))
        (-(k : ℝ) ^ 2 / (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3) u := by
      refine ((hasDerivAt_id u).div (hsq_deriv u hu) hsp.ne').congr_deriv ?_
      have hsq2 : 𝒜         (u ^ 2 - (k : ℝ) ^ 2) ^ 2 = u ^ 2 - (k : ℝ) ^ 2 := 𝒰            hp.le
      dsimp only [id_eq]
      field_simp [hsp.ne']
      nlinarith [hsq2]
    exact ((d1.mul (hasDerivAt_phi_div (U : ℝ) u)).add
      ((hsq_deriv u hu).mul (hasDerivAt_phi'_div (U : ℝ) u))).congr_deriv (by dsimp only [F'']; ring)
  have hsq_cont : ContinuousOn (fun u : ℝ => 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) (𝒳        (U : ℝ) (2 * (U : ℝ))) :=
    (𝒦.comp                    ((continuous_id.pow 2).sub continuous_const)).continuousOn
  have hF'_cont : ContinuousOn F' (𝒳        (U : ℝ) (2 * (U : ℝ))) := by
    refine ((continuousOn_id.div hsq_cont fun u hu => (𝒢.mpr             (hpos_sq u hu)).ne').mul ?_).add
      (hsq_cont.mul ?_)
    · unfold phi; fun_prop
    · unfold phi'; fun_prop
  have hF''_cont : ContinuousOn F'' (𝒳        (U : ℝ) (2 * (U : ℝ))) := by
    refine (((continuousOn_const.div (hsq_cont.pow 3) fun u hu =>
        pow_ne_zero 3 (𝒢.mpr             (hpos_sq u hu)).ne').mul (by unfold phi; fun_prop)).add
      ((continuousOn_const.mul (continuousOn_id.div hsq_cont fun u hu =>
        (𝒢.mpr             (hpos_sq u hu)).ne')).mul (by unfold phi'; fun_prop))).add
      (hsq_cont.mul (by unfold phi''; fun_prop))
  have hs1 : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)),
      HasDerivAt (fun t : ℝ => -𝒥        (2 * π * t) / (2 * π)) (𝒞        (2 * π * u)) u := by
    intro u _
    exact ((hasDerivAt_cos_mul_const (2 * π) u).neg.div_const (2 * π)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hs2 : ∀ u ∈ 𝒳        (U : ℝ) (2 * (U : ℝ)),
      HasDerivAt (fun t : ℝ => -𝒞        (2 * π * t) / (2 * π) ^ 2)
        (-𝒥        (2 * π * u) / (2 * π)) u := by
    intro u _
    exact ((hasDerivAt_sin_mul_const (2 * π) u).neg.div_const ((2 * π) ^ 2)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hs1 hF'_cont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ => 𝒞        (2 * π * t)).intervalIntegrable _ _)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF' hs2 hF''_cont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ => -𝒥        (2 * π * t) / (2 * π)).intervalIntegrable _ _)
  have hFU : F (U : ℝ) = 0 := by simp [F, div_self hUpos.ne', phi_one]
  have hF2U : F (2 * (U : ℝ)) = 0 := by simp [F, mul_div_cancel_right₀ (2 : ℝ) hUpos.ne', phi_two]
  have hF'U : F' (U : ℝ) = 0 := by simp [F', div_self hUpos.ne', phi_one, phi'_one]
  have hF'2U : F' (2 * (U : ℝ)) = 0 := by simp [F', mul_div_cancel_right₀ (2 : ℝ) hUpos.ne', phi_two, phi'_two]
  rw [hFU, hF2U, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  rw [hF'U, hF'2U, zero_mul, zero_mul, sub_zero, zero_sub] at hibp2
  change |∫ u in (U : ℝ)..(2 * (U : ℝ)), F u * 𝒞        (2 * π * u)| ≤ 26
  rw [hibp1, hibp2, neg_neg]
  have hbd : ∀ u ∈ Set.Icc (U : ℝ) (2 * (U : ℝ)),
      |F'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2)| ≤ 26 / (U : ℝ) := by
    intro u hu
    have h1 : 1 ≤ u / (U : ℝ) := (one_le_div hUpos).mpr hu.1
    have h2 : u / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu.2
    have hsin : |-𝒞        (2 * π * u) / (2 * π) ^ 2| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ 2)]
      exact (div_le_one (by positivity)).mpr ((𝒴                   _).trans (by nlinarith [𝒯               ]))
    have huk : 0 < u - (k : ℝ) := by linarith [hu.1, hklt]
    have hupk : (U : ℝ) ≤ u + (k : ℝ) := by linarith [hu.1, 𝒬               (α := ℝ) k]
    have hsq_ge : 𝒜         ((U : ℝ) * (u - (k : ℝ))) ≤ 𝒜         (u ^ 2 - (k : ℝ) ^ 2) := by
      apply 𝒱                
      have : u ^ 2 - (k : ℝ) ^ 2 = (u + (k : ℝ)) * (u - (k : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hupk huk.le
    have hsq_pos : 0 < 𝒜         (u ^ 2 - (k : ℝ) ^ 2) :=
      𝒢.mpr             (by nlinarith [hu.1, hklt, 𝒬               (α := ℝ) k])
    have hsq_le : 𝒜         (u ^ 2 - (k : ℝ) ^ 2) ≤ 2 * (U : ℝ) := by
      rw [𝒻               ]; constructor <;> nlinarith [hu.2, sq_nonneg (k : ℝ)]
    have hsub_le : u - (U : ℝ) ≤ u - (k : ℝ) := by linarith
    have huk_le : u - (k : ℝ) ≤ 2 * (U : ℝ) := by linarith [hu.2, 𝒬               (α := ℝ) k]
    have hrt_le : 𝒜         (u - (k : ℝ)) ≤ 2 * 𝒜         (U : ℝ) := by
      have h4 : (2 : ℝ) * 𝒜         (U : ℝ) = 𝒜         (4 * (U : ℝ)) := by
        rw [𝒿             (by norm_num : (0 : ℝ) ≤ 4), show 𝒜         4 = 2 by norm_num]
      rw [h4]; exact 𝒱                 (by linarith)
    have hphi_le : phi (u / (U : ℝ)) ≤ (u - (k : ℝ)) ^ 2 / (U : ℝ) ^ 2 := by
      have h := phi_le_sub_one_sq h1 h2
      have heq : (u / (U : ℝ) - 1) ^ 2 = (u - (U : ℝ)) ^ 2 / (U : ℝ) ^ 2 := by
        field_simp [hUpos.ne']
      rw [heq] at h
      exact h.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [hu.1]) hsub_le 2) (sq_nonneg _))
    have t1 : |(-(k : ℝ) ^ 2 / (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3) * phi (u / (U : ℝ))| ≤ 2 / (U : ℝ) := by
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hsq_pos 3),
        abs_of_nonneg (phi_nonneg _)]
      have hden : (𝒜         ((U : ℝ) * (u - (k : ℝ)))) ^ 3 ≤ (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (𝒩                _) hsq_ge 3
      have hden_pos : 0 < (𝒜         ((U : ℝ) * (u - (k : ℝ)))) ^ 3 :=
        pow_pos (𝒢.mpr             (mul_pos hUpos huk)) 3
      have hk2 : (k : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (𝒬               _) hklt.le 2
      have hden_eq : (𝒜         ((U : ℝ) * (u - (k : ℝ)))) ^ 3 =
          ((U : ℝ) * 𝒜         (U : ℝ)) * ((u - (k : ℝ)) * 𝒜         (u - (k : ℝ))) := by
        rw [𝒿             hUpos.le, mul_pow]
        have h1' : (𝒜         (U : ℝ)) ^ 3 = (U : ℝ) * 𝒜         (U : ℝ) := by
          rw [pow_succ, 𝒰            hUpos.le]
        have h2' : (𝒜         (u - (k : ℝ))) ^ 3 = (u - (k : ℝ)) * 𝒜         (u - (k : ℝ)) := by
          rw [pow_succ, 𝒰            huk.le]
        rw [h1', h2']
      calc (k : ℝ) ^ 2 / (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3 * phi (u / (U : ℝ))
          ≤ (U : ℝ) ^ 2 / (𝒜         ((U : ℝ) * (u - (k : ℝ)))) ^ 3 * ((u - (k : ℝ)) ^ 2 / (U : ℝ) ^ 2) :=
            mul_le_mul (div_le_div₀ (sq_nonneg _) hk2 hden_pos hden) hphi_le (phi_nonneg _) (by positivity)
        _ = 𝒜         (u - (k : ℝ)) / ((U : ℝ) * 𝒜         (U : ℝ)) := by
            rw [hden_eq]
            set sU := 𝒜         (U : ℝ)
            set sD := 𝒜         (u - (k : ℝ))
            have hsu : sU ≠ 0 := (𝒢.mpr             hUpos).ne'
            have hsuk : sD ≠ 0 := (𝒢.mpr             huk).ne'
            have hsqD : sD ^ 2 = u - (k : ℝ) := 𝒰            huk.le
            clear hF hF' hF'_cont hF''_cont hibp1 hibp2 hsq_deriv hsq_cont hs1 hs2
            rw [← hsqD]
            field_simp [hUpos.ne', hsu, hsuk]
        _ ≤ (2 * 𝒜         (U : ℝ)) / ((U : ℝ) * 𝒜         (U : ℝ)) :=
            div_le_div_of_nonneg_right hrt_le (by positivity)
        _ = 2 / (U : ℝ) := by
            have hsu : 𝒜         (U : ℝ) ≠ 0 := (𝒢.mpr             hUpos).ne'
            exact mul_div_mul_right 2 (U : ℝ) hsu
    have t2 : |2 * (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi' (u / (U : ℝ)) / (U : ℝ))| ≤ 16 / (U : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_div, abs_of_nonneg (hUpos.le.trans hu.1), abs_of_pos hsq_pos,
        abs_div, abs_of_pos hUpos]
      have hphi'_le : |phi' (u / (U : ℝ))| ≤ 2 * (u - (k : ℝ)) / (U : ℝ) := by
        have h := abs_phi'_le_two_mul h1 h2
        have heq : 2 * (u / (U : ℝ) - 1) = 2 * (u - (U : ℝ)) / (U : ℝ) := by field_simp [hUpos.ne']
        rw [heq] at h
        exact h.trans (div_le_div_of_nonneg_right (by linarith) hUpos.le)
      have hden_pos : 0 < 𝒜         ((U : ℝ) * (u - (k : ℝ))) := 𝒢.mpr             (mul_pos hUpos huk)
      calc 2 * (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (|phi' (u / (U : ℝ))| / (U : ℝ))
          ≤ 2 * ((2 * (U : ℝ)) / 𝒜         ((U : ℝ) * (u - (k : ℝ)))) * ((2 * (u - (k : ℝ)) / (U : ℝ)) / (U : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith) hu.2 hden_pos hsq_ge) (by norm_num))
              (div_le_div_of_nonneg_right hphi'_le hUpos.le) (by positivity) (by positivity)
        _ = 8 * 𝒜         (u - (k : ℝ)) / ((U : ℝ) * 𝒜         (U : ℝ)) := by
            rw [𝒿             hUpos.le]
            set sU := 𝒜         (U : ℝ)
            set sD := 𝒜         (u - (k : ℝ))
            have hsu : sU ≠ 0 := (𝒢.mpr             hUpos).ne'
            have hsuk : sD ≠ 0 := (𝒢.mpr             huk).ne'
            have hsqD : sD ^ 2 = u - (k : ℝ) := 𝒰            huk.le
            clear hF hF' hF'_cont hF''_cont hibp1 hibp2 hsq_deriv hsq_cont hs1 hs2
            rw [← hsqD]
            field_simp [hUpos.ne', hsu, hsuk]; ring
        _ ≤ 8 * (2 * 𝒜         (U : ℝ)) / ((U : ℝ) * 𝒜         (U : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 16 / (U : ℝ) := by
            have hsu : 𝒜         (U : ℝ) ≠ 0 := (𝒢.mpr             hUpos).ne'
            rw [show 8 * (2 * 𝒜         (U : ℝ)) = 16 * 𝒜         (U : ℝ) by ring]
            exact mul_div_mul_right 16 (U : ℝ) hsu
    have t3 : |𝒜         (u ^ 2 - (k : ℝ) ^ 2) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)| ≤ 8 / (U : ℝ) := by
      rw [abs_mul, abs_of_pos hsq_pos, abs_div, abs_of_pos (sq_pos_of_pos hUpos)]
      calc 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * (|phi'' (u / (U : ℝ))| / (U : ℝ) ^ 2)
          ≤ (2 * (U : ℝ)) * (4 / (U : ℝ) ^ 2) :=
            mul_le_mul hsq_le (div_le_div_of_nonneg_right (abs_phi''_le_four h1 h2) (sq_nonneg _))
              (by positivity) (by positivity)
        _ = 8 / (U : ℝ) := by field_simp [hUpos.ne']; ring
    have hF''_le : |F'' u| ≤ 26 / (U : ℝ) := by
      calc |F'' u|
          ≤ |-(k : ℝ) ^ 2 / (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3 * phi (u / (U : ℝ)) +
              2 * (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi' (u / (U : ℝ)) / (U : ℝ))| +
            |𝒜         (u ^ 2 - (k : ℝ) ^ 2) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)| := abs_add_le _ _
        _ ≤ |-(k : ℝ) ^ 2 / (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) ^ 3 * phi (u / (U : ℝ))| +
            |2 * (u / 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi' (u / (U : ℝ)) / (U : ℝ))| +
            |𝒜         (u ^ 2 - (k : ℝ) ^ 2) * (phi'' (u / (U : ℝ)) / (U : ℝ) ^ 2)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ 2 / (U : ℝ) + 16 / (U : ℝ) + 8 / (U : ℝ) := add_le_add (add_le_add t1 t2) t3
        _ = 26 / (U : ℝ) := by ring
    rw [abs_mul]
    exact (mul_le_mul hF''_le hsin (abs_nonneg _) (by positivity)).trans (by linarith)
  have hint_fn : IntervalIntegrable (fun u => F'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2))
      volume (U : ℝ) (2 * (U : ℝ)) :=
    (hF''_cont.mul ((𝒪.comp                   (continuous_const.mul continuous_id)).neg.div_const _).continuousOn).intervalIntegrable
  calc |∫ u in (U : ℝ)..(2 * (U : ℝ)), F'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2)|
      ≤ ∫ u in (U : ℝ)..(2 * (U : ℝ)), |F'' u * (-𝒞        (2 * π * u) / (2 * π) ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs hUle
    _ ≤ ∫ _u in (U : ℝ)..(2 * (U : ℝ)), (26 / (U : ℝ)) :=
        intervalIntegral.integral_mono_on hUle hint_fn.abs intervalIntegrable_const hbd
    _ = 26 := by
        simp [intervalIntegral.integral_const]
        field_simp [hUpos.ne']; ring

/-- Helper 1 for `cont_term_large_k`: bound on the smooth `g2` integral after 1 IBP. -/
private lemma cont_term_large_k_g2_bound {U k : ℕ} (hU : 1 ≤ U) (hk1 : U ≤ k) (hk2 : k + 1 ≤ 2 * U) :
    |(1 / (2 * π)) * ∫ v in (0 : ℝ)..(2 * (U : ℝ) - (k : ℝ)),
      (𝒜         (2 * (k : ℝ) * v + v ^ 2) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ))) *
        𝒥        (2 * π * v)| ≤ 4 := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by
    have : 1 ≤ k := by omega
    positivity
  have hUk : (U : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2U : (k : ℝ) + 1 ≤ 2 * (U : ℝ) := by exact_mod_cast hk2
  set L : ℝ := 2 * (U : ℝ) - (k : ℝ)
  have hLpos : 0 < L := by dsimp only [L]; linarith
  have hLU : L ≤ (U : ℝ) := by dsimp only [L]; linarith
  let g2 : ℝ → ℝ := fun v => 𝒜         (2 * (k : ℝ) * v + v ^ 2) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ))
  have hg2_cont : Continuous g2 := by unfold g2 phi'; fun_prop
  have hsq_pos : ∀ v ∈ Set.Ioc (0 : ℝ) L, 0 < 2 * (k : ℝ) * v + v ^ 2 := fun v hv => by nlinarith [hv.1, hkpos]
  let g2' : ℝ → ℝ := fun v =>
    (((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2)) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ)) +
    𝒜         (2 * (k : ℝ) * v + v ^ 2) * (phi'' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ) ^ 2)
  have hg2_deriv : ∀ v ∈ Set.Ioc (0 : ℝ) L, HasDerivAt g2 (g2' v) v := by
    intro v hv
    have hp := hsq_pos v hv
    have d0 : HasDerivAt (fun t : ℝ => 2 * (k : ℝ) * t + t ^ 2) (2 * (k : ℝ) + 2 * v) v :=
      (((hasDerivAt_id v).const_mul (2 * (k : ℝ))).add (hasDerivAt_pow 2 v)).congr_deriv (by norm_num)
    have d1 : HasDerivAt (fun t : ℝ => 𝒜         (2 * (k : ℝ) * t + t ^ 2))
        (((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2)) v :=
      (d0.sqrt hp.ne').congr_deriv (by field_simp [(𝒢.mpr             hp).ne'])
    exact d1.mul (hasDerivAt_phi'_add_div (k : ℝ) (U : ℝ) v)
  have hg2'_bdd : ∀ v ∈ Set.Ioc (0 : ℝ) L, |g2' v| ≤ (4 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) + 8 / (U : ℝ) := by
    intro v hv
    have hvpos : 0 < v := hv.1
    have h1 : 1 ≤ ((k : ℝ) + v) / (U : ℝ) := (one_le_div hUpos).mpr (by linarith)
    have h2 : ((k : ℝ) + v) / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr (by dsimp only [L] at hv; linarith [hv.2])
    have hden_ge : 𝒜         (2 * (k : ℝ) * v) ≤ 𝒜         (2 * (k : ℝ) * v + v ^ 2) :=
      𝒱                 (by nlinarith)
    have hden_pos : 0 < 𝒜         (2 * (k : ℝ) * v) := 𝒢.mpr             (by positivity)
    have ht1 : |(((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2)) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ))| ≤
        (4 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_nonneg (𝒩                _),
        abs_div, abs_of_pos hUpos]
      have hstep : ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2) * (|phi' (((k : ℝ) + v) / (U : ℝ))| / (U : ℝ)) ≤
          ((2 * (U : ℝ)) / 𝒜         (2 * (k : ℝ) * v)) * (2 / (U : ℝ)) :=
        mul_le_mul (div_le_div₀ (by positivity) (by dsimp only [L] at hv; linarith [hv.2]) hden_pos hden_ge)
          (div_le_div_of_nonneg_right (abs_phi'_le_two h1 h2) hUpos.le) (by positivity) (by positivity)
      refine hstep.trans ?_
      rw [𝒿             (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
      have hsq2k : 𝒜         (U : ℝ) ≤ 𝒜         (2 * (k : ℝ)) := 𝒱                 (by linarith)
      have hsu : 0 < 𝒜         (U : ℝ) := 𝒢.mpr             hUpos
      have hpow_eq : (𝒜         v)⁻¹ = v ^ (-1 / 2 : ℝ) := by
        rw [𝒹                , ← 𝓍             hvpos.le]; ring_nf
      have hsimp : 2 * (U : ℝ) / (𝒜         (2 * (k : ℝ)) * 𝒜         v) * (2 / (U : ℝ)) =
          (4 / 𝒜         (2 * (k : ℝ))) * v ^ (-1 / 2 : ℝ) := by
        rw [← hpow_eq]; field_simp [hUpos.ne', (𝒢.mpr             (by positivity : (0:ℝ) < 2 * k)).ne',
          (𝒢.mpr             hvpos).ne']; ring
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hsu hsq2k)
        (𝓌                hvpos.le _)
    have ht2 : |𝒜         (2 * (k : ℝ) * v + v ^ 2) * (phi'' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ) ^ 2)| ≤ 8 / (U : ℝ) := by
      rw [abs_mul, abs_of_nonneg (𝒩                _), abs_div, abs_of_pos (sq_pos_of_pos hUpos)]
      have hsq_le : 𝒜         (2 * (k : ℝ) * v + v ^ 2) ≤ 2 * (U : ℝ) := by
        rw [𝒻               ]; constructor
        · positivity
        · have : 2 * (k : ℝ) * v + v ^ 2 ≤ ((k : ℝ) + v) ^ 2 := by nlinarith
          dsimp only [L] at hv; nlinarith [hv.2]
      calc 𝒜         (2 * (k : ℝ) * v + v ^ 2) * (|phi'' (((k : ℝ) + v) / (U : ℝ))| / (U : ℝ) ^ 2)
          ≤ (2 * (U : ℝ)) * (4 / (U : ℝ) ^ 2) :=
            mul_le_mul hsq_le (div_le_div_of_nonneg_right (abs_phi''_le_four h1 h2) (sq_nonneg _))
              (by positivity) (by positivity)
        _ = 8 / (U : ℝ) := by field_simp [hUpos.ne']; ring
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hg2'_int : IntervalIntegrable g2' volume 0 L := by
    have hdom : IntervalIntegrable (fun v : ℝ => (4 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) + 8 / (U : ℝ)) volume 0 L :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).add intervalIntegrable_const
    have hm : AEStronglyMeasurable g2' (volume.restrict (𝓆        0 L)) := by
      have m1 : Measurable (fun v : ℝ => ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2)) :=
        (measurable_const.add measurable_id).div (𝒦.measurable.comp                   
          ((measurable_const.mul measurable_id).add (measurable_id.pow_const 2)))
      have m2 : Measurable (fun v : ℝ => phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ)) := by
        unfold phi'; fun_prop
      have m3 : Measurable (fun v : ℝ => 𝒜         (2 * (k : ℝ) * v + v ^ 2) * (phi'' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ) ^ 2)) := by
        unfold phi''; fun_prop
      exact ((m1.mul m2).add m3).aestronglyMeasurable
    refine hdom.mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [𝒶              hLpos.le] at hv
    rw [𝒵               ]
    exact hg2'_bdd v hv
  have hgc : ∀ v ∈ Set.Icc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => 𝒞        (2 * π * t) / (2 * π)) (𝒥        (2 * π * v)) v := by
    intro v _
    exact ((hasDerivAt_sin_mul_const (2 * π) v).div_const (2 * π)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hibp2 := ibp_right_open hLpos hg2_cont.continuousOn hg2_deriv hg2'_int hgc
    (𝒷.comp                   (continuous_const.mul continuous_id)).continuousOn
    ((𝒪.comp                   (continuous_const.mul continuous_id)).div_const (2 * π)).continuousOn
  have hg2_0 : g2 0 = 0 := by simp [g2]
  have hg2_L : g2 L = 0 := by
    have h2 : ((k : ℝ) + L) / (U : ℝ) = 2 := by dsimp only [L]; field_simp [hUpos.ne']; ring
    simp [g2, h2, phi'_two]
  rw [hg2_0, hg2_L, zero_mul, zero_mul, sub_zero, zero_sub] at hibp2
  change |(1 / (2 * π)) * ∫ v in (0 : ℝ)..L, g2 v * 𝒥        (2 * π * v)| ≤ 4
  rw [hibp2, mul_neg, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  have hint_g2' : |∫ v in (0 : ℝ)..L, g2' v * (𝒞        (2 * π * v) / (2 * π))| ≤ 16 := by
    have hdom : IntervalIntegrable (fun v : ℝ => (4 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) + 8 / (U : ℝ)) volume 0 L :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).add intervalIntegrable_const
    have hprod_int : IntervalIntegrable (fun v => g2' v * (𝒞        (2 * π * v) / (2 * π))) volume 0 L :=
      hg2'_int.mul_continuousOn ((𝒪.comp                   (continuous_const.mul continuous_id)).div_const _).continuousOn
    calc |∫ v in (0 : ℝ)..L, g2' v * (𝒞        (2 * π * v) / (2 * π))|
        ≤ ∫ v in (0 : ℝ)..L, |g2' v * (𝒞        (2 * π * v) / (2 * π))| :=
          intervalIntegral.abs_integral_le_integral_abs hLpos.le
      _ ≤ ∫ v in (0 : ℝ)..L, ((4 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) + 8 / (U : ℝ)) := by
          refine intervalIntegral.integral_mono_ae_restrict hLpos.le hprod_int.abs hdom ?_
          have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by simp [ae_iff]
          filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_Icc] with v hv0 hv
          have hvoc : v ∈ Set.Ioc (0 : ℝ) L := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2⟩
          rw [abs_mul]
          have hsin : |𝒞        (2 * π * v) / (2 * π)| ≤ 1 := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
            exact (div_le_one (by positivity)).mpr ((𝒴                   _).trans (by linarith [𝒯               ]))
          exact (mul_le_of_le_one_right (abs_nonneg _) hsin).trans (hg2'_bdd v hvoc)
      _ = (4 / 𝒜         (U : ℝ)) * (2 * 𝒜         L) + (8 / (U : ℝ)) * L := by
          rw [intervalIntegral.integral_add ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
              intervalIntegrable_const,
            intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
            intervalIntegral.integral_const]
          rw [𝓧              (by norm_num), sub_zero,
            show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← 𝒹                ]
          simp only [sub_zero, smul_eq_mul]; ring
      _ ≤ 16 := by
          have h1 : (4 / 𝒜         (U : ℝ)) * (2 * 𝒜         L) ≤ 8 := by
            have hsqL : 𝒜         L ≤ 𝒜         (U : ℝ) := 𝒱                 hLU
            have hsu : 0 < 𝒜         (U : ℝ) := 𝒢.mpr             hUpos
            rw [show (4 / 𝒜         (U : ℝ)) * (2 * 𝒜         L) = 8 * (𝒜         L / 𝒜         (U : ℝ)) by ring]
            have : 𝒜         L / 𝒜         (U : ℝ) ≤ 1 := (div_le_one hsu).mpr hsqL
            linarith
          have h2 : (8 / (U : ℝ)) * L ≤ 8 := by
            rw [show (8 / (U : ℝ)) * L = 8 * (L / (U : ℝ)) by ring]
            have : L / (U : ℝ) ≤ 1 := (div_le_one hUpos).mpr hLU
            linarith
          linarith
  have hpi : (1 / (2 * π)) * 16 ≤ 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [𝒯               ]
  exact (mul_le_mul_of_nonneg_left hint_g2' (by positivity)).trans hpi

/-- Helper 2 for `cont_term_large_k`: Fresnel lower bound for the `f1` integral. -/
private lemma cont_term_large_k_f1_bound {U k : ℕ} (hU : 1 ≤ U) (hk1 : U ≤ k) (hk2 : k + 1 ≤ 2 * U) :
    ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         k * phi ((k : ℝ) / (U : ℝ)) - 8 ≤
      (1 / (2 * π)) * ∫ v in (0 : ℝ)..(2 * (U : ℝ) - (k : ℝ)),
        (((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2) * phi (((k : ℝ) + v) / (U : ℝ))) *
          𝒥        (2 * π * v) := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by
    have : 1 ≤ k := by omega
    positivity
  have hUk : (U : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2U : (k : ℝ) + 1 ≤ 2 * (U : ℝ) := by exact_mod_cast hk2
  set L : ℝ := 2 * (U : ℝ) - (k : ℝ)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hLpos : 0 < L := by linarith
  have hLU : L ≤ (U : ℝ) := by dsimp only [L]; linarith
  let f1 : ℝ → ℝ := fun v => ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2) * phi (((k : ℝ) + v) / (U : ℝ))
  -- Split f1(v) = c_k / √v + R(v)
  let ck : ℝ := 𝒜         ((k : ℝ) / 2) * phi ((k : ℝ) / (U : ℝ))
  let h : ℝ → ℝ := fun v => ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) + v) * phi (((k : ℝ) + v) / (U : ℝ)) - ck
  let R : ℝ → ℝ := fun v => if v = 0 then 0 else h v / 𝒜         v
  have hck_eq : ck = (k : ℝ) / 𝒜         (2 * (k : ℝ)) * phi ((k : ℝ) / (U : ℝ)) := by
    dsimp only [ck]; congr 1
    rw [𝓼             hkpos.le, 𝒿             (by norm_num : (0 : ℝ) ≤ 2)]
    have hsk : 𝒜         (k : ℝ) ≠ 0 := (𝒢.mpr             hkpos).ne'
    have hs2 : 𝒜         2 ≠ 0 := (𝒢.mpr             (by norm_num)).ne'
    field_simp [hsk, hs2]
    exact 𝒰            hkpos.le
  have hh0 : h 0 = 0 := by simp [h, hck_eq]
  -- Derivative of h on [0, L] is bounded by 4 / √U
  let h' : ℝ → ℝ := fun v =>
    ((3 * (k : ℝ) + v) / (2 * (𝒜         (2 * (k : ℝ) + v)) ^ 3)) * phi (((k : ℝ) + v) / (U : ℝ)) +
    (((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) + v)) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ))
  have hh_deriv : ∀ v ∈ Set.Icc (0 : ℝ) L, HasDerivAt h (h' v) v := by
    intro v hv
    have hp : 0 < 2 * (k : ℝ) + v := by linarith [hv.1, hkpos]
    have hsp : 0 < 𝒜         (2 * (k : ℝ) + v) := 𝒢.mpr             hp
    have dsq : HasDerivAt (fun t : ℝ => 𝒜         (2 * (k : ℝ) + t))
        (1 / (2 * 𝒜         (2 * (k : ℝ) + v))) v := by
      have d0 : HasDerivAt (fun t : ℝ => 2 * (k : ℝ) + t) 1 v := (hasDerivAt_id v).const_add _
      simpa using d0.sqrt hp.ne'
    have dq : HasDerivAt (fun t : ℝ => ((k : ℝ) + t) / 𝒜         (2 * (k : ℝ) + t))
        ((3 * (k : ℝ) + v) / (2 * (𝒜         (2 * (k : ℝ) + v)) ^ 3)) v := by
      refine (((hasDerivAt_id v).const_add (k : ℝ)).div dsq hsp.ne').congr_deriv ?_
      have hsq2 : 𝒜         (2 * (k : ℝ) + v) ^ 2 = 2 * (k : ℝ) + v := 𝒰            hp.le
      dsimp only [id_eq]
      field_simp [hsp.ne']
      nlinarith [hsq2]
    exact (dq.mul (hasDerivAt_phi_add_div (k : ℝ) (U : ℝ) v)).sub_const ck
  have hh'_bdd : ∀ v ∈ Set.Icc (0 : ℝ) L, |h' v| ≤ 4 / 𝒜         (U : ℝ) := by
    intro v hv
    have h1 : 1 ≤ ((k : ℝ) + v) / (U : ℝ) := (one_le_div hUpos).mpr (by linarith [hv.1])
    have h2 : ((k : ℝ) + v) / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr (by dsimp only [L] at hv; linarith [hv.2])
    have hp : 0 < 2 * (k : ℝ) + v := by linarith [hv.1, hkpos]
    have hsp : 0 < 𝒜         (2 * (k : ℝ) + v) := 𝒢.mpr             hp
    have hsu : 0 < 𝒜         (U : ℝ) := 𝒢.mpr             hUpos
    have hsp_ge : 𝒜         (U : ℝ) ≤ 𝒜         (2 * (k : ℝ) + v) := 𝒱                 (by linarith [hv.1])
    have ht1 : |((3 * (k : ℝ) + v) / (2 * (𝒜         (2 * (k : ℝ) + v)) ^ 3)) * phi (((k : ℝ) + v) / (U : ℝ))| ≤
        1 / 𝒜         (U : ℝ) := by
      rw [abs_mul, abs_div, abs_of_nonneg (by linarith [hv.1, hkpos]), abs_of_pos (by positivity),
        abs_of_nonneg (phi_nonneg _)]
      have hnum : 3 * (k : ℝ) + v ≤ 2 * (2 * (k : ℝ) + v) := by linarith [hv.1, hkpos]
      have hsq3 : (𝒜         (2 * (k : ℝ) + v)) ^ 3 = (2 * (k : ℝ) + v) * 𝒜         (2 * (k : ℝ) + v) := by
        rw [pow_succ, 𝒰            hp.le]
      calc (3 * (k : ℝ) + v) / (2 * (𝒜         (2 * (k : ℝ) + v)) ^ 3) * phi (((k : ℝ) + v) / (U : ℝ))
          ≤ (2 * (2 * (k : ℝ) + v)) / (2 * ((2 * (k : ℝ) + v) * 𝒜         (2 * (k : ℝ) + v))) * 1 := by
            rw [← hsq3]
            exact mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) (phi_le_one h1 h2)
              (phi_nonneg _) (by positivity)
        _ = 1 / 𝒜         (2 * (k : ℝ) + v) := by field_simp [hp.ne', hsp.ne']
        _ ≤ 1 / 𝒜         (U : ℝ) := one_div_le_one_div_of_le hsu hsp_ge
    have ht2 : |(((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) + v)) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ))| ≤
        3 / 𝒜         (U : ℝ) := by
      rw [abs_mul, abs_div, abs_of_nonneg (by linarith [hv.1, hkpos]), abs_of_pos hsp,
        abs_div, abs_of_pos hUpos]
      have hnum_le : (k : ℝ) + v ≤ 2 * (U : ℝ) := by dsimp only [L] at hv; linarith [hv.2]
      have hden_ge : 𝒜         (2 * (U : ℝ)) ≤ 𝒜         (2 * (k : ℝ) + v) := 𝒱                 (by linarith [hv.1])
      have hs2u : 0 < 𝒜         (2 * (U : ℝ)) := 𝒢.mpr             (by positivity)
      calc ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) + v) * (|phi' (((k : ℝ) + v) / (U : ℝ))| / (U : ℝ))
          ≤ (2 * (U : ℝ)) / 𝒜         (2 * (U : ℝ)) * (2 / (U : ℝ)) :=
            mul_le_mul (div_le_div₀ (by positivity) hnum_le hs2u hden_ge)
              (div_le_div_of_nonneg_right (abs_phi'_le_two h1 h2) hUpos.le) (by positivity) (by positivity)
        _ = 4 / (𝒜         2 * 𝒜         (U : ℝ)) := by
            rw [𝒿             (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp [hUpos.ne', hsu.ne', (𝒢.mpr             (by norm_num : (0 : ℝ) < 2)).ne']; ring
        _ ≤ 3 / 𝒜         (U : ℝ) := by
            have hs2 : (4 / 3 : ℝ) ≤ 𝒜         2 := by
              rw [𝓅            (by norm_num) (by norm_num)]; norm_num
            rw [div_le_div_iff₀ (by positivity) hsu]
            nlinarith
    have hsum4 : 1 / 𝒜         (U : ℝ) + 3 / 𝒜         (U : ℝ) = 4 / 𝒜         (U : ℝ) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  -- By MVT, |h v| ≤ (4 / √U) * v on [0, L]
  have hh_bdd : ∀ v ∈ Set.Icc (0 : ℝ) L, |h v| ≤ (4 / 𝒜         (U : ℝ)) * v := by
    intro v hv
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := h') (s := Set.Icc 0 L) (C := 4 / 𝒜         (U : ℝ))
      (fun x hx => (hh_deriv x hx).hasDerivWithinAt)
      (fun x hx => by simpa [𝒵               ] using hh'_bdd x hx)
      (convex_Icc 0 L) ⟨le_rfl, hLpos.le⟩ hv
    simpa [hh0, 𝒵               , abs_of_nonneg hv.1] using hmvt
  -- R is continuous on [0, L], differentiable on (0, L] with |R' v| ≤ (6 / √U) * v^(-1/2)
  have hR_cont : ContinuousOn R (Set.Icc 0 L) := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      rw [ContinuousWithinAt, show R 0 = 0 by simp [R]]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min L ((ε * 𝒜         (U : ℝ) / 4) ^ 2), lt_min hLpos (by positivity), ?_⟩
      intro x hx hdist
      rw [𝔡           , sub_zero] at hdist ⊢
      by_cases hx0 : x = 0
      · simp [hx0, R, hε]
      · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        simp only [R, hx0, ↓reduceIte]
        rw [abs_div, abs_of_pos (𝒢.mpr             hxpos)]
        have hlt : x < (ε * 𝒜         (U : ℝ) / 4) ^ 2 := by
          have : |x| < min L ((ε * 𝒜         (U : ℝ) / 4) ^ 2) := hdist
          rw [abs_of_pos hxpos] at this
          exact lt_of_lt_of_le this (min_le_right _ _)
        have hsq_lt : 𝒜         x < ε * 𝒜         (U : ℝ) / 4 := by
          rw [𝔓             (by positivity)]; exact hlt
        calc |h x| / 𝒜         x
            ≤ ((4 / 𝒜         (U : ℝ)) * x) / 𝒜         x :=
              div_le_div_of_nonneg_right (hh_bdd x hx) (𝒩                x)
          _ = (4 / 𝒜         (U : ℝ)) * 𝒜         x := by
              rw [mul_div_assoc]; congr 1
              calc x / 𝒜         x = (𝒜         x * 𝒜         x) / 𝒜         x := by
                    rw [𝓑                  hxpos.le]
                _ = 𝒜         x := mul_div_cancel_right₀ _ (𝒢.mpr             hxpos).ne'
          _ < (4 / 𝒜         (U : ℝ)) * (ε * 𝒜         (U : ℝ) / 4) :=
              mul_lt_mul_of_pos_left hsq_lt (by positivity)
          _ = ε := by field_simp [(𝒢.mpr             hUpos).ne']
    · have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      have heq : R =ᶠ[𝓝 v] (fun t => h t / 𝒜         t) := by
        filter_upwards [eventually_gt_nhds hvpos] with t ht
        simp [R, ht.ne']
      have hcont_at : ContinuousAt (fun t => h t / 𝒜         t) v :=
        ((hh_deriv v hv).continuousAt).div 𝒦.continuousAt                    (𝒢.mpr             hvpos).ne'
      exact (hcont_at.congr heq.symm).continuousWithinAt
  let R' : ℝ → ℝ := fun v => h' v / 𝒜         v - h v / (2 * v * 𝒜         v)
  have hR_deriv : ∀ v ∈ Set.Ioc (0 : ℝ) L, HasDerivAt R (R' v) v := by
    intro v hv
    have hvpos : 0 < v := hv.1
    have heq : R =ᶠ[𝓝 v] (fun t => h t / 𝒜         t) := by
      filter_upwards [eventually_gt_nhds hvpos] with t ht
      simp [R, ht.ne']
    have dsq : HasDerivAt 𝒜         (1 / (2 * 𝒜         v)) v := by
      simpa using (hasDerivAt_id v).sqrt hvpos.ne'
    have hd := (hh_deriv v ⟨hv.1.le, hv.2⟩).div dsq (𝒢.mpr             hvpos).ne'
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    dsimp only [R']
    have hsq2 : 𝒜         v ^ 2 = v := 𝒰            hvpos.le
    field_simp [(𝒢.mpr             hvpos).ne', hvpos.ne']
    rw [hsq2]; ring
  have hR'_bdd : ∀ v ∈ Set.Ioc (0 : ℝ) L, |R' v| ≤ (6 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) := by
    intro v hv
    have hvpos : 0 < v := hv.1
    have hsq_inv : (𝒜         v)⁻¹ = v ^ (-1 / 2 : ℝ) := by
      rw [𝒹                , ← 𝓍             hvpos.le]; ring_nf
    dsimp only [R']
    have ht1 : |h' v / 𝒜         v| ≤ (4 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos (𝒢.mpr             hvpos), div_eq_mul_inv, hsq_inv]
      exact mul_le_mul_of_nonneg_right (hh'_bdd v ⟨hv.1.le, hv.2⟩) (𝓌                hvpos.le _)
    have ht2 : |h v / (2 * v * 𝒜         v)| ≤ (2 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * v * 𝒜         v)]
      calc |h v| / (2 * v * 𝒜         v)
          ≤ ((4 / 𝒜         (U : ℝ)) * v) / (2 * v * 𝒜         v) :=
            div_le_div_of_nonneg_right (hh_bdd v ⟨hv.1.le, hv.2⟩) (by positivity)
        _ = (2 / 𝒜         (U : ℝ)) * (𝒜         v)⁻¹ := by
            field_simp [hvpos.ne', (𝒢.mpr             hvpos).ne', (𝒢.mpr             hUpos).ne']; ring
        _ = (2 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) := by rw [hsq_inv]
    have hsum6 : 4 / 𝒜         (U : ℝ) * v ^ (-1 / 2 : ℝ) + 2 / 𝒜         (U : ℝ) * v ^ (-1 / 2 : ℝ) =
        6 / 𝒜         (U : ℝ) * v ^ (-1 / 2 : ℝ) := by ring
    exact (abs_sub _ _).trans (by linarith)
  have hR'_int : IntervalIntegrable R' volume 0 L := by
    have hdom : IntervalIntegrable (fun v : ℝ => (6 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ)) volume 0 L :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hm : AEStronglyMeasurable R' (volume.restrict (𝓆        0 L)) := by
      have m1 : Measurable h' := by unfold h' phi phi'; fun_prop
      have m2 : Measurable h := by unfold h phi; fun_prop
      exact ((m1.div 𝒦.measurable                   ).sub
        (m2.div ((measurable_const.mul measurable_id).mul 𝒦.measurable                   ))).aestronglyMeasurable
    refine hdom.mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [𝒶              hLpos.le] at hv
    rw [𝒵               ]; exact hR'_bdd v hv
  -- Bound |∫ R(v) cos(2π v)| via ibp_right_open
  have hR_bound : |(1 / (2 * π)) * ∫ v in (0 : ℝ)..L, R v * 𝒥        (2 * π * v)| ≤ 8 := by
    have hgc : ∀ v ∈ Set.Icc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => 𝒞        (2 * π * t) / (2 * π)) (𝒥        (2 * π * v)) v := by
      intro v _
      exact ((hasDerivAt_sin_mul_const (2 * π) v).div_const (2 * π)).congr_deriv
        (by field_simp [Real.pi_ne_zero])
    have hibpR := ibp_right_open hLpos hR_cont hR_deriv hR'_int hgc
      (𝒷.comp                   (continuous_const.mul continuous_id)).continuousOn
      ((𝒪.comp                   (continuous_const.mul continuous_id)).div_const (2 * π)).continuousOn
    have hR0 : R 0 = 0 := by simp [R]
    rw [hR0, zero_mul, sub_zero] at hibpR
    have hRL : |R L| ≤ 1 := by
      simp only [R, hLpos.ne', ↓reduceIte]
      have h2 : ((k : ℝ) + L) / (U : ℝ) = 2 := by dsimp only [L]; field_simp [hUpos.ne']; ring
      have hhL : h L = -ck := by simp [h, h2, phi_two]
      rw [hhL, abs_div, abs_neg, abs_of_pos (𝒢.mpr             hLpos),
        abs_of_nonneg (mul_nonneg (𝒩                _) (phi_nonneg _))]
      have h1 : 1 ≤ (k : ℝ) / (U : ℝ) := (one_le_div hUpos).mpr hUk
      have h2' : (k : ℝ) / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr (by linarith)
      have hphi_le : phi ((k : ℝ) / (U : ℝ)) ≤ (L / (U : ℝ)) ^ 2 := by
        have hp := phi_le_two_sub_sq h1 h2'
        have heq : 2 - (k : ℝ) / (U : ℝ) = L / (U : ℝ) := by dsimp only [L]; field_simp [hUpos.ne']
        rwa [heq] at hp
      have hsk_le : 𝒜         ((k : ℝ) / 2) ≤ 𝒜         (U : ℝ) := 𝒱                 (by linarith)
      have hL_le1 : L / (U : ℝ) ≤ 1 := (div_le_one hUpos).mpr hLU
      have hsqL : 𝒜         L ≤ 𝒜         (U : ℝ) := 𝒱                 hLU
      calc 𝒜         ((k : ℝ) / 2) * phi ((k : ℝ) / (U : ℝ)) / 𝒜         L
          ≤ 𝒜         (U : ℝ) * (L / (U : ℝ)) ^ 2 / 𝒜         L :=
            div_le_div_of_nonneg_right (mul_le_mul hsk_le hphi_le (phi_nonneg _) (𝒩                _))
              (𝒩                L)
        _ = (𝒜         L / 𝒜         (U : ℝ)) * (L / (U : ℝ)) * (𝒜         L / 𝒜         (U : ℝ)) * (𝒜         (U : ℝ) / 𝒜         L) := by
            have hLsq : L = 𝒜         L * 𝒜         L := (𝓑                  hLpos.le).symm
            have hUsq : (U : ℝ) = 𝒜         (U : ℝ) * 𝒜         (U : ℝ) := (𝓑                  hUpos.le).symm
            field_simp [(𝒢.mpr             hLpos).ne', (𝒢.mpr             hUpos).ne', hUpos.ne']
            nlinarith [hLsq, hUsq]
        _ = (𝒜         L / 𝒜         (U : ℝ)) * (L / (U : ℝ)) := by
            field_simp [(𝒢.mpr             hLpos).ne', (𝒢.mpr             hUpos).ne']
        _ ≤ 1 * 1 := mul_le_mul ((div_le_one (𝒢.mpr             hUpos)).mpr hsqL) hL_le1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hbd_term : |R L * (𝒞        (2 * π * L) / (2 * π))| ≤ 1 := by
      rw [abs_mul]
      have hs : |𝒞        (2 * π * L) / (2 * π)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        exact (div_le_one (by positivity)).mpr ((𝒴                   _).trans (by linarith [𝒯               ]))
      exact (mul_le_mul hRL hs (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hint_R' : |∫ v in (0 : ℝ)..L, R' v * (𝒞        (2 * π * v) / (2 * π))| ≤ 12 := by
      have hdom : IntervalIntegrable (fun v : ℝ => (6 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ)) volume 0 L :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
      have hprod_int : IntervalIntegrable (fun v => R' v * (𝒞        (2 * π * v) / (2 * π))) volume 0 L :=
        hR'_int.mul_continuousOn ((𝒪.comp                   (continuous_const.mul continuous_id)).div_const _).continuousOn
      calc |∫ v in (0 : ℝ)..L, R' v * (𝒞        (2 * π * v) / (2 * π))|
          ≤ ∫ v in (0 : ℝ)..L, |R' v * (𝒞        (2 * π * v) / (2 * π))| :=
            intervalIntegral.abs_integral_le_integral_abs hLpos.le
        _ ≤ ∫ v in (0 : ℝ)..L, (6 / 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ) := by
            refine intervalIntegral.integral_mono_ae_restrict hLpos.le hprod_int.abs hdom ?_
            have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by simp [ae_iff]
            filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_Icc] with v hv0 hv
            have hvoc : v ∈ Set.Ioc (0 : ℝ) L := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2⟩
            rw [abs_mul]
            have hsin : |𝒞        (2 * π * v) / (2 * π)| ≤ 1 := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
              exact (div_le_one (by positivity)).mpr ((𝒴                   _).trans (by linarith [𝒯               ]))
            exact (mul_le_of_le_one_right (abs_nonneg _) hsin).trans (hR'_bdd v hvoc)
        _ = (6 / 𝒜         (U : ℝ)) * (2 * 𝒜         L) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
              𝓧              (by norm_num), sub_zero,
              show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← 𝒹                ]
            ring
        _ ≤ 12 := by
            have hsqL : 𝒜         L ≤ 𝒜         (U : ℝ) := 𝒱                 hLU
            have hsu : 0 < 𝒜         (U : ℝ) := 𝒢.mpr             hUpos
            rw [show (6 / 𝒜         (U : ℝ)) * (2 * 𝒜         L) = 12 * (𝒜         L / 𝒜         (U : ℝ)) by ring]
            have : 𝒜         L / 𝒜         (U : ℝ) ≤ 1 := (div_le_one hsu).mpr hsqL
            linarith
    rw [hibpR, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    have htri : |R L * (𝒞        (2 * π * L) / (2 * π)) -
        ∫ v in (0 : ℝ)..L, R' v * (𝒞        (2 * π * v) / (2 * π))| ≤ 13 := by
      exact (abs_sub _ _).trans (by linarith)
    calc (1 / (2 * π)) * |R L * (𝒞        (2 * π * L) / (2 * π)) -
            ∫ v in (0 : ℝ)..L, R' v * (𝒞        (2 * π * v) / (2 * π))|
        ≤ (1 / (2 * π)) * 13 := mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ 8 := by rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith [𝒯               ]
  -- Combine f1 = ck / √v + R on (0, L]
  have hf1_split : ∫ v in (0 : ℝ)..L, f1 v * 𝒥        (2 * π * v) =
      ck * (∫ v in (0 : ℝ)..L, 𝒥        (2 * π * v) / 𝒜         v) +
      ∫ v in (0 : ℝ)..L, R v * 𝒥        (2 * π * v) := by
    have hcongr : (fun v => f1 v * 𝒥        (2 * π * v)) =ᵐ[volume.restrict (𝓆        0 L)]
        (fun v => ck * (𝒥        (2 * π * v) / 𝒜         v) + R v * 𝒥        (2 * π * v)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
      rw [𝒶              hLpos.le] at hv
      have hvpos : 0 < v := hv.1
      simp only [f1, R, h, hvpos.ne', ↓reduceIte]
      have hsq_fac : 𝒜         (2 * (k : ℝ) * v + v ^ 2) = 𝒜         (2 * (k : ℝ) + v) * 𝒜         v := by
        rw [← 𝒿             (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ) + v)]
        congr 1; ring
      rw [hsq_fac]
      field_simp [(𝒢.mpr             hvpos).ne', (𝒢.mpr             (by linarith : (0 : ℝ) < 2 * (k : ℝ) + v)).ne']
      ring
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_restrict_iff' measurableSet_uIoc |>.mp hcongr] with v hv hmem
      exact hv hmem)]
    have hi_cos : IntervalIntegrable (fun v => ck * (𝒥        (2 * π * v) / 𝒜         v)) volume 0 L :=
      (intervalIntegrable_cos_div_sqrt le_rfl hLpos.le).const_mul ck
    have hi_R : IntervalIntegrable (fun v => R v * 𝒥        (2 * π * v)) volume 0 L :=
      (hR_cont.mul (𝒷.comp                   (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hLpos.le
    rw [intervalIntegral.integral_add hi_cos hi_R, intervalIntegral.integral_const_mul]
  have hfresnel := fresnel_cos_lower (by linarith : (3 / 4 : ℝ) ≤ L)
  have hck_nn : 0 ≤ ck := mul_nonneg (𝒩                _) (phi_nonneg _)
  have hmain_lb : ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         k * phi ((k : ℝ) / (U : ℝ)) ≤
      (1 / (2 * π)) * (ck * ∫ v in (0 : ℝ)..L, 𝒥        (2 * π * v) / 𝒜         v) := by
    have hcoeff : ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         k * phi ((k : ℝ) / (U : ℝ)) =
        (1 / (2 * π)) * (ck * (2 / 3 - 2 / π)) := by
      dsimp only [ck]
      rw [𝓼             hkpos.le]
      ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfresnel hck_nn) (by positivity)
  have hR_lb : -8 ≤ (1 / (2 * π)) * ∫ v in (0 : ℝ)..L, R v * 𝒥        (2 * π * v) :=
    (abs_le.mp hR_bound).1
  change ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         k * phi ((k : ℝ) / (U : ℝ)) - 8 ≤
    (1 / (2 * π)) * ∫ v in (0 : ℝ)..L, f1 v * 𝒥        (2 * π * v)
  rw [hf1_split, mul_add]
  linarith

/-- For `U ≤ k ≤ 2 * U - 1`, the continuous term gives a coherent positive Fresnel contribution
`(2/3 - 2/π) / (2 * π * √2) * √k * Φ(k/U)` up to an `O(1)` error (at most `12`). -/
private lemma cont_term_large_k {U k : ℕ} (hU : 1 ≤ U) (hk1 : U ≤ k) (hk2 : k + 1 ≤ 2 * U) :
    ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         k * phi ((k : ℝ) / (U : ℝ)) - 12 ≤
      ∫ u in (k : ℝ)..(2 * (U : ℝ)), 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u) := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by
    have : 1 ≤ k := by omega
    positivity
  have hUk : (U : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2U : (k : ℝ) + 1 ≤ 2 * (U : ℝ) := by exact_mod_cast hk2
  set L : ℝ := 2 * (U : ℝ) - (k : ℝ)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hLpos : 0 < L := by linarith
  have hLU : L ≤ (U : ℝ) := by dsimp only [L]; linarith
  -- Translate u = k + v
  have hshift : ∫ u in (k : ℝ)..(2 * (U : ℝ)),
      𝒜         (u ^ 2 - (k : ℝ) ^ 2) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u) =
      ∫ v in (0 : ℝ)..L,
        𝒜         (2 * (k : ℝ) * v + v ^ 2) * phi (((k : ℝ) + v) / (U : ℝ)) * 𝒞        (2 * π * v) := by
    have hLadd : (k : ℝ) + L = 2 * (U : ℝ) := by dsimp only [L]; ring
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun u => 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u))
      (k : ℝ) (a := 0) (b := L)
    simp only [add_zero, hLadd] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hsq : ((k : ℝ) + v) ^ 2 - (k : ℝ) ^ 2 = 2 * (k : ℝ) * v + v ^ 2 := by ring
    have hsin : 𝒞        (2 * π * ((k : ℝ) + v)) = 𝒞        (2 * π * v) := by
      rw [show 2 * π * ((k : ℝ) + v) = 2 * π * v + (k : ℝ) * (2 * π) by ring]
      exact 𝓐                           _ k
    rw [hsq, hsin]
  rw [hshift]
  -- Define f(v) = √(2kv + v²) Φ((k+v)/U) and integrate by parts once via ibp_right_open
  let f : ℝ → ℝ := fun v => 𝒜         (2 * (k : ℝ) * v + v ^ 2) * phi (((k : ℝ) + v) / (U : ℝ))
  let f1 : ℝ → ℝ := fun v => ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2) * phi (((k : ℝ) + v) / (U : ℝ))
  let g2 : ℝ → ℝ := fun v => 𝒜         (2 * (k : ℝ) * v + v ^ 2) * (phi' (((k : ℝ) + v) / (U : ℝ)) / (U : ℝ))
  let f' : ℝ → ℝ := fun v => f1 v + g2 v
  have hf_cont : ContinuousOn f (Set.Icc 0 L) := by
    unfold f phi; fun_prop
  have hsq_pos : ∀ v ∈ Set.Ioc (0 : ℝ) L, 0 < 2 * (k : ℝ) * v + v ^ 2 := by
    intro v hv; nlinarith [hv.1, hkpos]
  have hf_deriv : ∀ v ∈ Set.Ioc (0 : ℝ) L, HasDerivAt f (f' v) v := by
    intro v hv
    have hp := hsq_pos v hv
    have d0 : HasDerivAt (fun t : ℝ => 2 * (k : ℝ) * t + t ^ 2) (2 * (k : ℝ) + 2 * v) v :=
      (((hasDerivAt_id v).const_mul (2 * (k : ℝ))).add (hasDerivAt_pow 2 v)).congr_deriv (by norm_num)
    have d1 : HasDerivAt (fun t : ℝ => 𝒜         (2 * (k : ℝ) * t + t ^ 2))
        (((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2)) v :=
      (d0.sqrt hp.ne').congr_deriv (by field_simp [(𝒢.mpr             hp).ne'])
    exact d1.mul (hasDerivAt_phi_add_div (k : ℝ) (U : ℝ) v)
  have hf1_int : IntervalIntegrable f1 volume 0 L := by
    have hinv : IntervalIntegrable (fun v : ℝ => (2 * 𝒜         (U : ℝ)) * v ^ (-1 / 2 : ℝ)) volume 0 L :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hm : AEStronglyMeasurable f1 (volume.restrict (𝓆        0 L)) := by
      have h1 : Measurable (fun v : ℝ => ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2)) :=
        (measurable_const.add measurable_id).div (𝒦.measurable.comp                   
          ((measurable_const.mul measurable_id).add (measurable_id.pow_const 2)))
      have h2 : Measurable (fun v : ℝ => phi (((k : ℝ) + v) / (U : ℝ))) := by
        unfold phi; fun_prop
      exact (h1.mul h2).aestronglyMeasurable
    refine hinv.mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [𝒶              hLpos.le] at hv
    have hvpos : 0 < v := hv.1
    have h1 : 1 ≤ ((k : ℝ) + v) / (U : ℝ) := (one_le_div hUpos).mpr (by linarith)
    have h2 : ((k : ℝ) + v) / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr (by dsimp only [L] at hv; linarith [hv.2])
    have hden_ge : 𝒜         (2 * (k : ℝ) * v) ≤ 𝒜         (2 * (k : ℝ) * v + v ^ 2) :=
      𝒱                 (by nlinarith)
    have hden_pos : 0 < 𝒜         (2 * (k : ℝ) * v) := 𝒢.mpr             (by positivity)
    rw [𝒵               ]
    dsimp only [f1]
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_nonneg (𝒩                _),
      abs_of_nonneg (phi_nonneg _)]
    have hstep : ((k : ℝ) + v) / 𝒜         (2 * (k : ℝ) * v + v ^ 2) * phi (((k : ℝ) + v) / (U : ℝ)) ≤
        (2 * (U : ℝ)) / 𝒜         (2 * (k : ℝ) * v) * 1 := by
      refine mul_le_mul (div_le_div₀ (by positivity) (by dsimp only [L] at hv; linarith [hv.2]) hden_pos hden_ge)
        (phi_le_one h1 h2) (phi_nonneg _) (by positivity)
    refine hstep.trans ?_
    rw [mul_one, 𝒿             (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)),
      div_eq_mul_inv, mul_inv]
    have hv_pow : (𝒜         v)⁻¹ = v ^ (-1 / 2 : ℝ) := by
      rw [𝒹                , ← 𝓍             hvpos.le]; ring_nf
    rw [hv_pow]
    have hsq2k : 𝒜         (U : ℝ) ≤ 𝒜         (2 * (k : ℝ)) := 𝒱                 (by linarith)
    have hsu : (0 : ℝ) < 𝒜         (U : ℝ) := 𝒢.mpr             hUpos
    have hquot : 2 * (U : ℝ) * (𝒜         (2 * (k : ℝ)))⁻¹ ≤ 2 * 𝒜         (U : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (𝒢.mpr             (by positivity))]
      have : 2 * 𝒜         (U : ℝ) * 𝒜         (U : ℝ) = 2 * (U : ℝ) := by
        rw [mul_assoc, 𝓑                  hUpos.le]
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hquot (𝓌                hvpos.le _)
  have hg2_cont : Continuous g2 := by unfold g2 phi'; fun_prop
  have hf'_int : IntervalIntegrable f' volume 0 L := hf1_int.add (hg2_cont.intervalIntegrable 0 L)
  have hgs : ∀ v ∈ Set.Icc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => -𝒥        (2 * π * t) / (2 * π)) (𝒞        (2 * π * v)) v := by
    intro v _
    exact ((hasDerivAt_cos_mul_const (2 * π) v).neg.div_const (2 * π)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  have hibp := ibp_right_open hLpos hf_cont hf_deriv hf'_int hgs
    (𝒪.comp                   (continuous_const.mul continuous_id)).continuousOn
    ((𝒷.comp                   (continuous_const.mul continuous_id)).neg.div_const (2 * π)).continuousOn
  have hf0 : f 0 = 0 := by simp [f]
  have hfL : f L = 0 := by
    have h2 : ((k : ℝ) + L) / (U : ℝ) = 2 := by
      dsimp only [L]; field_simp [hUpos.ne']; ring
    simp [f, h2, phi_two]
  rw [hf0, hfL, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hmain_eq : ∫ v in (0 : ℝ)..L, f v * 𝒞        (2 * π * v) =
      (1 / (2 * π)) * (∫ v in (0 : ℝ)..L, f1 v * 𝒥        (2 * π * v)) +
      (1 / (2 * π)) * (∫ v in (0 : ℝ)..L, g2 v * 𝒥        (2 * π * v)) := by
    rw [hibp, ← intervalIntegral.integral_neg]
    have hrew : ∀ v : ℝ, -(f' v * (-𝒥        (2 * π * v) / (2 * π))) =
        (1 / (2 * π)) * (f1 v * 𝒥        (2 * π * v)) + (1 / (2 * π)) * (g2 v * 𝒥        (2 * π * v)) := by
      intro v; dsimp only [f']; ring
    simp_rw [hrew]
    have hi1 : IntervalIntegrable (fun v => f1 v * 𝒥        (2 * π * v)) volume 0 L :=
      hf1_int.mul_continuousOn (𝒷.comp                   (continuous_const.mul continuous_id)).continuousOn
    have hi2 : IntervalIntegrable (fun v => g2 v * 𝒥        (2 * π * v)) volume 0 L :=
      (hg2_cont.mul (𝒷.comp                   (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hg2_lb : -4 ≤ (1 / (2 * π)) * ∫ v in (0 : ℝ)..L, g2 v * 𝒥        (2 * π * v) :=
    (abs_le.mp (cont_term_large_k_g2_bound hU hk1 hk2)).1
  have hf1_lb := cont_term_large_k_f1_bound hU hk1 hk2
  change _ ≤ ∫ v in (0 : ℝ)..L, f v * 𝒞        (2 * π * v)
  rw [hmain_eq]
  linarith

/-! ### Section 6: Sawtooth term bound (`1 ≤ k ≤ 2 * U - 1`) -/

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have hz := hasSum_zeta_two
  have h1 : ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    have hsub : ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ ∑ n ∈ range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro n hn; simp only [mem_Icc] at hn; exact mem_range.mpr (by omega)
    exact hsub.trans (hz.summable.sum_le_tsum (range (N + 1)) fun n _ => by positivity)
  rw [hz.tsum_eq] at h1
  have hpi4 : π < 3.4 := 𝔜.trans             (by norm_num)
  nlinarith [𝒾          ]

/-- Part A of `sawtooth_term_k`: L1 sawtooth-Fourier approximation error ≤ 1. -/
private lemma sawtooth_term_k_partA {U k : ℕ} (hU : 1 ≤ U) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 2 * U) :
    |∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)),
      (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox (U ^ 2) (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
        (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))| ≤ 1 := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by positivity
  set a : ℝ := max (U : ℝ) (k : ℝ)
  have ha_ge_U : (U : ℝ) ≤ a := le_max_left _ _
  have ha_ge_k : (k : ℝ) ≤ a := le_max_right _ _
  have ha_lt_2U : a < 2 * (U : ℝ) := by
    dsimp only [a]; rw [max_lt_iff]
    exact ⟨by linarith, by exact_mod_cast (show k < 2 * U by omega)⟩
  set N : ℕ := U ^ 2
  have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
  set x0 : ℝ := 𝒜         (a ^ 2 - (k : ℝ) ^ 2)
  set x1 : ℝ := 𝒜         ((2 * (U : ℝ)) ^ 2 - (k : ℝ) ^ 2)
  have hx0_nn : 0 ≤ x0 := 𝒩                _
  have hx0_lt_x1 : x0 < x1 := by
    apply 𝓀                 (by nlinarith [ha_ge_k, hkpos])
    nlinarith [ha_lt_2U, ha_ge_k, hkpos]
  have hx1_le : x1 ≤ 2 * (U : ℝ) := by
    rw [𝒻               ]; constructor <;> nlinarith [sq_nonneg (k : ℝ)]
  -- Substitution u(x) = √(k² + x²)
  let ufun : ℝ → ℝ := fun x => 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  let ufun' : ℝ → ℝ := fun x => x / 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  have hu_pos : ∀ x : ℝ, 0 < (k : ℝ) ^ 2 + x ^ 2 := fun x => by positivity
  have hu_deriv : ∀ x : ℝ, HasDerivAt ufun (ufun' x) x := by
    intro x
    have d0 : HasDerivAt (fun t : ℝ => (k : ℝ) ^ 2 + t ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).const_add ((k : ℝ) ^ 2)).congr_deriv (by norm_num)
    exact (d0.sqrt (hu_pos x).ne').congr_deriv (by dsimp only [ufun']; field_simp [(𝒢.mpr             (hu_pos x)).ne'])
  have hu_x0 : ufun x0 = a := by
    dsimp only [ufun, x0]
    rw [𝒰            (by nlinarith [ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (hkpos.le.trans ha_ge_k)
  have hu_x1 : ufun x1 = 2 * (U : ℝ) := by
    dsimp only [ufun, x1]
    rw [𝒰            (by nlinarith [ha_lt_2U, ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (by linarith)
  have hu_inv : ∀ x : ℝ, 0 ≤ x → 𝒜         ((ufun x) ^ 2 - (k : ℝ) ^ 2) = x := by
    intro x hx
    dsimp only [ufun]
    rw [𝒰            (hu_pos x).le, add_sub_cancel_left]
    exact 𝒽            hx
  -- Split psi = (psi - trigApprox N) + trigApprox N
  have hpsi_m : Measurable (fun u : ℝ => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) :=
    (measurable_fract.sub measurable_const).comp
      (𝒦.measurable.comp                    ((measurable_id.pow_const 2).sub measurable_const))
  have htrig_c : Continuous (trigApprox N) := by
    unfold trigApprox
    refine continuous_neg.comp (continuous_finsetSum _ fun n _ => ?_)
    exact (𝒪.comp                   (continuous_const.mul continuous_id)).div_const _
  have htrig_comp_c : Continuous (fun u : ℝ => trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) :=
    htrig_c.comp (𝒦.comp                    ((continuous_id.pow 2).sub continuous_const))
  have hweight_c : Continuous (fun u : ℝ => phi (u / (U : ℝ)) * 𝒞        (2 * π * u)) := by
    unfold phi; fun_prop
  have hweight_bdd : ∀ u ∈ Set.Icc a (2 * (U : ℝ)), |phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤ 1 := by
    intro u hu
    have h1 : 1 ≤ u / (U : ℝ) := (one_le_div hUpos).mpr (ha_ge_U.trans hu.1)
    have h2 : u / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu.2
    rw [abs_mul, abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_mul (phi_le_one h1 h2) (𝒴                   _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hint_diff : IntervalIntegrable
      (fun u => (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
        (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))) volume a (2 * (U : ℝ)) := by
    have hm : AEStronglyMeasurable (fun u =>
        (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
        (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))) (volume.restrict (𝓆        a (2 * (U : ℝ)))) :=
      ((hpsi_m.sub htrig_comp_c.measurable).mul hweight_c.measurable).aestronglyMeasurable
    refine (intervalIntegrable_const (c := 1 + (N : ℝ))).mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [𝒶              ha_lt_2U.le] at hu
    rw [𝒵               , abs_mul]
    have hw := hweight_bdd u ⟨hu.1.le, hu.2⟩
    have hp : |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ 1 := by
      unfold psi; rw [abs_le]; constructor <;> linarith [𝓂                (𝒜         (u ^ 2 - (k : ℝ) ^ 2)),
        𝓃                (𝒜         (u ^ 2 - (k : ℝ) ^ 2))]
    have ht : |trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ (N : ℝ) := by
      unfold trigApprox; rw [abs_neg]
      calc |∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) / (π * (n : ℝ))|
          ≤ ∑ n ∈ Icc 1 N, |𝒞        (2 * π * (n : ℝ) * 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) / (π * (n : ℝ))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < π * n), div_le_one (by positivity)]
            exact (𝒴                   _).trans (by nlinarith [𝒯               ])
        _ = (N : ℝ) := by simp
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans ((abs_sub _ _).trans (add_le_add hp ht))
  have hstep1 : |∫ u in a..(2 * (U : ℝ)),
      (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
        (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))| ≤
      ∫ u in a..(2 * (U : ℝ)), |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| := by
    have hint_abs : IntervalIntegrable
        (fun u => |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))|)
        volume a (2 * (U : ℝ)) := by
      have hm : AEStronglyMeasurable
          (fun u => |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))|)
          (volume.restrict (𝓆        a (2 * (U : ℝ)))) :=
        (hpsi_m.sub htrig_comp_c.measurable).abs.aestronglyMeasurable
      refine (intervalIntegrable_const (c := 1 + (N : ℝ))).mono_fun' hm ?_
      filter_upwards with u
      rw [𝒵               , abs_abs]
      have hp : |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ 1 := by
        unfold psi; rw [abs_le]; constructor <;> linarith [𝓂                (𝒜         (u ^ 2 - (k : ℝ) ^ 2)),
          𝓃                (𝒜         (u ^ 2 - (k : ℝ) ^ 2))]
      have ht : |trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ (N : ℝ) := by
        unfold trigApprox; rw [abs_neg]
        calc |∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) / (π * (n : ℝ))|
            ≤ ∑ n ∈ Icc 1 N, |𝒞        (2 * π * (n : ℝ) * 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) / (π * (n : ℝ))| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
              refine sum_le_sum fun n hn => ?_
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < π * n), div_le_one (by positivity)]
              exact (𝒴                   _).trans (by nlinarith [𝒯               ])
          _ = (N : ℝ) := by simp
      exact (abs_sub _ _).trans (add_le_add hp ht)
    calc |∫ u in a..(2 * (U : ℝ)),
            (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
              (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))|
        ≤ ∫ u in a..(2 * (U : ℝ)),
            |(psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
              (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))| :=
          intervalIntegral.abs_integral_le_integral_abs ha_lt_2U.le
      _ ≤ ∫ u in a..(2 * (U : ℝ)),
            |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| := by
          refine intervalIntegral.integral_mono_on ha_lt_2U.le hint_diff.abs hint_abs fun u hu => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hweight_bdd u hu)
  -- Change of variables on Ioo x0 x1 -> Ioo a (2U)
  have hcov : ∫ u in a..(2 * (U : ℝ)), |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| =
      ∫ x in x0..x1, ufun' x * |psi x - trigApprox N x| := by
    rw [intervalIntegral.integral_of_le ha_lt_2U.le, intervalIntegral.integral_of_le hx0_lt_x1.le,
      ← 𝓒                                   𝓚                          , ← 𝓒                                   𝓚                          ]
    have himg : ufun '' Set.Ioo x0 x1 = Set.Ioo a (2 * (U : ℝ)) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        have hx0' : 0 ≤ x := hx0_nn.trans h1.le
        have hlt1 : a < ufun x := by
          rw [← hu_x0]; exact 𝓀                 (hu_pos x0).le (by nlinarith)
        have hlt2 : ufun x < 2 * (U : ℝ) := by
          rw [← hu_x1]; exact 𝓀                 (hu_pos x).le (by nlinarith)
        exact ⟨hlt1, hlt2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨𝒜         (u ^ 2 - (k : ℝ) ^ 2), ⟨?_, ?_⟩, ?_⟩
        · exact 𝓀                 (by nlinarith [ha_ge_k, hkpos]) (by nlinarith [ha_ge_k, hkpos])
        · exact 𝓀                 (by nlinarith [ha_ge_k, hkpos, h1]) (by nlinarith [ha_ge_k, hkpos, h1, h2])
        · dsimp only [ufun]
          rw [𝒰            (by nlinarith [ha_ge_k, hkpos, h1]), add_sub_cancel]
          exact 𝒽            (by linarith [ha_ge_k, hkpos, h1])
    have hinj : Set.InjOn ufun (Set.Ioo x0 x1) := by
      intro x hx y hy hxy
      have hx0' : 0 ≤ x := hx0_nn.trans hx.1.le
      have hy0' : 0 ≤ y := hx0_nn.trans hy.1.le
      have hsq := congrArg (fun t => t ^ 2) hxy
      dsimp only [ufun] at hsq
      rw [𝒰            (hu_pos x).le, 𝒰            (hu_pos y).le] at hsq
      nlinarith
    rw [← himg, 𝔄                                                       measurableSet_Ioo
      (fun x _ => (hu_deriv x).hasDerivWithinAt) hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx0' : 0 ≤ x := hx0_nn.trans hx.1.le
    rw [smul_eq_mul, abs_of_nonneg (div_nonneg hx0' (𝒩                _)), hu_inv x hx0']
  have hstep2 : ∫ x in x0..x1, ufun' x * |psi x - trigApprox N x| ≤
      ∫ x in (0 : ℝ)..((2 * U : ℕ) : ℝ), |psi x - trigApprox N x| := by
    have hint_full : IntervalIntegrable (fun x : ℝ => |psi x - trigApprox N x|) volume 0 ((2 * U : ℕ) : ℝ) := by
      have hm : AEStronglyMeasurable (fun x : ℝ => |psi x - trigApprox N x|)
          (volume.restrict (𝓆        0 ((2 * U : ℕ) : ℝ))) :=
        ((measurable_fract.sub measurable_const).sub htrig_c.measurable).abs.aestronglyMeasurable
      refine (intervalIntegrable_const (c := 1 + (N : ℝ))).mono_fun' hm ?_
      filter_upwards with x
      rw [𝒵               , abs_abs]
      have hp : |psi x| ≤ 1 := by
        unfold psi; rw [abs_le]; constructor <;> linarith [𝓂                x, 𝓃                x]
      have ht : |trigApprox N x| ≤ (N : ℝ) := by
        unfold trigApprox; rw [abs_neg]
        calc |∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))|
            ≤ ∑ n ∈ Icc 1 N, |𝒞        (2 * π * (n : ℝ) * x) / (π * (n : ℝ))| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
              refine sum_le_sum fun n hn => ?_
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < π * n), div_le_one (by positivity)]
              exact (𝒴                   _).trans (by nlinarith [𝒯               ])
          _ = (N : ℝ) := by simp
      exact (abs_sub _ _).trans (add_le_add hp ht)
    have hint_sub : IntervalIntegrable (fun x : ℝ => |psi x - trigApprox N x|) volume x0 x1 :=
      hint_full.mono_set (by
        rw [𝒲              hx0_lt_x1.le, 𝒲              (𝒬               _)]
        exact Set.Icc_subset_Icc hx0_nn (by push_cast; exact hx1_le))
    have hint_mul : IntervalIntegrable (fun x => ufun' x * |psi x - trigApprox N x|) volume x0 x1 :=
      (hint_sub.mul_continuousOn (by
        unfold ufun'
        exact (continuous_id.div (𝒦.comp                    (continuous_const.add (continuous_id.pow 2)))
          fun x => (𝒢.mpr             (hu_pos x)).ne').continuousOn)).congr fun x _ => mul_comm _ _
    calc ∫ x in x0..x1, ufun' x * |psi x - trigApprox N x|
        ≤ ∫ x in x0..x1, |psi x - trigApprox N x| := by
          refine intervalIntegral.integral_mono_on hx0_lt_x1.le hint_mul hint_sub fun x hx => ?_
          have hle1 : ufun' x ≤ 1 := by
            dsimp only [ufun']
            rw [div_le_one (𝒢.mpr             (hu_pos x)), 𝓅            (hx0_nn.trans hx.1) (hu_pos x).le]
            nlinarith [sq_nonneg (k : ℝ)]
          exact mul_le_of_le_one_left (abs_nonneg _) hle1
      _ ≤ ∫ x in (0 : ℝ)..((2 * U : ℕ) : ℝ), |psi x - trigApprox N x| := by
          rw [intervalIntegral.integral_of_le hx0_lt_x1.le, intervalIntegral.integral_of_le (𝒬               _)]
          refine setIntegral_mono_set (hint_full.1)
            (𝓋                           fun x => abs_nonneg _)
            (𝓋                           (Set.Ioc_subset_Ioc hx0_nn (by push_cast; exact hx1_le)))
  have hstep3 := sawtooth_l1_on_interval (2 * U) N hN1
  have hle1 : ((2 * U : ℕ) : ℝ) / (π * 𝒜         N) ≤ 1 := by
    have hsqN : 𝒜         N = (U : ℝ) := by
      dsimp only [N]; push_cast; exact 𝒽            hUpos.le
    rw [hsqN, Nat.cast_mul, Nat.cast_ofNat, div_le_one (by positivity)]
    nlinarith [𝒯               ]
  exact hstep1.trans (hcov ▸ (hstep2.trans (hstep3.trans hle1)))

/-- Mode-by-mode oscillatory IBP bound for `sawtooth_term_k`. -/
private lemma sawtooth_term_k_mode {U k n : ℕ} (hU : 1 ≤ U) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 2 * U) (hn1 : 1 ≤ n) :
    |∫ x in (𝒜         ((max (U : ℝ) (k : ℝ)) ^ 2 - (k : ℝ) ^ 2))..(𝒜         ((2 * (U : ℝ)) ^ 2 - (k : ℝ) ^ 2)),
      (phi (𝒜         ((k : ℝ) ^ 2 + x ^ 2) / (U : ℝ)) * (x / 𝒜         ((k : ℝ) ^ 2 + x ^ 2))) *
        (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * 𝒜         ((k : ℝ) ^ 2 + x ^ 2)))| ≤
      (if n = 1 then 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else 2 / (n : ℝ)) + 1 / (n : ℝ) := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by positivity
  set a : ℝ := max (U : ℝ) (k : ℝ)
  have ha_ge_U : (U : ℝ) ≤ a := le_max_left _ _
  have ha_ge_k : (k : ℝ) ≤ a := le_max_right _ _
  have ha_lt_2U : a < 2 * (U : ℝ) := by
    dsimp only [a]; rw [max_lt_iff]
    exact ⟨by linarith, by exact_mod_cast (show k < 2 * U by omega)⟩
  set x0 : ℝ := 𝒜         (a ^ 2 - (k : ℝ) ^ 2)
  set x1 : ℝ := 𝒜         ((2 * (U : ℝ)) ^ 2 - (k : ℝ) ^ 2)
  have hx0_nn : 0 ≤ x0 := 𝒩                _
  have hx0_lt_x1 : x0 < x1 := by
    apply 𝓀                 (by nlinarith [ha_ge_k, hkpos])
    nlinarith [ha_lt_2U, ha_ge_k, hkpos]
  have hx1_le : x1 ≤ 2 * (U : ℝ) := by
    rw [𝒻               ]; constructor <;> nlinarith [sq_nonneg (k : ℝ)]
  let ufun : ℝ → ℝ := fun x => 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  let ufun' : ℝ → ℝ := fun x => x / 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  have hu_pos : ∀ x : ℝ, 0 < (k : ℝ) ^ 2 + x ^ 2 := fun x => by positivity
  have hu_deriv : ∀ x : ℝ, HasDerivAt ufun (ufun' x) x := by
    intro x
    have d0 : HasDerivAt (fun t : ℝ => (k : ℝ) ^ 2 + t ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).const_add ((k : ℝ) ^ 2)).congr_deriv (by norm_num)
    exact (d0.sqrt (hu_pos x).ne').congr_deriv (by dsimp only [ufun']; field_simp [(𝒢.mpr             (hu_pos x)).ne'])
  have hu_x0 : ufun x0 = a := by
    dsimp only [ufun, x0]
    rw [𝒰            (by nlinarith [ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (hkpos.le.trans ha_ge_k)
  have hu_x1 : ufun x1 = 2 * (U : ℝ) := by
    dsimp only [ufun, x1]
    rw [𝒰            (by nlinarith [ha_lt_2U, ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (by linarith)
  let g : ℝ → ℝ := fun x => phi (ufun x / (U : ℝ)) * ufun' x
  let g' : ℝ → ℝ := fun x =>
    (phi' (ufun x / (U : ℝ)) / (U : ℝ)) * (ufun' x) ^ 2 +
    phi (ufun x / (U : ℝ)) * ((k : ℝ) ^ 2 / (ufun x) ^ 3)
  have huf_cont : Continuous ufun := 𝒦.comp                    (continuous_const.add (continuous_id.pow 2))
  have huf'_cont : Continuous ufun' := continuous_id.div huf_cont fun x => (𝒢.mpr             (hu_pos x)).ne'
  have hu'_deriv : ∀ x : ℝ, HasDerivAt ufun' ((k : ℝ) ^ 2 / (ufun x) ^ 3) x := by
    intro x
    have hsp : 0 < ufun x := 𝒢.mpr             (hu_pos x)
    refine ((hasDerivAt_id x).div (hu_deriv x) hsp.ne').congr_deriv ?_
    have hsq2 : (ufun x) ^ 2 = (k : ℝ) ^ 2 + x ^ 2 := 𝒰            (hu_pos x).le
    dsimp only [id_eq, ufun', ufun] at hsq2 hsp ⊢
    field_simp [hsp.ne']
    nlinarith only [hsq2]
  have hg_cont : Continuous g := (continuous_phi.comp (huf_cont.div_const _)).mul huf'_cont
  have hg_deriv : ∀ x ∈ 𝒳        x0 x1, HasDerivAt g (g' x) x := by
    intro x _
    have d1 : HasDerivAt (fun t => phi (ufun t / (U : ℝ))) (phi' (ufun x / (U : ℝ)) * (ufun' x / (U : ℝ))) x := by
      simpa only [𝓊                ] using (hasDerivAt_phi (ufun x / (U : ℝ))).comp x ((hu_deriv x).div_const (U : ℝ))
    exact (d1.mul (hu'_deriv x)).congr_deriv (by dsimp only [g']; ring)
  have hg'_cont : Continuous g' :=
    (((continuous_phi'.comp (huf_cont.div_const _)).div_const _).mul (huf'_cont.pow 2)).add
      ((continuous_phi.comp (huf_cont.div_const _)).mul (continuous_const.div (huf_cont.pow 3)
        fun x => pow_ne_zero 3 (𝒢.mpr             (hu_pos x)).ne'))
  have hgx0 : g x0 = 0 := by
    dsimp only [g, ufun']; rw [hu_x0]
    by_cases hUk : (k : ℝ) ≤ (U : ℝ)
    · have haU : a = (U : ℝ) := max_eq_left hUk
      rw [haU, div_self hUpos.ne', phi_one, zero_mul]
    · have hak : a = (k : ℝ) := max_eq_right (le_of_not_ge hUk)
      have hx0_zero : x0 = 0 := by simp [x0, hak]
      simp [hx0_zero]
  have hgx1 : g x1 = 0 := by
    dsimp only [g]; rw [hu_x1, mul_div_cancel_right₀ (2 : ℝ) hUpos.ne', phi_two, zero_mul]
  have hg_bdd : ∀ x ∈ Set.Icc x0 x1, |g x| ≤ 1 := by
    intro x hx
    have hxnn : 0 ≤ x := hx0_nn.trans hx.1
    have hu_ge : (U : ℝ) ≤ ufun x := by
      have : a ≤ ufun x := by rw [← hu_x0]; exact 𝒱                 (by nlinarith only [hx.1, hx0_nn])
      exact ha_ge_U.trans this
    have hu_le : ufun x ≤ 2 * (U : ℝ) := by
      rw [← hu_x1]; exact 𝒱                 (by nlinarith only [hx.2, hxnn])
    have h1 : 1 ≤ ufun x / (U : ℝ) := (one_le_div hUpos).mpr hu_ge
    have h2 : ufun x / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu_le
    have hu'1 : |ufun' x| ≤ 1 := by
      dsimp only [ufun']
      rw [abs_div, abs_of_nonneg hxnn, abs_of_pos (𝒢.mpr             (hu_pos x)),
        div_le_one (𝒢.mpr             (hu_pos x)), 𝓅            hxnn (hu_pos x).le]
      nlinarith only [sq_nonneg (k : ℝ)]
    dsimp only [g]; rw [abs_mul, abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_mul (phi_le_one h1 h2) hu'1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hg'_int_le : ∫ x in x0..x1, |g' x| ≤ 5 := by
    have hbd : ∀ x ∈ Set.Icc x0 x1, |g' x| ≤ 2 / (U : ℝ) + (k : ℝ) ^ 2 / (ufun x) ^ 3 := by
      intro x hx
      have hxnn : 0 ≤ x := hx0_nn.trans hx.1
      have hu_ge : (U : ℝ) ≤ ufun x :=
        ha_ge_U.trans (by rw [← hu_x0]; exact 𝒱                 (by nlinarith only [hx.1, hx0_nn]))
      have hu_le : ufun x ≤ 2 * (U : ℝ) := by
        rw [← hu_x1]; exact 𝒱                 (by nlinarith only [hx.2, hxnn])
      have h1 : 1 ≤ ufun x / (U : ℝ) := (one_le_div hUpos).mpr hu_ge
      have h2 : ufun x / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu_le
      have hu'2 : (ufun' x) ^ 2 ≤ 1 := by
        dsimp only [ufun']
        rw [div_pow, 𝒰            (hu_pos x).le, div_le_one (hu_pos x)]
        nlinarith only [sq_nonneg (k : ℝ)]
      have ht1 : |(phi' (ufun x / (U : ℝ)) / (U : ℝ)) * (ufun' x) ^ 2| ≤ 2 / (U : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos hUpos, abs_of_nonneg (sq_nonneg (ufun' x))]
        exact (mul_le_of_le_one_right (by positivity) hu'2).trans
          (div_le_div_of_nonneg_right (abs_phi'_le_two h1 h2) hUpos.le)
      have ht2 : |phi (ufun x / (U : ℝ)) * ((k : ℝ) ^ 2 / (ufun x) ^ 3)| ≤ (k : ℝ) ^ 2 / (ufun x) ^ 3 := by
        rw [abs_mul, abs_of_nonneg (phi_nonneg _), abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity) (phi_le_one h1 h2)
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hint_r : IntervalIntegrable (fun x => (k : ℝ) ^ 2 / (ufun x) ^ 3) volume x0 x1 :=
      (continuous_const.div ((𝒦.comp                    (continuous_const.add (continuous_id.pow 2))).pow 3)
        fun x => pow_ne_zero 3 (𝒢.mpr             (hu_pos x)).ne').intervalIntegrable _ _
    have hint_r_val : ∫ x in x0..x1, (k : ℝ) ^ 2 / (ufun x) ^ 3 = ufun' x1 - ufun' x0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu'_deriv x) hint_r
    calc ∫ x in x0..x1, |g' x|
        ≤ ∫ x in x0..x1, (2 / (U : ℝ) + (k : ℝ) ^ 2 / (ufun x) ^ 3) :=
          intervalIntegral.integral_mono_on hx0_lt_x1.le (hg'_cont.abs.intervalIntegrable _ _)
            (intervalIntegrable_const.add hint_r) hbd
      _ = (2 / (U : ℝ)) * (x1 - x0) + (ufun' x1 - ufun' x0) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_r,
            intervalIntegral.integral_const, hint_r_val, smul_eq_mul]; ring
      _ ≤ 4 + 1 := by
          have h1 : (2 / (U : ℝ)) * (x1 - x0) ≤ 4 := by
            have : x1 - x0 ≤ 2 * (U : ℝ) := by linarith
            calc (2 / (U : ℝ)) * (x1 - x0) ≤ (2 / (U : ℝ)) * (2 * (U : ℝ)) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = 4 := by field_simp [hUpos.ne']; ring
          have h2 : ufun' x1 - ufun' x0 ≤ 1 := by
            have h1' : ufun' x1 ≤ 1 := by
              dsimp only [ufun']
              rw [div_le_one (𝒢.mpr             (hu_pos x1)), 𝓅            (hx0_nn.trans hx0_lt_x1.le) (hu_pos x1).le]
              nlinarith only [sq_nonneg (k : ℝ)]
            have h0' : 0 ≤ ufun' x0 := div_nonneg hx0_nn (𝒩                _)
            linarith
          linarith
      _ = 5 := by norm_num
  change |∫ x in x0..x1, g x * (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x))| ≤ _
  have hprod_cos : ∀ x : ℝ, g x * (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x)) =
      (1 / 2 : ℝ) * (g x * 𝒥        (2 * π * ((n : ℝ) * x - ufun x))) -
      (1 / 2 : ℝ) * (g x * 𝒥        (2 * π * ((n : ℝ) * x + ufun x))) := by
    intro x
    have h1 := 𝓿            (2 * π * (n : ℝ) * x) (2 * π * ufun x)
    have h2 := 𝔀            (2 * π * (n : ℝ) * x) (2 * π * ufun x)
    have ha : 2 * π * (n : ℝ) * x - 2 * π * ufun x = 2 * π * ((n : ℝ) * x - ufun x) := by ring
    have hb : 2 * π * (n : ℝ) * x + 2 * π * ufun x = 2 * π * ((n : ℝ) * x + ufun x) := by ring
    rw [ha] at h1; rw [hb] at h2
    have hsin : 𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x) =
        (𝒥        (2 * π * ((n : ℝ) * x - ufun x)) - 𝒥        (2 * π * ((n : ℝ) * x + ufun x))) / 2 := by
      linarith
    rw [hsin]; ring
  simp_rw [hprod_cos]
  have hint_m : IntervalIntegrable (fun x => g x * 𝒥        (2 * π * ((n : ℝ) * x - ufun x))) volume x0 x1 :=
    (hg_cont.mul (𝒷.comp                   (continuous_const.mul ((continuous_const.mul continuous_id).sub huf_cont)))).intervalIntegrable _ _
  have hint_p : IntervalIntegrable (fun x => g x * 𝒥        (2 * π * ((n : ℝ) * x + ufun x))) volume x0 x1 :=
    (hg_cont.mul (𝒷.comp                   (continuous_const.mul ((continuous_const.mul continuous_id).add huf_cont)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hint_m.const_mul _) (hint_p.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Bound plus phase φ_+(x) = n*x + ufun x with m_+ = n
  have hplus : |∫ x in x0..x1, g x * 𝒥        (2 * π * ((n : ℝ) * x + ufun x))| ≤ 2 / (n : ℝ) := by
    have hibp := ibp_oscillatory_cos hx0_lt_x1.le (by positivity : (0 : ℝ) < n) zero_le_one
      hg_deriv (hg'_cont.intervalIntegrable _ _) hgx0 hgx1 hg_bdd
      (φ := fun x => (n : ℝ) * x + ufun x)
      (φ' := fun x => (n : ℝ) + ufun' x)
      (φ'' := fun x => (k : ℝ) ^ 2 / (ufun x) ^ 3)
      (fun x _ => by
        have d1 : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) x := by simpa using (hasDerivAt_id x).const_mul (n : ℝ)
        exact d1.add (hu_deriv x))
      (fun x _ => (hu'_deriv x).const_add (n : ℝ))
      (by unfold ufun'; exact (continuous_const.add (continuous_id.div
            (𝒦.comp                    (continuous_const.add (continuous_id.pow 2)))
            fun x => (𝒢.mpr             (hu_pos x)).ne')).continuousOn)
      (by unfold ufun; exact (continuous_const.div ((𝒦.comp                    (continuous_const.add (continuous_id.pow 2))).pow 3)
            fun x => pow_ne_zero 3 (𝒢.mpr             (hu_pos x)).ne').continuousOn)
      (fun x hx => by
        have : 0 ≤ ufun' x := div_nonneg (hx0_nn.trans hx.1) (𝒩                _)
        linarith)
      (Or.inl fun x _ => by positivity)
    have hstep : (1 / (2 * π * (n : ℝ))) * (∫ x in x0..x1, |g' x|) + 1 / (2 * π * (n : ℝ)) ≤ 2 / (n : ℝ) := by
      have h1 : (1 / (2 * π * (n : ℝ))) * (∫ x in x0..x1, |g' x|) + 1 / (2 * π * (n : ℝ)) ≤
          6 / (2 * π * (n : ℝ)) := by
        have h5 : (1 / (2 * π * (n : ℝ))) * (∫ x in x0..x1, |g' x|) ≤ (1 / (2 * π * (n : ℝ))) * 5 :=
          mul_le_mul_of_nonneg_left hg'_int_le (by positivity)
        have h6 : (1 / (2 * π * (n : ℝ))) * 5 + 1 / (2 * π * (n : ℝ)) = 6 / (2 * π * (n : ℝ)) := by ring
        linarith
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [𝒯               , (by positivity : (0 : ℝ) < n)]
    exact hibp.trans hstep
  -- Bound minus phase φ_-(x) = n*x - ufun x
  have hminus : |∫ x in x0..x1, g x * 𝒥        (2 * π * ((n : ℝ) * x - ufun x))| ≤
      if n = 1 then 8 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else 4 / (n : ℝ) := by
    split_ifs with hn_eq
    · subst hn_eq
      have hm : (0 : ℝ) < (k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2) := by positivity
      have hibp := ibp_oscillatory_cos hx0_lt_x1.le hm zero_le_one
        hg_deriv (hg'_cont.intervalIntegrable _ _) hgx0 hgx1 hg_bdd
        (φ := fun x => (1 : ℝ) * x - ufun x)
        (φ' := fun x => (1 : ℝ) - ufun' x)
        (φ'' := fun x => -((k : ℝ) ^ 2 / (ufun x) ^ 3))
        (fun x _ => by
          have d1 : HasDerivAt (fun t => (1 : ℝ) * t) (1 : ℝ) x := by simpa using (hasDerivAt_id x).const_mul (1 : ℝ)
          exact d1.sub (hu_deriv x))
        (fun x _ => ((hasDerivAt_const x (1 : ℝ)).sub (hu'_deriv x)).congr_deriv (by ring))
        (by unfold ufun'; exact (continuous_const.sub (continuous_id.div
              (𝒦.comp                    (continuous_const.add (continuous_id.pow 2)))
              fun x => (𝒢.mpr             (hu_pos x)).ne')).continuousOn)
        (by unfold ufun; exact (continuous_const.div ((𝒦.comp                    (continuous_const.add (continuous_id.pow 2))).pow 3)
              fun x => pow_ne_zero 3 (𝒢.mpr             (hu_pos x)).ne').neg.continuousOn)
        (fun x hx => by
          have hxnn : 0 ≤ x := hx0_nn.trans hx.1
          have hu_le : ufun x ≤ 2 * (U : ℝ) := by
            rw [← hu_x1]; exact 𝒱                 (by nlinarith only [hx.2, hxnn])
          have hsp : 0 < ufun x := 𝒢.mpr             (hu_pos x)
          have hdiff : 1 - ufun' x = (k : ℝ) ^ 2 / (ufun x * (ufun x + x)) := by
            have hsq2 : (ufun x) ^ 2 = (k : ℝ) ^ 2 + x ^ 2 := 𝒰            (hu_pos x).le
            have hadd_pos : 0 < ufun x + x := by linarith
            dsimp only [ufun', ufun] at hsq2 hsp hadd_pos ⊢
            field_simp [hsp.ne', hadd_pos.ne']
            nlinarith only [hsq2]
          rw [hdiff]
          have hden_le : ufun x * (ufun x + x) ≤ 8 * (U : ℝ) ^ 2 := by
            have hx_le : x ≤ 2 * (U : ℝ) := hx.2.trans hx1_le
            nlinarith only [hu_le, hx_le, hsp, hxnn, hUpos]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le)
        (Or.inr fun x _ => by
          have : 0 ≤ (k : ℝ) ^ 2 / (ufun x) ^ 3 := by positivity
          linarith)
      have hstep : (1 / (2 * π * ((k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2)))) * (∫ x in x0..x1, |g' x|) +
          1 / (2 * π * ((k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2))) ≤ 8 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        have h5 : (1 / (2 * π * ((k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2)))) * (∫ x in x0..x1, |g' x|) ≤
            (1 / (2 * π * ((k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2)))) * 5 :=
          mul_le_mul_of_nonneg_left hg'_int_le (by positivity)
        have h6 : (1 / (2 * π * ((k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2)))) * 5 +
            1 / (2 * π * ((k : ℝ) ^ 2 / (8 * (U : ℝ) ^ 2))) =
            (6 / (2 * π)) * (8 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
          field_simp [Real.pi_ne_zero, hkpos.ne', hUpos.ne']; ring
        have hpi1 : 6 / (2 * π) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [𝒯               ]
        have hle := mul_le_of_le_one_left (by positivity : 0 ≤ 8 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2) hpi1
        linarith
      simpa using hibp.trans hstep
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      have hibp := ibp_oscillatory_cos hx0_lt_x1.le hm zero_le_one
        hg_deriv (hg'_cont.intervalIntegrable _ _) hgx0 hgx1 hg_bdd
        (φ := fun x => (n : ℝ) * x - ufun x)
        (φ' := fun x => (n : ℝ) - ufun' x)
        (φ'' := fun x => -((k : ℝ) ^ 2 / (ufun x) ^ 3))
        (fun x _ => by
          have d1 : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) x := by simpa using (hasDerivAt_id x).const_mul (n : ℝ)
          exact d1.sub (hu_deriv x))
        (fun x _ => ((hasDerivAt_const x (n : ℝ)).sub (hu'_deriv x)).congr_deriv (by ring))
        (by unfold ufun'; exact (continuous_const.sub (continuous_id.div
              (𝒦.comp                    (continuous_const.add (continuous_id.pow 2)))
              fun x => (𝒢.mpr             (hu_pos x)).ne')).continuousOn)
        (by unfold ufun; exact (continuous_const.div ((𝒦.comp                    (continuous_const.add (continuous_id.pow 2))).pow 3)
              fun x => pow_ne_zero 3 (𝒢.mpr             (hu_pos x)).ne').neg.continuousOn)
        (fun x hx => by
          have hle1 : ufun' x ≤ 1 := by
            dsimp only [ufun']
            rw [div_le_one (𝒢.mpr             (hu_pos x)), 𝓅            (hx0_nn.trans hx.1) (hu_pos x).le]
            nlinarith only [sq_nonneg (k : ℝ)]
          linarith)
        (Or.inr fun x _ => by
          have : 0 ≤ (k : ℝ) ^ 2 / (ufun x) ^ 3 := by positivity
          linarith)
      have hstep : (1 / (2 * π * ((n : ℝ) / 2))) * (∫ x in x0..x1, |g' x|) +
          1 / (2 * π * ((n : ℝ) / 2)) ≤ 4 / (n : ℝ) := by
        have h5 : (1 / (2 * π * ((n : ℝ) / 2))) * (∫ x in x0..x1, |g' x|) ≤
            (1 / (2 * π * ((n : ℝ) / 2))) * 5 :=
          mul_le_mul_of_nonneg_left hg'_int_le (by positivity)
        have h6 : (1 / (2 * π * ((n : ℝ) / 2))) * 5 + 1 / (2 * π * ((n : ℝ) / 2)) =
            6 / (π * (n : ℝ)) := by field_simp [Real.pi_ne_zero, (by positivity : (n : ℝ) ≠ 0)]; ring
        have hle : 6 / (π * (n : ℝ)) ≤ 4 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [𝒯               , (by positivity : (0 : ℝ) < n)]
        linarith
      exact hibp.trans hstep
  have htri := abs_sub ((1 / 2 : ℝ) * ∫ x in x0..x1, g x * 𝒥        (2 * π * ((n : ℝ) * x - ufun x)))
    ((1 / 2 : ℝ) * ∫ x in x0..x1, g x * 𝒥        (2 * π * ((n : ℝ) * x + ufun x)))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  split_ifs at hminus ⊢
  · have hsum : (1 / 2 : ℝ) * (8 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2) + (1 / 2 : ℝ) * (2 / (n : ℝ)) =
        4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 + 1 / (n : ℝ) := by ring
    linarith
  · have hsum : (1 / 2 : ℝ) * (4 / (n : ℝ)) + (1 / 2 : ℝ) * (2 / (n : ℝ)) =
        2 / (n : ℝ) + 1 / (n : ℝ) := by ring
    linarith

/-- Part B of `sawtooth_term_k`: smooth Fourier series part via oscillatory IBP. -/
private lemma sawtooth_term_k_partB {U k : ℕ} (hU : 1 ≤ U) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 2 * U) :
    |∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)),
      trigApprox (U ^ 2) (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))| ≤
      4 + 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by positivity
  set a : ℝ := max (U : ℝ) (k : ℝ)
  have ha_ge_U : (U : ℝ) ≤ a := le_max_left _ _
  have ha_ge_k : (k : ℝ) ≤ a := le_max_right _ _
  have ha_lt_2U : a < 2 * (U : ℝ) := by
    dsimp only [a]; rw [max_lt_iff]
    exact ⟨by linarith, by exact_mod_cast (show k < 2 * U by omega)⟩
  set N : ℕ := U ^ 2
  have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
  set x0 : ℝ := 𝒜         (a ^ 2 - (k : ℝ) ^ 2)
  set x1 : ℝ := 𝒜         ((2 * (U : ℝ)) ^ 2 - (k : ℝ) ^ 2)
  have hx0_nn : 0 ≤ x0 := 𝒩                _
  have hx0_lt_x1 : x0 < x1 := by
    apply 𝓀                 (by nlinarith [ha_ge_k, hkpos])
    nlinarith [ha_lt_2U, ha_ge_k, hkpos]
  have hx1_le : x1 ≤ 2 * (U : ℝ) := by
    rw [𝒻               ]; constructor <;> nlinarith [sq_nonneg (k : ℝ)]
  -- Substitution u(x) = √(k² + x²)
  let ufun : ℝ → ℝ := fun x => 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  let ufun' : ℝ → ℝ := fun x => x / 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  have hu_pos : ∀ x : ℝ, 0 < (k : ℝ) ^ 2 + x ^ 2 := fun x => by positivity
  have hu_deriv : ∀ x : ℝ, HasDerivAt ufun (ufun' x) x := by
    intro x
    have d0 : HasDerivAt (fun t : ℝ => (k : ℝ) ^ 2 + t ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).const_add ((k : ℝ) ^ 2)).congr_deriv (by norm_num)
    exact (d0.sqrt (hu_pos x).ne').congr_deriv (by dsimp only [ufun']; field_simp [(𝒢.mpr             (hu_pos x)).ne'])
  have hu_x0 : ufun x0 = a := by
    dsimp only [ufun, x0]
    rw [𝒰            (by nlinarith [ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (hkpos.le.trans ha_ge_k)
  have hu_x1 : ufun x1 = 2 * (U : ℝ) := by
    dsimp only [ufun, x1]
    rw [𝒰            (by nlinarith [ha_lt_2U, ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (by linarith)
  have hu_inv : ∀ x : ℝ, 0 ≤ x → 𝒜         ((ufun x) ^ 2 - (k : ℝ) ^ 2) = x := by
    intro x hx
    dsimp only [ufun]
    rw [𝒰            (hu_pos x).le, add_sub_cancel_left]
    exact 𝒽            hx
  -- Split psi = (psi - trigApprox N) + trigApprox N
  have hpsi_m : Measurable (fun u : ℝ => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) :=
    (measurable_fract.sub measurable_const).comp
      (𝒦.measurable.comp                    ((measurable_id.pow_const 2).sub measurable_const))
  have htrig_c : Continuous (trigApprox N) := by
    unfold trigApprox
    refine continuous_neg.comp (continuous_finsetSum _ fun n _ => ?_)
    exact (𝒪.comp                   (continuous_const.mul continuous_id)).div_const _
  have htrig_comp_c : Continuous (fun u : ℝ => trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) :=
    htrig_c.comp (𝒦.comp                    ((continuous_id.pow 2).sub continuous_const))
  have hweight_c : Continuous (fun u : ℝ => phi (u / (U : ℝ)) * 𝒞        (2 * π * u)) := by
    unfold phi; fun_prop
  have hweight_bdd : ∀ u ∈ Set.Icc a (2 * (U : ℝ)), |phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤ 1 := by
    intro u hu
    have h1 : 1 ≤ u / (U : ℝ) := (one_le_div hUpos).mpr (ha_ge_U.trans hu.1)
    have h2 : u / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu.2
    rw [abs_mul, abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_mul (phi_le_one h1 h2) (𝒴                   _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  -- Change of variable u = ufun x on [x0, x1] (everything continuous!)
  have hcov2 : ∫ u in a..(2 * (U : ℝ)),
      trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi (u / (U : ℝ)) * 𝒞        (2 * π * u)) =
      ∫ x in x0..x1, trigApprox N x * (phi (ufun x / (U : ℝ)) * ufun' x) * 𝒞        (2 * π * ufun x) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := x0) (b := x1) (f := ufun) (f' := ufun')
      (g := fun u => trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi (u / (U : ℝ)) * 𝒞        (2 * π * u)))
      (fun x _ => hu_deriv x)
      (by unfold ufun'; exact (continuous_id.div (𝒦.comp                    (continuous_const.add (continuous_id.pow 2)))
            fun x => (𝒢.mpr             (hu_pos x)).ne').continuousOn)
      (htrig_comp_c.mul hweight_c)
    rw [hu_x0, hu_x1] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [𝒲              hx0_lt_x1.le] at hx
    dsimp only [𝔍                  ]
    rw [hu_inv x (hx0_nn.trans hx.1)]
    ring
  rw [hcov2]
  let g : ℝ → ℝ := fun x => phi (ufun x / (U : ℝ)) * ufun' x
  have huf_cont : Continuous ufun := 𝒦.comp                    (continuous_const.add (continuous_id.pow 2))
  have huf'_cont : Continuous ufun' := continuous_id.div huf_cont fun x => (𝒢.mpr             (hu_pos x)).ne'
  have hg_cont : Continuous g := (continuous_phi.comp (huf_cont.div_const _)).mul huf'_cont
  have hmode_bound : ∀ n ∈ Icc 1 N,
      |∫ x in x0..x1, g x * (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x))| ≤
        (if n = 1 then 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else 2 / (n : ℝ)) + 1 / (n : ℝ) :=
    fun n hn => sawtooth_term_k_mode hU hk1 hk2 (mem_Icc.mp hn).1
  -- Sum mode bounds weighted by 1 / (π * n)
  have hrew_sum : ∀ x : ℝ, trigApprox N x * (phi (ufun x / (U : ℝ)) * ufun' x) * 𝒞        (2 * π * ufun x) =
      ∑ n ∈ Icc 1 N, (-(1 / (π * (n : ℝ)))) * (g x * (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x))) := by
    intro x
    unfold trigApprox
    rw [neg_mul, neg_mul, sum_mul, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [g]; ring
  simp_rw [hrew_sum]
  rw [intervalIntegral.integral_finsetSum]
  · calc |∑ n ∈ Icc 1 N, ∫ x in x0..x1,
            (-(1 / (π * (n : ℝ)))) * (g x * (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x)))|
        ≤ ∑ n ∈ Icc 1 N, |∫ x in x0..x1,
            (-(1 / (π * (n : ℝ)))) * (g x * (𝒞        (2 * π * (n : ℝ) * x) * 𝒞        (2 * π * ufun x)))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 N, ((1 / (π * (n : ℝ))) *
            ((if n = 1 then 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else 2 / (n : ℝ)) + 1 / (n : ℝ))) := by
          refine sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
          rw [intervalIntegral.integral_const_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (π * n))]
          exact mul_le_mul_of_nonneg_left (hmode_bound n hn) (by positivity)
      _ ≤ ∑ n ∈ Icc 1 N, ((if n = 1 then 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else 0) + 2 / (n : ℝ) ^ 2) := by
          refine sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
          have hnR : (0 : ℝ) < n := by positivity
          have hpi1 : 1 / π ≤ 1 := (div_le_one 𝒾          ).mpr (by linarith [𝒯               ])
          split_ifs with heq
          · subst heq
            have h1 : (1 / (π * (1 : ℝ))) * (4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 + 1 / (1 : ℝ)) ≤
                4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 + 2 / (1 : ℝ) ^ 2 := by
              have ha : (1 / (π * 1)) * (4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤ 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
                rw [mul_one]; exact mul_le_of_le_one_left (by positivity) hpi1
              have hb : (1 / (π * 1)) * (1 / 1) ≤ 2 / (1 : ℝ) ^ 2 := by
                rw [mul_one, div_one, mul_one, one_pow, div_one]; linarith
              linarith
            simpa only [𝓠           ] using h1
          · have h2 : (1 / (π * (n : ℝ))) * (2 / (n : ℝ) + 1 / (n : ℝ)) = (3 / π) / (n : ℝ) ^ 2 := by
              field_simp [Real.pi_ne_zero, hnR.ne']; ring
            rw [h2, zero_add]
            have h3pi : 3 / π ≤ 2 := by rw [div_le_iff₀ 𝒾          ]; linarith [𝒯               ]
            exact div_le_div_of_nonneg_right h3pi (sq_nonneg _)
      _ = (∑ n ∈ Icc 1 N, if n = 1 then 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else (0 : ℝ)) +
          2 * ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [sum_add_distrib, mul_sum]
          congr 1; refine sum_congr rfl fun n _ => by ring
      _ ≤ 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 + 2 * 2 := by
          have h1 : (∑ n ∈ Icc 1 N, if n = 1 then 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 else (0 : ℝ)) =
              4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
            rw [sum_ite_eq', if_pos (mem_Icc.mpr ⟨le_rfl, hN1⟩)]
          rw [h1]
          linarith [sum_inv_sq_le_two N]
      _ = 4 + 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
  · intro n _
    exact ((hg_cont.mul ((𝒪.comp                   (continuous_const.mul continuous_id)).mul
      (𝒪.comp                   (continuous_const.mul huf_cont)))).const_mul _).intervalIntegrable _ _

private lemma sawtooth_term_k {U k : ℕ} (hU : 1 ≤ U) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 2 * U) :
    |∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)),
      psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤
      5 + 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hUpos : (0 : ℝ) < U := by positivity
  have hkpos : (0 : ℝ) < k := by positivity
  set a : ℝ := max (U : ℝ) (k : ℝ)
  have ha_ge_U : (U : ℝ) ≤ a := le_max_left _ _
  have ha_ge_k : (k : ℝ) ≤ a := le_max_right _ _
  have ha_lt_2U : a < 2 * (U : ℝ) := by
    dsimp only [a]; rw [max_lt_iff]
    exact ⟨by linarith, by exact_mod_cast (show k < 2 * U by omega)⟩
  set N : ℕ := U ^ 2
  have hN1 : 1 ≤ N := by dsimp only [N]; nlinarith
  set x0 : ℝ := 𝒜         (a ^ 2 - (k : ℝ) ^ 2)
  set x1 : ℝ := 𝒜         ((2 * (U : ℝ)) ^ 2 - (k : ℝ) ^ 2)
  have hx0_nn : 0 ≤ x0 := 𝒩                _
  have hx0_lt_x1 : x0 < x1 := by
    apply 𝓀                 (by nlinarith [ha_ge_k, hkpos])
    nlinarith [ha_lt_2U, ha_ge_k, hkpos]
  have hx1_le : x1 ≤ 2 * (U : ℝ) := by
    rw [𝒻               ]; constructor <;> nlinarith [sq_nonneg (k : ℝ)]
  -- Substitution u(x) = √(k² + x²)
  let ufun : ℝ → ℝ := fun x => 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  let ufun' : ℝ → ℝ := fun x => x / 𝒜         ((k : ℝ) ^ 2 + x ^ 2)
  have hu_pos : ∀ x : ℝ, 0 < (k : ℝ) ^ 2 + x ^ 2 := fun x => by positivity
  have hu_deriv : ∀ x : ℝ, HasDerivAt ufun (ufun' x) x := by
    intro x
    have d0 : HasDerivAt (fun t : ℝ => (k : ℝ) ^ 2 + t ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).const_add ((k : ℝ) ^ 2)).congr_deriv (by norm_num)
    exact (d0.sqrt (hu_pos x).ne').congr_deriv (by dsimp only [ufun']; field_simp [(𝒢.mpr             (hu_pos x)).ne'])
  have hu_x0 : ufun x0 = a := by
    dsimp only [ufun, x0]
    rw [𝒰            (by nlinarith [ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (hkpos.le.trans ha_ge_k)
  have hu_x1 : ufun x1 = 2 * (U : ℝ) := by
    dsimp only [ufun, x1]
    rw [𝒰            (by nlinarith [ha_lt_2U, ha_ge_k, hkpos]), add_sub_cancel]
    exact 𝒽            (by linarith)
  have hu_inv : ∀ x : ℝ, 0 ≤ x → 𝒜         ((ufun x) ^ 2 - (k : ℝ) ^ 2) = x := by
    intro x hx
    dsimp only [ufun]
    rw [𝒰            (hu_pos x).le, add_sub_cancel_left]
    exact 𝒽            hx
  -- Split psi = (psi - trigApprox N) + trigApprox N
  have hpsi_m : Measurable (fun u : ℝ => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) :=
    (measurable_fract.sub measurable_const).comp
      (𝒦.measurable.comp                    ((measurable_id.pow_const 2).sub measurable_const))
  have htrig_c : Continuous (trigApprox N) := by
    unfold trigApprox
    refine continuous_neg.comp (continuous_finsetSum _ fun n _ => ?_)
    exact (𝒪.comp                   (continuous_const.mul continuous_id)).div_const _
  have htrig_comp_c : Continuous (fun u : ℝ => trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) :=
    htrig_c.comp (𝒦.comp                    ((continuous_id.pow 2).sub continuous_const))
  have hweight_c : Continuous (fun u : ℝ => phi (u / (U : ℝ)) * 𝒞        (2 * π * u)) := by
    unfold phi; fun_prop
  have hweight_bdd : ∀ u ∈ Set.Icc a (2 * (U : ℝ)), |phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤ 1 := by
    intro u hu
    have h1 : 1 ≤ u / (U : ℝ) := (one_le_div hUpos).mpr (ha_ge_U.trans hu.1)
    have h2 : u / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu.2
    rw [abs_mul, abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_mul (phi_le_one h1 h2) (𝒴                   _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hint_diff : IntervalIntegrable
      (fun u => (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
        (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))) volume a (2 * (U : ℝ)) := by
    have hm : AEStronglyMeasurable (fun u =>
        (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
        (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))) (volume.restrict (𝓆        a (2 * (U : ℝ)))) :=
      ((hpsi_m.sub htrig_comp_c.measurable).mul hweight_c.measurable).aestronglyMeasurable
    refine (intervalIntegrable_const (c := 1 + (N : ℝ))).mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [𝒶              ha_lt_2U.le] at hu
    rw [𝒵               , abs_mul]
    have hw := hweight_bdd u ⟨hu.1.le, hu.2⟩
    have hp : |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ 1 := by
      unfold psi; rw [abs_le]; constructor <;> linarith [𝓂                (𝒜         (u ^ 2 - (k : ℝ) ^ 2)),
        𝓃                (𝒜         (u ^ 2 - (k : ℝ) ^ 2))]
    have ht : |trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ (N : ℝ) := by
      unfold trigApprox; rw [abs_neg]
      calc |∑ n ∈ Icc 1 N, 𝒞        (2 * π * (n : ℝ) * 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) / (π * (n : ℝ))|
          ≤ ∑ n ∈ Icc 1 N, |𝒞        (2 * π * (n : ℝ) * 𝒜         (u ^ 2 - (k : ℝ) ^ 2)) / (π * (n : ℝ))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < π * n), div_le_one (by positivity)]
            exact (𝒴                   _).trans (by nlinarith [𝒯               ])
        _ = (N : ℝ) := by simp
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans ((abs_sub _ _).trans (add_le_add hp ht))
  have hint_trig : IntervalIntegrable
      (fun u => trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi (u / (U : ℝ)) * 𝒞        (2 * π * u)))
      volume a (2 * (U : ℝ)) :=
    (htrig_comp_c.mul hweight_c).intervalIntegrable _ _
  have hsplit : ∫ u in a..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u) =
      (∫ u in a..(2 * (U : ℝ)),
        (psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) - trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) *
          (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))) +
      (∫ u in a..(2 * (U : ℝ)),
        trigApprox N (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * (phi (u / (U : ℝ)) * 𝒞        (2 * π * u))) := by
    rw [← intervalIntegral.integral_add hint_diff hint_trig]
    congr 1; ext u; ring
  rw [hsplit]
  have hpartA := sawtooth_term_k_partA hU hk1 hk2
  have hpartB := sawtooth_term_k_partB hU hk1 hk2
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Section 7: Final assembly and contradiction -/

/-- Exact indicator-to-interval integral reduction for `k ≤ 2 * U`. -/
private lemma integral_indicator_Ici {U k : ℕ} (_hU : 1 ≤ U) (hk : k ≤ 2 * U) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (max (U : ℝ) (k : ℝ)) (2 * (U : ℝ))) :
    ∫ u in (U : ℝ)..(2 * (U : ℝ)), (if (k : ℝ) ≤ u then f u else 0) =
      ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), f u := by
  have hUle : (U : ℝ) ≤ 2 * (U : ℝ) := by linarith
  have hmax_ge : (U : ℝ) ≤ max (U : ℝ) (k : ℝ) := le_max_left _ _
  have hmax_le : max (U : ℝ) (k : ℝ) ≤ 2 * (U : ℝ) := max_le hUle (by exact_mod_cast hk)
  have hzero : IntervalIntegrable (fun u => if (k : ℝ) ≤ u then f u else 0) volume (U : ℝ) (max (U : ℝ) (k : ℝ)) := by
    have hae : (fun u => if (k : ℝ) ≤ u then f u else 0) =ᵐ[volume.restrict (𝓆        (U : ℝ) (max (U : ℝ) (k : ℝ)))]
        (fun _ => (0 : ℝ)) := by
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (k : ℝ) := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with u hu hmem
      rw [𝒶              hmax_ge] at hmem
      have hlt : u < (k : ℝ) := by
        by_cases hUk : (k : ℝ) ≤ (U : ℝ)
        · have : max (U : ℝ) (k : ℝ) = (U : ℝ) := max_eq_left hUk
          rw [this] at hmem; linarith [hmem.1, hmem.2]
        · have : max (U : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right (le_of_not_ge hUk)
          rw [this] at hmem; exact lt_of_le_of_ne hmem.2 hu
      simp [not_le.mpr hlt]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae.symm
  have hpart2 : IntervalIntegrable (fun u => if (k : ℝ) ≤ u then f u else 0) volume (max (U : ℝ) (k : ℝ)) (2 * (U : ℝ)) := by
    refine hf.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [𝒶              hmax_le] at hu
    have hk_le : (k : ℝ) ≤ u := (le_max_right (U : ℝ) (k : ℝ)).trans hu.1.le
    simp [hk_le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hzero hpart2]
  have hi1 : ∫ u in (U : ℝ)..(max (U : ℝ) (k : ℝ)), (if (k : ℝ) ≤ u then f u else 0) = 0 := by
    have hae : ∀ᵐ u : ℝ ∂volume, u ∈ 𝓆        (U : ℝ) (max (U : ℝ) (k : ℝ)) →
        (if (k : ℝ) ≤ u then f u else 0) = 0 := by
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (k : ℝ) := by simp [ae_iff]
      filter_upwards [hne] with u hu hmem
      rw [𝒶              hmax_ge] at hmem
      have hlt : u < (k : ℝ) := by
        by_cases hUk : (k : ℝ) ≤ (U : ℝ)
        · have : max (U : ℝ) (k : ℝ) = (U : ℝ) := max_eq_left hUk
          rw [this] at hmem; linarith [hmem.1, hmem.2]
        · have : max (U : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right (le_of_not_ge hUk)
          rw [this] at hmem; exact lt_of_le_of_ne hmem.2 hu
      simp [not_le.mpr hlt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hi2 : ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), (if (k : ℝ) ≤ u then f u else 0) =
      ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), f u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [𝒲              hmax_le] at hu
    simp [(le_max_right (U : ℝ) (k : ℝ)).trans hu.1]
  rw [hi1, hi2, zero_add]

theorem h2_proof : OMA.R_arxiv_2607_10971_R1.H2 := by
  intro q hq κ hκ_lo hκ_hi C T hC hT
  by_contra hno
  push Not at hno
  set V : ℝ := unitBallVolume q
  -- Define constants for the asymptotic contradiction
  set c0 : ℝ := ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * (1 / 256) * (1 / (1000 * (q : ℝ))) ^ q
  have hc0_pos : 0 < c0 := by
    have h1 : (0 : ℝ) < 2 / 3 - 2 / π := by
      have hpi : (3 : ℝ) < π := 𝒯               
      rw [sub_pos, div_lt_div_iff₀ 𝒾           (by norm_num)]; linarith
    dsimp only [c0]; positivity
  set Cvol : ℝ := |V| * ((q + 1 : ℝ) * q * 2 ^ (q - 1) + 4 * (q + 1 : ℝ) * 2 ^ q + 4 * 2 ^ (q + 1))
  set Cerr : ℝ := Cvol + 86 * (3 : ℝ) ^ (2 * q) * 2 ^ q + 2 + 64 * (3 : ℝ) ^ (2 * q) * 4 ^ (q - 2)
  have hCerr_nn : 0 ≤ Cerr := by dsimp only [Cerr, Cvol]; positivity
  -- Choose a sufficiently large natural number U
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ_pos : 0 < κ := by linarith
  have hexp_pos : 0 < (2 * (q : ℝ) - 1 - κ) / 2 := by linarith
  -- As U → ∞, c0 * √U → ∞ and (C * 2^(κ/2)) * U^((κ - (2q-1))/2) → 0
  have ht1 : 𝓁              (fun U : ℕ => (U : ℝ) ^ (1 / 2 : ℝ)) 𝓈            𝓈            :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have ht2 : 𝓁              (fun U : ℕ => (U : ℝ) ^ ((2 * (q : ℝ) - 1 - κ) / 2)) 𝓈            𝓈            :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨U, hU_T, hU_q, hU_1, hU_2⟩ :=
    ((𝓦                          (𝓭        (T ^ 2) + 1)).and
      ((𝓦                          (1000 * q + 10)).and
        ((ht1.eventually_gt_atTop ((2 * Cerr + 2) / c0)).and
          (ht2.eventually_gt_atTop ((2 * C * (2 : ℝ) ^ (κ / 2) + 2) / c0))))).exists
  have hU1 : 1 ≤ U := by omega
  have hUpos : (0 : ℝ) < U := by positivity
  have hUle : (U : ℝ) ≤ 2 * (U : ℝ) := by linarith
  have hUT2 : T ^ 2 ≤ (U : ℝ) := by
    have h1 : T ^ 2 ≤ (𝓭        (T ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (𝓭        (T ^ 2) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 𝓭        (T ^ 2) ≤ U by omega)
    exact h1.trans h2
  -- Define shell sum N(u) and weight w(u) = phi(u/U) * sin(2π u)
  let Nsum : ℝ → ℝ := fun u =>
    ((∑ k ∈ range (⌊u⌋₊ + 1), rCount q k * (2 * ⌊𝒜         (u ^ 2 - (k : ℝ) ^ 2)⌋₊ + 1) : ℕ) : ℝ)
  let w : ℝ → ℝ := fun u => phi (u / (U : ℝ)) * 𝒞        (2 * π * u)
  have hw_cont : Continuous w := by unfold w phi; fun_prop
  have hw_bdd : ∀ u ∈ Set.Icc (U : ℝ) (2 * (U : ℝ)), |w u| ≤ 1 := by
    intro u hu
    have h1 : 1 ≤ u / (U : ℝ) := (one_le_div hUpos).mpr hu.1
    have h2 : u / (U : ℝ) ≤ 2 := (div_le_iff₀ hUpos).mpr hu.2
    dsimp only [w]; rw [abs_mul, abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_mul (phi_le_one h1 h2) (𝒴                   _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  -- Step 1: Pointwise contradiction hypothesis bound on [U, 2U]
  have hpt : ∀ u ∈ Set.Icc (U : ℝ) (2 * (U : ℝ)), |Nsum u - V * u ^ (q + 1)| ≤ C * (2 * (U : ℝ)) ^ (κ / 2) := by
    intro u hu
    have hu0 : 0 ≤ u := hUpos.le.trans hu.1
    have ht_ge : T ≤ 𝒜         u := by
      rw [𝓅            (by linarith) hu0]
      exact hUT2.trans hu.1
    have hbound := hno (𝒜         u) ht_ge
    have hsq : (𝒜         u) ^ 2 = u := 𝒰            hu0
    have hsq4 : (𝒜         u) ^ 4 = u ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    have hpow : (𝒜         u) ^ (2 * q + 2) = u ^ (q + 1) := by
      rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul, hsq]
    have hrpow : (𝒜         u) ^ κ = u ^ (κ / 2) := by
      rw [𝒹                , ← 𝔙             hu0]; congr 1; ring
    have hN_eq : ((∑ k ∈ range (⌊(𝒜         u) ^ 2⌋₊ + 1),
        {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
          (2 * ⌊𝒜         ((𝒜         u) ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) : ℕ) : ℝ) = Nsum u := by
      simp only [Nsum, rCount, hsq, hsq4]
    rw [hN_eq, hpow, hrpow] at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact 𝔚                 hu0 hu.2 (by linarith)
  -- Step 2: Rewrite Nsum u on [U, 2U) as finite sum over k ∈ range (2U + 1) of indicator * (2√ - 2ψ)
  have hterm_cont_int : ∀ k ∈ range (2 * U + 1),
      IntervalIntegrable (fun u => (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0))
        volume (U : ℝ) (2 * (U : ℝ)) := by
    intro k hk
    have hcont : Continuous (fun u : ℝ => 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u) :=
      (𝒦.comp                    ((continuous_id.pow 2).sub continuous_const)).mul hw_cont
    have hm : AEStronglyMeasurable (fun u => if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)
        (volume.restrict (𝓆        (U : ℝ) (2 * (U : ℝ)))) :=
      (hcont.measurable.ite (measurableSet_Ici : MeasurableSet {u : ℝ | (k : ℝ) ≤ u}) measurable_const).aestronglyMeasurable
    refine (intervalIntegrable_const (c := 2 * (U : ℝ))).mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [𝒶              hUle] at hu
    rw [𝒵               ]
    split_ifs with hku
    · rw [abs_mul, abs_of_nonneg (𝒩                _)]
      have hsq_le : 𝒜         (u ^ 2 - (k : ℝ) ^ 2) ≤ 2 * (U : ℝ) := by
        rw [𝒻               ]; constructor <;> nlinarith [hu.2, sq_nonneg (k : ℝ)]
      exact (mul_le_of_le_one_right (𝒩                _) (hw_bdd u ⟨hu.1.le, hu.2⟩)).trans hsq_le
    · rw [abs_zero]; positivity
  have hterm_saw_int : ∀ k ∈ range (2 * U + 1),
      IntervalIntegrable (fun u => (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0))
        volume (U : ℝ) (2 * (U : ℝ)) := by
    intro k _
    have hpm : Measurable (fun u : ℝ => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u) :=
      ((measurable_fract.sub measurable_const).comp
        (𝒦.measurable.comp                    ((measurable_id.pow_const 2).sub measurable_const))).mul hw_cont.measurable
    have hm : AEStronglyMeasurable (fun u => if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)
        (volume.restrict (𝓆        (U : ℝ) (2 * (U : ℝ)))) :=
      (hpm.ite (measurableSet_Ici : MeasurableSet {u : ℝ | (k : ℝ) ≤ u}) measurable_const).aestronglyMeasurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [𝒶              hUle] at hu
    rw [𝒵               ]
    split_ifs with hku
    · rw [abs_mul]
      have hp : |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ 1 := by
        unfold psi; rw [abs_le]; constructor <;>
          linarith [𝓂                (𝒜         (u ^ 2 - (k : ℝ) ^ 2)), 𝓃                (𝒜         (u ^ 2 - (k : ℝ) ^ 2))]
      exact (mul_le_mul hp (hw_bdd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) zero_le_one).trans (by norm_num)
    · rw [abs_zero]; norm_num
  have hN_ae : ∀ u ∈ Set.Icc (U : ℝ) (2 * (U : ℝ)),
      Nsum u * w u =
        (∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)) -
        (∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)) := by
    intro u hu
    have hu0 : 0 ≤ u := hUpos.le.trans hu.1
    have hfl_le : ⌊u⌋₊ ≤ 2 * U := Nat.floor_le_of_le (by push_cast; exact hu.2)
    have hN_split : Nsum u = ∑ k ∈ range (2 * U + 1),
        (if (k : ℝ) ≤ u then (rCount q k : ℝ) * (2 * 𝒜         (u ^ 2 - (k : ℝ) ^ 2) - 2 * psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))) else 0) := by
      dsimp only [Nsum]
      push_cast
      rw [← sum_filter]
      have hfilt : (range (2 * U + 1)).filter (fun k : ℕ => (k : ℝ) ≤ u) = range (⌊u⌋₊ + 1) := by
        ext k; simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨_, hku⟩; exact Nat.lt_succ_of_le (Nat.le_floor hku)
        · intro hk
          have hk' : k ≤ ⌊u⌋₊ := 𝓇.mp               hk
          exact ⟨by omega, (𝓮.mpr           hk').trans (𝔂            hu0)⟩
      rw [hfilt]
      refine sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) ≤ u := (𝓮.mpr           (𝓇.mp               (mem_range.mp hk))).trans (𝔂            hu0)
      have hfl_eq : (⌊𝒜         (u ^ 2 - (k : ℝ) ^ 2)⌋₊ : ℝ) =
          𝒜         (u ^ 2 - (k : ℝ) ^ 2) - 𝓪         (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) := by
        have hnn : 0 ≤ 𝒜         (u ^ 2 - (k : ℝ) ^ 2) := 𝒩                _
        have h1 := Int.floor_add_fract (𝒜         (u ^ 2 - (k : ℝ) ^ 2))
        have h2 : (⌊𝒜         (u ^ 2 - (k : ℝ) ^ 2)⌋₊ : ℤ) = ⌊𝒜         (u ^ 2 - (k : ℝ) ^ 2)⌋ :=
          Int.natCast_floor_eq_floor hnn
        have h3 : (⌊𝒜         (u ^ 2 - (k : ℝ) ^ 2)⌋₊ : ℝ) = (⌊𝒜         (u ^ 2 - (k : ℝ) ^ 2)⌋ : ℝ) := by
          exact_mod_cast h2
        linarith
      unfold psi; rw [hfl_eq]; ring
    rw [hN_split, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  -- Step 3: Upper bound on |I(U)| from contradiction hypothesis
  have hint_vol : IntervalIntegrable (fun u => V * u ^ (q + 1) * w u) volume (U : ℝ) (2 * (U : ℝ)) :=
    ((continuous_const.mul (continuous_id.pow (q + 1))).mul hw_cont).intervalIntegrable _ _
  have hint_N : IntervalIntegrable (fun u => Nsum u * w u) volume (U : ℝ) (2 * (U : ℝ)) := by
    have hsum1 : IntervalIntegrable (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
        (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)) volume (U : ℝ) (2 * (U : ℝ)) := by
      have heq : (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)) =
          ∑ k ∈ range (2 * U + 1), fun u => (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0) := by ext u; simp
      rw [heq]; exact IntervalIntegrable.sum _ fun k hk => (hterm_cont_int k hk).const_mul _
    have hsum2 : IntervalIntegrable (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
        (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)) volume (U : ℝ) (2 * (U : ℝ)) := by
      have heq : (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)) =
          ∑ k ∈ range (2 * U + 1), fun u => (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0) := by ext u; simp
      rw [heq]; exact IntervalIntegrable.sum _ fun k hk => (hterm_saw_int k hk).const_mul _
    exact (hsum1.sub hsum2).congr fun u hu => by
      rw [𝒶              hUle] at hu
      exact (hN_ae u ⟨hu.1.le, hu.2⟩).symm
  have hI_upper : ∫ u in (U : ℝ)..(2 * (U : ℝ)), (Nsum u - V * u ^ (q + 1)) * w u ≤
      C * (2 : ℝ) ^ (κ / 2) * (U : ℝ) ^ (κ / 2 + 1) := by
    have hsub_int : IntervalIntegrable (fun u => (Nsum u - V * u ^ (q + 1)) * w u) volume (U : ℝ) (2 * (U : ℝ)) := by
      simpa [sub_mul] using hint_N.sub hint_vol
    calc ∫ u in (U : ℝ)..(2 * (U : ℝ)), (Nsum u - V * u ^ (q + 1)) * w u
        ≤ |∫ u in (U : ℝ)..(2 * (U : ℝ)), (Nsum u - V * u ^ (q + 1)) * w u| := le_abs_self _
      _ ≤ ∫ u in (U : ℝ)..(2 * (U : ℝ)), |(Nsum u - V * u ^ (q + 1)) * w u| :=
          intervalIntegral.abs_integral_le_integral_abs hUle
      _ ≤ ∫ _u in (U : ℝ)..(2 * (U : ℝ)), (C * (2 * (U : ℝ)) ^ (κ / 2)) := by
          refine intervalIntegral.integral_mono_on hUle hsub_int.abs intervalIntegrable_const fun u hu => ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hw_bdd u hu)).trans (hpt u hu)
      _ = C * (2 * (U : ℝ)) ^ (κ / 2) * (U : ℝ) := by simp [intervalIntegral.integral_const]; ring
      _ = C * (2 : ℝ) ^ (κ / 2) * (U : ℝ) ^ (κ / 2 + 1) := by
          rw [𝔞             (by norm_num) hUpos.le, 𝓛             hUpos, 𝓾            ]; ring
  -- Step 4: Lower bound on I(U) from volume + continuous + sawtooth estimates
  have hI_decomp : ∫ u in (U : ℝ)..(2 * (U : ℝ)), (Nsum u - V * u ^ (q + 1)) * w u =
      (∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
        ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u) -
      (∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
        ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u) -
      V * ∫ u in (U : ℝ)..(2 * (U : ℝ)), u ^ (q + 1) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u) := by
    have hrew1 : ∫ u in (U : ℝ)..(2 * (U : ℝ)), (Nsum u - V * u ^ (q + 1)) * w u =
        (∫ u in (U : ℝ)..(2 * (U : ℝ)), Nsum u * w u) -
        (∫ u in (U : ℝ)..(2 * (U : ℝ)), V * u ^ (q + 1) * w u) := by
      have : (fun u => (Nsum u - V * u ^ (q + 1)) * w u) = fun u => Nsum u * w u - V * u ^ (q + 1) * w u := by
        ext u; ring
      rw [this, intervalIntegral.integral_sub hint_N hint_vol]
    rw [hrew1]
    have hvol_eq : ∫ u in (U : ℝ)..(2 * (U : ℝ)), V * u ^ (q + 1) * w u =
        V * ∫ u in (U : ℝ)..(2 * (U : ℝ)), u ^ (q + 1) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext u; dsimp only [w]; ring
    rw [hvol_eq]
    congr 1
    have hN_int_eq : ∫ u in (U : ℝ)..(2 * (U : ℝ)), Nsum u * w u =
        (∫ u in (U : ℝ)..(2 * (U : ℝ)), ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)) -
        (∫ u in (U : ℝ)..(2 * (U : ℝ)), ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)) := by
      have h1 : IntervalIntegrable (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)) volume (U : ℝ) (2 * (U : ℝ)) := by
        have heq : (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
            (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0)) =
            ∑ k ∈ range (2 * U + 1), fun u => (2 * (rCount q k : ℝ)) *
            (if (k : ℝ) ≤ u then 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u else 0) := by ext u; simp
        rw [heq]; exact IntervalIntegrable.sum _ fun k hk => (hterm_cont_int k hk).const_mul _
      have h2 : IntervalIntegrable (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
          (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)) volume (U : ℝ) (2 * (U : ℝ)) := by
        have heq : (fun u => ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
            (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0)) =
            ∑ k ∈ range (2 * U + 1), fun u => (2 * (rCount q k : ℝ)) *
            (if (k : ℝ) ≤ u then psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u else 0) := by ext u; simp
        rw [heq]; exact IntervalIntegrable.sum _ fun k hk => (hterm_saw_int k hk).const_mul _
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [𝒲              hUle] at hu
      exact hN_ae u hu
    rw [hN_int_eq]
    rw [intervalIntegral.integral_finsetSum (fun k hk => (hterm_cont_int k hk).const_mul _),
      intervalIntegral.integral_finsetSum (fun k hk => (hterm_saw_int k hk).const_mul _)]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hk_le : k ≤ 2 * U := 𝓇.mp               (mem_range.mp hk)
      exact integral_indicator_Ici hU1 hk_le
        (((𝒦.comp                    ((continuous_id.pow 2).sub continuous_const)).mul hw_cont).intervalIntegrable _ _)
    · refine sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hk_le : k ≤ 2 * U := 𝓇.mp               (mem_range.mp hk)
      have hpm : Measurable (fun u : ℝ => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u) :=
        ((measurable_fract.sub measurable_const).comp
          (𝒦.measurable.comp                    ((measurable_id.pow_const 2).sub measurable_const))).mul hw_cont.measurable
      have hint_k : IntervalIntegrable (fun u => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u)
          volume (max (U : ℝ) (k : ℝ)) (2 * (U : ℝ)) := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hpm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        have hml : max (U : ℝ) (k : ℝ) ≤ 2 * (U : ℝ) := max_le hUle (by exact_mod_cast hk_le)
        rw [𝒶              hml] at hu
        rw [𝒵               , abs_mul]
        have hp : |psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2))| ≤ 1 := by
          unfold psi; rw [abs_le]; constructor <;>
            linarith [𝓂                (𝒜         (u ^ 2 - (k : ℝ) ^ 2)), 𝓃                (𝒜         (u ^ 2 - (k : ℝ) ^ 2))]
        exact (mul_le_mul hp (hw_bdd u ⟨(le_max_left _ _).trans hu.1.le, hu.2⟩) (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact integral_indicator_Ici hU1 hk_le hint_k
  -- Bound the three pieces of hI_decomp!
  have hR2U : (∑ k ∈ range (2 * U + 1), (rCount q k : ℝ)) ≤ (3 : ℝ) ^ (2 * q) * 2 ^ q * (U : ℝ) ^ q := by
    have h := rCount_sum_le q (2 * U)
    have hmax : max (((2 * U : ℕ) : ℝ)) 1 = 2 * (U : ℝ) := by
      rw [max_eq_left (by exact_mod_cast (show 1 ≤ 2 * U by omega))]; push_cast; ring
    refine h.trans ?_
    rw [hmax, mul_pow]
    exact le_of_eq (by ring)
  -- Piece 1: Volume term
  have hvol_bd : |V * ∫ u in (U : ℝ)..(2 * (U : ℝ)), u ^ (q + 1) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)| ≤
      Cvol * (U : ℝ) ^ q := by
    rw [abs_mul]
    calc |V| * |∫ u in (U : ℝ)..(2 * (U : ℝ)), u ^ (q + 1) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)|
        ≤ |V| * (((q + 1 : ℝ) * q * 2 ^ (q - 1) + 4 * (q + 1 : ℝ) * 2 ^ q + 4 * 2 ^ (q + 1)) * (U : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left (volume_term_bound q (by omega) U hU1) (abs_nonneg V)
      _ = Cvol * (U : ℝ) ^ q := by dsimp only [Cvol]; ring
  -- Piece 2: Sawtooth term
  have hsaw_bd : |∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
      ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u| ≤
      (10 * (3 : ℝ) ^ (2 * q) * 2 ^ q + 2 + 64 * (3 : ℝ) ^ (2 * q) * 4 ^ (q - 2)) * (U : ℝ) ^ q := by
    have hterm_bd : ∀ k ∈ range (2 * U + 1),
        |(2 * (rCount q k : ℝ)) * ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u| ≤
          (if k = 0 then 2 * (U : ℝ) else
           if k = 2 * U then 0 else
           10 * (rCount q k : ℝ) + 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2)) := by
      intro k hk
      have hk_le : k ≤ 2 * U := 𝓇.mp               (mem_range.mp hk)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (rCount q k : ℝ))]
      split_ifs with hk0 hk2U
      · subst hk0
        have hr0 : rCount q 0 = 1 := by
          unfold rCount
          simp only [𝔁            ]
          have heq : {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (0 : ℤ)} = {0} := by
            ext v
            simp only [𝓴                , Set.mem_singleton_iff]
            constructor
            · intro h
              funext i
              have hi : v i ^ 2 = 0 :=
                (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h i (mem_univ i)
              exact sq_eq_zero_iff.mp hi
            · rintro rfl; simp
          rw [heq, Set.ncard_singleton]
        rw [hr0, 𝓠           , mul_one]
        have hmax0 : max (U : ℝ) ((0 : ℕ) : ℝ) = (U : ℝ) := by
          simp only [𝔁            ]; exact max_eq_left (𝒬               U)
        rw [hmax0]
        have hpm : Measurable (fun u : ℝ => psi (𝒜         (u ^ 2 - ((0 : ℕ) : ℝ) ^ 2)) * w u) :=
          ((measurable_fract.sub measurable_const).comp
            (𝒦.measurable.comp                    ((measurable_id.pow_const 2).sub measurable_const))).mul hw_cont.measurable
        have hint0 : IntervalIntegrable (fun u => psi (𝒜         (u ^ 2 - ((0 : ℕ) : ℝ) ^ 2)) * w u) volume (U : ℝ) (2 * (U : ℝ)) := by
          refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hpm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
          rw [𝒶              hUle] at hu
          rw [𝒵               , abs_mul]
          exact (mul_le_mul (abs_psi_le_one _) (hw_bdd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) zero_le_one).trans (by norm_num)
        have hleU : |∫ u in (U : ℝ)..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - ((0 : ℕ) : ℝ) ^ 2)) * w u| ≤ (U : ℝ) := by
          calc |∫ u in (U : ℝ)..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - ((0 : ℕ) : ℝ) ^ 2)) * w u|
              ≤ ∫ u in (U : ℝ)..(2 * (U : ℝ)), |psi (𝒜         (u ^ 2 - ((0 : ℕ) : ℝ) ^ 2)) * w u| :=
                intervalIntegral.abs_integral_le_integral_abs hUle
            _ ≤ ∫ _u in (U : ℝ)..(2 * (U : ℝ)), (1 : ℝ) := by
                refine intervalIntegral.integral_mono_on hUle hint0.abs intervalIntegrable_const fun u hu => ?_
                rw [abs_mul]
                exact (mul_le_mul (abs_psi_le_one _) (hw_bdd u hu) (abs_nonneg _) zero_le_one).trans (by norm_num)
            _ = (U : ℝ) := by simp [intervalIntegral.integral_const]; ring
        linarith
      · subst hk2U
        have hmax2 : max (U : ℝ) ((2 * U : ℕ) : ℝ) = 2 * (U : ℝ) := by
          push_cast; exact max_eq_right (by linarith)
        rw [hmax2, intervalIntegral.integral_same, abs_zero, mul_zero]
      · have hk1 : 1 ≤ k := by omega
        have hk2 : k + 1 ≤ 2 * U := by omega
        have hst := sawtooth_term_k hU1 hk1 hk2
        have heq_w : (fun u => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u) =
            (fun u => psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)) := by
          ext u; dsimp only [w]; ring
        rw [heq_w]
        calc 2 * (rCount q k : ℝ) *
              |∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)),
                psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)|
            ≤ 2 * (rCount q k : ℝ) * (5 + 4 * (U : ℝ) ^ 2 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hst (by positivity)
          _ = 10 * (rCount q k : ℝ) + 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2) := by ring
    calc |∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
            ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u|
        ≤ ∑ k ∈ range (2 * U + 1), |(2 * (rCount q k : ℝ)) *
            ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), psi (𝒜         (u ^ 2 - (k : ℝ) ^ 2)) * w u| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (2 * U + 1),
            (if k = 0 then 2 * (U : ℝ) else
             if k = 2 * U then 0 else
             10 * (rCount q k : ℝ) + 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2)) :=
          sum_le_sum hterm_bd
      _ ≤ 2 * (U : ℝ) + 10 * (∑ k ∈ range (2 * U + 1), (rCount q k : ℝ)) +
          8 * (U : ℝ) ^ 2 * (∑ k ∈ Icc 1 (2 * U), (rCount q k : ℝ) / (k : ℝ) ^ 2) := by
          have h1 : (∑ k ∈ range (2 * U + 1),
              if k = 0 then 2 * (U : ℝ) else
              if k = 2 * U then 0 else
              10 * (rCount q k : ℝ) + 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2)) ≤
              (∑ k ∈ range (2 * U + 1), if k = 0 then 2 * (U : ℝ) else (0 : ℝ)) +
              (∑ k ∈ range (2 * U + 1), 10 * (rCount q k : ℝ)) +
              (∑ k ∈ Icc 1 (2 * U), 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2)) := by
            have hrw : ∑ k ∈ range (2 * U + 1),
                (if k = 0 then 2 * (U : ℝ) else
                 if k = 2 * U then 0 else
                 10 * (rCount q k : ℝ) + 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2)) ≤
                ∑ k ∈ range (2 * U + 1),
                  ((if k = 0 then 2 * (U : ℝ) else (0 : ℝ)) + 10 * (rCount q k : ℝ) +
                   (if 1 ≤ k then 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2) else 0)) := by
              refine sum_le_sum fun k _ => ?_
              split_ifs <;> first | omega | positivity | linarith [𝒬               (α := ℝ) (rCount q k)]
            refine hrw.trans ?_
            rw [sum_add_distrib, sum_add_distrib]
            have hIcc : ∑ k ∈ range (2 * U + 1),
                (if 1 ≤ k then 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2) else (0 : ℝ)) =
                ∑ k ∈ Icc 1 (2 * U), 8 * (U : ℝ) ^ 2 * ((rCount q k : ℝ) / (k : ℝ) ^ 2) := by
              rw [← sum_filter]
              congr 1; ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
            rw [hIcc]
          refine h1.trans ?_
          rw [sum_ite_eq', if_pos (mem_range.mpr (by omega)), ← mul_sum, ← mul_sum]
      _ ≤ 2 * (U : ℝ) ^ q + 10 * ((3 : ℝ) ^ (2 * q) * 2 ^ q * (U : ℝ) ^ q) +
          8 * (U : ℝ) ^ 2 * (8 * (3 : ℝ) ^ (2 * q) * (4 * (U : ℝ)) ^ (q - 2)) := by
          have hUq : (U : ℝ) ≤ (U : ℝ) ^ q := by
            calc (U : ℝ) = (U : ℝ) ^ 1 := by ring
              _ ≤ (U : ℝ) ^ q := pow_le_pow_right₀ (by exact_mod_cast hU1) (by omega)
          have hdyad := rCount_div_sq_sum_le q hq U hU1
          nlinarith only [hR2U, hdyad, hUq, show (0 : ℝ) ≤ (U : ℝ) ^ 2 by positivity]
      _ = (10 * (3 : ℝ) ^ (2 * q) * 2 ^ q + 2 + 64 * (3 : ℝ) ^ (2 * q) * 4 ^ (q - 2)) * (U : ℝ) ^ q := by
          rw [mul_pow]
          have hqeq : (U : ℝ) ^ 2 * (U : ℝ) ^ (q - 2) = (U : ℝ) ^ q := by
            rw [← pow_add, show 2 + (q - 2) = q by omega]
          have hstep : 8 * (U : ℝ) ^ 2 * (8 * (3 : ℝ) ^ (2 * q) * (4 ^ (q - 2) * (U : ℝ) ^ (q - 2))) =
              64 * (3 : ℝ) ^ (2 * q) * 4 ^ (q - 2) * ((U : ℝ) ^ 2 * (U : ℝ) ^ (q - 2)) := by ring
          rw [hstep, hqeq]; ring
  -- Piece 3: Continuous term lower bound
  have hcont_lb : c0 * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) -
      76 * (3 : ℝ) ^ (2 * q) * 2 ^ q * (U : ℝ) ^ q ≤
      ∑ k ∈ range (2 * U + 1), (2 * (rCount q k : ℝ)) *
        ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u := by
    have hterm_lb : ∀ k ∈ range (2 * U + 1),
        (if k ∈ Icc (5 * U / 4 + 1) (7 * U / 4) then
          2 * (rCount q k : ℝ) * (((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256)) else 0) -
          76 * (rCount q k : ℝ) ≤
        (2 * (rCount q k : ℝ)) *
          ∫ u in (max (U : ℝ) (k : ℝ))..(2 * (U : ℝ)), 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u := by
      intro k hk
      have hk_le : k ≤ 2 * U := 𝓇.mp               (mem_range.mp hk)
      have heq_w : (fun u => 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * w u) =
          (fun u => 𝒜         (u ^ 2 - (k : ℝ) ^ 2) * phi (u / (U : ℝ)) * 𝒞        (2 * π * u)) := by
        ext u; dsimp only [w]; ring
      rw [heq_w]
      by_cases hkU : k < U
      · have hnot : k ∉ Icc (5 * U / 4 + 1) (7 * U / 4) := by simp only [mem_Icc]; omega
        rw [if_neg hnot, zero_sub]
        have hmax : max (U : ℝ) (k : ℝ) = (U : ℝ) := max_eq_left (by exact_mod_cast hkU.le)
        rw [hmax]
        have hsm := (abs_le.mp (cont_term_small_k hU1 hkU)).1
        nlinarith only [hsm, 𝒬               (α := ℝ) (rCount q k)]
      · by_cases hk2U : k = 2 * U
        · subst hk2U
          have hnot : 2 * U ∉ Icc (5 * U / 4 + 1) (7 * U / 4) := by simp only [mem_Icc]; omega
          rw [if_neg hnot, zero_sub]
          have hmax : max (U : ℝ) ((2 * U : ℕ) : ℝ) = 2 * (U : ℝ) := by
            push_cast; exact max_eq_right (by linarith)
          rw [hmax, intervalIntegral.integral_same, mul_zero]
          linarith [𝒬               (α := ℝ) (rCount q (2 * U))]
        · have hk1 : U ≤ k := by omega
          have hk2 : k + 1 ≤ 2 * U := by omega
          have hmax : max (U : ℝ) (k : ℝ) = (k : ℝ) := max_eq_right (by exact_mod_cast hk1)
          rw [hmax]
          have hlg := cont_term_large_k hU1 hk1 hk2
          have hcoeff_nn : 0 ≤ (2 / 3 - 2 / π) / (2 * π * 𝒜         2) := by
            have h1 : (0 : ℝ) < 2 / 3 - 2 / π := by
              rw [sub_pos, div_lt_div_iff₀ 𝒾           (by norm_num)]; linarith [𝒯               ]
            positivity
          split_ifs with hmid
          · have hmid1 : 5 * U / 4 + 1 ≤ k := (mem_Icc.mp hmid).1
            have hmid2 : k ≤ 7 * U / 4 := (mem_Icc.mp hmid).2
            have h54 : (5 / 4 : ℝ) ≤ (k : ℝ) / (U : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) hUpos]
              have : 5 * U ≤ k * 4 := by omega
              exact_mod_cast this
            have h74 : (k : ℝ) / (U : ℝ) ≤ (7 / 4 : ℝ) := by
              rw [div_le_div_iff₀ hUpos (by norm_num)]
              have : k * 4 ≤ 7 * U := by omega
              exact_mod_cast this
            have hphi_mid := phi_ge_on_mid h54 h74
            have hsq_ge : 𝒜         (U : ℝ) ≤ 𝒜         (k : ℝ) := 𝒱                 (by exact_mod_cast hk1)
            have hprod_ge : ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256) ≤
                ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (k : ℝ) * phi ((k : ℝ) / (U : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq_ge hcoeff_nn) hphi_mid (by norm_num) (by positivity)
            nlinarith only [hlg, hprod_ge, 𝒬               (α := ℝ) (rCount q k)]
          · have hmain_nn : 0 ≤ ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (k : ℝ) * phi ((k : ℝ) / (U : ℝ)) :=
              mul_nonneg (mul_nonneg hcoeff_nn (𝒩                _)) (phi_nonneg _)
            nlinarith only [hlg, hmain_nn, 𝒬               (α := ℝ) (rCount q k)]
    have hsum_lb := sum_le_sum hterm_lb
    rw [sum_sub_distrib, ← mul_sum] at hsum_lb
    have hmid_sum : ∑ k ∈ range (2 * U + 1),
        (if k ∈ Icc (5 * U / 4 + 1) (7 * U / 4) then
          2 * (rCount q k : ℝ) * (((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256)) else 0) =
        (2 * (((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256))) *
          ∑ k ∈ Icc (5 * U / 4 + 1) (7 * U / 4), (rCount q k : ℝ) := by
      rw [← sum_filter, mul_sum]
      have hfilt : (range (2 * U + 1)).filter (fun k => k ∈ Icc (5 * U / 4 + 1) (7 * U / 4)) =
          Icc (5 * U / 4 + 1) (7 * U / 4) := by
        ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
      rw [hfilt]
      refine sum_congr rfl fun k _ => by ring
    rw [hmid_sum] at hsum_lb
    have hann := annulus_rCount_ge q hq U (by omega)
    have hmain_ge : c0 * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) ≤
        (2 * (((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256))) *
          ∑ k ∈ Icc (5 * U / 4 + 1) (7 * U / 4), (rCount q k : ℝ) := by
      have hcoeff_nn : 0 ≤ 2 * (((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256)) := by
        have h1 : (0 : ℝ) < 2 / 3 - 2 / π := by
          rw [sub_pos, div_lt_div_iff₀ 𝒾           (by norm_num)]; linarith [𝒯               ]
        positivity
      have hstep := mul_le_mul_of_nonneg_left hann hcoeff_nn
      have h1 : c0 * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) ≤
          2 * (((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * 𝒜         (U : ℝ) * (1 / 256)) *
            ((1 / (1000 * (q : ℝ))) ^ q * (U : ℝ) ^ q) := by
        rw [𝓲                , ← 𝒹                ]
        dsimp only [c0]
        have hnn : 0 ≤ ((2 / 3 - 2 / π) / (2 * π * 𝒜         2)) * (1 / 256) *
            (1 / (1000 * (q : ℝ))) ^ q * (U : ℝ) ^ q * 𝒜         (U : ℝ) := by
          have h1' : (0 : ℝ) < 2 / 3 - 2 / π := by
            rw [sub_pos, div_lt_div_iff₀ 𝒾           (by norm_num)]; linarith [𝒯               ]
          positivity
        linarith
      exact h1.trans hstep
    have herr_le : 76 * ∑ k ∈ range (2 * U + 1), (rCount q k : ℝ) ≤
        76 * (3 : ℝ) ^ (2 * q) * 2 ^ q * (U : ℝ) ^ q := by linarith
    linarith
  -- Combine lower and upper bounds on I(U) for the contradiction!
  have hI_lower : c0 * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) - Cerr * (U : ℝ) ^ q ≤
      ∫ u in (U : ℝ)..(2 * (U : ℝ)), (Nsum u - V * u ^ (q + 1)) * w u := by
    rw [hI_decomp]
    have hs := (abs_le.mp hsaw_bd).2
    have hv := (abs_le.mp hvol_bd).2
    dsimp only [Cerr]
    linarith
  have hcomb : c0 * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) ≤
      Cerr * (U : ℝ) ^ q + C * (2 : ℝ) ^ (κ / 2) * (U : ℝ) ^ (κ / 2 + 1) := by
    linarith [hI_lower.trans hI_upper]
  -- Split c0 * U^(q + 1/2) into two halves, each strictly larger than one RHS term!
  have hhalf1 : Cerr * (U : ℝ) ^ q < (c0 / 2) * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (2 * Cerr + 2) / c0 < (U : ℝ) ^ (1 / 2 : ℝ) := hU_1
    have h2 : Cerr < (c0 / 2) * (U : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hc0_pos] at h1; linarith
    rw [𝓲                , mul_assoc, mul_comm ((U : ℝ) ^ q), ← mul_assoc]
    exact mul_lt_mul_of_pos_right h2 (by positivity)
  have hhalf2 : C * (2 : ℝ) ^ (κ / 2) * (U : ℝ) ^ (κ / 2 + 1) <
      (c0 / 2) * (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (2 * C * (2 : ℝ) ^ (κ / 2) + 2) / c0 < (U : ℝ) ^ ((2 * (q : ℝ) - 1 - κ) / 2) := hU_2
    have h2 : C * (2 : ℝ) ^ (κ / 2) < (c0 / 2) * (U : ℝ) ^ ((2 * (q : ℝ) - 1 - κ) / 2) := by
      rw [div_lt_iff₀ hc0_pos] at h1; linarith
    have hmul := mul_lt_mul_of_pos_right h2 (𝔘                    hUpos (κ / 2 + 1))
    have hpow : (U : ℝ) ^ ((2 * (q : ℝ) - 1 - κ) / 2) * (U : ℝ) ^ (κ / 2 + 1) =
        (U : ℝ) ^ (q : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← 𝓛             hUpos, ← 𝓛             hUpos]
      congr 1; ring
    rw [mul_assoc (c0 / 2), hpow, ← mul_assoc (c0 / 2)] at hmul
    exact hmul
  linarith

end OMA.P_arxiv_2607_10971_R1_H2

theorem OMA.solution : OMA.R_arxiv_2607_10971_R1.H2 :=
  OMA.P_arxiv_2607_10971_R1_H2.h2_proof


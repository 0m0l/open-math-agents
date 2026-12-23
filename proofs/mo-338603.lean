import OMAStatements.S_mo_338603
open Filter renaming eventually_ge_atTop → 𝒲,eventually_atTop → 𝕠
open Filter.Eventually renaming of_forall → 𝓁
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_univ → 𝒢,card_univ → 𝒪,card_bij → 𝒯,card_union_of_disjoint → 𝒰,mem_image → 𝒱,card_le_card → 𝒳,sum_const → 𝒵,disjoint_left → 𝒶,sum_le_sum → 𝒷,mem_union → 𝒹,mem_range → 𝒻,card_image_of_injective → 𝒽,card_eq_sum_card_fiberwise → 𝒾,mem_map → 𝒿,sum_le_univ_sum_of_nonneg → 𝓂,range → 𝓅,sum_congr → 𝓆,card_filter_add_card_filter_not → 𝓉,mem_image_of_mem → 𝓍,card_le_card_of_injOn → 𝓎,card_le_univ → 𝓏,card_union_le → 𝓓,mem_union_left → 𝓚,mul_sum → 𝓛,card_powersetCard → 𝓠,subset_univ → 𝓢,mem_powersetCard → 𝓣,sum_add_distrib → 𝓦,mem_union_right → 𝓧,card_biUnion_le → 𝓨,mem_sdiff → 𝓩,card_map → 𝓪,mem_biUnion → 𝓮,card_image_of_injOn → 𝓯,mem_erase → 𝓲,sum_le_sum_of_subset_of_nonneg → 𝓸,notMem_empty → 𝓹,card_product → 𝓺,mem_product → 𝓼,card_filter → 𝓽,disjoint_iff_inter_eq_empty → 𝓾,card_empty → 𝓿,pred_card_le_card_erase → 𝔂,sum_comm → 𝔄,ssubset_iff_subset_ne → 𝔅,powersetCard_zero → 𝔇,card_erase_of_mem → 𝔈,filter_singleton → 𝔊,sum_sub_distrib → 𝔏,card_singleton → 𝔒,card_filter_le → 𝔓,le_card_sdiff → 𝔗,card_lt_card → 𝔛,Ico → 𝔜,sum_nonneg → 𝔣,inter_univ → 𝔤,card_sdiff → 𝔥,card_range → 𝔦,mem_inter → 𝔩,le_max' → 𝔪,sum_sdiff → 𝕀,sum_range_succ → 𝕁,sum_mul_sum → 𝕂,sum_mul → 𝕃,sum_ite → 𝕄,sum_eq_zero → 𝕆,sum_bij → 𝕊,prod_ite → 𝕌,prod_const_one → 𝕍,prod_const → 𝕎,not_subset → 𝕏,mem_singleton → 𝕐,mem_sigma → 𝕒,mem_insert → 𝕓,mem_coe → 𝕔,mem_Ico → 𝕕,max'_mem → 𝕖,filter_subset → 𝕗,erase_subset → 𝕘,disjoint_sdiff → 𝕙,card_sigma → 𝕚,card_pos → 𝕛,card_insert_of_notMem → 𝕜,card_image_le → 𝕝,card_erase_le → 𝕞,add_sum_erase → 𝕟
open Fintype renaming card → 𝒦,card_fin → 𝒴,bijective_iff_injective_and_card → 𝓀,card_fun → 𝓖,card_subtype_compl → 𝓭,card_bool → 𝓰,equivFinOfCardEq → 𝓱,card_unique → 𝓷,card_coe → 𝔀,card_subtype → 𝔐,card_pos_iff → 𝔑,card_prod → 𝔞,sum_prod_type → 𝔵,sum_bool → 𝔶,prod_sum → 𝔷,card_perm → 𝔸,card_le_of_injective → 𝔹,card_congr → 𝔾
open Function renaming Injective → 𝒸,Bijective → 𝔴
open Nat renaming mod_eq_of_lt → 𝒩,choose → 𝒬,factorial → 𝓃,mod_lt → 𝓇,cast_nonneg → 𝓊,mod_eq_sub_mod → 𝓋,cast_sub → 𝓐,descFactorial → 𝓔,cast_ofNat → 𝓗,cast_sum → 𝓘,cast_pow → 𝓙,lt_succ_iff → 𝓥,cast_zero → 𝓳,cast_pos → 𝓵,cast_one → 𝓶,cast_mul → 𝔃,card → 𝔉,le_of_mul_le_mul_left → 𝔍,add_one_mul_choose_eq → 𝔎,mod_self → 𝔘,cast_ite → 𝔙,descFactorial_succ → 𝔚,mul_le_mul_right → 𝔡,choose_succ_succ → 𝔢,pow_le_pow_left → 𝔧,mul_le_mul_left → 𝔨,mod_add_mod → 𝔫,choose_symm → 𝔬,mul_le_mul → 𝔰,choose_pos → 𝔱
open Real renaming exp → 𝒥,sqrt → 𝓈,exp_add → 𝓌,exp_nat_mul → 𝓑,log → 𝓒,hasDerivAt_exp → 𝓜,exp_le_exp → 𝓫,add_one_le_exp → 𝓬,exp_pos → 𝓴,one_le_exp_iff → 𝓻,le_sqrt → 𝔁,sq_sqrt → 𝔔,exp_neg → 𝔖,sqrt_pos → 𝔭,rpow_one → 𝔮,exp_zero → 𝔯,log_pos → 𝔲,exp_log → 𝔳,sum_le_exp_of_nonneg → 𝕡,rpow_nonneg → 𝕢,rpow_natCast → 𝕣,rpow_def_of_pos → 𝕤,rpow_add_one → 𝕥,log_two_gt_d9 → 𝕦,log_le_log → 𝕧,log_exp → 𝕨,exp_one_lt_d9 → 𝕩
open Set renaming mem_Ici → 𝔟


-- Credit: @kent234535

/-!
# Zero-One Law for Hamiltonian Paths in Random Hamming Distance Graphs (`OMA.S_mo_338603`)

We prove the complete zero-one law and superpolynomial path-count growth for random
`n`-element subgraphs of the `d(n)`-dimensional Hamming cube (`d(n) = ω(log n)`).

Architecture (100% elementary finite counting + deterministic quasirandom Hamiltonicity):
1. Elementary exponential and binomial bounds (`exp(-u) ≤ 1 - u + u²/2`, `cosh u ≤ exp(u²/2)`,
   exact Hoeffding lower/upper tails for `Bin(d, 1/2)`, central binomial bound
   `C(2m, m)² (2m + 1) ≤ (4^m)²`, `Var(Bin(r, 1/2)) = r/4`, and `Fintype.prod_sum` Bernoulli tails).
2. Degree and codegree bounds on `Vertex d = Fin d → Bool` at `(α, β) = (1, 1/2)`:
   XOR invariance gives `deg / 2^d ≥ 0.499` for large `d`; for pairs with
   `|hammingDist v w - d/2| ≤ 10^{-12} d`, decomposing `Fin d ≃ Fin m ⊕ Fin m ⊕ Fin r`
   (`m = min(a, b)`) yields an exact 4-way disjoint bijection `(x, y) ↦ (xᶜ, y), (y, x), (y, xᶜ)`
   giving `≤ 1/4`, plus Chebyshev on `Fin r` and the central binomial peak bound ⇒ `codeg / 2^d ≤ 0.255`.
3. Tuple coupling (`powersetCard n` vs `Fin n → Vertex d` with ratio `≤ 2` for `2^d ≥ 2 n²`):
   union bounds establish `0` edges w.h.p. for `α < 1 ∨ β < 1/2`, and quasirandomness
   (`deg ≥ 0.49 n`, `codeg ≤ 0.26 n`) w.h.p. at `(α, β) = (1, 1/2)`.
4. Deterministic quasirandomness ⇒ Hamiltonian cycle ⇒ `pathCount ≥ n^C`:
   Cauchy–Schwarz gives edges between all disjoint sets of size `≥ 0.15 n`; a 4-case
   longest-path cycle closure proves Hamiltonicity; extending each of `≥ (2n/5)^{C+2}` ordered
   `(C+2)`-paths by a Hamiltonian cycle on the remaining `n - (C+1)` vertices gives `pathCount ≥ n^C`.
5. Monotonicity in `β ∈ [1/2, 1]` and contradiction at `α = (a + 1)/2` for `hasInteriorThreshold`.
-/

namespace OMA.P_mo_338603

open OMA.S_mo_338603
open Filter
open scoped Topology BigOperators

/-! ## Section 1: Elementary Exponential, Binomial, and Product-Space Bounds -/

lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    𝒥        (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - 𝒥        (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + 𝒥        (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun x : ℝ => 𝒥        (-x)) (𝒥        (-t) * (-1)) t :=
      (𝓜                   (-t)).comp t (hasDerivAt_id t).fun_neg
    exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hderiv t).deriv]
    have hle := 𝓬                   (-t)
    linarith
  have h0 : f 0 ≤ f u := hmono (𝔟.mpr           le_rfl) hu hu
  dsimp only [f] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, 𝔯            , sub_self] at h0
  linarith

lemma cosh_le_exp_half_sq {u : ℝ} (hu : 0 ≤ u) :
    (𝒥        u + 𝒥        (-u)) / 2 ≤ 𝒥        (u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t => (1 + t) * 𝒥        (-t) - (1 - t) * 𝒥        t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * (𝒥        t - 𝒥        (-t))) t := by
    intro t
    have he_neg : HasDerivAt (fun x : ℝ => 𝒥        (-x)) (𝒥        (-t) * (-1)) t :=
      (𝓜                   (-t)).comp t (hasDerivAt_id t).fun_neg
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) * 𝒥        (-x))
        ((0 + 1) * 𝒥        (-t) + (1 + t) * (𝒥        (-t) * (-1))) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_mul he_neg
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * 𝒥        x)
        ((0 - 1) * 𝒥        t + (1 - t) * 𝒥        t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_mul (𝓜                   t)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := by
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      rw [(hh_deriv t).deriv]
      have hexp : 𝒥        (-t) ≤ 𝒥        t := 𝓫.mpr               (by linarith)
      exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
    intro t ht
    have h0 : h 0 ≤ h t := hmono (𝔟.mpr           le_rfl) ht ht
    have hz : h 0 = 0 := by simp [h]
    linarith
  let g : ℝ → ℝ := fun t => 𝒥        (-(t ^ 2 / 2)) * ((𝒥        t + 𝒥        (-t)) / 2)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (-(𝒥        (-(t ^ 2 / 2)) / 2 * h t)) t := by
    intro t
    have ha : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-((2 * t ^ (2 - 1)) / 2)) t :=
      ((hasDerivAt_pow 2 t).div_const 2).fun_neg
    have h1 : HasDerivAt (fun x : ℝ => 𝒥        (-(x ^ 2 / 2)))
        (𝒥        (-(t ^ 2 / 2)) * (-((2 * t ^ (2 - 1)) / 2))) t :=
      ha.exp
    have hn : HasDerivAt (fun x : ℝ => 𝒥        (-x)) (𝒥        (-t) * (-1)) t :=
      (𝓜                   (-t)).comp t (hasDerivAt_id t).fun_neg
    have h2 : HasDerivAt (fun x : ℝ => (𝒥        x + 𝒥        (-x)) / 2)
        ((𝒥        t + 𝒥        (-t) * (-1)) / 2) t :=
      ((𝓜                   t).fun_add hn).div_const 2
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [h]; ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
    rw [(hg_deriv t).deriv]
    have hpos : 0 ≤ 𝒥        (-(t ^ 2 / 2)) / 2 := by positivity
    linarith [mul_nonneg hpos (hh_nonneg t ht0)]
  have hgu : g u ≤ g 0 := hg_anti (𝔟.mpr           le_rfl) hu hu
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgu
  dsimp only [g] at hgu
  have hpos : 0 < 𝒥        (u ^ 2 / 2) := 𝓴            _
  have hmul := mul_le_mul_of_nonneg_left hgu (le_of_lt hpos)
  rw [← mul_assoc, ← 𝓌           , add_neg_cancel, 𝔯            , one_mul, mul_one] at hmul
  exact hmul

lemma binom_lower_tail (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
        (𝒬          d k : ℝ) ≤
      (2 : ℝ) ^ d * 𝒥        (-2 * ε ^ 2 * d) := by
  let x : ℝ := 4 * ε
  have hx : 0 ≤ x := by positivity
  let t : ℝ := 𝒥        (-x)
  have ht_pos : 0 < t := 𝓴            _
  have hstep1 :
      ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
          (𝒬          d k : ℝ) ≤
      𝒥        (x * (1 / 2 - ε) * d) *
        ∑ k ∈ 𝓅            (d + 1), (𝒬          d k : ℝ) * t ^ k := by
    rw [𝓛             ]
    calc ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
            (𝒬          d k : ℝ)
        ≤ ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
            𝒥        (x * (1 / 2 - ε) * d) * ((𝒬          d k : ℝ) * t ^ k) := by
          refine 𝒷                 fun k hk => ?_
          have hk' : (k : ℝ) ≤ (1 / 2 - ε) * d := (𝒜.mp                 hk).2
          have hpow : t ^ k = 𝒥        (-(x * k)) := by
            dsimp only [t]; rw [← 𝓑               ]; congr 1; ring
          have hexp_ge : 1 ≤ 𝒥        (x * (1 / 2 - ε) * d) * t ^ k := by
            rw [hpow, ← 𝓌           , 𝓻                  ]
            have : x * ((1 / 2 - ε) * d - k) ≥ 0 := mul_nonneg hx (sub_nonneg.mpr hk')
            linarith
          have hc_nn : (0 : ℝ) ≤ 𝒬          d k := 𝓊               _
          have := mul_le_mul_of_nonneg_left hexp_ge hc_nn
          linarith
      _ ≤ ∑ k ∈ 𝓅            (d + 1),
            𝒥        (x * (1 / 2 - ε) * d) * ((𝒬          d k : ℝ) * t ^ k) := by
          refine 𝓸                                     (𝕗                    _ _) ?_
          intro k _ _
          positivity
  have hbinom : ∑ k ∈ 𝓅            (d + 1), (𝒬          d k : ℝ) * t ^ k = (t + 1) ^ d := by
    rw [add_pow]
    refine 𝓆                rfl fun k _ => ?_
    simp [mul_comm]
  rw [hbinom] at hstep1
  have h1t : t + 1 ≤ 2 * 𝒥        (-2 * ε + 2 * ε ^ 2) := by
    have hcosh := cosh_le_exp_half_sq (u := 2 * ε) (by positivity)
    have heq : t + 1 = 2 * 𝒥        (-2 * ε) * ((𝒥        (2 * ε) + 𝒥        (-(2 * ε))) / 2) := by
      dsimp only [t, x]
      have h1 : 𝒥        (-2 * ε) * 𝒥        (2 * ε) = 1 := by
        rw [← 𝓌           ]; simp
      have h2 : 𝒥        (-2 * ε) * 𝒥        (-(2 * ε)) = 𝒥        (-(4 * ε)) := by
        rw [← 𝓌           ]; congr 1; ring
      linarith
    rw [heq]
    calc 2 * 𝒥        (-2 * ε) * ((𝒥        (2 * ε) + 𝒥        (-(2 * ε))) / 2)
        ≤ 2 * 𝒥        (-2 * ε) * 𝒥        ((2 * ε) ^ 2 / 2) := by
          exact mul_le_mul_of_nonneg_left hcosh (by positivity)
      _ = 2 * 𝒥        (-2 * ε + 2 * ε ^ 2) := by
          rw [mul_assoc, ← 𝓌           ]; congr 2; ring
  have hpow_le : (t + 1) ^ d ≤ (2 * 𝒥        (-2 * ε + 2 * ε ^ 2)) ^ d :=
    pow_le_pow_left₀ (by positivity) h1t d
  calc ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
          (𝒬          d k : ℝ)
      ≤ 𝒥        (x * (1 / 2 - ε) * d) * (t + 1) ^ d := hstep1
    _ ≤ 𝒥        (x * (1 / 2 - ε) * d) * (2 * 𝒥        (-2 * ε + 2 * ε ^ 2)) ^ d :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (2 : ℝ) ^ d * 𝒥        (-2 * ε ^ 2 * d) := by
        rw [mul_pow, ← 𝓑               ]
        have : 𝒥        (x * (1 / 2 - ε) * d) * ((2 : ℝ) ^ d * 𝒥        (d * (-2 * ε + 2 * ε ^ 2))) =
            (2 : ℝ) ^ d * (𝒥        (x * (1 / 2 - ε) * d) * 𝒥        (d * (-2 * ε + 2 * ε ^ 2))) := by ring
        rw [this, ← 𝓌           ]
        congr 2; dsimp only [x]; ring

lemma binom_upper_tail (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)),
        (𝒬          d k : ℝ) ≤
      (2 : ℝ) ^ d * 𝒥        (-2 * ε ^ 2 * d) := by
  have heq :
      ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)),
          (𝒬          d k : ℝ) =
      ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
          (𝒬          d k : ℝ) := by
    refine 𝕊              (fun k _ => d - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases 𝒜.mp                 hk with ⟨hr, hge⟩
      have hkd : k ≤ d := 𝓥.mp               (𝒻.mp                hr)
      refine 𝒜.mpr                 ⟨𝒻.mpr                (by omega), ?_⟩
      rw [𝓐            hkd]; linarith
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : k₁ ≤ d := 𝓥.mp               (𝒻.mp                (𝒜.mp                 hk₁).1)
      have h2 : k₂ ≤ d := 𝓥.mp               (𝒻.mp                (𝒜.mp                 hk₂).1)
      omega
    · intro k hk
      rcases 𝒜.mp                 hk with ⟨hr, hle⟩
      have hkd : k ≤ d := 𝓥.mp               (𝒻.mp                hr)
      refine ⟨d - k, 𝒜.mpr                 ⟨𝒻.mpr                (by omega), ?_⟩, by omega⟩
      rw [𝓐            hkd]; linarith
    · intro k hk
      have hkd : k ≤ d := 𝓥.mp               (𝒻.mp                (𝒜.mp                 hk).1)
      rw [𝔬               hkd]
  rw [heq]
  exact binom_lower_tail d ε hε

lemma central_binom_sq_mul_le (m : ℕ) :
    (𝒬          (2 * m) m) ^ 2 * (2 * m + 1) ≤ (4 ^ m) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (k + 1) * 𝒬          (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * 𝒬          (2 * k) k := by
      have ha : (k + 1) * 𝒬          (2 * k + 2) (k + 1) =
          (2 * k + 2) * 𝒬          (2 * k + 1) k :=
        (mul_comm _ _).trans (𝔎                         (2 * k + 1) k).symm
      have hb : 𝒬          (2 * k + 1) k = 𝒬          (2 * k + 1) (k + 1) := by
        have := 𝔬               (n := 2 * k + 1) (k := k) (by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this.symm
      have hc : (k + 1) * 𝒬          (2 * k + 1) (k + 1) =
          (2 * k + 1) * 𝒬          (2 * k) k :=
        (mul_comm _ _).trans (𝔎                         (2 * k) k).symm
      have h2k2 : 2 * k + 2 = 2 * (k + 1) := by ring
      rw [ha, hb, h2k2, mul_assoc, hc]
      ring
    have hmul : (k + 1) ^ 2 * ((𝒬          (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
      have hsq : (k + 1) ^ 2 * (𝒬          (2 * (k + 1)) (k + 1)) ^ 2 =
          4 * (2 * k + 1) ^ 2 * (𝒬          (2 * k) k) ^ 2 := by
        have := congrArg (fun x => x ^ 2) h1
        simpa [show 2 * (k + 1) = 2 * k + 2 by ring, mul_pow] using this
      calc (k + 1) ^ 2 * ((𝒬          (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1))
          = ((k + 1) ^ 2 * (𝒬          (2 * (k + 1)) (k + 1)) ^ 2) * (2 * k + 3) := by ring
        _ = (4 * (2 * k + 1) ^ 2 * (𝒬          (2 * k) k) ^ 2) * (2 * k + 3) := by rw [hsq]
        _ = (4 * ((2 * k + 1) * (2 * k + 3))) * ((𝒬          (2 * k) k) ^ 2 * (2 * k + 1)) := by ring
        _ ≤ (4 * (4 * (k + 1) ^ 2)) * (4 ^ k) ^ 2 := by
            have hq : (2 * k + 1) * (2 * k + 3) ≤ 4 * (k + 1) ^ 2 := by nlinarith
            exact 𝔰              (𝔨                   4 hq) ih
        _ = (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
            rw [pow_succ]; ring
    exact 𝔍                         hmul (by positivity)

lemma central_binom_div_le (m : ℕ) :
    (𝒬          (2 * m) m : ℝ) / (4 : ℝ) ^ m ≤ 1 / 𝓈         (2 * m + 1) := by
  have h1 : ((𝒬          (2 * m) m : ℝ) * 𝓈         (2 * m + 1)) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, 𝔔            (by positivity)]
    exact_mod_cast central_binom_sq_mul_le m
  have h2 : (𝒬          (2 * m) m : ℝ) * 𝓈         (2 * m + 1) ≤ (4 : ℝ) ^ m := by
    nlinarith [sq_nonneg ((𝒬          (2 * m) m : ℝ) * 𝓈         (2 * m + 1) - (4 : ℝ) ^ m),
      show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity]
  rw [div_le_div_iff₀ (by positivity) (𝔭.mpr             (by positivity)), one_mul]
  exact h2

/-- Hamming weight of a Boolean vector in `Fin r → Bool`. -/
def wt {r : ℕ} (x : Fin r → Bool) : ℕ :=
  (𝒞.filter           fun i => x i = true).card

lemma wt_le {r : ℕ} (x : Fin r → Bool) : wt x ≤ r := by
  calc wt x ≤ (𝒞           : Finset (Fin r)).card := 𝔓                     _ _
    _ = r := by simp

lemma wt_compl {r : ℕ} (x : Fin r → Bool) : wt (fun i => !(x i)) = r - wt x := by
  have hpart : (𝒞.filter           fun i : Fin r => (!x i) = true).card +
      (𝒞.filter           fun i : Fin r => x i = true).card = r := by
    have hdisj : Disjoint (𝒞.filter           fun i : Fin r => (!x i) = true)
        (𝒞.filter           fun i : Fin r => x i = true) := by
      rw [𝒶                   ]
      intro i h1 h2
      have hb1 := (𝒜.mp                 h1).2
      have hb2 := (𝒜.mp                 h2).2
      rw [hb2] at hb1; simp at hb1
    have hunion : (𝒞.filter           fun i : Fin r => (!x i) = true) ∪
        (𝒞.filter           fun i : Fin r => x i = true) = 𝒞           := by
      ext i; simp only [𝒹               , 𝒜                , 𝒢              , true_and, iff_true]
      cases x i <;> simp
    rw [← 𝒰                             hdisj, hunion, 𝒪               , 𝒴               ]
  change (𝒞.filter           fun i : Fin r => (!x i) = true).card =
    r - (𝒞.filter           fun i : Fin r => x i = true).card
  omega

lemma card_wt_eq (r k : ℕ) :
    (𝒞.filter           fun x : Fin r → Bool => wt x = k).card = 𝒬          r k := by
  have h1 : ((𝒞           : Finset (Fin r)).powersetCard k).card = 𝒬          r k := by
    simp
  rw [← h1]
  refine 𝒯               (fun x _ => 𝒞.filter           fun i => x i = true) ?_ ?_ ?_
  · intro x hx
    exact 𝓣.mpr                       ⟨𝓢                  _, (𝒜.mp                 hx).2⟩
  · intro x₁ _ x₂ _ heq
    funext i
    have hi : i ∈ 𝒞.filter           (fun j => x₁ j = true) ↔
        i ∈ 𝒞.filter           (fun j => x₂ j = true) := by rw [heq]
    simp only [𝒜                , 𝒢              , true_and] at hi
    cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
  · intro s hs
    refine ⟨fun i => decide (i ∈ s), 𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
    · have hfilt : (𝒞.filter           fun i : Fin r => decide (i ∈ s) = true) = s := by
        ext i; simp
      rw [wt, hfilt, (𝓣.mp                       hs).2]
    · ext i; simp

lemma sum_wt_sq_centered (r : ℕ) :
    ∑ x : Fin r → Bool, ((2 * (wt x : ℤ) - (r : ℤ)) ^ 2) = (r : ℤ) * 2 ^ r := by
  induction r with
  | zero => simp [wt]
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨b, x⟩ => by simp [Fin.tail_cons]
        right_inv := fun x => by simp [Fin.cons_self_tail] }
    have hwt : ∀ (b : Bool) (x : Fin k → Bool),
        wt (Fin.cons b x) = (if b = true then 1 else 0) + wt x := by
      intro b x
      dsimp only [wt]
      rw [Fin.card_filter_univ_succ]
      cases b <;> simp [Fin.cons_zero, Fin.cons_succ, add_comm]
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, 𝔵                    , 𝔶               ]
    have hstep : ∀ x : Fin k → Bool,
        (2 * (wt (Fin.cons true x) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
          (2 * (wt (Fin.cons false x) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 =
        2 * (2 * (wt x : ℤ) - (k : ℤ)) ^ 2 + 2 := by
      intro x
      rw [hwt true x, hwt false x]
      simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      push_cast; ring
    rw [← 𝓦                     ]
    simp_rw [hstep, 𝓦                     , ← 𝓛             , ih, 𝒵               ,
      𝒪               , 𝓖               , 𝓰                , 𝒴               , nsmul_eq_mul]
    push_cast; rw [pow_succ]; ring

lemma card_wt_centered_ge (r K : ℕ) (hK : 0 < K) :
    ((𝒞.filter           fun x : Fin r → Bool =>
        (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℝ) ≤
      (r : ℝ) / (4 * (K : ℝ) ^ 2) * (2 : ℝ) ^ r := by
  have hsum_le :
      ((𝒞.filter           fun x : Fin r → Bool =>
          (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℤ) * (4 * (K : ℤ) ^ 2) ≤
      (r : ℤ) * 2 ^ r := by
    rw [← sum_wt_sq_centered r]
    calc ((𝒞.filter           fun x : Fin r → Bool =>
              (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℤ) * (4 * (K : ℤ) ^ 2)
        = ∑ _x ∈ 𝒞.filter           (fun x : Fin r → Bool =>
              (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|), (4 * (K : ℤ) ^ 2) := by
            simp [𝒵               ]
      _ ≤ ∑ x ∈ 𝒞.filter           (fun x : Fin r → Bool =>
              (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|), (2 * (wt x : ℤ) - (r : ℤ)) ^ 2 := by
            refine 𝒷                 fun x hx => ?_
            have hge := (𝒜.mp                 hx).2
            have hsq : (2 * (K : ℤ)) ^ 2 ≤ |2 * (wt x : ℤ) - (r : ℤ)| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hge 2
            rw [sq_abs] at hsq
            linarith
      _ ≤ ∑ x : Fin r → Bool, (2 * (wt x : ℤ) - (r : ℤ)) ^ 2 :=
            𝓂                                fun x => sq_nonneg _
  have hreal : ((𝒞.filter           fun x : Fin r → Bool =>
        (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℝ) * (4 * (K : ℝ) ^ 2) ≤
      (r : ℝ) * (2 : ℝ) ^ r := by
    exact_mod_cast hsum_le
  have h4K : (0 : ℝ) < 4 * (K : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h4K]
  exact hreal

/-- Product-space MGF identity for hit counts in a subset `S ⊆ α`. -/
lemma sum_pow_hit_count {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (S : Finset α) (t : ℝ) :
    ∑ g : Fin m → α, t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card =
      ((S.card : ℝ) * t + ((𝒦            α - S.card : ℕ) : ℝ)) ^ m := by
  have hterm : ∀ g : Fin m → α,
      t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card =
        ∏ j : Fin m, (if g j ∈ S then t else 1) := by
    intro g
    rw [𝕌              , 𝕎                , 𝕍                    , mul_one]
  simp_rw [hterm]
  rw [← 𝔷                (fun (_ : Fin m) (a : α) => if a ∈ S then t else (1 : ℝ))]
  have hinner : ∑ a : α, (if a ∈ S then t else (1 : ℝ)) =
      (S.card : ℝ) * t + ((𝒦            α - S.card : ℕ) : ℝ) := by
    rw [𝕄             , 𝒵               , 𝒵               , nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (𝒞.filter           fun a : α => a ∈ S) = S := by ext a; simp
    have h2 : (𝒞.filter           fun a : α => a ∉ S).card = 𝒦            α - S.card := by
      have hcard := 𝓉                                      (s := (𝒞           : Finset α))
        (p := fun a => a ∈ S)
      rw [h1, 𝒪               ] at hcard
      omega
    rw [h1, h2]
  simp [hinner]

/-- Exponential lower-tail bound for independent uniform samples hitting `S` (`|S|/|α| ≥ 0.499`). -/
lemma bernoulli_lower_tail {α : Type*} [Fintype α] [DecidableEq α]
    (hcard_pos : 0 < 𝒦            α) (m : ℕ) (S : Finset α)
    (hp : (499 / 1000 : ℝ) * 𝒦            α ≤ S.card) :
    ((𝒞.filter           fun g : Fin m → α =>
        ((𝒞.filter           fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ) ≤
      (𝒦            α : ℝ) ^ m * 𝒥        (-(4 / 100000 : ℝ) * m) := by
  let u : ℝ := 1 / 100
  let t : ℝ := 𝒥        (-u)
  have ht_pos : 0 < t := 𝓴            _
  have hmarkov :
      ((𝒞.filter           fun g : Fin m → α =>
          ((𝒞.filter           fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ) ≤
      𝒥        (u * (491 / 1000 : ℝ) * m) *
        ∑ g : Fin m → α, t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card := by
    rw [𝓛             ]
    calc ((𝒞.filter           fun g : Fin m → α =>
            ((𝒞.filter           fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ)
        = ∑ _g ∈ 𝒞.filter           (fun g : Fin m → α =>
            ((𝒞.filter           fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m), (1 : ℝ) := by
          simp
      _ ≤ ∑ g ∈ 𝒞.filter           (fun g : Fin m → α =>
            ((𝒞.filter           fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m),
            𝒥        (u * (491 / 1000 : ℝ) * m) *
              t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card := by
          refine 𝒷                 fun g hg => ?_
          have hle := (𝒜.mp                 hg).2
          have hpow : t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card =
              𝒥        (-(u * (𝒞.filter           fun j : Fin m => g j ∈ S).card)) := by
            rw [← 𝓑               ]; congr 1; ring
          rw [hpow, ← 𝓌           , 𝓻                  ]
          dsimp only [u]; linarith
      _ ≤ ∑ g : Fin m → α,
            𝒥        (u * (491 / 1000 : ℝ) * m) *
              t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card :=
          𝓂                                fun g => by positivity
  rw [sum_pow_hit_count] at hmarkov
  have hN : (0 : ℝ) < 𝒦            α := 𝓵.mpr            hcard_pos
  let p : ℝ := (S.card : ℝ) / 𝒦            α
  have hp_ge : (499 / 1000 : ℝ) ≤ p := by
    dsimp only [p]; rw [le_div_iff₀ hN]; exact hp
  have hp_le : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hN]
    exact_mod_cast 𝓏                   S
  have hS_le : S.card ≤ 𝒦            α := 𝓏                   S
  have hbase : (S.card : ℝ) * t + ((𝒦            α - S.card : ℕ) : ℝ) ≤
      (𝒦            α : ℝ) * 𝒥        (-p * u + p * u ^ 2 / 2) := by
    rw [𝓐            hS_le]
    have hfac : (S.card : ℝ) * t + ((𝒦            α : ℝ) - S.card) =
        (𝒦            α : ℝ) * (p * t + (1 - p)) := by
      dsimp only [p]; field_simp [ne_of_gt hN]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hN)
    have ht_le : t ≤ 1 - u + u ^ 2 / 2 := exp_neg_le_one_sub_add_half_sq (by norm_num [u])
    have hp0 : 0 ≤ p := by linarith
    calc p * t + (1 - p) ≤ p * (1 - u + u ^ 2 / 2) + (1 - p) := by
            linarith [mul_le_mul_of_nonneg_left ht_le hp0]
      _ = (-p * u + p * u ^ 2 / 2) + 1 := by ring
      _ ≤ 𝒥        (-p * u + p * u ^ 2 / 2) := 𝓬                   _
  have hpow_le : ((S.card : ℝ) * t + ((𝒦            α - S.card : ℕ) : ℝ)) ^ m ≤
      ((𝒦            α : ℝ) * 𝒥        (-p * u + p * u ^ 2 / 2)) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  calc ((𝒞.filter           fun g : Fin m → α =>
          ((𝒞.filter           fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ)
      ≤ 𝒥        (u * (491 / 1000 : ℝ) * m) *
          ((𝒦            α : ℝ) * 𝒥        (-p * u + p * u ^ 2 / 2)) ^ m :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    _ = (𝒦            α : ℝ) ^ m *
          𝒥        ((u * (491 / 1000 : ℝ) + (-p * u + p * u ^ 2 / 2)) * m) := by
        rw [mul_pow, ← 𝓑               ]
        have : 𝒥        (u * (491 / 1000 : ℝ) * m) *
            ((𝒦            α : ℝ) ^ m * 𝒥        (m * (-p * u + p * u ^ 2 / 2))) =
            (𝒦            α : ℝ) ^ m *
            (𝒥        (u * (491 / 1000 : ℝ) * m) * 𝒥        (m * (-p * u + p * u ^ 2 / 2))) := by ring
        rw [this, ← 𝓌           ]; congr 2; ring
    _ ≤ (𝒦            α : ℝ) ^ m * 𝒥        (-(4 / 100000 : ℝ) * m) := by
        refine mul_le_mul_of_nonneg_left (𝓫.mpr               ?_) (by positivity)
        have hcoef : u * (491 / 1000 : ℝ) + (-p * u + p * u ^ 2 / 2) ≤ -(4 / 100000 : ℝ) := by
          dsimp only [u]; nlinarith
        nlinarith [𝓊               (α := ℝ) m]

/-- Exponential upper-tail bound for independent uniform samples hitting `S` (`|S|/|α| ≤ 0.255`). -/
lemma bernoulli_upper_tail {α : Type*} [Fintype α] [DecidableEq α]
    (hcard_pos : 0 < 𝒦            α) (m : ℕ) (S : Finset α)
    (hp : (S.card : ℝ) ≤ (255 / 1000 : ℝ) * 𝒦            α) :
    ((𝒞.filter           fun g : Fin m → α =>
        (26 / 100 : ℝ) * m ≤ (𝒞.filter           fun j : Fin m => g j ∈ S).card).card : ℝ) ≤
      (𝒦            α : ℝ) ^ m * 𝒥        (-(2 / 100000 : ℝ) * m) := by
  let u : ℝ := 1 / 100
  let t : ℝ := 𝒥        u
  have ht_pos : 0 < t := 𝓴            _
  have hmarkov :
      ((𝒞.filter           fun g : Fin m → α =>
          (26 / 100 : ℝ) * m ≤ (𝒞.filter           fun j : Fin m => g j ∈ S).card).card : ℝ) ≤
      𝒥        (-(u * (26 / 100 : ℝ) * m)) *
        ∑ g : Fin m → α, t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card := by
    rw [𝓛             ]
    calc ((𝒞.filter           fun g : Fin m → α =>
            (26 / 100 : ℝ) * m ≤ (𝒞.filter           fun j : Fin m => g j ∈ S).card).card : ℝ)
        = ∑ _g ∈ 𝒞.filter           (fun g : Fin m → α =>
            (26 / 100 : ℝ) * m ≤ (𝒞.filter           fun j : Fin m => g j ∈ S).card), (1 : ℝ) := by
          simp
      _ ≤ ∑ g ∈ 𝒞.filter           (fun g : Fin m → α =>
            (26 / 100 : ℝ) * m ≤ (𝒞.filter           fun j : Fin m => g j ∈ S).card),
            𝒥        (-(u * (26 / 100 : ℝ) * m)) *
              t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card := by
          refine 𝒷                 fun g hg => ?_
          have hge := (𝒜.mp                 hg).2
          have hpow : t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card =
              𝒥        (u * (𝒞.filter           fun j : Fin m => g j ∈ S).card) := by
            rw [← 𝓑               ]; congr 1; ring
          rw [hpow, ← 𝓌           , 𝓻                  ]
          dsimp only [u]; linarith
      _ ≤ ∑ g : Fin m → α,
            𝒥        (-(u * (26 / 100 : ℝ) * m)) *
              t ^ (𝒞.filter           fun j : Fin m => g j ∈ S).card :=
          𝓂                                fun g => by positivity
  rw [sum_pow_hit_count] at hmarkov
  have hN : (0 : ℝ) < 𝒦            α := 𝓵.mpr            hcard_pos
  let p : ℝ := (S.card : ℝ) / 𝒦            α
  have hp_le : p ≤ (255 / 1000 : ℝ) := by
    dsimp only [p]; rw [div_le_iff₀ hN]; exact hp
  have hp_nn : 0 ≤ p := by positivity
  have hS_le : S.card ≤ 𝒦            α := 𝓏                   S
  have ht_le : t ≤ 100 / 99 := by
    have h1 : (99 / 100 : ℝ) ≤ 𝒥        (-u) := by
      have := 𝓬                   (-u)
      dsimp only [u] at this ⊢; linarith
    have h2 : 𝒥        u = (𝒥        (-u))⁻¹ := by rw [𝔖           , inv_inv]
    rw [show t = 𝒥        u from rfl, h2]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) h1
    norm_num at this ⊢; exact this
  have hbase : (S.card : ℝ) * t + ((𝒦            α - S.card : ℕ) : ℝ) ≤
      (𝒦            α : ℝ) * 𝒥        (p / 99) := by
    rw [𝓐            hS_le]
    have hfac : (S.card : ℝ) * t + ((𝒦            α : ℝ) - S.card) =
        (𝒦            α : ℝ) * (p * t + (1 - p)) := by
      dsimp only [p]; field_simp [ne_of_gt hN]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hN)
    calc p * t + (1 - p) ≤ p * (100 / 99 : ℝ) + (1 - p) := by
            linarith [mul_le_mul_of_nonneg_left ht_le hp_nn]
      _ = p / 99 + 1 := by ring
      _ ≤ 𝒥        (p / 99) := 𝓬                   _
  have hpow_le : ((S.card : ℝ) * t + ((𝒦            α - S.card : ℕ) : ℝ)) ^ m ≤
      ((𝒦            α : ℝ) * 𝒥        (p / 99)) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  calc ((𝒞.filter           fun g : Fin m → α =>
          (26 / 100 : ℝ) * m ≤ (𝒞.filter           fun j : Fin m => g j ∈ S).card).card : ℝ)
      ≤ 𝒥        (-(u * (26 / 100 : ℝ) * m)) *
          ((𝒦            α : ℝ) * 𝒥        (p / 99)) ^ m :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    _ = (𝒦            α : ℝ) ^ m *
          𝒥        ((-(u * (26 / 100 : ℝ)) + p / 99) * m) := by
        rw [mul_pow, ← 𝓑               ]
        have : 𝒥        (-(u * (26 / 100 : ℝ) * m)) *
            ((𝒦            α : ℝ) ^ m * 𝒥        (m * (p / 99))) =
            (𝒦            α : ℝ) ^ m *
            (𝒥        (-(u * (26 / 100 : ℝ) * m)) * 𝒥        (m * (p / 99))) := by ring
        rw [this, ← 𝓌           ]; congr 2; ring
    _ ≤ (𝒦            α : ℝ) ^ m * 𝒥        (-(2 / 100000 : ℝ) * m) := by
        refine mul_le_mul_of_nonneg_left (𝓫.mpr               ?_) (by positivity)
        have hcoef : -(u * (26 / 100 : ℝ)) + p / 99 ≤ -(2 / 100000 : ℝ) := by
          dsimp only [u]; linarith
        nlinarith [𝓊               (α := ℝ) m]

/-! ## Section 2: Degree and Codegree Counts on `Vertex d` at `(α, β) = (1, 1/2)` -/

def AdjHalf {d : ℕ} (v w : Vertex d) : Prop :=
  0 < hammingDist v w ∧ 2 * hammingDist v w < d

instance instDecidableAdjHalf {d : ℕ} (v w : Vertex d) : Decidable (AdjHalf v w) := by
  unfold AdjHalf; infer_instance

lemma adj_one_half_iff {d : ℕ} (v w : Vertex d) :
    Adj 1 (1 / 2) v w ↔ AdjHalf v w := by
  unfold Adj AdjHalf
  rw [𝔮            ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (2 * hammingDist v w : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (2 * hammingDist v w : ℝ) < (d : ℝ) := by exact_mod_cast h2
    linarith

lemma hammingDist_eq_wt_xor {d : ℕ} (u v : Vertex d) :
    hammingDist u v = wt (fun i => xor (u i) (v i)) := by
  unfold hammingDist wt
  congr 1
  ext i
  simp only [𝒜                , 𝒢              , true_and]
  cases u i <;> cases v i <;> decide

/-- Number of vertices `u` with `hammingDist v u = k` equals `Nat.choose d k`. -/
lemma card_hammingDist_eq {d : ℕ} (v : Vertex d) (k : ℕ) :
    (𝒞.filter           fun u : Vertex d => hammingDist v u = k).card = 𝒬          d k := by
  rw [← card_wt_eq d k]
  refine 𝒯               (fun u _ => fun i => xor (u i) (v i)) ?_ ?_ ?_
  · intro u hu
    rw [𝒜                ] at hu ⊢
    refine ⟨𝒢               _, ?_⟩
    rw [← hammingDist_eq_wt_xor, hammingDist_comm]
    exact hu.2
  · intro u₁ _ u₂ _ h
    funext i
    have hi := congrFun h i
    cases h1 : u₁ i <;> cases h2 : u₂ i <;> cases hv : v i <;> simp_all
  · intro x hx
    refine ⟨fun i => xor (x i) (v i), 𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
    · rw [hammingDist_comm, hammingDist_eq_wt_xor]
      have hxx : (fun i => xor (xor (x i) (v i)) (v i)) = x := by
        funext i; cases x i <;> cases v i <;> decide
      rw [hxx]
      exact (𝒜.mp                 hx).2
    · funext i; dsimp only; cases x i <;> cases v i <;> decide

lemma card_hammingDist_le_tail {d : ℕ} (v : Vertex d) (ε : ℝ) (hε : 0 ≤ ε) :
    ((𝒞.filter           fun u : Vertex d =>
        (hammingDist v u : ℝ) ≤ (1 / 2 - ε) * d).card : ℝ) ≤
      (2 : ℝ) ^ d * 𝒥        (-2 * ε ^ 2 * d) := by
  have hpart :
      (𝒞.filter           fun u : Vertex d =>
        (hammingDist v u : ℝ) ≤ (1 / 2 - ε) * d).card =
      ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
        𝒬          d k := by
    rw [𝒾                                 (f := fun u => hammingDist v u)
      (t := (𝓅            (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d))]
    · refine 𝓆                rfl fun k hk => ?_
      rw [← card_hammingDist_eq v k]
      congr 1; ext u
      simp only [𝒜                , 𝒢              , true_and]
      have hkle := (𝒜.mp                 hk).2
      constructor
      · intro ⟨_, heq⟩; exact heq
      · intro heq; exact ⟨by rw [heq]; exact hkle, heq⟩
    · intro u hu
      have hle := (𝒜.mp                 hu).2
      refine 𝒜.mpr                 ⟨𝒻.mpr                ?_, hle⟩
      have hbd : hammingDist v u ≤ d := by
        simpa using hammingDist_le_card_fintype (x := v) (y := u)
      dsimp only; omega
  rw [hpart, 𝓘           ]
  exact binom_lower_tail d ε hε

lemma card_hammingDist_ge_tail {d : ℕ} (v : Vertex d) (ε : ℝ) (hε : 0 ≤ ε) :
    ((𝒞.filter           fun u : Vertex d =>
        (1 / 2 + ε) * d ≤ (hammingDist v u : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ d * 𝒥        (-2 * ε ^ 2 * d) := by
  have hpart :
      (𝒞.filter           fun u : Vertex d =>
        (1 / 2 + ε) * d ≤ (hammingDist v u : ℝ)).card =
      ∑ k ∈ (𝓅            (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)),
        𝒬          d k := by
    rw [𝒾                                 (f := fun u => hammingDist v u)
      (t := (𝓅            (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)))]
    · refine 𝓆                rfl fun k hk => ?_
      rw [← card_hammingDist_eq v k]
      congr 1; ext u
      simp only [𝒜                , 𝒢              , true_and]
      have hkge := (𝒜.mp                 hk).2
      constructor
      · intro ⟨_, heq⟩; exact heq
      · intro heq; exact ⟨by rw [heq]; exact hkge, heq⟩
    · intro u hu
      have hge := (𝒜.mp                 hu).2
      refine 𝒜.mpr                 ⟨𝒻.mpr                ?_, hge⟩
      have hbd : hammingDist v u ≤ d := by
        simpa using hammingDist_le_card_fintype (x := v) (y := u)
      dsimp only; omega
  rw [hpart, 𝓘           ]
  exact binom_upper_tail d ε hε

/-- Lower bound on the neighborhood fraction at `(1, 1/2)`: `|N(v)| ≥ 0.499 * 2^d` for `d ≥ 10^7`. -/
lemma deg_card_lower {d : ℕ} (hd : 10000000 ≤ d) (v : Vertex d) :
    (499 / 1000 : ℝ) * (𝒦            (Vertex d) : ℝ) ≤
      ((𝒞.filter           fun u : Vertex d => AdjHalf v u).card : ℝ) := by
  have hcardV : 𝒦            (Vertex d) = 2 ^ d := by simp
  rw [hcardV]
  have hlt : (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u < d).card =
      (𝒞.filter           fun u : Vertex d => AdjHalf v u).card + 1 := by
    have h1 : (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u < d) =
        insert v (𝒞.filter           fun u : Vertex d => AdjHalf v u) := by
      ext u
      simp only [𝕓                , 𝒜                , 𝒢              , true_and]
      unfold AdjHalf
      constructor
      · intro h
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨hammingDist_pos.mpr (Ne.symm huv), h⟩
      · rintro (rfl | ⟨_, h⟩)
        · simp; omega
        · exact h
    have hnot : v ∉ 𝒞.filter           (fun u : Vertex d => AdjHalf v u) := by
      simp [AdjHalf]
    rw [h1, 𝕜                            hnot]
  have hgt_eq : (𝒞.filter           fun u : Vertex d => d < 2 * hammingDist v u).card =
      (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u < d).card := by
    refine 𝒯               (fun u _ => fun i => !(u i)) ?_ ?_ ?_
    · intro u hu
      have hlt' := (𝒜.mp                 hu).2
      refine 𝒜.mpr                 ⟨𝒢               _, ?_⟩
      have hdist : hammingDist v (fun i => !(u i)) = d - hammingDist v u := by
        rw [hammingDist_comm, hammingDist_eq_wt_xor, hammingDist_comm, hammingDist_eq_wt_xor]
        have hfun : (fun i => xor (!(u i)) (v i)) = fun i => !(xor (u i) (v i)) := by
          funext i; cases u i <;> cases v i <;> decide
        rw [hfun, wt_compl]
      have hle : hammingDist v u ≤ d := by
        simpa using hammingDist_le_card_fintype (x := v) (y := u)
      rw [hdist]; omega
    · intro u₁ _ u₂ _ h
      funext i
      have hi := congrFun h i
      cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
    · intro u hu
      refine ⟨fun i => !(u i), 𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
      · have hgt' := (𝒜.mp                 hu).2
        have hdist : hammingDist v (fun i => !(u i)) = d - hammingDist v u := by
          rw [hammingDist_comm, hammingDist_eq_wt_xor, hammingDist_comm, hammingDist_eq_wt_xor]
          have hfun : (fun i => xor (!(u i)) (v i)) = fun i => !(xor (u i) (v i)) := by
            funext i; cases u i <;> cases v i <;> decide
          rw [hfun, wt_compl]
        have hle : hammingDist v u ≤ d := by
          simpa using hammingDist_le_card_fintype (x := v) (y := u)
        rw [hdist]; omega
      · funext i; dsimp only; cases u i <;> decide
  have hsum_all :
      (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u < d).card +
      (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u = d).card +
      (𝒞.filter           fun u : Vertex d => d < 2 * hammingDist v u).card = 2 ^ d := by
    let S1 := 𝒞.filter           fun u : Vertex d => 2 * hammingDist v u < d
    let S2 := 𝒞.filter           fun u : Vertex d => 2 * hammingDist v u = d
    let S3 := 𝒞.filter           fun u : Vertex d => d < 2 * hammingDist v u
    have hd12 : Disjoint S1 S2 := by
      rw [𝒶                   ]; intro u h1 h2
      have := (𝒜.mp                 h1).2; have := (𝒜.mp                 h2).2; omega
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [𝒶                   ]; intro u h1 h2
      have h3 := (𝒜.mp                 h2).2
      rcases 𝒹.mp                h1 with h | h
      · have := (𝒜.mp                 h).2; omega
      · have := (𝒜.mp                 h).2; omega
    have hunion : (S1 ∪ S2) ∪ S3 = 𝒞           := by
      ext u; simp only [S1, S2, S3, 𝒹               , 𝒜                , 𝒢              ,
        true_and, iff_true]
      omega
    rw [← 𝒰                             hd12, ← 𝒰                             hd123, hunion,
      𝒪               , hcardV]
  have heq_le : ((𝒞.filter           fun u : Vertex d => 2 * hammingDist v u = d).card : ℝ) ≤
      (2 : ℝ) ^ d / 1000 := by
    by_cases hev : 2 ∣ d
    · rcases hev with ⟨m, rfl⟩
      have hfilt : (𝒞.filter           fun u : Vertex (2 * m) => 2 * hammingDist v u = 2 * m) =
          𝒞.filter           (fun u : Vertex (2 * m) => hammingDist v u = m) := by
        ext u; simp only [𝒜                , 𝒢              , true_and]; omega
      rw [hfilt, card_hammingDist_eq]
      have hcb := central_binom_div_le m
      have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
        rw [pow_mul]; norm_num
      rw [h4m] at hcb
      have hsqrt : (1000 : ℝ) ≤ 𝓈         (2 * m + 1) := by
        rw [𝔁            (by norm_num) (by positivity)]
        have : (10000000 : ℝ) ≤ 2 * m := by exact_mod_cast hd
        linarith
      have hdiv : (𝒬          (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) ≤ 1 / 1000 := by
        calc (𝒬          (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)
            ≤ 1 / 𝓈         (2 * m + 1) := hcb
          _ ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hsqrt
      rw [div_le_iff₀ (by positivity)] at hdiv
      linarith
    · have hfilt : (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u = d) = ∅ := by
        ext u; simp only [𝒜                , 𝒢              , true_and, 𝓹                  ,
          iff_false]
        intro h; exact hev ⟨hammingDist v u, h.symm⟩
      rw [hfilt, 𝓿                , 𝓳            ]
      positivity
  have h2d_big : (10000 : ℝ) ≤ (2 : ℝ) ^ d := by
    have h14 : (10000 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
    have hpow : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsum_real : 2 * (((𝒞.filter           fun u : Vertex d => AdjHalf v u).card : ℝ) + 1) +
      ((𝒞.filter           fun u : Vertex d => 2 * hammingDist v u = d).card : ℝ) = (2 : ℝ) ^ d := by
    have : 2 * ((𝒞.filter           fun u : Vertex d => AdjHalf v u).card + 1) +
        (𝒞.filter           fun u : Vertex d => 2 * hammingDist v u = d).card = 2 ^ d := by
      omega
    exact_mod_cast this
  push_cast at *
  linarith

/-- Exact 4-fold disjoint symmetry bound on `(Fin m → Bool) × (Fin m → Bool)`:
at most `1/4` of all pairs satisfy `wt x + wt y < m ∧ wt x + (m - wt y) < m`. -/
lemma four_fold_symmetry_bound (m : ℕ) :
    4 * (𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card ≤ 4 ^ m := by
  let R1 := 𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.1 < wt p.2 ∧ wt p.1 + wt p.2 < m
  let R2 := 𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.2 < wt p.1 ∧ m < wt p.1 + wt p.2
  let R3 := 𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.2 < wt p.1 ∧ wt p.1 + wt p.2 < m
  let R4 := 𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.1 < wt p.2 ∧ m < wt p.1 + wt p.2
  have hR1_eq : (𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
      wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m) = R1 := by
    ext p
    simp only [R1, 𝒜                , 𝒢              , true_and]
    have h2 : wt p.2 ≤ m := wt_le p.2
    omega
  rw [hR1_eq]
  have hc2 : R1.card = R2.card := by
    refine 𝒯               (fun p _ => (fun i => !(p.1 i), p.2)) ?_ ?_ ?_
    · intro p hp
      rcases (𝒜.mp                 hp).2 with ⟨h1, h2⟩
      refine 𝒜.mpr                 ⟨𝒢               _, ?_⟩
      dsimp only
      rw [wt_compl]
      have := wt_le p.1
      omega
    · intro p₁ _ p₂ _ h
      have h2 : p₁.2 = p₂.2 := (Prod.mk.inj h).2
      refine Prod.ext ?_ h2
      funext i
      have hi := congrFun (Prod.mk.inj h).1 i
      cases h1 : p₁.1 i <;> cases h2' : p₂.1 i <;> simp_all
    · intro q hq
      rcases (𝒜.mp                 hq).2 with ⟨h1, h2⟩
      refine ⟨(fun i => !(q.1 i), q.2), 𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
      · dsimp only; rw [wt_compl]; have := wt_le q.1; omega
      · refine Prod.ext (funext fun i => by dsimp only; cases q.1 i <;> decide) rfl
  have hc3 : R1.card = R3.card := by
    refine 𝒯               (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases (𝒜.mp                 hp).2 with ⟨h1, h2⟩
      exact 𝒜.mpr                 ⟨𝒢               _, h1, by dsimp only; omega⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases (𝒜.mp                 hq).2 with ⟨h1, h2⟩
      exact ⟨(q.2, q.1), 𝒜.mpr                 ⟨𝒢               _, h1, by dsimp only; omega⟩, rfl⟩
  have hc4 : R1.card = R4.card := by
    refine 𝒯               (fun p _ => (p.2, fun i => !(p.1 i))) ?_ ?_ ?_
    · intro p hp
      rcases (𝒜.mp                 hp).2 with ⟨h1, h2⟩
      refine 𝒜.mpr                 ⟨𝒢               _, ?_⟩
      dsimp only; rw [wt_compl]; have := wt_le p.1; omega
    · intro p₁ _ p₂ _ h
      have h2 : p₁.2 = p₂.2 := congrArg (fun p : (Fin m → Bool) × (Fin m → Bool) => p.1) h
      refine Prod.ext ?_ h2
      funext i
      have hi := congrFun (congrArg (fun p : (Fin m → Bool) × (Fin m → Bool) => p.2) h) i
      cases h1 : p₁.1 i <;> cases h2' : p₂.1 i <;> simp_all
    · intro q hq
      rcases (𝒜.mp                 hq).2 with ⟨h1, h2⟩
      refine ⟨(fun i => !(q.2 i), q.1), 𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
      · dsimp only; rw [wt_compl]; have := wt_le q.2; omega
      · refine Prod.ext rfl (funext fun i => by dsimp only; cases q.2 i <;> decide)
  have hd12 : Disjoint R1 R2 := by
    rw [𝒶                   ]; intro p h1 h2
    have a := (𝒜.mp                 h1).2; have b := (𝒜.mp                 h2).2; omega
  have hd34 : Disjoint R3 R4 := by
    rw [𝒶                   ]; intro p h1 h2
    have a := (𝒜.mp                 h1).2; have b := (𝒜.mp                 h2).2; omega
  have hd1234 : Disjoint (R1 ∪ R2) (R3 ∪ R4) := by
    rw [𝒶                   ]; intro p h1 h2
    rcases 𝒹.mp                h1 with h1 | h1 <;>
    rcases 𝒹.mp                h2 with h2 | h2
    · have a := (𝒜.mp                 h1).2; have b := (𝒜.mp                 h2).2; omega
    · have a := (𝒜.mp                 h1).2; have b := (𝒜.mp                 h2).2; omega
    · have a := (𝒜.mp                 h1).2; have b := (𝒜.mp                 h2).2; omega
    · have a := (𝒜.mp                 h1).2; have b := (𝒜.mp                 h2).2; omega
  have htot : ((R1 ∪ R2) ∪ (R3 ∪ R4)).card ≤ 4 ^ m := by
    calc ((R1 ∪ R2) ∪ (R3 ∪ R4)).card
        ≤ (𝒞           : Finset ((Fin m → Bool) × (Fin m → Bool))).card := 𝓏                   _
      _ = 2 ^ m * 2 ^ m := by simp
      _ = 4 ^ m := by rw [← mul_pow]; norm_num
  rw [𝒰                             hd1234, 𝒰                             hd12,
    𝒰                             hd34, ← hc2, ← hc3, ← hc4] at htot
  omega

/-- Number of pairs `(x, y)` in `(Fin m → Bool)²` with `m ≤ wt x + wt y < m + K` is at most
`K * Nat.choose (2 * m) m`. -/
lemma card_sum_wt_band (m K : ℕ) :
    (𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card ≤
      K * 𝒬          (2 * m) m := by
  let e : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin (2 * m) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Bool).symm.trans
      (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega))) (Equiv.refl Bool))
  have hwt_e : ∀ p : (Fin m → Bool) × (Fin m → Bool), wt (e p) = wt p.1 + wt p.2 := by
    intro p
    dsimp only [wt, e]
    let f : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega))
    have hbij : (𝒞.filter           fun i : Fin (2 * m) =>
        (Sum.elim p.1 p.2 (f.symm i)) = true).card =
        (𝒞.filter           fun s : Fin m ⊕ Fin m => Sum.elim p.1 p.2 s = true).card := by
      refine 𝒯               (fun i _ => f.symm i) ?_ ?_ ?_
      · intro i hi; exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hi).2⟩
      · intro i₁ _ i₂ _ h; exact f.symm.injective h
      · intro s hs
        refine ⟨f s, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, by simp⟩
        simpa using (𝒜.mp                 hs).2
    change (𝒞.filter           fun i : Fin (2 * m) =>
        (Sum.elim p.1 p.2 (f.symm i)) = true).card = _
    rw [hbij]
    have hsplit : (𝒞.filter           fun s : Fin m ⊕ Fin m => Sum.elim p.1 p.2 s = true) =
        ((𝒞.filter           fun i : Fin m => p.1 i = true).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((𝒞.filter           fun i : Fin m => p.2 i = true).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext s
      cases s with
      | inl i => simp
      | inr j => simp
    have hdisj : Disjoint
        ((𝒞.filter           fun i : Fin m => p.1 i = true).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((𝒞.filter           fun i : Fin m => p.2 i = true).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [𝒶                   ]; intro s h1 h2
      rcases 𝒿.mp              h1 with ⟨_, _, rfl⟩
      rcases 𝒿.mp              h2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [hsplit, 𝒰                             hdisj, 𝓪              , 𝓪              ]
  have hcard_eq :
      (𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card =
      (𝒞.filter           fun z : Fin (2 * m) → Bool =>
        m ≤ wt z ∧ wt z < m + K).card := by
    refine 𝒯               (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      refine 𝒜.mpr                 ⟨𝒢               _, ?_⟩
      rw [hwt_e]; exact (𝒜.mp                 hp).2
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro z hz
      refine ⟨e.symm z, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, e.apply_symm_apply z⟩
      have := hwt_e (e.symm z)
      rw [e.apply_symm_apply] at this
      rw [← this]; exact (𝒜.mp                 hz).2
  rw [hcard_eq]
  rw [𝒾                                 (f := wt) (t := 𝔜          m (m + K))]
  · calc ∑ j ∈ 𝔜          m (m + K),
            ((𝒞.filter           fun z : Fin (2 * m) → Bool => m ≤ wt z ∧ wt z < m + K).filter
              fun z => wt z = j).card
        ≤ ∑ j ∈ 𝔜          m (m + K), 𝒬          (2 * m) m := by
          refine 𝒷                 fun j _ => ?_
          calc ((𝒞.filter           fun z : Fin (2 * m) → Bool => m ≤ wt z ∧ wt z < m + K).filter
                  fun z => wt z = j).card
              ≤ (𝒞.filter           fun z : Fin (2 * m) → Bool => wt z = j).card := by
                refine 𝒳                   fun z hz => ?_
                exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hz).2⟩
            _ = 𝒬          (2 * m) j := card_wt_eq (2 * m) j
            _ ≤ 𝒬          (2 * m) m := by
                simpa [show 2 * m / 2 = m by omega] using Nat.choose_le_middle j (2 * m)
      _ = K * 𝒬          (2 * m) m := by
          rw [𝒵               , Nat.card_Ico, show m + K - m = K by omega, smul_eq_mul]
  · intro z hz
    rcases (𝒜.mp                 hz).2 with ⟨h1, h2⟩
    exact 𝕕.mpr              ⟨h1, h2⟩

/-- Core counting step of `codeg_card_upper` with opaque `(m, r)` coordinate decomposition. -/
lemma codeg_card_upper_of_decomp {d m r : ℕ} (hd : 10000000000 ≤ d) (v w : Vertex d)
    (h2mr : 2 * m + r = d)
    (hr_le : (r : ℝ) ≤ (2 / 1000000000000 : ℝ) * d)
    (hm_ge : (49 / 100 : ℝ) * d ≤ (m : ℝ))
    (e : Fin m ⊕ Fin m ⊕ Fin r ≃ Fin d)
    (he1 : ∀ i : Fin m, v (e (Sum.inl i)) = w (e (Sum.inl i)))
    (he2 : ∀ j : Fin m, v (e (Sum.inr (Sum.inl j))) ≠ w (e (Sum.inr (Sum.inl j))))
    (he3 : (∀ k : Fin r, v (e (Sum.inr (Sum.inr k))) = w (e (Sum.inr (Sum.inr k)))) ∨
           (∀ k : Fin r, v (e (Sum.inr (Sum.inr k))) ≠ w (e (Sum.inr (Sum.inr k))))) :
    ((𝒞.filter           fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card : ℝ) ≤
      (255 / 1000 : ℝ) * (2 : ℝ) ^ d := by
  let Φ : Vertex d ≃ ((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool) :=
    { toFun := fun u =>
        let x := fun i => xor (u i) (v i)
        ((fun i => x (e (Sum.inl i)), fun j => x (e (Sum.inr (Sum.inl j)))),
          fun k => x (e (Sum.inr (Sum.inr k))))
      invFun := fun p => fun idx =>
        let b_val := match e.symm idx with
          | Sum.inl i => p.1.1 i
          | Sum.inr (Sum.inl j) => p.1.2 j
          | Sum.inr (Sum.inr k) => p.2 k
        xor b_val (v idx)
      left_inv := fun u => by
        funext idx
        dsimp only
        cases h : e.symm idx with
        | inl i =>
          have hi : e (Sum.inl i) = idx := by rw [← h, e.apply_symm_apply]
          dsimp only; rw [hi]; cases u idx <;> cases v idx <;> decide
        | inr s =>
          cases s with
          | inl j =>
            have hj : e (Sum.inr (Sum.inl j)) = idx := by rw [← h, e.apply_symm_apply]
            dsimp only; rw [hj]; cases u idx <;> cases v idx <;> decide
          | inr k =>
            have hk : e (Sum.inr (Sum.inr k)) = idx := by rw [← h, e.apply_symm_apply]
            dsimp only; rw [hk]; cases u idx <;> cases v idx <;> decide
      right_inv := fun ⟨⟨x, y⟩, z⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i; simp only [Equiv.symm_apply_apply]
          cases x i <;> cases v (e (Sum.inl i)) <;> decide
        · funext j; simp only [Equiv.symm_apply_apply]
          cases y j <;> cases v (e (Sum.inr (Sum.inl j))) <;> decide
        · funext k; simp only [Equiv.symm_apply_apply]
          cases z k <;> cases v (e (Sum.inr (Sum.inr k))) <;> decide }
  -- Express `hammingDist v u` and `hammingDist w u` via `Φ u = ((x, y), z)`.
  have hwt_sum : ∀ f : Fin d → Bool,
      wt f = wt (fun i => f (e (Sum.inl i))) +
             wt (fun j => f (e (Sum.inr (Sum.inl j)))) +
             wt (fun k => f (e (Sum.inr (Sum.inr k)))) := by
    intro f
    dsimp only [wt]
    have hbij : (𝒞.filter           fun idx : Fin d => f idx = true).card =
        (𝒞.filter           fun s : Fin m ⊕ Fin m ⊕ Fin r => f (e s) = true).card := by
      refine 𝒯               (fun idx _ => e.symm idx) ?_ ?_ ?_
      · intro idx hi
        refine 𝒜.mpr                 ⟨𝒢               _, ?_⟩
        simpa using (𝒜.mp                 hi).2
      · intro i₁ _ i₂ _ h; exact e.symm.injective h
      · intro s hs
        exact ⟨e s, 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hs).2⟩, by simp⟩
    rw [hbij]
    let emb1 : Fin m ↪ Fin m ⊕ Fin m ⊕ Fin r :=
      ⟨fun i => Sum.inl i, Sum.inl_injective⟩
    let emb2 : Fin m ↪ Fin m ⊕ Fin m ⊕ Fin r :=
      ⟨fun j => Sum.inr (Sum.inl j), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
    let emb3 : Fin r ↪ Fin m ⊕ Fin m ⊕ Fin r :=
      ⟨fun k => Sum.inr (Sum.inr k), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩
    let S1 : Finset (Fin m ⊕ Fin m ⊕ Fin r) :=
      (𝒞.filter           fun i : Fin m => f (e (Sum.inl i)) = true).map emb1
    let S2 : Finset (Fin m ⊕ Fin m ⊕ Fin r) :=
      (𝒞.filter           fun j : Fin m => f (e (Sum.inr (Sum.inl j))) = true).map emb2
    let S3 : Finset (Fin m ⊕ Fin m ⊕ Fin r) :=
      (𝒞.filter           fun k : Fin r => f (e (Sum.inr (Sum.inr k))) = true).map emb3
    have hun : (𝒞.filter           fun s : Fin m ⊕ Fin m ⊕ Fin r => f (e s) = true) =
        (S1 ∪ S2) ∪ S3 := by
      ext s
      rcases s with i | (j | k)
      · constructor
        · intro hs
          exact 𝓚                     _ (𝓚                     _
            (𝒿.mpr              ⟨i, 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hs).2⟩, rfl⟩))
        · intro hs
          rcases 𝒹.mp                hs with h12 | h3
          · rcases 𝒹.mp                h12 with h1 | h2
            · rcases 𝒿.mp              h1 with ⟨a, ha, heq⟩
              have := Sum.inl_injective heq; subst this
              exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 ha).2⟩
            · rcases 𝒿.mp              h2 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq.symm).elim
          · rcases 𝒿.mp              h3 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq.symm).elim
      · constructor
        · intro hs
          exact 𝓚                     _ (𝓧                      _
            (𝒿.mpr              ⟨j, 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hs).2⟩, rfl⟩))
        · intro hs
          rcases 𝒹.mp                hs with h12 | h3
          · rcases 𝒹.mp                h12 with h1 | h2
            · rcases 𝒿.mp              h1 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq).elim
            · rcases 𝒿.mp              h2 with ⟨a, ha, heq⟩
              have := Sum.inl_injective (Sum.inr_injective heq); subst this
              exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 ha).2⟩
          · rcases 𝒿.mp              h3 with ⟨_, _, heq⟩
            exact (Sum.inl_ne_inr (Sum.inr_injective heq).symm).elim
      · constructor
        · intro hs
          exact 𝓧                      _
            (𝒿.mpr              ⟨k, 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hs).2⟩, rfl⟩)
        · intro hs
          rcases 𝒹.mp                hs with h12 | h3
          · rcases 𝒹.mp                h12 with h1 | h2
            · rcases 𝒿.mp              h1 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq).elim
            · rcases 𝒿.mp              h2 with ⟨_, _, heq⟩
              exact (Sum.inl_ne_inr (Sum.inr_injective heq)).elim
          · rcases 𝒿.mp              h3 with ⟨a, ha, heq⟩
            have := Sum.inr_injective (Sum.inr_injective heq); subst this
            exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 ha).2⟩
    have hd12 : Disjoint S1 S2 := by
      rw [𝒶                   ]; intro s h1 h2
      rcases 𝒿.mp              h1 with ⟨_, _, rfl⟩
      rcases 𝒿.mp              h2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [𝒶                   ]; intro s h1 h2
      rcases 𝒿.mp              h2 with ⟨_, _, rfl⟩
      rcases 𝒹.mp                h1 with h | h
      · rcases 𝒿.mp              h with ⟨_, _, h'⟩; exact Sum.inl_ne_inr h'
      · rcases 𝒿.mp              h with ⟨_, _, h'⟩; exact Sum.inl_ne_inr (Sum.inr_injective h')
    rw [hun, 𝒰                             hd123, 𝒰                             hd12,
      𝓪              , 𝓪              , 𝓪              ]
  have hdv : ∀ u : Vertex d,
      hammingDist v u = wt (Φ u).1.1 + wt (Φ u).1.2 + wt (Φ u).2 := by
    intro u
    rw [hammingDist_comm, hammingDist_eq_wt_xor, hwt_sum]
    rfl
  have hdw : ∀ u : Vertex d,
      (hammingDist w u = wt (Φ u).1.1 + (m - wt (Φ u).1.2) + wt (Φ u).2) ∨
      (hammingDist w u = wt (Φ u).1.1 + (m - wt (Φ u).1.2) + (r - wt (Φ u).2)) := by
    intro u
    rw [hammingDist_comm, hammingDist_eq_wt_xor, hwt_sum]
    have hx1 : (fun i => xor (u (e (Sum.inl i))) (w (e (Sum.inl i)))) = (Φ u).1.1 := by
      funext i
      simp [Φ, he1 i]
    have hx2 : (fun j => xor (u (e (Sum.inr (Sum.inl j)))) (w (e (Sum.inr (Sum.inl j))))) =
        fun j => !((Φ u).1.2 j) := by
      funext j
      have hvw := he2 j
      dsimp only [Φ]
      cases h1 : u (e (Sum.inr (Sum.inl j))) <;>
      cases h2 : v (e (Sum.inr (Sum.inl j))) <;>
      cases h3 : w (e (Sum.inr (Sum.inl j))) <;> simp_all
    rw [hx1, hx2, wt_compl]
    rcases he3 with he3A | he3B
    · left
      have hx3 : (fun k => xor (u (e (Sum.inr (Sum.inr k)))) (w (e (Sum.inr (Sum.inr k))))) =
          (Φ u).2 := by
        funext k
        simp [Φ, he3A k]
      rw [hx3]
    · right
      have hx3 : (fun k => xor (u (e (Sum.inr (Sum.inr k)))) (w (e (Sum.inr (Sum.inr k))))) =
          fun k => !((Φ u).2 k) := by
        funext k
        have hvw := he3B k
        dsimp only [Φ]
        cases h1 : u (e (Sum.inr (Sum.inr k))) <;>
        cases h2 : v (e (Sum.inr (Sum.inr k))) <;>
        cases h3 : w (e (Sum.inr (Sum.inr k))) <;> simp_all
      rw [hx3, wt_compl]
  -- Choose integer band width `K = ⌈10^{-4} √d⌉`.
  let K : ℕ := Nat.ceil ((1 / 10000 : ℝ) * 𝓈         d)
  have hK_ge : (1 / 10000 : ℝ) * 𝓈         d ≤ K := Nat.le_ceil _
  have hK_pos : 0 < K := by
    have hsqrt : (100000 : ℝ) ≤ 𝓈         d := by
      rw [𝔁            (by norm_num) (by positivity)]
      exact_mod_cast hd
    have : (10 : ℝ) ≤ K := by linarith
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  have hK_le : (K : ℝ) ≤ (2 / 10000 : ℝ) * 𝓈         d := by
    have hsqrt : (100000 : ℝ) ≤ 𝓈         d := by
      rw [𝔁            (by norm_num) (by positivity)]
      exact_mod_cast hd
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 10000 : ℝ) * 𝓈         d)
    linarith
  -- Cover the image under `Φ` by four product sets.
  let E1 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    𝒞.filter           fun q => (2 * K : ℤ) ≤ |2 * (wt q.2 : ℤ) - (r : ℤ)|
  let E2 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    𝒞.filter           fun q => wt q.1.1 + wt q.1.2 < m ∧ wt q.1.1 + (m - wt q.1.2) < m
  let E3 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    𝒞.filter           fun q => m ≤ wt q.1.1 + wt q.1.2 ∧ wt q.1.1 + wt q.1.2 < m + K
  let E4 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    𝒞.filter           fun q => m ≤ wt q.1.1 + (m - wt q.1.2) ∧ wt q.1.1 + (m - wt q.1.2) < m + K
  have hcover :
      (𝒞.filter           fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card ≤
      E1.card + E2.card + E3.card + E4.card := by
    have hinj : (𝒞.filter           fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card ≤
        (((E1 ∪ E2) ∪ E3) ∪ E4).card := by
      refine 𝓎                            Φ ?_ (fun _ _ _ _ h => Φ.injective h)
      intro u hu
      rcases (𝒜.mp                 hu).2 with ⟨⟨_, hv2⟩, ⟨_, hw2⟩⟩
      rw [hdv u] at hv2
      simp only [𝕔             , 𝒹               , E1, E2, E3, E4, 𝒜                ,
        𝒢              , true_and]
      by_cases hz : (2 * K : ℤ) ≤ |2 * (wt (Φ u).2 : ℤ) - (r : ℤ)|
      · exact Or.inl (Or.inl (Or.inl hz))
      · push Not at hz
        have hz_lt : |2 * (wt (Φ u).2 : ℤ) - (r : ℤ)| < 2 * (K : ℤ) := hz
        have hz_bounds := abs_lt.mp hz_lt
        have h1_lt : wt (Φ u).1.1 + wt (Φ u).1.2 < m + K := by
          have : 2 * (wt (Φ u).1.1 + wt (Φ u).1.2 + wt (Φ u).2) < 2 * m + r := by omega
          omega
        have h2_lt : wt (Φ u).1.1 + (m - wt (Φ u).1.2) < m + K := by
          rcases hdw u with hdw1 | hdw2
          · rw [hdw1] at hw2; omega
          · rw [hdw2] at hw2
            have hwz : wt (Φ u).2 ≤ r := wt_le (Φ u).2
            omega
        by_cases hlt1 : wt (Φ u).1.1 + wt (Φ u).1.2 < m
        · by_cases hlt2 : wt (Φ u).1.1 + (m - wt (Φ u).1.2) < m
          · exact Or.inl (Or.inl (Or.inr ⟨hlt1, hlt2⟩))
          · exact Or.inr ⟨by omega, h2_lt⟩
        · exact Or.inl (Or.inr ⟨by omega, h1_lt⟩)
    calc (𝒞.filter           fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card
        ≤ (((E1 ∪ E2) ∪ E3) ∪ E4).card := hinj
      _ ≤ ((E1 ∪ E2) ∪ E3).card + E4.card := 𝓓                    _ _
      _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by linarith [𝓓                    (E1 ∪ E2) E3]
      _ ≤ E1.card + E2.card + E3.card + E4.card := by linarith [𝓓                    E1 E2]
  -- Bound each of `E1, E2, E3, E4`.
  have h2pow : (4 : ℝ) ^ m * (2 : ℝ) ^ r = (2 : ℝ) ^ d := by
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [h4, ← pow_add, h2mr]
  have hE1 : (E1.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
    have hprod : E1 = 𝒞           ×ˢ (𝒞.filter           fun z : Fin r → Bool =>
        (2 * K : ℤ) ≤ |2 * (wt z : ℤ) - (r : ℤ)|) := by
      ext q; simp only [E1, 𝒜                , 𝓼                 , 𝒢              , true_and]
    rw [hprod, 𝓺                  , 𝔃           ]
    have hc1 : ((𝒞           : Finset ((Fin m → Bool) × (Fin m → Bool))).card : ℝ) = (4 : ℝ) ^ m := by
      have : (𝒞           : Finset ((Fin m → Bool) × (Fin m → Bool))).card = 4 ^ m := by
        rw [𝒪               , 𝔞                , 𝓖               , 𝓰                ,
          𝒴               , ← mul_pow]
        rfl
      exact_mod_cast this
    rw [hc1]
    calc (4 : ℝ) ^ m * ((𝒞.filter           fun z : Fin r → Bool =>
            (2 * K : ℤ) ≤ |2 * (wt z : ℤ) - (r : ℤ)|).card : ℝ)
        ≤ (4 : ℝ) ^ m * ((r : ℝ) / (4 * (K : ℝ) ^ 2) * (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (card_wt_centered_ge r K hK_pos) (by positivity)
      _ = (r : ℝ) / (4 * (K : ℝ) ^ 2) * (2 : ℝ) ^ d := by
          rw [← h2pow]; ring
      _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hKsq : (1 / 100000000 : ℝ) * d ≤ (K : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hK_ge 2
            rw [mul_pow, 𝔔            (by positivity)] at this
            linarith
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hE2 : (E2.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ d := by
    have hprod : E2 = (𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m) ×ˢ 𝒞           := by
      ext q; simp only [E2, 𝒜                , 𝓼                 , 𝒢              , true_and, and_true]
    rw [hprod, 𝓺                  , 𝔃           ]
    have h4 : ((𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card : ℝ) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ m := by
      have : 4 * ((𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
          wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card : ℝ) ≤ (4 : ℝ) ^ m := by
        exact_mod_cast four_fold_symmetry_bound m
      linarith
    have hc2 : ((𝒞           : Finset (Fin r → Bool)).card : ℝ) = (2 : ℝ) ^ r := by
      rw [𝒪               , 𝓖               , 𝓰                , 𝒴               ]
      norm_cast
    rw [hc2]
    calc ((𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
            wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card : ℝ) * (2 : ℝ) ^ r
        ≤ ((1 / 4 : ℝ) * (4 : ℝ) ^ m) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ d := by rw [← h2pow]; ring
  have hband_bound : (K : ℝ) * (𝒬          (2 * m) m : ℝ) ≤ (1 / 1000 : ℝ) * (4 : ℝ) ^ m := by
    have hcb := central_binom_div_le m
    have hsqrt_le : (9 / 10 : ℝ) * 𝓈         d ≤ 𝓈         (2 * m + 1) := by
      rw [𝔁            (by positivity) (by positivity), mul_pow, 𝔔            (by positivity)]
      linarith
    have hcb' : (𝒬          (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m / ((9 / 10 : ℝ) * 𝓈         d) := by
      rw [div_le_iff₀ (by positivity)] at hcb
      have hdiv : 1 / 𝓈         (2 * m + 1) ≤ 1 / ((9 / 10 : ℝ) * 𝓈         d) :=
        one_div_le_one_div_of_le (by positivity) hsqrt_le
      calc (𝒬          (2 * m) m : ℝ)
          ≤ 1 / 𝓈         (2 * m + 1) * (4 : ℝ) ^ m := hcb
        _ ≤ 1 / ((9 / 10 : ℝ) * 𝓈         d) * (4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (4 : ℝ) ^ m / ((9 / 10 : ℝ) * 𝓈         d) := by ring
    have hsqrt_pos : 0 < 𝓈         d := 𝔭.mpr             (by exact_mod_cast (by omega : 0 < d))
    calc (K : ℝ) * (𝒬          (2 * m) m : ℝ)
        ≤ ((2 / 10000 : ℝ) * 𝓈         d) * ((4 : ℝ) ^ m / ((9 / 10 : ℝ) * 𝓈         d)) :=
          mul_le_mul hK_le hcb' (𝓊               _) (by positivity)
      _ = (2 / 9000 : ℝ) * (4 : ℝ) ^ m := by field_simp [ne_of_gt hsqrt_pos]; ring
      _ ≤ (1 / 1000 : ℝ) * (4 : ℝ) ^ m := by nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity]
  have hE3 : (E3.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
    have hprod : E3 = (𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K) ×ˢ 𝒞           := by
      ext q; simp only [E3, 𝒜                , 𝓼                 , 𝒢              , true_and, and_true]
    rw [hprod, 𝓺                  , 𝔃           ]
    have hc2 : ((𝒞           : Finset (Fin r → Bool)).card : ℝ) = (2 : ℝ) ^ r := by
      rw [𝒪               , 𝓖               , 𝓰                , 𝒴               ]
      norm_cast
    have hle : ((𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card : ℝ) ≤
        (K : ℝ) * (𝒬          (2 * m) m : ℝ) := by
      exact_mod_cast card_sum_wt_band m K
    rw [hc2]
    calc ((𝒞.filter           fun p : (Fin m → Bool) × (Fin m → Bool) =>
            m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card : ℝ) * (2 : ℝ) ^ r
        ≤ ((K : ℝ) * (𝒬          (2 * m) m : ℝ)) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ ((1 / 1000 : ℝ) * (4 : ℝ) ^ m) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hband_bound (by positivity)
      _ = (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by rw [← h2pow]; ring
  have hE4 : (E4.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
    have hcard4 : E4.card = E3.card := by
      refine 𝒯               (fun q _ => ((q.1.1, fun j => !(q.1.2 j)), q.2)) ?_ ?_ ?_
      · intro q hq
        refine 𝒜.mpr                 ⟨𝒢               _, ?_⟩
        dsimp only; rw [wt_compl]; exact (𝒜.mp                 hq).2
      · intro q₁ _ q₂ _ h
        have h1 := Prod.mk.inj (Prod.mk.inj h).1
        have h2 : q₁.2 = q₂.2 := (Prod.mk.inj h).2
        refine Prod.ext (Prod.ext h1.1 ?_) h2
        funext j
        have hj := congrFun h1.2 j
        cases ha : q₁.1.2 j <;> cases hb : q₂.1.2 j <;> simp_all
      · intro q hq
        refine ⟨((q.1.1, fun j => !(q.1.2 j)), q.2), 𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
        · dsimp only; rw [wt_compl]
          have hq2 := (𝒜.mp                 hq).2
          have hle := wt_le q.1.2
          omega
        · refine Prod.ext (Prod.ext rfl (funext fun j => by dsimp only; cases q.1.2 j <;> decide)) rfl
    rw [hcard4]; exact hE3
  have hcover_r : ((𝒞.filter           fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
    exact_mod_cast hcover
  linarith

/-- Upper bound on the common-neighbor fraction at `(1, 1/2)`:
when `|hammingDist v w - d/2| ≤ 10^{-12} d` and `d ≥ 10^{10}`, `|N(v) ∩ N(w)| ≤ 0.255 * 2^d`. -/
lemma codeg_card_upper {d : ℕ} (hd : 10000000000 ≤ d) (v w : Vertex d)
    (hdist : |(hammingDist v w : ℝ) - (d : ℝ) / 2| ≤ (1 / 1000000000000 : ℝ) * d) :
    ((𝒞.filter           fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card : ℝ) ≤
      (255 / 1000 : ℝ) * (𝒦            (Vertex d) : ℝ) := by
  have hcardV : 𝒦            (Vertex d) = 2 ^ d := by simp
  rw [hcardV, 𝓙           , 𝓗             ]
  let A : Finset (Fin d) := 𝒞.filter           fun i => v i = w i
  let B : Finset (Fin d) := 𝒞.filter           fun i => v i ≠ w i
  have hB_eq : B.card = hammingDist v w := rfl
  have hAB_sum : A.card + B.card = d := by
    have := 𝓉                                      (s := (𝒞           : Finset (Fin d)))
      (p := fun i => v i = w i)
    simpa [A, B] using this
  let a := A.card
  let b := B.card
  let m := min a b
  let r := max a b - min a b
  have h2mr : 2 * m + r = d := by omega
  have hr_le : (r : ℝ) ≤ (2 / 1000000000000 : ℝ) * d := by
    have hab : |((a : ℝ) - (b : ℝ))| = (r : ℝ) := by
      rcases le_total a b with h | h
      · have hr' : r = b - a := by omega
        have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
        rw [hr', 𝓐            h, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · have hr' : r = a - b := by omega
        have hle : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
        rw [hr', 𝓐            h, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [← hab]
    have hsum_r : (a : ℝ) + (b : ℝ) = (d : ℝ) := by exact_mod_cast hAB_sum
    have hdiff : (a : ℝ) - (b : ℝ) = -2 * ((b : ℝ) - (d : ℝ) / 2) := by linarith
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← hB_eq] at hdist
    linarith
  have hm_ge : (49 / 100 : ℝ) * d ≤ (m : ℝ) := by
    have hsum_r : 2 * (m : ℝ) + (r : ℝ) = (d : ℝ) := by exact_mod_cast h2mr
    linarith
  have hAB_disj : Disjoint A B := by
    rw [𝒶                   ]; intro i h1 h2
    exact (𝒜.mp                 h2).2 (𝒜.mp                 h1).2
  have hAB_univ : ∀ i : Fin d, i ∈ A ∨ i ∈ B := fun i => by
    by_cases h : v i = w i
    · exact Or.inl (𝒜.mpr                 ⟨𝒢               _, h⟩)
    · exact Or.inr (𝒜.mpr                 ⟨𝒢               _, h⟩)
  let eAB : ↥A ⊕ ↥B ≃ Fin d :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if h : i ∈ A then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, (hAB_univ i).resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hnot : y.1 ∉ A := fun h => 𝒶.mp                    hAB_disj h y.2
          simp [hnot]
      right_inv := fun i => by by_cases h : i ∈ A <;> simp [h] }
  let eA : Fin a ≃ ↥A := A.equivFin.symm
  let eB : Fin b ≃ ↥B := B.equivFin.symm
  by_cases hab : b ≤ a
  · have ha_eq : a = m + r := by omega
    have hb_eq : b = m := by omega
    let e1 : Fin m ⊕ Fin r ≃ ↥A :=
      (finSumFinEquiv.trans (finCongr ha_eq.symm)).trans eA
    let e2 : Fin m ≃ ↥B := (finCongr hb_eq.symm).trans eB
    let eswap : Fin m ⊕ Fin m ⊕ Fin r ≃ (Fin m ⊕ Fin r) ⊕ Fin m :=
      { toFun := fun s => match s with
          | Sum.inl i => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inl j) => Sum.inr j
          | Sum.inr (Sum.inr k) => Sum.inl (Sum.inr k)
        invFun := fun s => match s with
          | Sum.inl (Sum.inl i) => Sum.inl i
          | Sum.inl (Sum.inr k) => Sum.inr (Sum.inr k)
          | Sum.inr j => Sum.inr (Sum.inl j)
        left_inv := fun s => by rcases s with i | (j | k) <;> rfl
        right_inv := fun s => by rcases s with (i | k) | j <;> rfl }
    refine codeg_card_upper_of_decomp hd v w h2mr hr_le hm_ge
      ((eswap.trans (Equiv.sumCongr e1 e2)).trans eAB) ?_ ?_ (Or.inl ?_)
    · intro i; exact (𝒜.mp                 (e1 (Sum.inl i)).2).2
    · intro j; exact (𝒜.mp                 (e2 j).2).2
    · intro k; exact (𝒜.mp                 (e1 (Sum.inr k)).2).2
  · have ha_eq : a = m := by omega
    have hb_eq : b = m + r := by omega
    let e1 : Fin m ≃ ↥A := (finCongr ha_eq.symm).trans eA
    let e2 : Fin m ⊕ Fin r ≃ ↥B :=
      (finSumFinEquiv.trans (finCongr hb_eq.symm)).trans eB
    refine codeg_card_upper_of_decomp hd v w h2mr hr_le hm_ge
      ((Equiv.sumCongr e1 e2).trans eAB) ?_ ?_ (Or.inr ?_)
    · intro i; exact (𝒜.mp                 (e1 i).2).2
    · intro j; exact (𝒜.mp                 (e2 (Sum.inl j)).2).2
    · intro k; exact (𝒜.mp                 (e2 (Sum.inr k)).2).2

/-! ## Section 3: Tuple Coupling (`powersetCard n` vs `Fin n → Vertex d`) -/

lemma descFactorial_ge_sub_pow (N n : ℕ) : (N - n) ^ n ≤ 𝓔                 N n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [𝔚                     , pow_succ, mul_comm (N - k)]
    have h1 : (N - (k + 1)) ^ k ≤ (N - k) ^ k := 𝔧                   (by omega) k
    have h2 : N - (k + 1) ≤ N - k := by omega
    exact 𝔰              (le_trans h1 ih) h2

lemma powersetCard_prob_le_two_mul_tuple_prob {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (hn : 2 * n ^ 2 ≤ 𝒦            α)
    (P : Finset α → Prop) [DecidablePred P]
    (Q : (Fin n → α) → Prop) [DecidablePred Q]
    (hPQ : ∀ f : Fin n → α, 𝒸                  f → P (𝒞.image           f) → Q f) :
    ((((𝒞           : Finset α).powersetCard n).filter P).card : ℝ) /
        (((𝒞           : Finset α).powersetCard n).card : ℝ) ≤
      2 * ((𝒞.filter           Q).card : ℝ) / (𝒦            α : ℝ) ^ n := by
  let N := 𝒦            α
  have hN_ge_n : n ≤ N := by nlinarith
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : (((𝒞           : Finset α).powersetCard 0).filter P).card ≤ (𝒞.filter           Q).card := by
      by_cases hP : P ∅
      · have hQ : Q Fin.elim0 := hPQ Fin.elim0 (fun i => i.elim0) (by simpa using hP)
        have hL : (((𝒞           : Finset α).powersetCard 0).filter P).card = 1 := by
          rw [𝔇                       , 𝔊                      , if_pos hP, 𝔒                    ]
        have hR : (𝒞.filter           Q).card = 1 := by
          have : 𝒞.filter           Q = {Fin.elim0} := by
            ext f; simp only [𝒜                , 𝒢              , true_and, 𝕐                   ]
            have hf : f = Fin.elim0 := funext fun i => i.elim0
            subst hf; simp [hQ]
          rw [this, 𝔒                    ]
        rw [hL, hR]
      · have hL : (((𝒞           : Finset α).powersetCard 0).filter P).card = 0 := by
          rw [𝔇                       , 𝔊                      , if_neg hP, 𝓿                ]
        rw [hL]; exact Nat.zero_le _
    simp only [𝓠                       , 𝒪               , Nat.choose_zero_right, 𝓶           ,
      div_one, pow_zero]
    have : ((((𝒞           : Finset α).powersetCard 0).filter P).card : ℝ) ≤ ((𝒞.filter           Q).card : ℝ) := by
      exact_mod_cast h1
    linarith [𝓊               (α := ℝ) (𝒞.filter           Q).card]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hN_pos : 0 < N := by nlinarith
  -- Count fibers over `s ∈ powersetCard n`: each `s` has `n!` injective enumerations `Fin n → α`.
  let Inj : Finset (Fin n → α) := 𝒞.filter           𝒸                 
  have hfiber : ∀ s : Finset α, s.card = n →
      (Inj.filter fun f => 𝒞.image           f = s).card = 𝓃             n := by
    intro s hs
    have hcard_equiv : 𝒦            (Fin n ≃ ↥s) = 𝓃             n := by
      have he : (Fin n ≃ ↥s) ≃ (Fin n ≃ Fin n) :=
        Equiv.equivCongr (Equiv.refl (Fin n)) (𝓱                        (by simp [hs]))
      rw [𝔾                  he, 𝔸                , 𝒴               ]
    rw [← hcard_equiv]
    symm
    refine 𝒯               (fun (e : Fin n ≃ ↥s) _ => fun i => (e i).val) ?_ ?_ ?_
    · intro e _
      refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒢               _, ?_⟩, ?_⟩
      · intro i j h; exact e.injective (Subtype.ext h)
      · ext x
        simp only [𝒱               , 𝒢              , true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    · intro e₁ _ e₂ _ h
      ext i; exact congrFun h i
    · intro f hf
      rcases 𝒜.mp                 hf with ⟨hfinj, himg⟩
      have hinj : 𝒸                  f := (𝒜.mp                 hfinj).2
      have hmem : ∀ i : Fin n, f i ∈ s := fun i => by
        rw [← himg]; exact 𝓍                       f (𝒢               i)
      let g : Fin n → ↥s := fun i => ⟨f i, hmem i⟩
      have hg_inj : 𝒸                  g := fun i j h => hinj (congrArg Subtype.val h)
      have hg_bij : 𝔴                  g :=
        (𝓀                                        g).mpr ⟨hg_inj, by simp [hs]⟩
      exact ⟨Equiv.ofBijective g hg_bij, 𝒢               _, rfl⟩
  have hmul_P : ((𝒞.powersetCard           n).filter P).card * 𝓃             n ≤
      (𝒞.filter           Q).card := by
    have h1 : ((𝒞.powersetCard           n).filter P).card * 𝓃             n =
        (Inj.filter fun f => P (𝒞.image           f)).card := by
      rw [𝒾                                 (f := fun f => 𝒞.image           f)
        (t := (𝒞.powersetCard           n).filter P)]
      · have hcongr : ∑ s ∈ (𝒞.powersetCard           n).filter P,
            ((Inj.filter fun f => P (𝒞.image           f)).filter
              fun f => 𝒞.image           f = s).card =
            ∑ _s ∈ (𝒞.powersetCard           n).filter P, 𝓃             n := by
          refine 𝓆                rfl fun s hs => ?_
          rcases 𝒜.mp                 hs with ⟨hsp, hPs⟩
          have hcard_s : s.card = n := (𝓣.mp                       hsp).2
          rw [← hfiber s hcard_s]
          congr 1; ext f
          simp only [𝒜                ]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.symm ▸ hPs⟩, h3⟩
        rw [hcongr, 𝒵               , smul_eq_mul]
      · intro f hf
        rcases 𝒜.mp                 hf with ⟨hfinj, hPf⟩
        have hinj : 𝒸                  f := (𝒜.mp                 hfinj).2
        refine 𝒜.mpr                 ⟨𝓣.mpr                       ⟨𝓢                  _, ?_⟩, hPf⟩
        rw [𝒽                              _ hinj, 𝒪               , 𝒴               ]
    rw [h1]
    refine 𝒳                   fun f hf => ?_
    rcases 𝒜.mp                 hf with ⟨hfinj, hPf⟩
    exact 𝒜.mpr                 ⟨𝒢               _, hPQ f (𝒜.mp                 hfinj).2 hPf⟩
  have hchoose_step : ∀ a k : ℕ, a.choose (k + 1) * (k + 1) = a.choose k * (a - k) := by
    intro a
    induction a with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      cases k with
      | zero => simp
      | succ j =>
        by_cases hmj : m ≤ j
        · have h1 : (m + 1).choose (j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : (m + 1) - (j + 1) = 0 := by omega
          rw [h1, h2, zero_mul, mul_zero]
        · rw [𝔢                    m (j + 1), add_mul]
          have hA : m.choose (j + 1) * (j + 2) = m.choose (j + 1) * (j + 1) + m.choose (j + 1) := by ring
          rw [hA, ih j, ih (j + 1)]
          have hsub : m - (j + 1) + 1 = m - j := by omega
          have hsub2 : m + 1 - (j + 1) = m - j := by omega
          rw [hsub2, 𝔢                    m j]
          calc m.choose j * (m - j) + m.choose (j + 1) + m.choose (j + 1) * (m - (j + 1))
              = m.choose j * (m - j) + m.choose (j + 1) * (m - (j + 1) + 1) := by ring
            _ = (m.choose j + m.choose (j + 1)) * (m - j) := by rw [hsub]; ring
  have hchoose_desc : ∀ a b : ℕ, a.choose b * b.factorial = a.descFactorial b := by
    intro a b
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, 𝔚                     , ← ih]
      calc a.choose (k + 1) * ((k + 1) * k.factorial)
          = (a.choose (k + 1) * (k + 1)) * k.factorial := by ring
        _ = (a.choose k * (a - k)) * k.factorial := by rw [hchoose_step]
        _ = (a - k) * (a.choose k * k.factorial) := by ring
  have hdenom : ((𝒞           : Finset α).powersetCard n).card * 𝓃             n = 𝓔                 N n := by
    rw [𝓠                       , 𝒪               ]
    exact hchoose_desc N n
  have hdesc_ge : ((N : ℝ) ^ n) / 2 ≤ (𝓔                 N n : ℝ) := by
    have h1 : ((N - n : ℕ) : ℝ) ^ n ≤ (𝓔                 N n : ℝ) := by
      exact_mod_cast descFactorial_ge_sub_pow N n
    have h2 : (1 - (n : ℝ) / N) ^ n ≥ 1 - (n : ℝ) * ((n : ℝ) / N) := by
      have hlt : (-2 : ℝ) ≤ -((n : ℝ) / N) := by
        have : (n : ℝ) / N ≤ 1 := by rw [div_le_one (by exact_mod_cast hN_pos)]; exact_mod_cast hN_ge_n
        linarith
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hlt n
    have h3 : (1 / 2 : ℝ) ≤ 1 - (n : ℝ) * ((n : ℝ) / N) := by
      have hnn : (2 * n ^ 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have : (n : ℝ) * ((n : ℝ) / N) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hN_pos)]
        nlinarith
      linarith
    have h4 : ((N : ℝ) ^ n) * (1 - (n : ℝ) / N) ^ n = ((N - n : ℕ) : ℝ) ^ n := by
      rw [← mul_pow, 𝓐            hN_ge_n]
      congr 1; field_simp [ne_of_gt (show (0 : ℝ) < N by exact_mod_cast hN_pos)]
    have h5 : (N : ℝ) ^ n / 2 ≤ ((N - n : ℕ) : ℝ) ^ n := by
      rw [← h4]; nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ n by positivity]
    linarith
  have hfac_pos : (0 : ℝ) < 𝓃             n := 𝓵.mpr            (Nat.factorial_pos n)
  have hch_pos : (0 : ℝ) < ((𝒞           : Finset α).powersetCard n).card := by
    rw [𝓠                       , 𝒪               ]
    exact 𝓵.mpr            (𝔱              hN_ge_n)
  have hmul_P_r : ((((𝒞           : Finset α).powersetCard n).filter P).card : ℝ) * (𝓃             n : ℝ) ≤
      ((𝒞.filter           Q).card : ℝ) := by
    exact_mod_cast hmul_P
  have hdenom_r : (((𝒞           : Finset α).powersetCard n).card : ℝ) * (𝓃             n : ℝ) =
      (𝓔                 N n : ℝ) := by
    exact_mod_cast hdenom
  rw [div_le_div_iff₀ hch_pos (by positivity)]
  have hstep : ((((𝒞           : Finset α).powersetCard n).filter P).card : ℝ) * (𝓃             n : ℝ) *
      (N : ℝ) ^ n ≤ 2 * ((𝒞.filter           Q).card : ℝ) *
      ((((𝒞           : Finset α).powersetCard n).card : ℝ) * (𝓃             n : ℝ)) := by
    rw [hdenom_r]
    calc ((((𝒞           : Finset α).powersetCard n).filter P).card : ℝ) * (𝓃             n : ℝ) * (N : ℝ) ^ n
        ≤ ((𝒞.filter           Q).card : ℝ) * (N : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hmul_P_r (by positivity)
      _ ≤ ((𝒞.filter           Q).card : ℝ) * (2 * (𝓔                 N n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (𝓊               _)
      _ = 2 * ((𝒞.filter           Q).card : ℝ) * (𝓔                 N n : ℝ) := by ring
  refine le_of_mul_le_mul_right ?_ hfac_pos
  calc ((((𝒞           : Finset α).powersetCard n).filter P).card : ℝ) *
        (𝒦            α : ℝ) ^ n * (𝓃             n : ℝ)
      = ((((𝒞           : Finset α).powersetCard n).filter P).card : ℝ) *
        (𝓃             n : ℝ) * (N : ℝ) ^ n := by dsimp only [N]; ring
    _ ≤ 2 * ((𝒞.filter           Q).card : ℝ) *
        ((((𝒞           : Finset α).powersetCard n).card : ℝ) * (𝓃             n : ℝ)) := hstep
    _ = 2 * ((𝒞.filter           Q).card : ℝ) *
        (((𝒞           : Finset α).powersetCard n).card : ℝ) * (𝓃             n : ℝ) := by ring

/-! ## Section 4: Deterministic Quasirandomness ⇒ Hamiltonian Cycle ⇒ `pathCount ≥ n^C` -/

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    𝔣                 fun x _ => 𝔣                 fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have hsub : ∀ y : ι, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 :=
        fun y => by ring
      simp_rw [hsub]
      rw [𝓦                     , 𝔏                     , 𝒵               , nsmul_eq_mul,
        ← 𝓛             ]
    rw [𝓆                rfl h1, 𝓦                     , 𝔏                     ,
      ← 𝓛             , ← 𝕃             , ← 𝓛             , 𝒵               , nsmul_eq_mul]
    ring
  linarith

lemma quasirandom_has_edge {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (hE_symm : ∀ u v, E u v → E v u)
    (hn : 1000 ≤ 𝒦            V)
    (hdeg : ∀ v : V, 97 * 𝒦            V ≤ 200 * (𝒞.filter           fun u => E v u).card)
    (hcodeg : ∀ u v : V, u ≠ v →
      200 * (𝒞.filter           fun w => E u w ∧ E v w).card ≤ 53 * 𝒦            V)
    (S T : Finset V) (_hdisj : Disjoint S T)
    (hS : 15 * 𝒦            V ≤ 100 * S.card)
    (hT : 15 * 𝒦            V ≤ 100 * T.card) :
    ∃ u ∈ S, ∃ w ∈ T, E u w := by
  by_contra hno
  push Not at hno
  let n : ℕ := 𝒦            V
  let dS : V → ℝ := fun w => ((S.filter fun u => E u w).card : ℝ)
  have hdS_zero : ∀ w ∈ T, dS w = 0 := by
    intro w hw
    have hfilt : S.filter (fun u => E u w) = ∅ := by
      ext u; simp only [𝒜                , 𝓹                  , iff_false, not_and]
      intro hu; exact hno u hu w hw
    simp [dS, hfilt]
  have hsum1 : ∑ w ∈ 𝒞           \ T, dS w = ∑ u ∈ S, ((𝒞.filter           fun w => E u w).card : ℝ) := by
    have htot : ∑ w ∈ 𝒞           \ T, dS w = ∑ w : V, dS w := by
      have hpart := 𝕀                (s₁ := T) (s₂ := 𝒞          ) (f := dS) (𝓢                  T)
      have hT0 : ∑ w ∈ T, dS w = 0 := 𝕆                  hdS_zero
      linarith
    rw [htot]
    dsimp only [dS]
    simp_rw [𝓽                 , 𝓘           , 𝔙           , 𝓶           , 𝓳            ]
    exact 𝔄              
  have hsum1_ge : (97 / 200 : ℝ) * n * S.card ≤ ∑ w ∈ 𝒞           \ T, dS w := by
    rw [hsum1]
    calc (97 / 200 : ℝ) * n * S.card
        = ∑ _u ∈ S, (97 / 200 : ℝ) * n := by simp [𝒵               ]; ring
      _ ≤ ∑ u ∈ S, ((𝒞.filter           fun w => E u w).card : ℝ) := by
          refine 𝒷                 fun u _ => ?_
          have hdu : (97 * n : ℝ) ≤ 200 * ((𝒞.filter           fun w => E u w).card : ℝ) := by
            exact_mod_cast hdeg u
          linarith
  have hsum2 : ∑ w : V, (dS w) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ) := by
    have hterm : ∀ w : V, (dS w) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (if E u w ∧ E v w then (1 : ℝ) else 0) := by
      intro w
      dsimp only [dS]
      rw [sq, 𝓽                 , 𝓘           ]
      simp only [𝔙           , 𝓶           , 𝓳            ]
      rw [𝕂                 ]
      refine 𝓆                rfl fun u _ => 𝓆                rfl fun v _ => ?_
      split_ifs <;> simp_all
    simp_rw [hterm]
    rw [𝔄              ]
    refine 𝓆                rfl fun u _ => ?_
    rw [𝔄              ]
    refine 𝓆                rfl fun v _ => ?_
    rw [𝓽                 , 𝓘           ]
    simp only [𝔙           , 𝓶           , 𝓳            ]
  have hsum2_le : ∑ w ∈ 𝒞           \ T, (dS w) ^ 2 ≤
      (S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n := by
    calc ∑ w ∈ 𝒞           \ T, (dS w) ^ 2
        ≤ ∑ w : V, (dS w) ^ 2 := 𝓂                                fun w => sq_nonneg _
      _ = ∑ u ∈ S, ∑ v ∈ S, ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ) := hsum2
      _ ≤ ∑ u ∈ S, ((n : ℝ) + ∑ _v ∈ S, (53 / 200 : ℝ) * n) := by
          refine 𝒷                 fun u hu => ?_
          have hsplit : ∑ v ∈ S, ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ) =
              ((𝒞.filter           fun w => E u w ∧ E u w).card : ℝ) +
              ∑ v ∈ S.erase u, ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ) :=
            (𝕟                    _ _ hu).symm
          rw [hsplit]
          have hdiag : ((𝒞.filter           fun w => E u w ∧ E u w).card : ℝ) ≤ n := by
            exact_mod_cast 𝓏                   _
          have hoff : ∑ v ∈ S.erase u, ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ) ≤
              ∑ _v ∈ S, (53 / 200 : ℝ) * n := by
            calc ∑ v ∈ S.erase u, ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ)
                ≤ ∑ _v ∈ S.erase u, (53 / 200 : ℝ) * n := by
                  refine 𝒷                 fun v hv => ?_
                  have hne : u ≠ v := (𝓲.mp                hv).1.symm
                  have hcd : 200 * ((𝒞.filter           fun w => E u w ∧ E v w).card : ℝ) ≤
                      53 * n := by exact_mod_cast hcodeg u v hne
                  linarith
              _ ≤ ∑ _v ∈ S, (53 / 200 : ℝ) * n :=
                  𝓸                                     (𝕘                   u S) (fun _ _ _ => by positivity)
          linarith
      _ = (S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n := by
          simp [𝒵               ]; ring
  have hCS := sq_sum_le_card_mul_sum_sq (𝒞           \ T) dS
  have hcard_sdiff : ((𝒞           \ T).card : ℝ) = (n : ℝ) - T.card := by
    rw [𝔥                , 𝔤                , 𝒪               , 𝓐            (𝓏                   T)]
  rw [hcard_sdiff] at hCS
  have hsq_ge : ((97 / 200 : ℝ) * n * S.card) ^ 2 ≤ (∑ w ∈ 𝒞           \ T, dS w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum1_ge 2
  have hprod_le : ((n : ℝ) - T.card) * (∑ w ∈ 𝒞           \ T, (dS w) ^ 2) ≤
      ((n : ℝ) - T.card) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) := by
    refine mul_le_mul_of_nonneg_left hsum2_le ?_
    have : (T.card : ℝ) ≤ n := by exact_mod_cast 𝓏                   T
    linarith
  have hcomb : ((97 / 200 : ℝ) * n * S.card) ^ 2 ≤
      ((n : ℝ) - T.card) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) :=
    le_trans hsq_ge (le_trans hCS hprod_le)
  have hn_r : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hS_r : (15 / 100 : ℝ) * n ≤ S.card := by
    have : (15 * n : ℝ) ≤ 100 * S.card := by exact_mod_cast hS
    linarith
  have hT_r : (15 / 100 : ℝ) * n ≤ T.card := by
    have : (15 * n : ℝ) ≤ 100 * T.card := by exact_mod_cast hT
    linarith
  have hS_ge150 : (150 : ℝ) ≤ S.card := by linarith
  -- Divide out `n * S.card > 0` by checking `(97/200)^2 * n * S.card > 0.85 * n * (1 + 53/200 * S.card)`.
  have hbound1 : (n : ℝ) - T.card ≤ (85 / 100 : ℝ) * n := by linarith
  have hbound2 : ((n : ℝ) - T.card) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) ≤
      ((85 / 100 : ℝ) * n) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) :=
    mul_le_mul_of_nonneg_right hbound1 (by positivity)
  have hcontra : ((97 / 200 : ℝ) * n * S.card) ^ 2 ≤
      ((85 / 100 : ℝ) * n) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) :=
    le_trans hcomb hbound2
  have hfactor : (0 : ℝ) < (n : ℝ) ^ 2 * (S.card : ℝ) := by positivity
  have hdiv : ((97 / 200 : ℝ) ^ 2 * (S.card : ℝ)) ≤
      (85 / 100 : ℝ) * (1 + (53 / 200 : ℝ) * (S.card : ℝ)) := by
    nlinarith
  linarith

/-- Cycle-closing permutation 1 (Dirac): `0..i, L-1..i+1`. -/
noncomputable def cyclePerm1 (L i : ℕ) (hi : i + 1 < L) : Fin L ≃ Fin L := by
  let f : Fin L → Fin L := fun t =>
    if h : t.1 ≤ i then ⟨t.1, t.2⟩
    else ⟨L - 1 - (t.1 - (i + 1)), by omega⟩
  have hinj : 𝒸                  f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (congrArg Fin.val hab)
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
  exact Equiv.ofBijective f ((𝓀                                        f).mpr ⟨hinj, rfl⟩)

lemma cyclePerm1_apply (L i : ℕ) (hi : i + 1 < L) (t : Fin L) :
    cyclePerm1 L i hi t =
      if _ : t.1 ≤ i then ⟨t.1, t.2⟩ else ⟨L - 1 - (t.1 - (i + 1)), by omega⟩ := rfl

/-- Cycle-closing permutation 2: `0..i, j+1..L-1, j..i+1` (`i + 1 ≤ j`, `j + 1 < L`). -/
noncomputable def cyclePerm2 (L i j : ℕ) (hij : i + 1 ≤ j) (hj : j + 1 < L) : Fin L ≃ Fin L := by
  let f : Fin L → Fin L := fun t =>
    if h1 : t.1 ≤ i then ⟨t.1, t.2⟩
    else if h2 : t.1 ≤ i + (L - 1 - j) then ⟨j + 1 + (t.1 - (i + 1)), by omega⟩
    else ⟨j - (t.1 - (i + L - j)), by omega⟩
  have hinj : 𝒸                  f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega))
  exact Equiv.ofBijective f ((𝓀                                        f).mpr ⟨hinj, rfl⟩)

lemma cyclePerm2_apply (L i j : ℕ) (hij : i + 1 ≤ j) (hj : j + 1 < L) (t : Fin L) :
    cyclePerm2 L i j hij hj t =
      if h1 : t.1 ≤ i then ⟨t.1, t.2⟩
      else if h2 : t.1 ≤ i + (L - 1 - j) then ⟨j + 1 + (t.1 - (i + 1)), by omega⟩
      else ⟨j - (t.1 - (i + L - j)), by omega⟩ := rfl

/-- Cycle-closing permutation 3: `0..a, b..L-1, a+1..b-1` (`a + 2 ≤ b`, `b < L`). -/
noncomputable def cyclePerm3 (L a b : ℕ) (hab : a + 2 ≤ b) (hb : b < L) : Fin L ≃ Fin L := by
  let f : Fin L → Fin L := fun t =>
    if h1 : t.1 ≤ a then ⟨t.1, t.2⟩
    else if h2 : t.1 ≤ a + (L - b) then ⟨b + (t.1 - (a + 1)), by omega⟩
    else ⟨a + 1 + (t.1 - (a + L - b + 1)), by omega⟩
  have hinj : 𝒸                  f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy <;> (have := congrArg Fin.val hxy; dsimp at this; exact Fin.ext (by omega))
  exact Equiv.ofBijective f ((𝓀                                        f).mpr ⟨hinj, rfl⟩)

lemma cyclePerm3_apply (L a b : ℕ) (hab : a + 2 ≤ b) (hb : b < L) (t : Fin L) :
    cyclePerm3 L a b hab hb t =
      if h1 : t.1 ≤ a then ⟨t.1, t.2⟩
      else if h2 : t.1 ≤ a + (L - b) then ⟨b + (t.1 - (a + 1)), by omega⟩
      else ⟨a + 1 + (t.1 - (a + L - b + 1)), by omega⟩ := rfl

/-- Deterministic Hamiltonicity: every sufficiently large quasirandom graph has a Hamiltonian cycle. -/
lemma exists_hamCycle {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E]
    (hE_symm : ∀ u v, E u v → E v u) (hE_irrefl : ∀ v, ¬ E v v)
    (hn : 1000 ≤ 𝒦            V)
    (hdeg : ∀ v : V, 97 * 𝒦            V ≤ 200 * (𝒞.filter           fun u => E v u).card)
    (hcodeg : ∀ u v : V, u ≠ v →
      200 * (𝒞.filter           fun w => E u w ∧ E v w).card ≤ 53 * 𝒦            V) :
    ∃ c : Fin (𝒦            V) ≃ V,
      ∀ i : Fin (𝒦            V),
        E (c i) (c ⟨(i.1 + 1) % 𝒦            V, 𝓇          _ (by omega)⟩) := by
  classical
  let n := 𝒦            V
  let IsPath (L : ℕ) (p : Fin L ↪ V) : Prop :=
    ∀ (i : ℕ) (hi : i + 1 < L), E (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)
  let validL : Finset ℕ := (𝓅            (n + 1)).filter fun L => ∃ p : Fin L ↪ V, IsPath L p
  have hvalid_ne : validL.Nonempty := by
    have hVne : Nonempty V := 𝔑.mp                    (by omega)
    rcases hVne with ⟨v0⟩
    refine ⟨1, 𝒜.mpr                 ⟨𝒻.mpr                (by omega), ?_⟩⟩
    exact ⟨⟨fun _ => v0, fun a b _ => Subsingleton.elim a b⟩, fun i hi => by omega⟩
  let L := validL.max' hvalid_ne
  have hL_mem : L ∈ validL := 𝕖               validL hvalid_ne
  have hL_le : L ≤ n := 𝓥.mp               (𝒻.mp                (𝒜.mp                 hL_mem).1)
  have hL_max : ∀ L' ≤ n, (∃ p : Fin L' ↪ V, IsPath L' p) → L' ≤ L := fun L' hle hex =>
    𝔪              validL L' (𝒜.mpr                 ⟨𝒻.mpr                (by omega), hex⟩)
  rcases (𝒜.mp                 hL_mem).2 with ⟨p, hp⟩
  have hL_pos : 0 < L := by
    have h1 : 1 ∈ validL := by
      have hVne : Nonempty V := 𝔑.mp                    (by omega)
      rcases hVne with ⟨v0⟩
      exact 𝒜.mpr                 ⟨𝒻.mpr                (by omega),
        ⟨⟨fun _ => v0, fun a b _ => Subsingleton.elim a b⟩, fun i hi => by omega⟩⟩
    have := 𝔪              validL 1 h1
    omega
  -- All neighbors of `p 0` and `p (L - 1)` lie on `p`.
  have hnbr_first : ∀ w : V, E (p ⟨0, hL_pos⟩) w → ∃ k : Fin L, p k = w := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hL1_le : L + 1 ≤ n := by
      have hcard_lt : (𝒞.image           p).card < 𝒦            V := by
        refine 𝔛                   ?_
        rw [𝔅                           ]
        refine ⟨𝓢                  _, fun heq => ?_⟩
        have hw_mem : w ∈ 𝒞.image           p := by rw [heq]; exact 𝒢               w
        rcases 𝒱.mp                hw_mem with ⟨k, _, hk⟩
        exact hnot k hk
      rw [𝒽                              _ p.injective, 𝒪               , 𝒴               ] at hcard_lt
      omega
    let p' : Fin (L + 1) ↪ V :=
      ⟨fun t => if h : t.1 = 0 then w else p ⟨t.1 - 1, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hnot ⟨b.1 - 1, by omega⟩ hab.symm).elim
        · exact (hnot ⟨a.1 - 1, by omega⟩ hab).elim
        · have := p.injective hab
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)⟩
    have hp'_apply : ∀ t : Fin (L + 1),
        p' t = if h : t.1 = 0 then w else p ⟨t.1 - 1, by omega⟩ := fun _ => rfl
    have hp' : IsPath (L + 1) p' := by
      intro i hi
      rw [hp'_apply, hp'_apply]
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        rw [dif_pos rfl, dif_neg (by omega)]
        exact hE_symm _ _ hw
      · rw [dif_neg hi0, dif_neg (by omega)]
        have hstep := hp (i - 1) (by omega)
        convert hstep using 2
        exact Fin.ext (by dsimp only; omega)
    have := hL_max (L + 1) hL1_le ⟨p', hp'⟩
    omega
  have hnbr_last : ∀ w : V, E (p ⟨L - 1, by omega⟩) w → ∃ k : Fin L, p k = w := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hL1_le : L + 1 ≤ n := by
      have hcard_lt : (𝒞.image           p).card < 𝒦            V := by
        refine 𝔛                   ?_
        rw [𝔅                           ]
        refine ⟨𝓢                  _, fun heq => ?_⟩
        have hw_mem : w ∈ 𝒞.image           p := by rw [heq]; exact 𝒢               w
        rcases 𝒱.mp                hw_mem with ⟨k, _, hk⟩
        exact hnot k hk
      rw [𝒽                              _ p.injective, 𝒪               , 𝒴               ] at hcard_lt
      omega
    let p' : Fin (L + 1) ↪ V :=
      ⟨fun t => if h : t.1 < L then p ⟨t.1, h⟩ else w, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (p.injective hab); dsimp at this; exact Fin.ext this
        · exact (hnot ⟨a.1, ha⟩ hab).elim
        · exact (hnot ⟨b.1, hb⟩ hab.symm).elim
        · exact Fin.ext (by omega)⟩
    have hp'_apply : ∀ t : Fin (L + 1),
        p' t = if h : t.1 < L then p ⟨t.1, h⟩ else w := fun _ => rfl
    have hp' : IsPath (L + 1) p' := by
      intro i hi
      rw [hp'_apply, hp'_apply]
      dsimp only
      by_cases hiL : i + 1 < L
      · have hi' : i < L := by omega
        rw [dif_pos hi', dif_pos hiL]
        exact hp i hiL
      · have hi_eq : i = L - 1 := by omega
        have hi' : i < L := by omega
        rw [dif_pos hi', dif_neg hiL]
        convert hw using 2; exact Fin.ext hi_eq
    have := hL_max (L + 1) hL1_le ⟨p', hp'⟩
    omega
  -- Bound `L` from below using `deg (p 0)`.
  have hL_ge : 97 * n ≤ 200 * L := by
    have hsub : (𝒞.filter           fun w => E (p ⟨0, hL_pos⟩) w) ⊆ 𝒞.image           p := by
      intro w hw
      rcases hnbr_first w (𝒜.mp                 hw).2 with ⟨k, rfl⟩
      exact 𝓍                       p (𝒢               k)
    have hcard := 𝒳                   hsub
    rw [𝒽                              _ p.injective, 𝒪               , 𝒴               ] at hcard
    have := hdeg (p ⟨0, hL_pos⟩)
    omega
  -- Prove there exists a cycle permutation `π : Fin L ≃ Fin L` of the `L` vertices of `p`.
  have hcycle : ∃ π : Fin L ≃ Fin L,
      ∀ t : Fin L, E (p (π t)) (p (π ⟨(t.1 + 1) % L, 𝓇          _ hL_pos⟩)) := by
    let M : ℕ := L / 2
    let L1 : Finset (Fin L) := 𝒞.filter           fun i =>
      i.1 < M ∧ ∃ hi : i.1 + 1 < L, E (p ⟨0, hL_pos⟩) (p ⟨i.1 + 1, hi⟩)
    let R1 : Finset (Fin L) := 𝒞.filter           fun i =>
      M ≤ i.1 ∧ i.1 + 1 < L ∧ ∃ hi : i.1 + 1 < L, E (p ⟨0, hL_pos⟩) (p ⟨i.1 + 1, hi⟩)
    let L2 : Finset (Fin L) := 𝒞.filter           fun i =>
      i.1 < M ∧ E (p ⟨L - 1, by omega⟩) (p i)
    let R2 : Finset (Fin L) := 𝒞.filter           fun i =>
      M ≤ i.1 ∧ i.1 + 1 < L ∧ E (p ⟨L - 1, by omega⟩) (p i)
    have hL1R1_disj : Disjoint L1 R1 := by
      rw [𝒶                   ]; intro i h1 h2
      have := (𝒜.mp                 h1).2.1; have := (𝒜.mp                 h2).2.1; omega
    have hL2R2_disj : Disjoint L2 R2 := by
      rw [𝒶                   ]; intro i h1 h2
      have := (𝒜.mp                 h1).2.1; have := (𝒜.mp                 h2).2.1; omega
    have hdeg1_eq : (𝒞.filter           fun w => E (p ⟨0, hL_pos⟩) w).card ≤ L1.card + R1.card := by
      rw [← 𝒰                             hL1R1_disj]
      refine 𝓎                            (fun w =>
          if h : ∃ k : Fin L, p k = w then
            let k := Classical.choose h
            ⟨k.1 - 1, by omega⟩
          else ⟨0, hL_pos⟩) ?_ ?_
      · intro w hw
        have hwE : E (p ⟨0, hL_pos⟩) w := (𝒜.mp                 hw).2
        have hex := hnbr_first w hwE
        dsimp only
        rw [dif_pos hex]
        set k := Classical.choose hex
        have hk : p k = w := Classical.choose_spec hex
        have hk_pos : 0 < k.1 := by
          by_contra h0
          have hk0 : k = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [hk0] at hk; rw [← hk] at hwE; exact hE_irrefl _ hwE
        have hstep : E (p ⟨0, hL_pos⟩) (p ⟨(k.1 - 1) + 1, by omega⟩) := by
          have heq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin L) = k := Fin.ext (by dsimp only; omega)
          rw [heq, hk]; exact hwE
        by_cases hkM : k.1 - 1 < M
        · refine 𝓚                     _ (𝒜.mpr                 ⟨𝒢               _, ?_, ?_, hstep⟩)
          · exact hkM
          · dsimp only; omega
        · refine 𝓧                      _ (𝒜.mpr                 ⟨𝒢               _, ?_, ?_, ?_, hstep⟩)
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
      · intro w₁ hw₁ w₂ hw₂ heq
        have hex₁ := hnbr_first w₁ (𝒜.mp                 hw₁).2
        have hex₂ := hnbr_first w₂ (𝒜.mp                 hw₂).2
        dsimp only at heq
        rw [dif_pos hex₁, dif_pos hex₂] at heq
        set k₁ := Classical.choose hex₁
        set k₂ := Classical.choose hex₂
        have hk₁ : p k₁ = w₁ := Classical.choose_spec hex₁
        have hk₂ : p k₂ = w₂ := Classical.choose_spec hex₂
        have hk1_pos : 0 < k₁.1 := by
          by_contra h0
          have : k₁ = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at hk₁; exact hE_irrefl _ (hk₁ ▸ (𝒜.mp                 hw₁).2)
        have hk2_pos : 0 < k₂.1 := by
          by_contra h0
          have : k₂ = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at hk₂; exact hE_irrefl _ (hk₂ ▸ (𝒜.mp                 hw₂).2)
        have hv : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val heq
        have hk_eq : k₁ = k₂ := Fin.ext (by omega)
        rw [← hk₁, ← hk₂, hk_eq]
    have hdeg2_eq : (𝒞.filter           fun w => E (p ⟨L - 1, by omega⟩) w).card ≤ L2.card + R2.card := by
      rw [← 𝒰                             hL2R2_disj]
      refine 𝓎                            (fun w =>
          if h : ∃ k : Fin L, p k = w then Classical.choose h else ⟨0, hL_pos⟩) ?_ ?_
      · intro w hw
        have hwE : E (p ⟨L - 1, by omega⟩) w := (𝒜.mp                 hw).2
        have hex := hnbr_last w hwE
        dsimp only
        rw [dif_pos hex]
        set k := Classical.choose hex
        have hk : p k = w := Classical.choose_spec hex
        have hk_lt : k.1 + 1 < L := by
          by_contra h0
          have : k = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at hk; exact hE_irrefl _ (hk ▸ hwE)
        by_cases hkM : k.1 < M
        · exact 𝓚                     _ (𝒜.mpr                 ⟨𝒢               _, hkM, hk ▸ hwE⟩)
        · exact 𝓧                      _ (𝒜.mpr                 ⟨𝒢               _, by omega, hk_lt, hk ▸ hwE⟩)
      · intro w₁ hw₁ w₂ hw₂ heq
        have hex₁ := hnbr_last w₁ (𝒜.mp                 hw₁).2
        have hex₂ := hnbr_last w₂ (𝒜.mp                 hw₂).2
        dsimp only at heq
        rw [dif_pos hex₁, dif_pos hex₂] at heq
        rw [← Classical.choose_spec hex₁, ← Classical.choose_spec hex₂, heq]
    have hsum1_ge : 97 * n ≤ 200 * (L1.card + R1.card) := by
      have := hdeg (p ⟨0, hL_pos⟩); omega
    have hsum2_ge : 97 * n ≤ 200 * (L2.card + R2.card) := by
      have := hdeg (p ⟨L - 1, by omega⟩); omega
    -- Subcase A: `L1 ∩ L2 ≠ ∅` or `R1 ∩ R2 ≠ ∅` gives an immediate Dirac cycle.
    by_cases hdirac : (L1 ∩ L2).Nonempty ∨ (R1 ∩ R2).Nonempty
    · have hex_i : ∃ i : Fin L, ∃ hi : i.1 + 1 < L,
          E (p ⟨0, hL_pos⟩) (p ⟨i.1 + 1, hi⟩) ∧ E (p ⟨L - 1, by omega⟩) (p i) := by
        rcases hdirac with ⟨i, hi⟩ | ⟨i, hi⟩
        · rcases 𝔩.mp                hi with ⟨h1, h2⟩
          rcases (𝒜.mp                 h1).2 with ⟨_, hi', hE1⟩
          exact ⟨i, hi', hE1, (𝒜.mp                 h2).2.2⟩
        · rcases 𝔩.mp                hi with ⟨h1, h2⟩
          rcases (𝒜.mp                 h1).2 with ⟨_, _, hi', hE1⟩
          exact ⟨i, hi', hE1, (𝒜.mp                 h2).2.2.2⟩
      rcases hex_i with ⟨i, hi, hE1, hE2⟩
      refine ⟨cyclePerm1 L i.1 hi, fun t => ?_⟩
      rw [cyclePerm1_apply, cyclePerm1_apply]
      dsimp only
      by_cases ht1 : t.1 < i.1
      · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
        rw [dif_pos (by omega), dif_pos (by omega)]
        convert hp t.1 (by omega) using 2; exact Fin.ext htn
      · by_cases ht2 : t.1 = i.1
        · have htn : (t.1 + 1) % L = i.1 + 1 := by rw [ht2]; exact 𝒩                hi
          rw [dif_pos (by omega), dif_neg (by omega)]
          have heq1 : (⟨t.1, t.2⟩ : Fin L) = i := Fin.ext ht2
          have heq2 : (⟨L - 1 - ((t.1 + 1) % L - (i.1 + 1)), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq1, heq2]; exact hE_symm _ _ hE2
        · by_cases ht3 : t.1 + 1 < L
          · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                ht3
            rw [dif_neg (by omega), dif_neg (by omega)]
            have hidx : L - 1 - (t.1 - (i.1 + 1)) = (L - 1 - ((t.1 + 1) % L - (i.1 + 1))) + 1 := by omega
            have hstep := hp (L - 1 - ((t.1 + 1) % L - (i.1 + 1))) (by omega)
            refine hE_symm _ _ ?_
            convert hstep using 2; exact Fin.ext (by dsimp only; exact hidx)
          · have ht_last : t.1 = L - 1 := by omega
            have htn : (t.1 + 1) % L = 0 := by rw [show t.1 + 1 = L by omega, 𝔘           ]
            rw [dif_neg (by omega), dif_pos (by omega)]
            have heq1 : (⟨L - 1 - (t.1 - (i.1 + 1)), by omega⟩ : Fin L) = ⟨i.1 + 1, hi⟩ :=
              Fin.ext (by dsimp only; omega)
            have heq2 : (⟨(t.1 + 1) % L, 𝓇          _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
              Fin.ext htn
            rw [heq1, heq2]; exact hE_symm _ _ hE1
    · -- Subcase B: `L1 ∩ L2 = ∅` and `R1 ∩ R2 = ∅`.
      push Not at hdirac
      have hdisjL : Disjoint L1 L2 := 𝓾.mpr                                  hdirac.1
      have hdisjR : Disjoint R1 R2 := 𝓾.mpr                                  hdirac.2
      have hL_cap : L1.card + L2.card ≤ M := by
        rw [← 𝒰                             hdisjL]
        calc (L1 ∪ L2).card ≤ (𝒞.filter           fun i : Fin L => i.1 < M).card := by
              refine 𝒳                   fun i hi => ?_
              rcases 𝒹.mp                hi with h | h
              · exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 h).2.1⟩
              · exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 h).2.1⟩
          _ = M := by
              have hbij : (𝒞.filter           fun i : Fin L => i.1 < M).card = (𝓅            M).card := by
                refine 𝒯               (fun i _ => i.1) ?_ ?_ ?_
                · intro i hi; exact 𝒻.mpr                (𝒜.mp                 hi).2
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro k hk
                  have hlt := 𝒻.mp                hk
                  exact ⟨⟨k, by omega⟩, 𝒜.mpr                 ⟨𝒢               _, hlt⟩, rfl⟩
              rw [hbij, 𝔦                ]
      have hR_cap : R1.card + R2.card ≤ L - M := by
        rw [← 𝒰                             hdisjR]
        calc (R1 ∪ R2).card ≤ (𝒞.filter           fun i : Fin L => M ≤ i.1).card := by
              refine 𝒳                   fun i hi => ?_
              rcases 𝒹.mp                hi with h | h
              · exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 h).2.1⟩
              · exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 h).2.1⟩
          _ = L - M := by
              have hpart := 𝓉                                      (s := (𝒞           : Finset (Fin L)))
                (p := fun i : Fin L => i.1 < M)
              have hltM : (𝒞.filter           fun i : Fin L => i.1 < M).card = M := by
                have hbij : (𝒞.filter           fun i : Fin L => i.1 < M).card = (𝓅            M).card := by
                  refine 𝒯               (fun i _ => i.1) ?_ ?_ ?_
                  · intro i hi; exact 𝒻.mpr                (𝒜.mp                 hi).2
                  · intro i₁ _ i₂ _ h; exact Fin.ext h
                  · intro k hk
                    have hlt := 𝒻.mp                hk
                    exact ⟨⟨k, by omega⟩, 𝒜.mpr                 ⟨𝒢               _, hlt⟩, rfl⟩
                rw [hbij, 𝔦                ]
              have hnot_eq : (𝒞.filter           fun i : Fin L => ¬ i.1 < M) =
                  𝒞.filter           (fun i : Fin L => M ≤ i.1) := by
                ext i; simp only [𝒜                , 𝒢              , true_and, not_lt]
              rw [hnot_eq, hltM, 𝒪               , 𝒴               ] at hpart
              omega
      by_cases hL1_big : 20 * n ≤ 100 * L1.card
      · -- Subcase B1: `|L1| ≥ 0.20 n` and `|R2| ≥ 0.18 n`.
        have hR2_big : 15 * n ≤ 100 * R2.card := by omega
        let S : Finset V := L1.image p
        let T : Finset V := R2.image (fun j => if hj : j.1 + 1 < L then p ⟨j.1 + 1, hj⟩ else p ⟨0, hL_pos⟩)
        have hS_card : S.card = L1.card := 𝒽                              L1 p.injective
        have hT_card : T.card = R2.card := by
          refine 𝓯                          ?_
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 + 1 < L := (𝒜.mp                 hj₁).2.2.1
          have h2 : j₂.1 + 1 < L := (𝒜.mp                 hj₂).2.2.1
          dsimp only at heq
          rw [dif_pos h1, dif_pos h2] at heq
          have := congrArg Fin.val (p.injective heq)
          dsimp at this; exact Fin.ext (by omega)
        have hST_disj : Disjoint S T := by
          rw [𝒶                   ]; intro v hvS hvT
          rcases 𝒱.mp                hvS with ⟨i, hi, rfl⟩
          rcases 𝒱.mp                hvT with ⟨j, hj, hjeq⟩
          have hiM : i.1 < M := (𝒜.mp                 hi).2.1
          have hjM : M ≤ j.1 := (𝒜.mp                 hj).2.1
          have hjL : j.1 + 1 < L := (𝒜.mp                 hj).2.2.1
          rw [dif_pos hjL] at hjeq
          have := congrArg Fin.val (p.injective hjeq); dsimp at this; omega
        obtain ⟨u, huS, w, hwT, huw⟩ :=
          quasirandom_has_edge E hE_symm hn hdeg hcodeg S T hST_disj (by omega) (by omega)
        rcases 𝒱.mp                huS with ⟨i, hi, rfl⟩
        rcases 𝒱.mp                hwT with ⟨j, hj, rfl⟩
        have hiM : i.1 < M := (𝒜.mp                 hi).2.1
        rcases (𝒜.mp                 hi).2.2 with ⟨hiL, hE_0i⟩
        have hjM : M ≤ j.1 := (𝒜.mp                 hj).2.1
        have hjL : j.1 + 1 < L := (𝒜.mp                 hj).2.2.1
        have hE_Lj : E (p ⟨L - 1, by omega⟩) (p j) := (𝒜.mp                 hj).2.2.2
        rw [dif_pos hjL] at huw
        refine ⟨cyclePerm2 L i.1 j.1 (by omega) hjL, fun t => ?_⟩
        rw [cyclePerm2_apply, cyclePerm2_apply]
        dsimp only
        by_cases ht1 : t.1 < i.1
        · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
          rw [dif_pos (by omega), dif_pos (by omega)]
          convert hp t.1 (by omega) using 2; exact Fin.ext htn
        · by_cases ht2 : t.1 = i.1
          · have htn : (t.1 + 1) % L = i.1 + 1 := by rw [ht2]; exact 𝒩                (by omega)
            rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have heq1 : (⟨t.1, t.2⟩ : Fin L) = i := Fin.ext ht2
            have heq2 : (⟨j.1 + 1 + ((t.1 + 1) % L - (i.1 + 1)), by omega⟩ : Fin L) = ⟨j.1 + 1, hjL⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq1, heq2]; exact huw
          · by_cases ht3 : t.1 < i.1 + (L - 1 - j.1)
            · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
              rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
              have hstep := hp (j.1 + 1 + (t.1 - (i.1 + 1))) (by omega)
              convert hstep using 2; exact Fin.ext (by dsimp only; omega)
            · by_cases ht4 : t.1 = i.1 + (L - 1 - j.1)
              · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
                rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
                have heq1 : (⟨j.1 + 1 + (t.1 - (i.1 + 1)), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have heq2 : (⟨j.1 - ((t.1 + 1) % L - (i.1 + L - j.1)), by omega⟩ : Fin L) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]; exact hE_Lj
              · by_cases ht5 : t.1 + 1 < L
                · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                ht5
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                  have hstep := hp (j.1 - ((t.1 + 1) % L - (i.1 + L - j.1))) (by omega)
                  refine hE_symm _ _ ?_
                  convert hstep using 2; exact Fin.ext (by dsimp only; omega)
                · have htn : (t.1 + 1) % L = 0 := by rw [show t.1 + 1 = L by omega, 𝔘           ]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                  have heq1 : (⟨j.1 - (t.1 - (i.1 + L - j.1)), by omega⟩ : Fin L) = ⟨i.1 + 1, hiL⟩ :=
                    Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨(t.1 + 1) % L, 𝓇          _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
                    Fin.ext htn
                  rw [heq1, heq2]; exact hE_symm _ _ hE_0i
      · -- Subcase B2: `|L1| < 0.20 n` ⇒ `|R1| ≥ 0.285 n` and `|L2| ≥ 0.270 n`.
        let L2' : Finset (Fin L) := L2.filter fun x => 0 < x.1
        let R1' : Finset (Fin L) := R1.filter fun y => y.1 + 2 < L
        have hL2'_ge : L2.card - 1 ≤ L2'.card := by
          have hsub : L2.erase ⟨0, hL_pos⟩ ⊆ L2' := by
            intro x hx
            rcases 𝓲.mp                hx with ⟨hne, hx2⟩
            exact 𝒜.mpr                 ⟨hx2, by
              by_contra h0; exact hne (Fin.ext (by dsimp only; omega))⟩
          have := 𝒳                   hsub
          have := 𝕞                    (s := L2) (a := ⟨0, hL_pos⟩)
          have hle := 𝔂                              (s := L2) (a := ⟨0, hL_pos⟩)
          omega
        have hR1'_ge : R1.card - 1 ≤ R1'.card := by
          have hsub : R1.erase ⟨L - 2, by omega⟩ ⊆ R1' := by
            intro y hy
            rcases 𝓲.mp                hy with ⟨hne, hy1⟩
            have hyL : y.1 + 1 < L := (𝒜.mp                 hy1).2.2.1
            exact 𝒜.mpr                 ⟨hy1, by
              by_contra h0; exact hne (Fin.ext (by dsimp only; omega))⟩
          have := 𝒳                   hsub
          have hle := 𝔂                              (s := R1) (a := ⟨L - 2, by omega⟩)
          omega
        let S : Finset V := L2'.image (fun x => p ⟨x.1 - 1, by omega⟩)
        let T : Finset V := R1'.image (fun y => if hy : y.1 + 2 < L then p ⟨y.1 + 2, hy⟩ else p ⟨0, hL_pos⟩)
        have hS_card : S.card = L2'.card := by
          refine 𝓯                          ?_
          intro x₁ hx₁ x₂ hx₂ heq
          have h1 : 0 < x₁.1 := (𝒜.mp                 hx₁).2
          have h2 : 0 < x₂.1 := (𝒜.mp                 hx₂).2
          have := congrArg Fin.val (p.injective heq); dsimp at this; exact Fin.ext (by omega)
        have hT_card : T.card = R1'.card := by
          refine 𝓯                          ?_
          intro y₁ hy₁ y₂ hy₂ heq
          have h1 : y₁.1 + 2 < L := (𝒜.mp                 hy₁).2
          have h2 : y₂.1 + 2 < L := (𝒜.mp                 hy₂).2
          dsimp only at heq
          rw [dif_pos h1, dif_pos h2] at heq
          have := congrArg Fin.val (p.injective heq); dsimp at this; exact Fin.ext (by omega)
        have hST_disj : Disjoint S T := by
          rw [𝒶                   ]; intro v hvS hvT
          rcases 𝒱.mp                hvS with ⟨x, hx, rfl⟩
          rcases 𝒱.mp                hvT with ⟨y, hy, hyeq⟩
          have hxM : x.1 < M := (𝒜.mp                 (𝒜.mp                 hx).1).2.1
          have hyM : M ≤ y.1 := (𝒜.mp                 (𝒜.mp                 hy).1).2.1
          have hyL : y.1 + 2 < L := (𝒜.mp                 hy).2
          rw [dif_pos hyL] at hyeq
          have := congrArg Fin.val (p.injective hyeq); dsimp at this; omega
        obtain ⟨u, huS, w, hwT, huw⟩ :=
          quasirandom_has_edge E hE_symm hn hdeg hcodeg S T hST_disj (by omega) (by omega)
        rcases 𝒱.mp                huS with ⟨x, hx, rfl⟩
        rcases 𝒱.mp                hwT with ⟨y, hy, rfl⟩
        have hx0 : 0 < x.1 := (𝒜.mp                 hx).2
        have hxM : x.1 < M := (𝒜.mp                 (𝒜.mp                 hx).1).2.1
        have hE_Lx : E (p ⟨L - 1, by omega⟩) (p x) :=
          (𝒜.mp                 (𝒜.mp                 hx).1).2.2
        have hyL2 : y.1 + 2 < L := (𝒜.mp                 hy).2
        have hyM : M ≤ y.1 := (𝒜.mp                 (𝒜.mp                 hy).1).2.1
        rcases (𝒜.mp                 (𝒜.mp                 hy).1).2.2.2 with ⟨hyL1, hE_0y⟩
        rw [dif_pos hyL2] at huw
        let a : ℕ := x.1 - 1
        let b : ℕ := y.1 + 2
        refine ⟨cyclePerm3 L a b (by omega) hyL2, fun t => ?_⟩
        rw [cyclePerm3_apply, cyclePerm3_apply]
        dsimp only
        by_cases ht1 : t.1 < a
        · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
          rw [dif_pos (by omega), dif_pos (by omega)]
          convert hp t.1 (by omega) using 2; exact Fin.ext htn
        · by_cases ht2 : t.1 = a
          · have htn : (t.1 + 1) % L = a + 1 := by rw [ht2]; exact 𝒩                (by omega)
            rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have heq1 : (⟨t.1, t.2⟩ : Fin L) = ⟨x.1 - 1, by omega⟩ := Fin.ext ht2
            have heq2 : (⟨b + ((t.1 + 1) % L - (a + 1)), by omega⟩ : Fin L) = ⟨y.1 + 2, hyL2⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq1, heq2]; exact huw
          · by_cases ht3 : t.1 < a + (L - b)
            · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
              rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
              have hstep := hp (b + (t.1 - (a + 1))) (by omega)
              convert hstep using 2; exact Fin.ext (by dsimp only; omega)
            · by_cases ht4 : t.1 = a + (L - b)
              · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                (by omega)
                rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
                have heq1 : (⟨b + (t.1 - (a + 1)), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have heq2 : (⟨a + 1 + ((t.1 + 1) % L - (a + L - b + 1)), by omega⟩ : Fin L) = x :=
                  Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]; exact hE_Lx
              · by_cases ht5 : t.1 + 1 < L
                · have htn : (t.1 + 1) % L = t.1 + 1 := 𝒩                ht5
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                  have hstep := hp (a + 1 + (t.1 - (a + L - b + 1))) (by omega)
                  convert hstep using 2; exact Fin.ext (by dsimp only; omega)
                · have htn : (t.1 + 1) % L = 0 := by rw [show t.1 + 1 = L by omega, 𝔘           ]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                  have heq1 : (⟨a + 1 + (t.1 - (a + L - b + 1)), by omega⟩ : Fin L) = ⟨y.1 + 1, hyL1⟩ :=
                    Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨(t.1 + 1) % L, 𝓇          _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
                    Fin.ext htn
                  rw [heq1, heq2]; exact hE_symm _ _ hE_0y
  -- Prove `L = n`: otherwise an outside vertex has a neighbor on the cycle, giving a path of length `L + 1`.
  rcases hcycle with ⟨π, hπ⟩
  have hLn : L = n := by
    by_contra hne
    have hL_lt : L < n := by omega
    let A : Finset V := 𝒞.image           p
    let B : Finset V := 𝒞           \ A
    have hA_card : A.card = L := by
      rw [𝒽                              _ p.injective, 𝒪               , 𝒴               ]
    have hB_card : B.card = n - L := by
      rw [𝔥                , 𝔤                , 𝒪               , hA_card]
    have hex_edge : ∃ w ∈ B, ∃ r : Fin L, E w (p (π r)) := by
      by_cases hB_big : 15 * n ≤ 100 * B.card
      · have hAB_disj : Disjoint A B := 𝕙                    
        obtain ⟨u, huA, w, hwB, huw⟩ :=
          quasirandom_has_edge E hE_symm hn hdeg hcodeg A B hAB_disj (by omega) hB_big
        rcases 𝒱.mp                huA with ⟨k, _, rfl⟩
        exact ⟨w, hwB, π.symm k, by simpa using hE_symm _ _ huw⟩
      · have hB_ne : B.Nonempty := 𝕛.mp               (by omega)
        rcases hB_ne with ⟨w, hwB⟩
        have hnot_sub : ¬ (𝒞.filter           fun u => E w u) ⊆ B := by
          intro hsub
          have := 𝒳                   hsub
          have := hdeg w
          omega
        rcases 𝕏.mp                 hnot_sub with ⟨u, huN, hu_notB⟩
        have huA : u ∈ A := by
          by_contra hnotA
          exact hu_notB (𝓩.mpr                ⟨𝒢               u, hnotA⟩)
        rcases 𝒱.mp                huA with ⟨k, _, rfl⟩
        exact ⟨w, hwB, π.symm k, by simpa using (𝒜.mp                 huN).2⟩
    rcases hex_edge with ⟨w, hwB, r, hwr⟩
    have hw_notA : ∀ k : Fin L, p k ≠ w := fun k hk =>
      (𝓩.mp                hwB).2 (hk ▸ 𝓍                       p (𝒢               k))
    let q : Fin (L + 1) ↪ V :=
      ⟨fun t => if h : t.1 = 0 then w else p (π ⟨(r.1 + (t.1 - 1)) % L, 𝓇          _ hL_pos⟩), by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hw_notA _ hab.symm).elim
        · exact (hw_notA _ hab).elim
        · have := congrArg Fin.val (π.injective (p.injective hab))
          dsimp at this
          have ha1 : a.1 - 1 < L := by omega
          have hb1 : b.1 - 1 < L := by omega
          have hmod : (r.1 + (a.1 - 1)) % L = (r.1 + (b.1 - 1)) % L := this
          have hdiv : a.1 - 1 = b.1 - 1 := by
            by_cases h1 : r.1 + (a.1 - 1) < L <;> by_cases h2 : r.1 + (b.1 - 1) < L
            · rw [𝒩                h1, 𝒩                h2] at hmod; omega
            · rw [𝒩                h1,
                𝓋                  (by omega : L ≤ r.1 + (b.1 - 1)),
                𝒩                (by omega)] at hmod; omega
            · rw [𝒩                h2,
                𝓋                  (by omega : L ≤ r.1 + (a.1 - 1)),
                𝒩                (by omega)] at hmod; omega
            · rw [𝓋                  (by omega : L ≤ r.1 + (a.1 - 1)),
                𝒩                (by omega),
                𝓋                  (by omega : L ≤ r.1 + (b.1 - 1)),
                𝒩                (by omega)] at hmod; omega
          exact Fin.ext (by omega)⟩
    have hq_apply : ∀ t : Fin (L + 1),
        q t = if h : t.1 = 0 then w else p (π ⟨(r.1 + (t.1 - 1)) % L, 𝓇          _ hL_pos⟩) := fun _ => rfl
    have hq : IsPath (L + 1) q := by
      intro i hi
      rw [hq_apply, hq_apply]
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        rw [dif_pos rfl, dif_neg (by omega)]
        have : (⟨(r.1 + (0 + 1 - 1)) % L, 𝓇          _ hL_pos⟩ : Fin L) = r :=
          Fin.ext (by simp [𝒩                r.2])
        rw [this]; exact hwr
      · rw [dif_neg hi0, dif_neg (by omega)]
        have hstep := hπ ⟨(r.1 + (i - 1)) % L, 𝓇          _ hL_pos⟩
        have hidx : (⟨((r.1 + (i - 1)) % L + 1) % L, 𝓇          _ hL_pos⟩ : Fin L) =
            ⟨(r.1 + (i + 1 - 1)) % L, 𝓇          _ hL_pos⟩ := by
          refine Fin.ext ?_
          dsimp only
          rw [𝔫              , show r.1 + (i - 1) + 1 = r.1 + (i + 1 - 1) by omega]
        rwa [hidx] at hstep
    have := hL_max (L + 1) (by omega) ⟨q, hq⟩
    omega
  -- Transport `p ∘ π` along `L = n`.
  let c_fn : Fin n → V := fun i => p (π ⟨i.1, by omega⟩)
  have hc_inj : 𝒸                  c_fn := fun i j h => by
    have := congrArg Fin.val (π.injective (p.injective h))
    dsimp at this; exact Fin.ext this
  let c : Fin n ≃ V :=
    Equiv.ofBijective c_fn ((𝓀                                        c_fn).mpr ⟨hc_inj, by simp [n]⟩)
  have hc_apply : ∀ i : Fin n, c i = p (π ⟨i.1, by omega⟩) := fun _ => rfl
  refine ⟨c, fun i => ?_⟩
  rw [hc_apply, hc_apply]
  have hstep := hπ ⟨i.1, by omega⟩
  have hidx : (⟨(i.1 + 1) % L, 𝓇          _ hL_pos⟩ : Fin L) =
      ⟨(i.1 + 1) % n, by rw [hLn]; exact 𝓇          _ (by omega)⟩ :=
    Fin.ext (by simp [hLn])
  rwa [hidx] at hstep

/-- Quasirandomness on an `n`-element subset `s` forces `pathCount 1 (1/2) s ≥ n ^ C`. -/
lemma pathCount_ge_of_quasirandom {d n C : ℕ} (s : Finset (Vertex d)) (hs : s.card = n)
    (hn : 1000 + 200 * (C + 1) ≤ n) (hnC : 2 * 3 ^ (C + 2) ≤ n)
    (hdeg : ∀ v ∈ s, 49 * n ≤ 100 * (s.filter fun u => AdjHalf v u).card)
    (hcodeg : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      100 * (s.filter fun w => AdjHalf u w ∧ AdjHalf v w).card ≤ 26 * n) :
    n ^ C ≤ pathCount 1 (1 / 2) s := by
  classical
  let k : ℕ := C + 1
  -- Count ordered `(m + 1)`-paths in `s`.
  let Paths (m : ℕ) : Finset (Fin (m + 1) → ↥s) :=
    𝒞.filter           fun t =>
      𝒸                  t ∧ ∀ i : Fin m, AdjHalf (t i.castSucc).val (t i.succ).val
  have hPaths_card : ∀ m ≤ k, (2 * n / 5) ^ (m + 1) ≤ (Paths m).card := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (Paths 0).card = n := by
        have hall : Paths 0 = 𝒞           := by
          ext t; simp only [Paths, 𝒜                , 𝒢              , true_and, iff_true]
          exact ⟨fun a b _ => Fin.ext (by omega), fun i => i.elim0⟩
        rw [hall, 𝒪               , 𝓖               , 𝔀               , 𝒴               , hs, pow_one]
      rw [h0, pow_one]; omega
    | succ r ih =>
      have hih := ih (by omega)
      -- Each `t ∈ Paths r` extends in at least `2 * n / 5` ways via `Fin.snoc`.
      let extSet (t : Fin (r + 1) → ↥s) : Finset ↥s :=
        𝒞.filter           fun x : ↥s =>
          AdjHalf (t (Fin.last r)).val x.val ∧ ∀ i : Fin (r + 1), x ≠ t i
      have hext_card : ∀ t ∈ Paths r, 2 * n / 5 ≤ (extSet t).card := by
        intro t _
        have hnbr : (𝒞.filter           fun x : ↥s => AdjHalf (t (Fin.last r)).val x.val).card =
            (s.filter fun u => AdjHalf (t (Fin.last r)).val u).card := by
          refine 𝒯               (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; exact 𝒜.mpr                 ⟨x.2, (𝒜.mp                 hx).2⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro u hu
            rcases 𝒜.mp                 hu with ⟨hus, hAdj⟩
            exact ⟨⟨u, hus⟩, 𝒜.mpr                 ⟨𝒢               _, hAdj⟩, rfl⟩
        have hdiff : (𝒞.filter           fun x : ↥s => AdjHalf (t (Fin.last r)).val x.val) \
            𝒞.image           t ⊆ extSet t := by
          intro x hx
          rcases 𝓩.mp                hx with ⟨hAdj, hnot⟩
          refine 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hAdj).2, fun i hi => ?_⟩
          exact hnot (hi ▸ 𝓍                       t (𝒢               i))
        have hc1 := 𝒳                   hdiff
        have hc2 := 𝔗                    (𝒞.image           t)
          (𝒞.filter           fun x : ↥s => AdjHalf (t (Fin.last r)).val x.val)
        have himg : (𝒞.image           t).card ≤ r + 1 := by
          calc (𝒞.image           t).card ≤ (𝒞           : Finset (Fin (r + 1))).card :=
                𝕝                   
            _ = r + 1 := by simp
        have hd := hdeg (t (Fin.last r)).val (t (Fin.last r)).2
        omega
      have htot : (Paths r).card * (2 * n / 5) ≤ (Paths (r + 1)).card := by
        calc (Paths r).card * (2 * n / 5)
            = ∑ _t ∈ Paths r, (2 * n / 5) := by simp [𝒵               ]
          _ ≤ ∑ t ∈ Paths r, (extSet t).card := 𝒷                 hext_card
          _ = ((Paths r).sigma extSet).card := by rw [𝕚                ]
          _ ≤ (Paths (r + 1)).card := by
              refine 𝓎                            (fun p => Fin.snoc p.1 p.2) ?_ ?_
              · rintro ⟨t, x⟩ hp
                rcases 𝕒.mp                hp with ⟨ht, hx⟩
                rcases (𝒜.mp                 ht).2 with ⟨ht_inj, ht_adj⟩
                rcases (𝒜.mp                 hx).2 with ⟨hx_adj, hx_ne⟩
                refine 𝒜.mpr                 ⟨𝒢               _, ?_, ?_⟩
                · intro a b
                  refine Fin.lastCases ?_ (fun a' => ?_) a <;>
                  refine Fin.lastCases ?_ (fun b' => ?_) b <;>
                  intro hab
                  · rfl
                  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
                    exact (hx_ne b' hab).elim
                  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
                    exact (hx_ne a' hab.symm).elim
                  · simp only [Fin.snoc_castSucc] at hab
                    exact congrArg Fin.castSucc (ht_inj hab)
                · intro i
                  refine Fin.lastCases ?_ (fun i' => ?_) i
                  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
                    exact hx_adj
                  · have h2 : i'.castSucc.succ = (i'.succ).castSucc := by
                      ext; simp
                    dsimp only
                    rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
                    exact ht_adj i'
              · rintro ⟨t₁, x₁⟩ _ ⟨t₂, x₂⟩ _ h
                have hx : x₁ = x₂ := by
                  have := congrFun h (Fin.last (r + 1))
                  simpa using this
                have ht : t₁ = t₂ := by
                  funext i
                  have := congrFun h i.castSucc
                  simpa using this
                exact Sigma.ext ht (heq_of_eq hx)
      calc (2 * n / 5) ^ (r + 1 + 1) = (2 * n / 5) ^ (r + 1) * (2 * n / 5) := pow_succ _ _
        _ ≤ (Paths r).card * (2 * n / 5) := 𝔡                    _ hih
        _ ≤ (Paths (r + 1)).card := htot
  -- Extend every `t ∈ Paths k` to an oriented Hamilton path on `s`.
  have hextend : ∀ t ∈ Paths k,
      ∃ p : Fin s.card ≃ ↥s, pathOrdering 1 (1 / 2) s p ∧
        ∀ i : Fin (k + 1), p ⟨i.1, by omega⟩ = t i := by
    intro t ht
    rcases (𝒜.mp                 ht).2 with ⟨ht_inj, ht_adj⟩
    let Del : Finset ↥s := 𝒞.image           (fun i : Fin k => t i.castSucc)
    have hDel_card : Del.card = k := by
      rw [𝒽                              _ (fun a b h => Fin.castSucc_injective _ (ht_inj h)),
        𝒪               , 𝒴               ]
    let V' := {x : ↥s // x ∉ Del}
    have hV'_card : 𝒦            V' = n - k := by
      have h1 : 𝒦            V' = (𝒞.filter           fun x : ↥s => x ∉ Del).card :=
        𝔐                    _
      have h2 := 𝓉                                      (s := (𝒞           : Finset ↥s))
        (p := fun x : ↥s => x ∈ Del)
      have h3 : (𝒞.filter           fun x : ↥s => x ∈ Del) = Del := by ext x; simp
      rw [h3, hDel_card, 𝒪               , 𝔀               , hs] at h2
      omega
    let E' : V' → V' → Prop := fun x y => AdjHalf x.val.val y.val.val
    have hE'_symm : ∀ x y : V', E' x y → E' y x := fun x y ⟨h1, h2⟩ =>
      ⟨by rw [hammingDist_comm]; exact h1, by rw [hammingDist_comm]; exact h2⟩
    have hE'_irrefl : ∀ x : V', ¬ E' x x := fun x ⟨h1, _⟩ => by simp at h1
    have hdeg' : ∀ x : V', 97 * 𝒦            V' ≤ 200 * (𝒞.filter           fun y : V' => E' x y).card := by
      intro x
      have hfull := hdeg x.val.val x.val.2
      have hcard_s : (s.filter fun u => AdjHalf x.val.val u).card ≤
          (𝒞.filter           fun y : V' => E' x y).card + k := by
        have h1 : (s.filter fun u => AdjHalf x.val.val u).card =
            (𝒞.filter           fun y : ↥s => AdjHalf x.val.val y.val).card := by
          symm
          refine 𝒯               (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy; exact 𝒜.mpr                 ⟨y.2, (𝒜.mp                 hy).2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro u hu
            rcases 𝒜.mp                 hu with ⟨hus, hA⟩
            exact ⟨⟨u, hus⟩, 𝒜.mpr                 ⟨𝒢               _, hA⟩, rfl⟩
        have h2 : (𝒞.filter           fun y : ↥s => AdjHalf x.val.val y.val).card ≤
            ((𝒞.filter           fun y : ↥s => AdjHalf x.val.val y.val) \ Del).card + Del.card := by
          have := 𝔗                    Del (𝒞.filter           fun y : ↥s => AdjHalf x.val.val y.val)
          omega
        have h3 : ((𝒞.filter           fun y : ↥s => AdjHalf x.val.val y.val) \ Del).card =
            (𝒞.filter           fun y : V' => E' x y).card := by
          symm
          refine 𝒯               (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            exact 𝓩.mpr                ⟨𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hy).2⟩, y.2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro y hy
            rcases 𝓩.mp                hy with ⟨hA, hnot⟩
            exact ⟨⟨y, hnot⟩, 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hA).2⟩, rfl⟩
        rw [h1, ← h3, ← hDel_card]; exact h2
      rw [hV'_card]; omega
    have hcodeg' : ∀ x y : V', x ≠ y →
        200 * (𝒞.filter           fun z : V' => E' x z ∧ E' y z).card ≤ 53 * 𝒦            V' := by
      intro x y hxy
      have hne : x.val.val ≠ y.val.val := fun h => hxy (Subtype.ext (Subtype.ext h))
      have hfull := hcodeg x.val.val x.val.2 y.val.val y.val.2 hne
      have hle : (𝒞.filter           fun z : V' => E' x z ∧ E' y z).card ≤
          (s.filter fun w => AdjHalf x.val.val w ∧ AdjHalf y.val.val w).card := by
        refine 𝓎                            (fun z => z.val.val) ?_ ?_
        · intro z hz
          exact 𝒜.mpr                 ⟨z.val.2, (𝒜.mp                 hz).2⟩
        · intro z₁ _ z₂ _ h; exact Subtype.ext (Subtype.ext h)
      rw [hV'_card]; omega
    obtain ⟨c, hc⟩ := exists_hamCycle E' hE'_symm hE'_irrefl (by omega) hdeg' hcodeg'
    -- `t (Fin.last k)` belongs to `V'`.
    have hlast_notDel : t (Fin.last k) ∉ Del := by
      intro hmem
      rcases 𝒱.mp                hmem with ⟨i, _, hi⟩
      have := ht_inj hi
      have hval := congrArg Fin.val this
      simp at hval; omega
    let xlast : V' := ⟨t (Fin.last k), hlast_notDel⟩
    let r0 : Fin (𝒦            V') := c.symm xlast
    have hn' : 𝒦            V' = n - k := hV'_card
    have hposV' : 0 < 𝒦            V' := by omega
    let p_fn : Fin s.card → ↥s := fun i =>
      if h : i.1 < k then t ⟨i.1, by omega⟩
      else (c ⟨(r0.1 + (i.1 - k)) % 𝒦            V', 𝓇          _ hposV'⟩).val
    have hp_inj : 𝒸                  p_fn := by
      intro a b hab
      dsimp only [p_fn] at hab
      split_ifs at hab with ha hb hb
      · have := congrArg Fin.val (ht_inj hab); dsimp at this; exact Fin.ext this
      · have hmem : t ⟨a.1, by omega⟩ ∈ Del :=
          𝒱.mpr                ⟨⟨a.1, ha⟩, 𝒢               _, rfl⟩
        exact ((c _).2 (hab ▸ hmem)).elim
      · have hmem : t ⟨b.1, by omega⟩ ∈ Del :=
          𝒱.mpr                ⟨⟨b.1, hb⟩, 𝒢               _, rfl⟩
        exact ((c _).2 (hab.symm ▸ hmem)).elim
      · have := congrArg Fin.val (c.injective (Subtype.ext hab))
        dsimp at this
        have ha' : a.1 - k < 𝒦            V' := by omega
        have hb' : b.1 - k < 𝒦            V' := by omega
        have hmod : (r0.1 + (a.1 - k)) % 𝒦            V' = (r0.1 + (b.1 - k)) % 𝒦            V' := this
        have heq : a.1 - k = b.1 - k := by
          by_cases h1 : r0.1 + (a.1 - k) < 𝒦            V' <;>
          by_cases h2 : r0.1 + (b.1 - k) < 𝒦            V'
          · rw [𝒩                h1, 𝒩                h2] at hmod; omega
          · rw [𝒩                h1,
              𝓋                  (by omega : 𝒦            V' ≤ r0.1 + (b.1 - k)),
              𝒩                (by omega)] at hmod; omega
          · rw [𝒩                h2,
              𝓋                  (by omega : 𝒦            V' ≤ r0.1 + (a.1 - k)),
              𝒩                (by omega)] at hmod; omega
          · rw [𝓋                  (by omega : 𝒦            V' ≤ r0.1 + (a.1 - k)),
              𝒩                (by omega),
              𝓋                  (by omega : 𝒦            V' ≤ r0.1 + (b.1 - k)),
              𝒩                (by omega)] at hmod; omega
        exact Fin.ext (by omega)
    let p : Fin s.card ≃ ↥s :=
      Equiv.ofBijective p_fn ((𝓀                                        p_fn).mpr ⟨hp_inj, by simp⟩)
    have hp_apply : ∀ i : Fin s.card,
        p i = if h : i.1 < k then t ⟨i.1, by omega⟩
              else (c ⟨(r0.1 + (i.1 - k)) % 𝒦            V', 𝓇          _ hposV'⟩).val := fun _ => rfl
    refine ⟨p, ?_, ?_⟩
    · intro i hi
      rw [adj_one_half_iff, hp_apply, hp_apply]
      dsimp only
      by_cases hi1 : i + 1 < k
      · rw [dif_pos (by omega : i < k), dif_pos hi1]
        exact ht_adj ⟨i, by omega⟩
      · by_cases hi2 : i < k
        · have hik : i = k - 1 := by omega
          rw [dif_pos hi2, dif_neg hi1]
          have hzero : i + 1 - k = 0 := by omega
          have hc0 : (c ⟨(r0.1 + (i + 1 - k)) % 𝒦            V', 𝓇          _ hposV'⟩).val = t (Fin.last k) := by
            have : (⟨(r0.1 + (i + 1 - k)) % 𝒦            V', 𝓇          _ hposV'⟩ : Fin (𝒦            V')) = r0 :=
              Fin.ext (by rw [hzero, add_zero]; exact 𝒩                r0.2)
            rw [this]; simp [r0, xlast]
          rw [hc0]
          have hstep := ht_adj ⟨k - 1, by omega⟩
          have hi_fin : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by simp [hik])
          have hlast_fin : Fin.last k = (⟨k - 1, by omega⟩ : Fin k).succ :=
            Fin.ext (by simp; omega)
          rw [hi_fin, hlast_fin]
          exact hstep
        · rw [dif_neg hi2, dif_neg hi1]
          have hstep := hc ⟨(r0.1 + (i - k)) % 𝒦            V', 𝓇          _ hposV'⟩
          have hidx : (⟨((r0.1 + (i - k)) % 𝒦            V' + 1) % 𝒦            V',
                𝓇          _ hposV'⟩ : Fin (𝒦            V')) =
              ⟨(r0.1 + (i + 1 - k)) % 𝒦            V', 𝓇          _ hposV'⟩ := by
            refine Fin.ext ?_
            dsimp only
            rw [𝔫              , show r0.1 + (i - k) + 1 = r0.1 + (i + 1 - k) by omega]
          rwa [hidx] at hstep
    · intro i
      rw [hp_apply]
      dsimp only
      by_cases hik : i.1 < k
      · rw [dif_pos hik]
      · rw [dif_neg hik]
        have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
        subst hi_eq
        have : (⟨(r0.1 + ((Fin.last k).1 - k)) % 𝒦            V', 𝓇          _ hposV'⟩ : Fin (𝒦            V')) = r0 :=
          Fin.ext (by simp [𝒩                r0.2])
        rw [this]; simp [r0, xlast]
  -- Injection from `↥(Paths k)` to oriented Hamilton paths.
  have horiented : (Paths k).card ≤
      𝔉        {p : Fin s.card ≃ ↥s // pathOrdering 1 (1 / 2) s p} := by
    rw [Nat.card_eq_fintype_card, ← 𝔀               ]
    let f : ↥(Paths k) → {p : Fin s.card ≃ ↥s // pathOrdering 1 (1 / 2) s p} := fun t =>
      ⟨Classical.choose (hextend t.val t.property), (Classical.choose_spec (hextend t.val t.property)).1⟩
    have hf_inj : 𝒸                  f := by
      intro t₁ t₂ heq
      apply Subtype.ext
      funext i
      have h1 := (Classical.choose_spec (hextend t₁.val t₁.property)).2 i
      have h2 := (Classical.choose_spec (hextend t₂.val t₂.property)).2 i
      have hp : Classical.choose (hextend t₁.val t₁.property) =
          Classical.choose (hextend t₂.val t₂.property) := congrArg Subtype.val heq
      rw [← h1, ← h2, hp]
    exact 𝔹                            f hf_inj
  have hge_pow : 2 * n ^ C ≤ (2 * n / 5) ^ (k + 1) := by
    have h3 : n ≤ 3 * (2 * n / 5) := by omega
    have hpow : n ^ (k + 1) ≤ (3 * (2 * n / 5)) ^ (k + 1) := 𝔧                   h3 (k + 1)
    rw [mul_pow] at hpow
    have h2n : 3 ^ (k + 1) * (2 * n ^ C) ≤ n ^ (k + 1) := by
      have hkp : k + 1 = C + 2 := rfl
      rw [hkp]
      calc 3 ^ (C + 2) * (2 * n ^ C) = (2 * 3 ^ (C + 2)) * n ^ C := by ring
        _ ≤ n * n ^ C := 𝔡                    _ hnC
        _ ≤ n * (n * n ^ C) := 𝔨                   _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = n ^ (C + 2) := by rw [pow_succ, pow_succ]; ring
    exact 𝔍                         (le_trans h2n hpow) (by positivity)
  have hge_ori : 2 * n ^ C ≤ 𝔉        {p : Fin s.card ≃ ↥s // pathOrdering 1 (1 / 2) s p} :=
    le_trans hge_pow (le_trans (hPaths_card k le_rfl) horiented)
  unfold pathCount
  have hgt1 : ¬ s.card ≤ 1 := by omega
  rw [if_neg hgt1]
  omega

/-! ## Section 5: Asymptotic Limits and Final Assembly -/

lemma growsFasterThanLog_eventually_ge {d : ℕ → ℕ} (hd : growsFasterThanLog d) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * 𝓒        (n : ℝ) ≤ (d n : ℝ) := by
  have h1 := hd.eventually (𝒲                          M)
  filter_upwards [h1, 𝒲                          2] with n hn hn2
  have hlog : 0 < 𝓒        (n : ℝ) := 𝔲            (by exact_mod_cast (by omega : 1 < n))
  exact (le_div_iff₀ hlog).mp hn

lemma growsFasterThanLog_tendsto_atTop {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto d atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have h1 := growsFasterThanLog_eventually_ge hd (B : ℝ)
  rcases 𝕠.mp                       h1 with ⟨N, hN⟩
  refine ⟨max N 3, fun n hn => ?_⟩
  have hlog : (1 : ℝ) ≤ 𝓒        (n : ℝ) := by
    have : 𝒥        1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right N 3) hn)
      linarith [𝕩                 ]
    simpa [𝕨           ] using 𝕧               (𝓴            1) this
  have hle := hN n (le_trans (le_max_left N 3) hn)
  have : (B : ℝ) ≤ (d n : ℝ) := by nlinarith [𝓊               (α := ℝ) B]
  exact_mod_cast this

lemma growsFasterThanLog_exp_tail_tendsto_zero {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * 𝒥        (-c * (d n : ℝ))) atTop (𝓝 0) := by
  have h1 := growsFasterThanLog_eventually_ge hd (3 / c)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * 𝒥        (-c * (d n : ℝ)) ≤ (n : ℝ)⁻¹ := by
    filter_upwards [h1, 𝒲                          2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hexp_le : 𝒥        (-c * (d n : ℝ)) ≤ 𝒥        (-3 * 𝓒        (n : ℝ)) := by
      refine 𝓫.mpr               ?_
      have hmul : c * ((3 / c) * 𝓒        (n : ℝ)) ≤ c * (d n : ℝ) :=
        mul_le_mul_of_nonneg_left hn (le_of_lt hc)
      have hsimp : c * ((3 / c) * 𝓒        (n : ℝ)) = 3 * 𝓒        (n : ℝ) := by
        field_simp [ne_of_gt hc]
      linarith
    have heval : 𝒥        (-3 * 𝓒        (n : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) * 𝓒        (n : ℝ) = -((3 : ℕ) * 𝓒        (n : ℝ)) by push_cast; ring,
        𝔖           , 𝓑               , 𝔳            hn_pos]
    calc (n : ℝ) ^ 2 * 𝒥        (-c * (d n : ℝ))
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ := by
          rw [← heval]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (𝓁                           fun n => by positivity) hbound

lemma growsFasterThanLog_two_pow_ge {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    ∀ᶠ n : ℕ in atTop, 2 * n ^ 2 ≤ 2 ^ (d n) := by
  have h1 := growsFasterThanLog_eventually_ge hd 6
  filter_upwards [h1, 𝒲                          4] with n hn hn4
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (1 / 2 : ℝ) < 𝓒        2 := by linarith [𝕦                 ]
  have hexp : 𝒥        (3 * 𝓒        (n : ℝ)) ≤ (2 : ℝ) ^ (d n) := by
    rw [show (2 : ℝ) ^ (d n) = 𝒥        ((d n : ℝ) * 𝓒        2) by
      rw [← 𝕣                , 𝕤                    (by norm_num : (0 : ℝ) < 2), mul_comm]]
    refine 𝓫.mpr               ?_
    have hlog_pos : 0 < 𝓒        (n : ℝ) := 𝔲            (by exact_mod_cast (by omega : 1 < n))
    nlinarith
  have hpow3 : 𝒥        (3 * 𝓒        (n : ℝ)) = (n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) * 𝓒        (n : ℝ) = (3 : ℕ) * 𝓒        (n : ℝ) by norm_num,
      𝓑               , 𝔳            hn_pos]
  rw [hpow3] at hexp
  have h2n2 : (2 * n ^ 2 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    nlinarith
  have hreal : (2 * n ^ 2 : ℝ) ≤ (2 : ℝ) ^ (d n) := le_trans h2n2 hexp
  exact_mod_cast hreal

lemma poly_mul_exp_neg_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * 𝒥        (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * 𝒥        (-c * (n : ℝ)) ≤ (6 / c ^ 3) * (n : ℝ)⁻¹ := by
    filter_upwards [𝒲                          1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcn_nn : 0 ≤ c * (n : ℝ) := by positivity
    have hexp_ge : (c * (n : ℝ)) ^ 3 / 6 ≤ 𝒥        (c * (n : ℝ)) := by
      have h3 := 𝕡                         hcn_nn 4
      simp [𝕁                    , 𝓃            ] at h3
      have h1 : 0 ≤ 1 + c * (n : ℝ) + (c * (n : ℝ)) ^ 2 / 2 := by positivity
      linarith
    have hinv : 𝒥        (-c * (n : ℝ)) ≤ 6 / (c * (n : ℝ)) ^ 3 := by
      rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, 𝔖           ]
      have := inv_anti₀ (by positivity : (0 : ℝ) < (c * (n : ℝ)) ^ 3 / 6) hexp_ge
      rwa [inv_div] at this
    calc (n : ℝ) ^ 2 * 𝒥        (-c * (n : ℝ))
        ≤ (n : ℝ) ^ 2 * (6 / (c * (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (6 / c ^ 3) * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hc, ne_of_gt hn_pos]
  have hlim : Tendsto (fun n : ℕ => (6 / c ^ 3) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (6 / c ^ 3)
    rwa [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (𝓁                           fun n => by positivity) hbound

/-- Sparse regime: when `α < 1 ∨ β < 1/2`, `pathProbability α β (d n) n 1 → 0`. -/
lemma pathProbability_tendsto_zero_of_sparse {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {α β : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hsparse : ¬(α = 1 ∧ 1 / 2 ≤ β)) :
    Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 0) := by
  classical
  -- Extract a fixed `ε > 0` such that eventually `β * (d n)^α ≤ (1/2 - ε) * d n`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, β * (d n : ℝ) ^ α ≤ (1 / 2 - ε) * (d n : ℝ) := by
    by_cases hα1 : α = 1
    · have hβlt : β < 1 / 2 := by
        by_contra hge; exact hsparse ⟨hα1, not_lt.mp hge⟩
      refine ⟨(1 / 2 - β) / 2, by linarith, ?_⟩
      filter_upwards with n
      rw [hα1, 𝔮            ]
      nlinarith [𝓊               (α := ℝ) (d n)]
    · have hαlt : α < 1 := lt_of_le_of_ne hα.2 hα1
      refine ⟨1 / 4, by norm_num, ?_⟩
      have hlim : Tendsto (fun n : ℕ => (d n : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1)) |>.congr (fun x => by ring_nf)
        exact h1.comp (tendsto_natCast_atTop_atTop.comp (growsFasterThanLog_tendsto_atTop hd))
      have hsmall := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      have hdpos := (growsFasterThanLog_tendsto_atTop hd).eventually (𝒲                          1)
      filter_upwards [hsmall, hdpos] with n hn hdp
      have hd_pos : (0 : ℝ) < d n := by exact_mod_cast (by omega : 0 < d n)
      have hpow : (d n : ℝ) ^ α = (d n : ℝ) ^ (α - 1) * (d n : ℝ) := by
        rw [← 𝕥                 (ne_of_gt hd_pos)]; ring_nf
      rw [hpow]
      have hβle : β ≤ 1 := hβ.2
      have hβnn : 0 ≤ β := le_of_lt hβ.1
      have hnn : 0 ≤ (d n : ℝ) ^ (α - 1) := 𝕢                (le_of_lt hd_pos) _
      have h1 : β * (d n : ℝ) ^ (α - 1) ≤ 1 / 4 := by nlinarith
      nlinarith
  rcases hex_eps with ⟨ε, hε, hcut⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      pathProbability α β (d n) n 1 ≤ 2 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε ^ 2 * (d n : ℝ))) := by
    filter_upwards [hcut, growsFasterThanLog_two_pow_ge hd, 𝒲                          2] with n hcn h2pow hn2
    unfold pathProbability
    let P : Finset (Vertex (d n)) → Prop := fun s => 1 ≤ pathCount α β s
    let Q : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i j : Fin n, i ≠ j ∧ (hammingDist (f i) (f j) : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)
    have hPQ : ∀ f : Fin n → Vertex (d n), 𝒸                  f →
        P (𝒞.image           f) → Q f := by
      intro f hfinj hP
      have hcard_img : (𝒞.image           f).card = n := by
        rw [𝒽                              _ hfinj, 𝒪               , 𝒴               ]
      dsimp only [P, pathCount] at hP
      have hgt1 : ¬ (𝒞.image           f).card ≤ 1 := by omega
      rw [if_neg hgt1] at hP
      have hori_pos : 0 < 𝔉        {p : Fin (𝒞.image           f).card ≃ ↥(𝒞.image           f) //
          pathOrdering α β (𝒞.image           f) p} := by omega
      have hne : Nonempty {p : Fin (𝒞.image           f).card ≃ ↥(𝒞.image           f) //
          pathOrdering α β (𝒞.image           f) p} := Nat.card_pos_iff.mp hori_pos |>.1
      rcases hne with ⟨⟨p, hp⟩⟩
      have hadj := hp 0 (by omega)
      rcases 𝒱.mp                (p ⟨0, by omega⟩).2 with ⟨i, _, hi⟩
      rcases 𝒱.mp                (p ⟨1, by omega⟩).2 with ⟨j, _, hj⟩
      have hij : i ≠ j := by
        intro heq; subst heq
        have hpeq : p ⟨0, by omega⟩ = p ⟨1, by omega⟩ := Subtype.ext (hi.symm.trans hj)
        have := congrArg Fin.val (p.injective hpeq)
        simp at this
      refine ⟨i, j, hij, ?_⟩
      rw [hi, hj]
      exact le_trans (le_of_lt hadj.2) hcn
    have hcardV : 𝒦            (Vertex (d n)) = 2 ^ (d n) := by simp
    have hcoup := powersetCard_prob_le_two_mul_tuple_prob n (by rw [hcardV]; exact h2pow) P Q hPQ
    -- Bound `(Finset.univ.filter Q).card` by union bound over `(i, j)`.
    have hQ_card : ((𝒞.filter           Q).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) := by
      let B (i j : Fin n) : Finset (Fin n → Vertex (d n)) :=
        𝒞.filter           fun f => (hammingDist (f i) (f j) : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)
      have hsub : 𝒞.filter           Q ⊆
          (𝒞.filter           fun p : Fin n × Fin n => p.1 ≠ p.2).biUnion (fun p => B p.1 p.2) := by
        intro f hf
        rcases (𝒜.mp                 hf).2 with ⟨i, j, hij, hd_le⟩
        exact 𝓮.mpr                  ⟨(i, j), 𝒜.mpr                 ⟨𝒢               _, hij⟩,
          𝒜.mpr                 ⟨𝒢               _, hd_le⟩⟩
      have hB_le : ∀ i j : Fin n, i ≠ j →
          ((B i j).card : ℝ) ≤ ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) := by
        intro i j hij
        -- Split `Fin n → Vertex (d n)` into `f j` and `f` on `Fin n \ {j}`.
        let rest := {r : Fin n // r ≠ j}
        let e : (Fin n → Vertex (d n)) ≃ Vertex (d n) × (rest → Vertex (d n)) :=
          { toFun := fun f => (f j, fun r => f r.val)
            invFun := fun p r => if h : r = j then p.1 else p.2 ⟨r, h⟩
            left_inv := fun f => funext fun r => by by_cases h : r = j <;> simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun r => by simp [r.2]) }
        have hcard_Bij : (B i j).card =
            ∑ g : rest → Vertex (d n),
              (𝒞.filter           fun u : Vertex (d n) =>
                (hammingDist (g ⟨i, hij⟩) u : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)).card := by
          have h1 : (B i j).card =
              (𝒞.filter           fun p : Vertex (d n) × (rest → Vertex (d n)) =>
                (hammingDist (p.2 ⟨i, hij⟩) p.1 : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)).card := by
            refine 𝒯               (fun f _ => e f) ?_ ?_ ?_
            · intro f hf
              exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hf).2⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, e.apply_symm_apply p⟩
              dsimp only [e, Equiv.coe_fn_symm_mk]
              simp only [hij, ↓reduceDIte]
              exact (𝒜.mp                 hp).2
          rw [h1, 𝒾                                 (f := Prod.snd) (t := 𝒞          )]
          · refine 𝓆                rfl fun g _ => ?_
            refine 𝒯               (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp
              rcases 𝒜.mp                 hp with ⟨hp1, rfl⟩
              exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hp1).2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              exact Prod.ext h ((𝒜.mp                 hp₁).2.trans (𝒜.mp                 hp₂).2.symm)
            · intro u hu
              exact ⟨(u, g), 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒢               _,
                (𝒜.mp                 hu).2⟩, rfl⟩, rfl⟩
          · intro _ _; exact 𝒢               _
        rw [hcard_Bij, 𝓘           ]
        have hrest_card : 𝒦            rest = n - 1 := by
          have := 𝓭                          (fun r : Fin n => r = j)
          simp only [𝒴               , 𝓷                  ] at this
          exact this
        calc ∑ g : rest → Vertex (d n),
                ((𝒞.filter           fun u : Vertex (d n) =>
                  (hammingDist (g ⟨i, hij⟩) u : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)).card : ℝ)
            ≤ ∑ _g : rest → Vertex (d n),
                (2 : ℝ) ^ (d n) * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) :=
              𝒷                 fun g _ => card_hammingDist_le_tail (g ⟨i, hij⟩) ε (le_of_lt hε)
          _ = ((2 : ℝ) ^ (d n)) ^ (n - 1) * ((2 : ℝ) ^ (d n) * 𝒥        (-2 * ε ^ 2 * (d n : ℝ))) := by
              rw [𝒵               , 𝒪               , 𝓖               , hcardV, hrest_card,
                nsmul_eq_mul, 𝓙           , 𝓙           , 𝓗             ]
          _ = ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) := by
              rw [← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
      have hcard_le : ((𝒞.filter           Q).card : ℝ) ≤
          ∑ p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2), ((B p.1 p.2).card : ℝ) := by
        exact_mod_cast le_trans (𝒳                   hsub) 𝓨                     
      calc ((𝒞.filter           Q).card : ℝ)
          ≤ ∑ p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2),
              ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) :=
            le_trans hcard_le (𝒷                 fun p hp => hB_le p.1 p.2 (𝒜.mp                 hp).2)
        _ ≤ ∑ _p : Fin n × Fin n,
              ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) :=
            𝓂                                fun _ => by positivity
        _ = (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)) := by
            simp [𝒵               , sq]; ring
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (d n)) ^ n := by positivity
    calc (((𝒞           : Finset (Vertex (d n))).powersetCard n |>.filter P).card : ℝ) /
            ((𝒞           : Finset (Vertex (d n))).powersetCard n).card
        ≤ 2 * ((𝒞.filter           Q).card : ℝ) / (𝒦            (Vertex (d n)) : ℝ) ^ n := hcoup
      _ ≤ 2 * ((n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε ^ 2 * (d n : ℝ))) /
            ((2 : ℝ) ^ (d n)) ^ n := by
          rw [hcardV, 𝓙           , 𝓗             ]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_card (by norm_num))
            (le_of_lt hpow_pos)
      _ = 2 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε ^ 2 * (d n : ℝ))) := by
          field_simp [ne_of_gt hpow_pos]
  have hlim : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε ^ 2 * (d n : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (growsFasterThanLog_exp_tail_tendsto_zero hd (c := 2 * ε ^ 2) (by positivity)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (𝓁                           fun n => ?_) hbound
  unfold pathProbability; positivity

lemma pathProbability_le_one (α β : ℝ) (d n t : ℕ) :
    pathProbability α β d n t ≤ 1 := by
  classical
  dsimp only [pathProbability]
  by_cases h0 : (((𝒞           : Finset (Vertex d)).powersetCard n).card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (𝓊               _) (Ne.symm h0))]
    exact_mod_cast 𝔓                     _ _

/-- Critical regime: for any `C > 0`, `pathProbability 1 (1/2) (d n) n (n ^ C) → 1`. -/
lemma pathProbability_one_half_tendsto_one {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    (C : ℕ) (hC : 0 < C) :
    Tendsto (fun n ↦ pathProbability 1 (1 / 2) (d n) n (n ^ C)) atTop (𝓝 1) := by
  classical
  let ε0 : ℝ := 1 / 1000000000000
  have hε0 : 0 < ε0 := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 - (4 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))) +
           2 * ((n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
           2 * ((n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)))) ≤
      pathProbability 1 (1 / 2) (d n) n (n ^ C) := by
    filter_upwards [growsFasterThanLog_two_pow_ge hd,
      (growsFasterThanLog_tendsto_atTop hd).eventually (𝒲                          10000000000),
      𝒲                          (max (1000 + 200 * (C + 1)) (2 * 3 ^ (C + 2)))]
      with n h2pow hd_big hn_big
    have hn_1000 : 1000 + 200 * (C + 1) ≤ n := le_trans (le_max_left _ _) hn_big
    have hn_C : 2 * 3 ^ (C + 2) ≤ n := le_trans (le_max_right _ _) hn_big
    have hcardV : 𝒦            (Vertex (d n)) = 2 ^ (d n) := by simp
    have hN_ge_n : n ≤ 𝒦            (Vertex (d n)) := by rw [hcardV]; nlinarith
    have hch_pos : (0 : ℝ) < ((𝒞           : Finset (Vertex (d n))).powersetCard n).card := by
      rw [𝓠                       , 𝒪               ]
      exact 𝓵.mpr            (𝔱              hN_ge_n)
    -- Complement probability = fraction of `n`-subsets with `pathCount < n ^ C`.
    let samples := (𝒞           : Finset (Vertex (d n))).powersetCard n
    let P_bad : Finset (Vertex (d n)) → Prop := fun s => ¬ (n ^ C ≤ pathCount 1 (1 / 2) s)
    have hcomp : pathProbability 1 (1 / 2) (d n) n (n ^ C) =
        1 - ((samples.filter P_bad).card : ℝ) / (samples.card : ℝ) := by
      dsimp only [pathProbability, samples]
      have hsum := 𝓉                                      (s := samples)
        (p := fun s => n ^ C ≤ pathCount 1 (1 / 2) s)
      have hsum_r : ((samples.filter fun s => n ^ C ≤ pathCount 1 (1 / 2) s).card : ℝ) +
          ((samples.filter P_bad).card : ℝ) = (samples.card : ℝ) := by exact_mod_cast hsum
      dsimp only [samples] at hsum_r
      field_simp [ne_of_gt hch_pos]
      linarith
    rw [hcomp]
    -- Lift `P_bad` to three tuple events: `Q_dist ∨ Q_deg ∨ Q_codeg`.
    let Q_dist : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i j : Fin n, i ≠ j ∧ ε0 * (d n : ℝ) < |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2|
    let Q_deg : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i : Fin n, ((𝒞.filter           fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) ≤
        (491 / 1000 : ℝ) * (n - 1 : ℕ)
    let Q_codeg : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i j : Fin n, i ≠ j ∧ |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
        (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
          ((𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j ∧
            AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ)
    let Q_all : (Fin n → Vertex (d n)) → Prop := fun f => Q_dist f ∨ Q_deg f ∨ Q_codeg f
    have hPQ : ∀ f : Fin n → Vertex (d n), 𝒸                  f →
        P_bad (𝒞.image           f) → Q_all f := by
      intro f hfinj hbad
      by_contra hgood
      dsimp only [Q_all, Q_dist, Q_deg, Q_codeg] at hgood
      push Not at hgood
      rcases hgood with ⟨hndist, hndeg, hncodeg⟩
      apply hbad
      have hcard_img : (𝒞.image           f).card = n := by
        rw [𝒽                              _ hfinj, 𝒪               , 𝒴               ]
      refine pathCount_ge_of_quasirandom (𝒞.image           f) hcard_img hn_1000 hn_C ?_ ?_
      · intro v hv
        rcases 𝒱.mp                hv with ⟨i, _, rfl⟩
        have hgt := hndeg i
        have hcard_eq : ((𝒞.image           f).filter fun u => AdjHalf (f i) u).card =
            (𝒞.filter           fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card := by
          symm
          refine 𝒯               (fun j _ => f j) ?_ ?_ ?_
          · intro j hj
            exact 𝒜.mpr                 ⟨𝓍                       f (𝒢               j),
              (𝒜.mp                 hj).2.2⟩
          · intro j₁ _ j₂ _ h; exact hfinj h
          · intro u hu
            rcases 𝒜.mp                 hu with ⟨huimg, hA⟩
            rcases 𝒱.mp                huimg with ⟨j, _, rfl⟩
            have hji : j ≠ i := fun h => by subst h; simp [AdjHalf] at hA
            exact ⟨j, 𝒜.mpr                 ⟨𝒢               _, hji, hA⟩, rfl⟩
        rw [hcard_eq]
        have h1 : (491 / 1000 : ℝ) * (n - 1 : ℕ) <
            ((𝒞.filter           fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) := hgt
        have h2 : (49 * n : ℝ) ≤ 100 * ((491 / 1000 : ℝ) * (n - 1 : ℕ)) := by
          rw [𝓐            (by omega : 1 ≤ n)]; push_cast
          have : (1000 : ℝ) ≤ n := by exact_mod_cast (by omega : 1000 ≤ n)
          linarith
        have h3 : (49 * n : ℝ) ≤
            100 * ((𝒞.filter           fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) := by
          linarith
        exact_mod_cast h3
      · intro u hu v hv huv
        rcases 𝒱.mp                hu with ⟨i, _, rfl⟩
        rcases 𝒱.mp                hv with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => huv (congrArg f h)
        have hdist_le : |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) :=
          hndist i j hij
        have hlt := hncodeg i j hij hdist_le
        have hcard_eq : ((𝒞.image           f).filter fun w => AdjHalf (f i) w ∧ AdjHalf (f j) w).card =
            (𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j ∧
              AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card := by
          symm
          refine 𝒯               (fun r _ => f r) ?_ ?_ ?_
          · intro r hr
            rcases (𝒜.mp                 hr).2 with ⟨_, _, hAi, hAj⟩
            exact 𝒜.mpr                 ⟨𝓍                       f (𝒢               r), hAi, hAj⟩
          · intro r₁ _ r₂ _ h; exact hfinj h
          · intro w hw
            rcases 𝒜.mp                 hw with ⟨hwimg, hAi, hAj⟩
            rcases 𝒱.mp                hwimg with ⟨r, _, rfl⟩
            have hri : r ≠ i := fun h => by subst h; simp [AdjHalf] at hAi
            have hrj : r ≠ j := fun h => by subst h; simp [AdjHalf] at hAj
            exact ⟨r, 𝒜.mpr                 ⟨𝒢               _, hri, hrj, hAi, hAj⟩, rfl⟩
        rw [hcard_eq]
        have hle : ((𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j ∧
            AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ) < (26 / 100 : ℝ) * (n - 2 : ℕ) := hlt
        have hle2 : (26 / 100 : ℝ) * (n - 2 : ℕ) ≤ (26 / 100 : ℝ) * n := by
          have : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 2)
          linarith
        have h3 : (100 * ((𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j ∧
            AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ)) ≤ 26 * n := by linarith
        exact_mod_cast h3
    have hcoup := powersetCard_prob_le_two_mul_tuple_prob n (by rw [hcardV]; exact h2pow) P_bad Q_all hPQ
    -- Bound each of `Q_dist`, `Q_deg`, `Q_codeg` by `Finset` fiberwise counting.
    have hQ_union : ((𝒞.filter           Q_all).card : ℝ) ≤
        ((𝒞.filter           Q_dist).card : ℝ) +
        ((𝒞.filter           Q_deg).card : ℝ) +
        ((𝒞.filter           Q_codeg).card : ℝ) := by
      have hsub : 𝒞.filter           Q_all ⊆
          (𝒞.filter           Q_dist) ∪ ((𝒞.filter           Q_deg) ∪ (𝒞.filter           Q_codeg)) := by
        intro f hf
        simp only [𝒹               , 𝒜                , 𝒢              , true_and]
        exact (𝒜.mp                 hf).2
      have hc1 := 𝒳                   hsub
      have hc2 := 𝓓                    (𝒞.filter           Q_dist)
        ((𝒞.filter           Q_deg) ∪ (𝒞.filter           Q_codeg))
      have hc3 := 𝓓                    (𝒞.filter           Q_deg) (𝒞.filter           Q_codeg)
      exact_mod_cast (by omega : (𝒞.filter           Q_all).card ≤
        (𝒞.filter           Q_dist).card + (𝒞.filter           Q_deg).card +
          (𝒞.filter           Q_codeg).card)
    -- 1. `Q_dist` bound.
    have hQ_dist : ((𝒞.filter           Q_dist).card : ℝ) ≤
        2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) := by
      let B (i j : Fin n) : Finset (Fin n → Vertex (d n)) :=
        𝒞.filter           fun f => ε0 * (d n : ℝ) < |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2|
      have hsub : 𝒞.filter           Q_dist ⊆
          (𝒞.filter           fun p : Fin n × Fin n => p.1 ≠ p.2).biUnion (fun p => B p.1 p.2) := by
        intro f hf
        rcases (𝒜.mp                 hf).2 with ⟨i, j, hij, hd_gt⟩
        exact 𝓮.mpr                  ⟨(i, j), 𝒜.mpr                 ⟨𝒢               _, hij⟩,
          𝒜.mpr                 ⟨𝒢               _, hd_gt⟩⟩
      have hB_le : ∀ i j : Fin n, i ≠ j →
          ((B i j).card : ℝ) ≤ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) := by
        intro i j hij
        let rest := {r : Fin n // r ≠ j}
        let e : (Fin n → Vertex (d n)) ≃ Vertex (d n) × (rest → Vertex (d n)) :=
          { toFun := fun f => (f j, fun r => f r.val)
            invFun := fun p r => if h : r = j then p.1 else p.2 ⟨r, h⟩
            left_inv := fun f => funext fun r => by by_cases h : r = j <;> simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun r => by simp [r.2]) }
        have hcard_Bij : (B i j).card =
            ∑ g : rest → Vertex (d n),
              (𝒞.filter           fun u : Vertex (d n) =>
                ε0 * (d n : ℝ) < |(hammingDist (g ⟨i, hij⟩) u : ℝ) - (d n : ℝ) / 2|).card := by
          have h1 : (B i j).card =
              (𝒞.filter           fun p : Vertex (d n) × (rest → Vertex (d n)) =>
                ε0 * (d n : ℝ) < |(hammingDist (p.2 ⟨i, hij⟩) p.1 : ℝ) - (d n : ℝ) / 2|).card := by
            refine 𝒯               (fun f _ => e f) ?_ ?_ ?_
            · intro f hf; exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hf).2⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, e.apply_symm_apply p⟩
              dsimp only [e, Equiv.coe_fn_symm_mk]; simp only [hij, ↓reduceDIte]
              exact (𝒜.mp                 hp).2
          rw [h1, 𝒾                                 (f := Prod.snd) (t := 𝒞          )]
          · refine 𝓆                rfl fun g _ => ?_
            refine 𝒯               (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp
              rcases 𝒜.mp                 hp with ⟨hp1, rfl⟩
              exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hp1).2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              exact Prod.ext h ((𝒜.mp                 hp₁).2.trans (𝒜.mp                 hp₂).2.symm)
            · intro u hu
              exact ⟨(u, g), 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒢               _,
                (𝒜.mp                 hu).2⟩, rfl⟩, rfl⟩
          · intro _ _; exact 𝒢               _
        rw [hcard_Bij, 𝓘           ]
        have hrest_card : 𝒦            rest = n - 1 := by
          have := 𝓭                          (fun r : Fin n => r = j)
          simp only [𝒴               , 𝓷                  ] at this
          exact this
        have htail_two : ∀ v : Vertex (d n),
            ((𝒞.filter           fun u : Vertex (d n) =>
              ε0 * (d n : ℝ) < |(hammingDist v u : ℝ) - (d n : ℝ) / 2|).card : ℝ) ≤
            2 * ((2 : ℝ) ^ (d n) * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))) := by
          intro v
          have hsub_u : (𝒞.filter           fun u : Vertex (d n) =>
              ε0 * (d n : ℝ) < |(hammingDist v u : ℝ) - (d n : ℝ) / 2|) ⊆
              (𝒞.filter           fun u : Vertex (d n) => (hammingDist v u : ℝ) ≤ (1 / 2 - ε0) * (d n : ℝ)) ∪
              (𝒞.filter           fun u : Vertex (d n) => (1 / 2 + ε0) * (d n : ℝ) ≤ (hammingDist v u : ℝ)) := by
            intro u hu
            have hgt := (𝒜.mp                 hu).2
            simp only [𝒹               , 𝒜                , 𝒢              , true_and]
            rcases lt_abs.mp hgt with h | h
            · right; linarith
            · left; linarith
          have hc : ((𝒞.filter           fun u : Vertex (d n) =>
              ε0 * (d n : ℝ) < |(hammingDist v u : ℝ) - (d n : ℝ) / 2|).card : ℝ) ≤
              ((𝒞.filter           fun u : Vertex (d n) =>
                (hammingDist v u : ℝ) ≤ (1 / 2 - ε0) * (d n : ℝ)).card : ℝ) +
              ((𝒞.filter           fun u : Vertex (d n) =>
                (1 / 2 + ε0) * (d n : ℝ) ≤ (hammingDist v u : ℝ)).card : ℝ) := by
            exact_mod_cast le_trans (𝒳                   hsub_u) (𝓓                    _ _)
          linarith [card_hammingDist_le_tail v ε0 (le_of_lt hε0),
            card_hammingDist_ge_tail v ε0 (le_of_lt hε0)]
        calc ∑ g : rest → Vertex (d n),
                ((𝒞.filter           fun u : Vertex (d n) =>
                  ε0 * (d n : ℝ) < |(hammingDist (g ⟨i, hij⟩) u : ℝ) - (d n : ℝ) / 2|).card : ℝ)
            ≤ ∑ _g : rest → Vertex (d n),
                2 * ((2 : ℝ) ^ (d n) * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))) :=
              𝒷                 fun g _ => htail_two (g ⟨i, hij⟩)
          _ = ((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 * ((2 : ℝ) ^ (d n) * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)))) := by
              rw [𝒵               , 𝒪               , 𝓖               , hcardV, hrest_card,
                nsmul_eq_mul, 𝓙           , 𝓙           , 𝓗             ]
          _ = 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) := by
              have hmul : ((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 : ℝ) ^ (d n) = ((2 : ℝ) ^ (d n)) ^ n := by
                rw [← pow_succ, show n - 1 + 1 = n by omega]
              calc ((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 * ((2 : ℝ) ^ (d n) * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))))
                  = 2 * (((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 : ℝ) ^ (d n)) * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) := by ring
                _ = 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) := by rw [hmul]
      have hcard_le : ((𝒞.filter           Q_dist).card : ℝ) ≤
          ∑ p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2), ((B p.1 p.2).card : ℝ) := by
        exact_mod_cast le_trans (𝒳                   hsub) 𝓨                     
      calc ((𝒞.filter           Q_dist).card : ℝ)
          ≤ ∑ p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2),
              2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) :=
            le_trans hcard_le (𝒷                 fun p hp => hB_le p.1 p.2 (𝒜.mp                 hp).2)
        _ ≤ ∑ _p : Fin n × Fin n,
              2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) :=
            𝓂                                fun _ => by positivity
        _ = 2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) := by
            simp [𝒵               , sq]; ring
    -- 2. `Q_deg` bound via `bernoulli_lower_tail`.
    have hQ_deg : ((𝒞.filter           Q_deg).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
      let B (i : Fin n) : Finset (Fin n → Vertex (d n)) :=
        𝒞.filter           fun f =>
          ((𝒞.filter           fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) ≤
            (491 / 1000 : ℝ) * (n - 1 : ℕ)
      have hsub : 𝒞.filter           Q_deg ⊆ 𝒞.biUnion           B := by
        intro f hf
        rcases (𝒜.mp                 hf).2 with ⟨i, hi⟩
        exact 𝓮.mpr                  ⟨i, 𝒢               _, 𝒜.mpr                 ⟨𝒢               _, hi⟩⟩
      have hB_le : ∀ i : Fin n,
          ((B i).card : ℝ) ≤ ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
        intro i
        let rest := {j : Fin n // j ≠ i}
        have hrest_card : 𝒦            rest = n - 1 := by
          have := 𝓭                          (fun j : Fin n => j = i)
          simp only [𝒴               , 𝓷                  ] at this
          exact this
        let eRest : Fin (n - 1) ≃ rest := (𝓱                        hrest_card).symm
        let e : (Fin n → Vertex (d n)) ≃ Vertex (d n) × (Fin (n - 1) → Vertex (d n)) :=
          { toFun := fun f => (f i, fun k => f (eRest k).val)
            invFun := fun p j => if h : j = i then p.1 else p.2 (eRest.symm ⟨j, h⟩)
            left_inv := fun f => funext fun j => by
              by_cases h : j = i
              · simp [h]
              · simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun k => by
              simp [(eRest k).2]) }
        have hcard_Bi : (B i).card =
            ∑ v : Vertex (d n),
              (𝒞.filter           fun g : Fin (n - 1) → Vertex (d n) =>
                ((𝒞.filter           fun k : Fin (n - 1) =>
                  g k ∈ 𝒞.filter           (fun u => AdjHalf v u)).card : ℝ) ≤
                  (491 / 1000 : ℝ) * (n - 1 : ℕ)).card := by
          have hcnt : ∀ f : Fin n → Vertex (d n),
              (𝒞.filter           fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card =
              (𝒞.filter           fun k : Fin (n - 1) =>
                (e f).2 k ∈ 𝒞.filter           (fun u => AdjHalf (f i) u)).card := by
            intro f
            symm
            refine 𝒯               (fun k _ => (eRest k).val) ?_ ?_ ?_
            · intro k hk
              have hA := (𝒜.mp                 (𝒜.mp                 hk).2).2
              exact 𝒜.mpr                 ⟨𝒢               _, (eRest k).2, hA⟩
            · intro k₁ _ k₂ _ h; exact eRest.injective (Subtype.ext h)
            · intro j hj
              rcases (𝒜.mp                 hj).2 with ⟨hji, hA⟩
              refine ⟨eRest.symm ⟨j, hji⟩, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, by simp⟩
              exact 𝒜.mpr                 ⟨𝒢               _, by simpa [e] using hA⟩
          have h1 : (B i).card =
              (𝒞.filter           fun p : Vertex (d n) × (Fin (n - 1) → Vertex (d n)) =>
                ((𝒞.filter           fun k : Fin (n - 1) =>
                  p.2 k ∈ 𝒞.filter           (fun u => AdjHalf p.1 u)).card : ℝ) ≤
                  (491 / 1000 : ℝ) * (n - 1 : ℕ)).card := by
            refine 𝒯               (fun f _ => e f) ?_ ?_ ?_
            · intro f hf
              have hle := (𝒜.mp                 hf).2
              rw [hcnt f] at hle
              exact 𝒜.mpr                 ⟨𝒢               _, hle⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, e.apply_symm_apply p⟩
              rw [hcnt (e.symm p), e.apply_symm_apply]
              have hv : (e.symm p) i = p.1 := by simp [e]
              rw [hv]
              exact (𝒜.mp                 hp).2
          rw [h1, 𝒾                                 (f := Prod.fst) (t := 𝒞          )]
          · refine 𝓆                rfl fun v _ => ?_
            refine 𝒯               (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              rcases 𝒜.mp                 hp with ⟨hp1, rfl⟩
              exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hp1).2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              exact Prod.ext ((𝒜.mp                 hp₁).2.trans (𝒜.mp                 hp₂).2.symm) h
            · intro g hg
              exact ⟨(v, g), 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒢               _,
                (𝒜.mp                 hg).2⟩, rfl⟩, rfl⟩
          · intro _ _; exact 𝒢               _
        rw [hcard_Bi, 𝓘           ]
        calc ∑ v : Vertex (d n),
                ((𝒞.filter           fun g : Fin (n - 1) → Vertex (d n) =>
                  ((𝒞.filter           fun k : Fin (n - 1) =>
                    g k ∈ 𝒞.filter           (fun u => AdjHalf v u)).card : ℝ) ≤
                    (491 / 1000 : ℝ) * (n - 1 : ℕ)).card : ℝ)
            ≤ ∑ _v : Vertex (d n),
                (𝒦            (Vertex (d n)) : ℝ) ^ (n - 1) * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) :=
              𝒷                 fun v _ =>
                bernoulli_lower_tail (by rw [hcardV]; positivity) (n - 1)
                  (𝒞.filter           fun u => AdjHalf v u) (deg_card_lower (by omega) v)
          _ = ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
              rw [𝒵               , 𝒪               , hcardV, nsmul_eq_mul, 𝓙           ,
                𝓗             , ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
      have hcard_le : ((𝒞.filter           Q_deg).card : ℝ) ≤ ∑ i : Fin n, ((B i).card : ℝ) := by
        exact_mod_cast le_trans (𝒳                   hsub) 𝓨                     
      calc ((𝒞.filter           Q_deg).card : ℝ)
          ≤ ∑ _i : Fin n, ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) :=
            le_trans hcard_le (𝒷                 fun i _ => hB_le i)
        _ = (n : ℝ) * (((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) := by
            simp [𝒵               ]
        _ ≤ (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
            have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
              nlinarith
            have hnn : 0 ≤ ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
              positivity
            nlinarith
    -- 3. `Q_codeg` bound via `bernoulli_upper_tail` + `codeg_card_upper`.
    have hQ_codeg : ((𝒞.filter           Q_codeg).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
      let B (i j : Fin n) : Finset (Fin n → Vertex (d n)) :=
        𝒞.filter           fun f =>
          |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
          (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
            ((𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j ∧
              AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ)
      have hsub : 𝒞.filter           Q_codeg ⊆
          (𝒞.filter           fun p : Fin n × Fin n => p.1 ≠ p.2).biUnion (fun p => B p.1 p.2) := by
        intro f hf
        rcases (𝒜.mp                 hf).2 with ⟨i, j, hij, h1, h2⟩
        exact 𝓮.mpr                  ⟨(i, j), 𝒜.mpr                 ⟨𝒢               _, hij⟩,
          𝒜.mpr                 ⟨𝒢               _, h1, h2⟩⟩
      have hB_le : ∀ i j : Fin n, i ≠ j →
          ((B i j).card : ℝ) ≤ ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
        intro i j hij
        let rest := {r : Fin n // r ≠ i ∧ r ≠ j}
        have hrest_card : 𝒦            rest = n - 2 := by
          have h1 : 𝒦            rest = (𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j).card :=
            𝔐                    _
          have h2 : (𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j) =
              (𝒞.erase           i).erase j := by
            ext r; simp [and_comm]
          rw [h1, h2, 𝔈                        (𝓲.mpr                ⟨hij.symm, 𝒢               j⟩),
            𝔈                        (𝒢               i), 𝒪               , 𝒴               ]
          omega
        let eRest : Fin (n - 2) ≃ rest := (𝓱                        hrest_card).symm
        let e : (Fin n → Vertex (d n)) ≃ (Vertex (d n) × Vertex (d n)) × (Fin (n - 2) → Vertex (d n)) :=
          { toFun := fun f => ((f i, f j), fun k => f (eRest k).val)
            invFun := fun p r =>
              if h1 : r = i then p.1.1
              else if h2 : r = j then p.1.2
              else p.2 (eRest.symm ⟨r, h1, h2⟩)
            left_inv := fun f => funext fun r => by
              by_cases h1 : r = i
              · simp [h1]
              · by_cases h2 : r = j
                · subst h2; simp [h1]
                · simp [h1, h2]
            right_inv := fun ⟨⟨v, w⟩, g⟩ => Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
              (funext fun k => by simp [(eRest k).2.1, (eRest k).2.2]) }
        have hcnt : ∀ f : Fin n → Vertex (d n),
            (𝒞.filter           fun r : Fin n => r ≠ i ∧ r ≠ j ∧
              AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card =
            (𝒞.filter           fun k : Fin (n - 2) =>
              (e f).2 k ∈ 𝒞.filter           (fun u => AdjHalf (f i) u ∧ AdjHalf (f j) u)).card := by
          intro f
          symm
          refine 𝒯               (fun k _ => (eRest k).val) ?_ ?_ ?_
          · intro k hk
            have hA := (𝒜.mp                 (𝒜.mp                 hk).2).2
            exact 𝒜.mpr                 ⟨𝒢               _, (eRest k).2.1, (eRest k).2.2, hA⟩
          · intro k₁ _ k₂ _ h; exact eRest.injective (Subtype.ext h)
          · intro r hr
            rcases (𝒜.mp                 hr).2 with ⟨hri, hrj, hAi, hAj⟩
            refine ⟨eRest.symm ⟨r, hri, hrj⟩, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, by simp⟩
            exact 𝒜.mpr                 ⟨𝒢               _, by simpa [e] using And.intro hAi hAj⟩
        have hcard_Bij : (B i j).card =
            ∑ vw : Vertex (d n) × Vertex (d n),
              if |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) then
                (𝒞.filter           fun g : Fin (n - 2) → Vertex (d n) =>
                  (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                    ((𝒞.filter           fun k : Fin (n - 2) =>
                      g k ∈ 𝒞.filter           (fun u => AdjHalf vw.1 u ∧ AdjHalf vw.2 u)).card : ℝ)).card
              else 0 := by
          have h1 : (B i j).card =
              (𝒞.filter           fun p : (Vertex (d n) × Vertex (d n)) × (Fin (n - 2) → Vertex (d n)) =>
                |(hammingDist p.1.1 p.1.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
                (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                  ((𝒞.filter           fun k : Fin (n - 2) =>
                    p.2 k ∈ 𝒞.filter           (fun u => AdjHalf p.1.1 u ∧ AdjHalf p.1.2 u)).card : ℝ)).card := by
            refine 𝒯               (fun f _ => e f) ?_ ?_ ?_
            · intro f hf
              rcases (𝒜.mp                 hf).2 with ⟨h1, h2⟩
              rw [hcnt f] at h2
              exact 𝒜.mpr                 ⟨𝒢               _, h1, h2⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, 𝒜.mpr                 ⟨𝒢               _, ?_⟩, e.apply_symm_apply p⟩
              have hfi : (e.symm p) i = p.1.1 := by simp [e]
              have hfj : (e.symm p) j = p.1.2 := by simp [e, hij.symm]
              rw [hcnt (e.symm p), e.apply_symm_apply, hfi, hfj]
              exact (𝒜.mp                 hp).2
          rw [h1, 𝒾                                 (f := Prod.fst) (t := 𝒞          )]
          · refine 𝓆                rfl fun vw _ => ?_
            by_cases hdist : |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ)
            · rw [if_pos hdist]
              refine 𝒯               (fun p _ => p.2) ?_ ?_ ?_
              · intro p hp
                rcases 𝒜.mp                 hp with ⟨hp1, rfl⟩
                exact 𝒜.mpr                 ⟨𝒢               _, (𝒜.mp                 hp1).2.2⟩
              · intro p₁ hp₁ p₂ hp₂ h
                exact Prod.ext ((𝒜.mp                 hp₁).2.trans (𝒜.mp                 hp₂).2.symm) h
              · intro g hg
                exact ⟨(vw, g), 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒢               _,
                  hdist, (𝒜.mp                 hg).2⟩, rfl⟩, rfl⟩
            · rw [if_neg hdist]
              have hemp : (𝒞.filter           fun p : (Vertex (d n) × Vertex (d n)) × (Fin (n - 2) → Vertex (d n)) =>
                  |(hammingDist p.1.1 p.1.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
                  (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                    ((𝒞.filter           fun k : Fin (n - 2) =>
                      p.2 k ∈ 𝒞.filter           (fun u => AdjHalf p.1.1 u ∧ AdjHalf p.1.2 u)).card : ℝ)).filter
                  (fun p => p.1 = vw) = ∅ := by
                ext p; simp only [𝒜                , 𝒢              , true_and, 𝓹                  ,
                  iff_false, not_and]
                rintro ⟨h1, _⟩ rfl; exact hdist h1
              rw [hemp, 𝓿                ]
          · intro _ _; exact 𝒢               _
        rw [hcard_Bij, 𝓘           ]
        calc ∑ vw : Vertex (d n) × Vertex (d n),
                ((if |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) then
                  (𝒞.filter           fun g : Fin (n - 2) → Vertex (d n) =>
                    (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                      ((𝒞.filter           fun k : Fin (n - 2) =>
                        g k ∈ 𝒞.filter           (fun u => AdjHalf vw.1 u ∧ AdjHalf vw.2 u)).card : ℝ)).card
                else 0 : ℕ) : ℝ)
            ≤ ∑ _vw : Vertex (d n) × Vertex (d n),
                (𝒦            (Vertex (d n)) : ℝ) ^ (n - 2) * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
              refine 𝒷                 fun vw _ => ?_
              by_cases hdist : |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ)
              · rw [if_pos hdist]
                exact bernoulli_upper_tail (by rw [hcardV]; positivity) (n - 2)
                  (𝒞.filter           fun u => AdjHalf vw.1 u ∧ AdjHalf vw.2 u)
                  (codeg_card_upper hd_big vw.1 vw.2 hdist)
              · rw [if_neg hdist, 𝓳            ]; positivity
          _ = ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
              rw [𝒵               , 𝒪               , 𝔞                , hcardV, nsmul_eq_mul,
                𝔃           , 𝓙           , 𝓗             , ← mul_assoc]
              have hpow : (2 : ℝ) ^ (d n) * (2 : ℝ) ^ (d n) * ((2 : ℝ) ^ (d n)) ^ (n - 2) =
                  ((2 : ℝ) ^ (d n)) ^ n := by
                calc (2 : ℝ) ^ (d n) * (2 : ℝ) ^ (d n) * ((2 : ℝ) ^ (d n)) ^ (n - 2)
                    = ((2 : ℝ) ^ (d n)) ^ 2 * ((2 : ℝ) ^ (d n)) ^ (n - 2) := by ring
                  _ = ((2 : ℝ) ^ (d n)) ^ (2 + (n - 2)) := (pow_add _ _ _).symm
                  _ = ((2 : ℝ) ^ (d n)) ^ n := by congr 1; omega
              rw [hpow]
      have hcard_le : ((𝒞.filter           Q_codeg).card : ℝ) ≤
          ∑ p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2), ((B p.1 p.2).card : ℝ) := by
        exact_mod_cast le_trans (𝒳                   hsub) 𝓨                     
      calc ((𝒞.filter           Q_codeg).card : ℝ)
          ≤ ∑ p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2),
              ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) :=
            le_trans hcard_le (𝒷                 fun p hp => hB_le p.1 p.2 (𝒜.mp                 hp).2)
        _ ≤ ∑ _p : Fin n × Fin n,
              ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) :=
            𝓂                                fun _ => by positivity
        _ = (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
            simp [𝒵               , sq]; ring
    -- Combine coupling + three union bounds.
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (d n)) ^ n := by positivity
    have hbad_le : ((samples.filter P_bad).card : ℝ) / (samples.card : ℝ) ≤
        4 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))) +
        2 * ((n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
        2 * ((n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ))) := by
      have hsum_Q : ((𝒞.filter           Q_all).card : ℝ) ≤
          ((2 : ℝ) ^ (d n)) ^ n *
            (2 * (n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) +
             (n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) +
             (n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ))) := by
        linarith
      calc ((samples.filter P_bad).card : ℝ) / (samples.card : ℝ)
          ≤ 2 * ((𝒞.filter           Q_all).card : ℝ) / (𝒦            (Vertex (d n)) : ℝ) ^ n := hcoup
        _ ≤ 2 * (((2 : ℝ) ^ (d n)) ^ n *
              (2 * (n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)) +
               (n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) +
               (n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)))) / ((2 : ℝ) ^ (d n)) ^ n := by
            rw [hcardV, 𝓙           , 𝓗             ]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Q (by norm_num))
              (le_of_lt hpow_pos)
        _ = 4 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))) +
            2 * ((n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
            2 * ((n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ))) := by
            field_simp [ne_of_gt hpow_pos]; ring
    linarith
  -- Show the lower bound tends to `1` and the upper bound is `1`.
  have hlim1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (growsFasterThanLog_exp_tail_tendsto_zero hd (c := 2 * ε0 ^ 2) (by positivity)).const_mul 4
  have hlim2 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ)))) atTop (𝓝 0) := by
    have hbase := (poly_mul_exp_neg_tendsto_zero (c := 4 / 100000) (by norm_num)).const_mul
      (2 * 𝒥        (4 / 100000))
    have hzero : 2 * 𝒥        (4 / 100000) * 0 = 0 := mul_zero _
    rw [hzero] at hbase
    refine hbase.congr' ?_
    filter_upwards [𝒲                          1] with n hn
    rw [𝓐            hn, 𝓶           ]
    have : 𝒥        (4 / 100000 : ℝ) * 𝒥        (-(4 / 100000 : ℝ) * (n : ℝ)) =
        𝒥        (-(4 / 100000 : ℝ) * ((n : ℝ) - 1)) := by
      rw [← 𝓌           ]; congr 1; ring
    have hmul : 2 * 𝒥        (4 / 100000) * ((n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n : ℝ))) =
        2 * ((n : ℝ) ^ 2 * (𝒥        (4 / 100000) * 𝒥        (-(4 / 100000 : ℝ) * (n : ℝ)))) := by ring
    rw [hmul, this]
  have hlim3 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ)))) atTop (𝓝 0) := by
    have hbase := (poly_mul_exp_neg_tendsto_zero (c := 2 / 100000) (by norm_num)).const_mul
      (2 * 𝒥        (4 / 100000))
    have hzero : 2 * 𝒥        (4 / 100000) * 0 = 0 := mul_zero _
    rw [hzero] at hbase
    refine hbase.congr' ?_
    filter_upwards [𝒲                          2] with n hn
    rw [𝓐            hn, 𝓗             ]
    have : 𝒥        (4 / 100000 : ℝ) * 𝒥        (-(2 / 100000 : ℝ) * (n : ℝ)) =
        𝒥        (-(2 / 100000 : ℝ) * ((n : ℝ) - 2)) := by
      rw [← 𝓌           ]; congr 1; ring
    have hmul : 2 * 𝒥        (4 / 100000) * ((n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n : ℝ))) =
        2 * ((n : ℝ) ^ 2 * (𝒥        (4 / 100000) * 𝒥        (-(2 / 100000 : ℝ) * (n : ℝ)))) := by ring
    rw [hmul, this]
  have hlim_lb : Tendsto (fun n : ℕ =>
      1 - (4 * ((n : ℝ) ^ 2 * 𝒥        (-2 * ε0 ^ 2 * (d n : ℝ))) +
           2 * ((n : ℝ) ^ 2 * 𝒥        (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
           2 * ((n : ℝ) ^ 2 * 𝒥        (-(2 / 100000 : ℝ) * (n - 2 : ℕ))))) atTop (𝓝 1) := by
    have hsum := (hlim1.add hlim2).add hlim3
    simpa using tendsto_const_nhds.sub hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lb tendsto_const_nhds hbound
    (𝓁                           fun n => pathProbability_le_one 1 (1 / 2) (d n) n (n ^ C))

lemma pathProbability_mono_beta {α β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (d n t : ℕ) :
    pathProbability α β₁ d n t ≤ pathProbability α β₂ d n t := by
  classical
  unfold pathProbability
  refine div_le_div_of_nonneg_right ?_ (𝓊               _)
  have hsub : ((𝒞           : Finset (Vertex d)).powersetCard n).filter (fun s => t ≤ pathCount α β₁ s) ⊆
      ((𝒞           : Finset (Vertex d)).powersetCard n).filter (fun s => t ≤ pathCount α β₂ s) := by
    intro s hs
    rcases 𝒜.mp                 hs with ⟨hsp, ht⟩
    refine 𝒜.mpr                 ⟨hsp, le_trans ht ?_⟩
    unfold pathCount
    have hori : 𝔉        {p : Fin s.card ≃ ↥s // pathOrdering α β₁ s p} ≤
        𝔉        {p : Fin s.card ≃ ↥s // pathOrdering α β₂ s p} := by
      have hinj : 𝒸                  (fun (q : {p : Fin s.card ≃ ↥s // pathOrdering α β₁ s p}) =>
          (⟨q.val, fun i hi => ⟨(q.property i hi).1,
            lt_of_lt_of_le (q.property i hi).2 (mul_le_mul_of_nonneg_right hβ (by positivity))⟩⟩ :
            {p : Fin s.card ≃ ↥s // pathOrdering α β₂ s p})) := by
        intro q₁ q₂ h; exact Subtype.ext (congrArg (fun x => x.val) h)
      exact Nat.card_le_card_of_injective _ hinj
    split_ifs
    · exact hori
    · exact Nat.div_le_div_right hori
  exact_mod_cast 𝒳                   hsub

lemma pathProbability_anti_t {α β : ℝ} {d n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    pathProbability α β d n t₂ ≤ pathProbability α β d n t₁ := by
  classical
  unfold pathProbability
  refine div_le_div_of_nonneg_right ?_ (𝓊               _)
  exact_mod_cast 𝒳                   fun s hs =>
    𝒜.mpr                 ⟨(𝒜.mp                 hs).1, le_trans ht (𝒜.mp                 hs).2⟩

lemma solution_main :
    ∀ (d : ℕ → ℕ), growsFasterThanLog d →
    ∀ β ∈ Set.Ioc (0 : ℝ) 1,
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        let q : ℝ := if α = 1 ∧ 1 / 2 ≤ β then 1 else 0
        Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 q) ∧
        ∀ C : ℕ, 0 < C →
          Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 q)) ∧
      ¬hasInteriorThreshold d β := by
  intro d hd β hβ
  have hmain_alpha : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      let q : ℝ := if α = 1 ∧ 1 / 2 ≤ β then 1 else 0
      Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 q) ∧
      ∀ C : ℕ, 0 < C →
        Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 q) := by
    intro α hα
    by_cases hcrit : α = 1 ∧ 1 / 2 ≤ β
    · simp only [if_pos hcrit]
      rcases hcrit with ⟨rfl, hβge⟩
      have hC : ∀ C : ℕ, 0 < C →
          Tendsto (fun n ↦ pathProbability 1 β (d n) n (n ^ C)) atTop (𝓝 1) := by
        intro C hCpos
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (pathProbability_one_half_tendsto_one hd C hCpos) tendsto_const_nhds
          (𝓁                           fun n => pathProbability_mono_beta hβge (d n) n (n ^ C))
          (𝓁                           fun n => pathProbability_le_one 1 β (d n) n (n ^ C))
      refine ⟨?_, hC⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hC 1 one_pos) tendsto_const_nhds ?_
        (𝓁                           fun n => pathProbability_le_one 1 β (d n) n 1)
      filter_upwards [𝒲                          1] with n hn
      exact pathProbability_anti_t (by simpa using hn)
    · simp only [if_neg hcrit]
      have h1 := pathProbability_tendsto_zero_of_sparse hd hα hβ hcrit
      refine ⟨h1, fun C hCpos => ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (𝓁                           fun n => by unfold pathProbability; positivity) ?_
      filter_upwards [𝒲                          1] with n hn
      exact pathProbability_anti_t (Nat.one_le_pow C n hn)
  refine ⟨hmain_alpha, ?_⟩
  rintro ⟨a, ⟨ha0, ha1⟩, _, hright⟩
  let α0 : ℝ := (a + 1) / 2
  have hα0_Ioc : α0 ∈ Set.Ioc a 1 := ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
  have hα0_01 : α0 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
  have hlim1 : Tendsto (fun n ↦ pathProbability α0 β (d n) n 1) atTop (𝓝 1) := hright α0 hα0_Ioc
  have hnot1 : ¬(α0 = 1 ∧ 1 / 2 ≤ β) := fun ⟨h, _⟩ => by dsimp [α0] at h; linarith
  have hlim0 : Tendsto (fun n ↦ pathProbability α0 β (d n) n 1) atTop (𝓝 0) :=
    pathProbability_tendsto_zero_of_sparse hd hα0_01 hβ hnot1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

end OMA.P_mo_338603

theorem OMA.solution : type_of% @OMA.S_mo_338603.main :=
  OMA.P_mo_338603.solution_main

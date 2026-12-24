import OMAReductions.R_wpc_entropy_influence_conjecture_R4
open Bool renaming false_eq_true → 𝔑
open Finset renaming sum_congr → 𝒜,sum_nonneg → 𝒞,range → 𝒢,univ → 𝒦,mem_filter → 𝒩,sum_le_sum → 𝒰,mul_sum → 𝒳,mem_sdiff → 𝒴,mem_univ → 𝒵,sum_div → 𝒷,mem_inter → 𝒹,mem_powersetCard → 𝒻,mem_range → 𝒽,sum_singleton → 𝒿,mem_singleton → 𝓀,sum_le_sum_of_subset_of_nonneg → 𝓁,Icc → 𝓂,mem_powerset → 𝓃,sum_filter → 𝓅,sum_mul → 𝓆,sum_comm → 𝓇,sum_const → 𝓉,mem_product → 𝓊,prod_congr → 𝓋,ne_of_mem_erase → 𝓌,sum_le_univ_sum_of_nonneg → 𝓍,mem_image → 𝓎,mem_map → 𝓐,mem_biUnion → 𝓑,mem_singleton_self → 𝓓,sum_image → 𝓔,sum_neg_distrib → 𝓖,card_pos → 𝓗,card_map → 𝓘,mem_Icc → 𝓛,card_le_card → 𝓠,card_eq_one → 𝓢,sum_insert → 𝓨,mem_insert → 𝓩,sum_eq_zero_iff_of_nonneg → 𝓪,card_union_of_disjoint → 𝓬,card_insert_of_notMem → 𝓮,singleton_injective → 𝓯,eq_empty_of_isEmpty → 𝓰,card_erase_of_mem → 𝓵,sum_sub_distrib → 𝓷,sum_add_distrib → 𝓸,card_biUnion_le → 𝓹,mul_prod_erase → 𝓻,add_sum_erase → 𝓽,mem_preimage → 𝓿,insert_erase → 𝔀,induction_on → 𝔁,erase_insert → 𝔂,sum_eq_zero → 𝔄,prod_insert → 𝔅,prod_eq_one → 𝔇,sum_attach → 𝔍,prod_const → 𝔎,mem_erase → 𝔏,card_univ → 𝔐,prod_map → 𝔓,univ_inter → 𝔞,union_sdiff_of_subset → 𝔟,sum_union_inter → 𝔡,sum_product → 𝔢,sum_map → 𝔣,sum_ite_mem → 𝔤,sum_fiberwise_of_maps_to → 𝔥,sum_biUnion → 𝔦,subset_univ → 𝔧,subset_biUnion_of_mem → 𝔨,sdiff_union_of_subset → 𝔩,sdiff_subset → 𝔪,prod_mul_distrib → 𝔫,prod_const_one → 𝔬,prod_add → 𝔭,nonempty_iff_ne_empty → 𝔮,mem_of_mem_erase → 𝔯,mem_insert_self → 𝔰,map_injective → 𝔱,map → 𝔲,inter_subset_right → 𝔳,inter_subset_left → 𝔴,inter_eq_left → 𝔵,insert_subset → 𝔶,insert_eq_of_mem → 𝔷,image_insert → 𝔸,ext → 𝔹,exists_min_image → 𝔾,exists_max_image → 𝕀,erase_subset → 𝕁,disjoint_left → 𝕂,card_singleton → 𝕃,card_sdiff → 𝕄,card_powersetCard → 𝕆,card_le_univ → 𝕊,card_image_le → 𝕌,card → 𝕍,biUnion_insert → 𝕎,abs_sum_le_sum_abs → 𝕏,abs_prod → 𝕐
open Finset.Subset renaming trans → 𝓱
open Fintype renaming sum_prod_type → 𝓙,equivFinOfCardEq → 𝓲,sum_equiv → 𝔃,sum_bool → 𝔉,card_fin → 𝔊,card_fun → 𝔛,card_bool → 𝔜
open Function renaming update → 𝒥,update_of_ne → 𝒲,update_self → 𝓶
open Nat renaming cast_nonneg → 𝓚,factorial → 𝓺,cast_one → 𝓾,pow_le_pow_right → 𝔈,cast_sub → 𝔚
open Real renaming rpow_natCast → 𝒪,rpow_nonneg → 𝒬,rpow_mul → 𝒯,sqrt → 𝒱,rpow_le_rpow → 𝒶,log → 𝒸,logb → 𝒾,zero_rpow → 𝓈,mul_rpow → 𝓏,exp → 𝓒,rpow_pos_of_pos → 𝓜,rpow_one → 𝓣,rpow_add → 𝓥,one_rpow → 𝓦,div_rpow → 𝓧,rpow_le_rpow_of_exponent_le → 𝓫,exp_nat_mul → 𝓭,rpow_add' → 𝓳,log_le_sub_one_of_pos → 𝓴,exp_log → 𝓼,sqrt_eq_rpow → 𝔒,rpow_two → 𝔖,sq_sqrt → 𝔗,log_pow → 𝔘,log_pos → 𝔙,sqrt_pos → 𝕒,rpow_zero → 𝕓,rpow_neg → 𝕔,rpow_le_rpow_of_exponent_ge → 𝕕,pow_div_factorial_le_exp → 𝕖,mul_self_sqrt → 𝕗,logb_pow → 𝕘,log_two_gt_d9 → 𝕙,log_mul → 𝕚,log_inv → 𝕛,geom_mean_le_arith_mean2_weighted → 𝕜,exp_one_lt_d9 → 𝕝,exp_lt_exp → 𝕞,add_one_le_exp → 𝕟


/-!
# Unconditional Super-Quadratic Surprisal Tail FEI & Level-k L_{2 - 1/k} (step H1 of FEI R4)

We prove `OMA.R_wpc_entropy_influence_conjecture_R4.H1` unconditionally (zero integrals, zero
measure theory, zero DFKO theorem):
```
∑_{S ≠ ∅} f̂(S)² · max(0, log₂(1 / f̂(S)²) - 6 |S|²) ≤ C₁ · I(f).
```
Along the way we also establish:
1. Full **Bonami `(6, 2)` hypercontractivity** on the Boolean cube (`avg ((T_{1/√5} g)⁶) ≤ (avg g²)³`),
   proved by elementary polynomial induction (`60 a² b⁴ + 124 b⁶ ≥ 0` + finite-sum `L³` Minkowski).
2. **4-line Pure `(6, 2)` Decoupled Level-`k` Energy Lemma**: for every partition `[n] = I ⊔ J`,
   `∑_{j ∈ J} ∑_{T ⊆ I, |T| = k - 1} f̂(insert j T)² ≤ 5^{k - 1} · (∑_{j ∈ J} I_j(f)²)^{2/3}`.
3. **Single-Exponential Level-`k` `L_{2 - 1/k}` Spectral Norm Bound** (for all `k ≥ 1`, via single-sum
   dyadic pooling `U_b = ⋃_{a ≤ b} B_a` and weighted subset averaging over `J ⊆ B_b`):
   `∑_{|S| = k} |f̂(S)|^{2 - 1/k} ≤ 2 k · 5^k · I(f)`,
   yielding **unconditional Level-2 `L_{3/2}` and Level-2 FEI** (`H₂(f̂²) ≤ C · I(f)`) as an
   immediate corollary (`k = 2`).
4. **Geometric-Series Tail Closure**: on `f̂(S)² < 2^{-6 k²}` (`|S| = k ≥ 1`),
   `|f̂(S)|^{1/k} · log₂(1 / f̂(S)²) ≤ 10 k² · 8^{-k}`, so summing over `k = 1, ..., n` yields
   `≤ 20 · (∑_{k=1}^n k³ (5/8)^k) · I(f) ≤ 77760 · I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR4H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R4

/-! ### Part 1: Elementary Finite-Sum Hölder and Real-Valued Cube Fourier Analysis -/

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using 𝔁                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝕎                    , 𝓨                 ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have := 𝔡                      (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := 𝒞                 fun b _ => hf b
      linarith
    linarith

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using 𝔁                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝔸                  , 𝓨                 ha]
    by_cases hmem : g a ∈ s.image g
    · rw [𝔷                       hmem]
      linarith [hf (g a)]
    · rw [𝓨                 hmem]
      linarith

/-- Weighted finite-sum Hölder inequality:
`∑_{x ∈ s} u(x)^α v(x)^β ≤ (∑ u)^α (∑ v)^β` for `α, β > 0`, `α + β = 1`. -/
lemma sum_rpow_mul_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hv : ∀ x ∈ s, 0 ≤ v x)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    ∑ x ∈ s, (u x) ^ α * (v x) ^ β ≤ (∑ x ∈ s, u x) ^ α * (∑ x ∈ s, v x) ^ β := by
  set U := ∑ x ∈ s, u x
  set V := ∑ x ∈ s, v x
  have hU_nn : 0 ≤ U := 𝒞                 hu
  have hV_nn : 0 ≤ V := 𝒞                 hv
  by_cases hU0 : U = 0
  · have hall : ∀ x ∈ s, u x = 0 := (𝓪                                hu).mp hU0
    have hzero : ∑ x ∈ s, (u x) ^ α * (v x) ^ β = 0 := by
      refine 𝔄                  fun x hx => ?_
      rw [hall x hx, 𝓈              (ne_of_gt hα), zero_mul]
    rw [hzero, hU0, 𝓈              (ne_of_gt hα), zero_mul]
  · by_cases hV0 : V = 0
    · have hall : ∀ x ∈ s, v x = 0 := (𝓪                                hv).mp hV0
      have hzero : ∑ x ∈ s, (u x) ^ α * (v x) ^ β = 0 := by
        refine 𝔄                  fun x hx => ?_
        rw [hall x hx, 𝓈              (ne_of_gt hβ), mul_zero]
      rw [hzero, hV0, 𝓈              (ne_of_gt hβ), mul_zero]
    · have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU0)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have hUV_pos : 0 < U ^ α * V ^ β :=
        mul_pos (𝓜                    hU_pos α) (𝓜                    hV_pos β)
      have hstep : ∀ x ∈ s, (u x / U) ^ α * (v x / V) ^ β ≤ α * (u x / U) + β * (v x / V) := by
        intro x hx
        exact 𝕜                                      (le_of_lt hα) (le_of_lt hβ)
          (div_nonneg (hu x hx) hU_nn) (div_nonneg (hv x hx) hV_nn) hαβ
      have hsum : ∑ x ∈ s, (u x / U) ^ α * (v x / V) ^ β ≤ 1 := by
        calc ∑ x ∈ s, (u x / U) ^ α * (v x / V) ^ β
            ≤ ∑ x ∈ s, (α * (u x / U) + β * (v x / V)) := 𝒰                 hstep
          _ = α * (∑ x ∈ s, u x / U) + β * (∑ x ∈ s, v x / V) := by
            rw [𝓸                     , ← 𝒳             , ← 𝒳             ]
          _ = α * (U / U) + β * (V / V) := by
            rw [← 𝒷             , ← 𝒷             ]
          _ = 1 := by
            rw [div_self (ne_of_gt hU_pos), div_self (ne_of_gt hV_pos), mul_one, mul_one, hαβ]
      have hlhs : ∑ x ∈ s, (u x / U) ^ α * (v x / V) ^ β =
          (∑ x ∈ s, (u x) ^ α * (v x) ^ β) / (U ^ α * V ^ β) := by
        rw [𝒷             ]
        refine 𝒜                rfl fun x hx => ?_
        rw [𝓧             (hu x hx) hU_nn, 𝓧             (hv x hx) hV_nn, div_mul_div_comm]
      rw [hlhs, div_le_one hUV_pos] at hsum
      exact hsum

/-- Uniform average over the `m`-dimensional Boolean cube. -/
noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

/-- Walsh character indexed by `T ⊆ Fin m`. -/
noncomputable def chi {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ j ∈ T, sgn (x j)

/-- Fourier coefficient of a real-valued function on `Fin m → Bool`. -/
noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi T x)

/-- Noise operator `T_ρ` on real-valued functions. -/
noncomputable def noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ T : Finset (Fin m), ρ ^ T.card * fhat g T * chi T x

lemma avg_add {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg
  rw [𝓸                     , add_div]

lemma avg_const_mul {m : ℕ} (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← 𝒳             , mul_div_assoc]

lemma avg_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (𝒞                 fun x _ => hg x) (by positivity)

lemma avg_mono {m : ℕ} {g₁ g₂ : (Fin m → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ :=
  div_le_div_of_nonneg_right (𝒰                 fun x _ => h x) (by positivity)

lemma abs_avg_le {m : ℕ} (g : (Fin m → Bool) → ℝ) : |avg g| ≤ avg (fun x => |g x|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact div_le_div_of_nonneg_right (𝕏                         _ _) (by positivity)

lemma avg_const {m : ℕ} (c : ℝ) : avg (m := m) (fun _ => c) = c := by
  unfold avg
  rw [𝓉               , 𝔐               , 𝔛               , 𝔜                , 𝔊               ,
    nsmul_eq_mul]
  push_cast
  have h2 : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [h2]

/-- Weighted Hölder inequality for `avg`. -/
lemma avg_rpow_mul_le {m : ℕ} (u v : (Fin m → Bool) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    avg (fun x => (u x) ^ α * (v x) ^ β) ≤ (avg u) ^ α * (avg v) ^ β := by
  unfold avg
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsum := sum_rpow_mul_le 𝒦           u v (fun x _ => hu x) (fun x _ => hv x) hα hβ hαβ
  rw [𝓧             (𝒞                 fun x _ => hu x) h2m.le,
    𝓧             (𝒞                 fun x _ => hv x) h2m.le, div_mul_div_comm,
    ← 𝓥             h2m, hαβ, 𝓣            ]
  exact div_le_div_of_nonneg_right hsum h2m.le

lemma chi_sq {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) :
    chi T x * chi T x = 1 := by
  unfold chi
  rw [← 𝔫                      ]
  exact 𝔇                  fun j _ => sgn_sq (x j)

lemma chi_update_not {m : ℕ} (T : Finset (Fin m)) (k : Fin m) (x : Fin m → Bool) :
    chi T (𝒥               x k (!x k)) = if k ∈ T then -chi T x else chi T x := by
  unfold chi
  split_ifs with hk
  · rw [← 𝓻                     _ _ hk, ← 𝓻                     _ _ hk,
      𝓶                   , sgn_not]
    have hrest : ∏ j ∈ T.erase k, sgn (𝒥               x k (!x k) j) =
        ∏ j ∈ T.erase k, sgn (x j) :=
      𝓋                 rfl fun j hj => by rw [𝒲                     (𝓌                      hj)]
    rw [hrest]; ring
  · refine 𝓋                 rfl fun j hj => ?_
    have hne : j ≠ k := fun h => hk (h ▸ hj)
    rw [𝒲                     hne]

lemma avg_chi_mul {m : ℕ} (S T : Finset (Fin m)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  split_ifs with hST
  · subst hST
    simp_rw [chi_sq]
    exact avg_const 1
  · have hex : ∃ k : Fin m, (k ∈ S ∧ k ∉ T) ∨ (k ∈ T ∧ k ∉ S) := by
      by_contra h
      push Not at h
      exact hST (𝔹          fun k => ⟨(h k).1, (h k).2⟩)
    obtain ⟨k, hk⟩ := hex
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x => 𝒥               x k (!x k)
        invFun := fun x => 𝒥               x k (!x k)
        left_inv := fun x => by
          ext j; by_cases hj : j = k
          · subst hj; simp
          · simp [𝒲                     hj]
        right_inv := fun x => by
          ext j; by_cases hj : j = k
          · subst hj; simp
          · simp [𝒲                     hj] }
    have hneg : ∀ x : Fin m → Bool,
        chi S (flip x) * chi T (flip x) = -(chi S x * chi T x) := by
      intro x
      change chi S (𝒥               x k (!x k)) * chi T (𝒥               x k (!x k)) = _
      rw [chi_update_not, chi_update_not]
      rcases hk with ⟨hkS, hkT⟩ | ⟨hkT, hkS⟩ <;> simp [hkS, hkT]
    have hsum : ∑ x : Fin m → Bool, chi S x * chi T x =
        ∑ x : Fin m → Bool, -(chi S x * chi T x) := by
      rw [← Equiv.sum_comp flip (fun x => chi S x * chi T x)]
      exact 𝒜                rfl fun x _ => hneg x
    rw [𝓖                     ] at hsum
    have hzero : ∑ x : Fin m → Bool, chi S x * chi T x = 0 := by linarith
    unfold avg
    rw [hzero, zero_div]

private lemma sum_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
    (∑ y : Fin m → Bool, F (Fin.insertNth 0 false y)) +
    (∑ y : Fin m → Bool, F (Fin.insertNth 0 true y)) := by
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth 0 p.1 p.2
      invFun := fun x => (x 0, Fin.removeNth 0 x)
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp
      right_inv := fun x => by
        simp }
  rw [← Equiv.sum_comp e, 𝓙                    ]
  simp [e, 𝔉               , add_comm]

private lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
             avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth0, pow_succ]
  ring

private lemma not_mem_map_succAbove0 {m : ℕ} (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ T.map (Fin.succAboveEmb 0) := by
  simp [Fin.succAbove_ne]

private lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi
  rw [𝔓              ]
  refine 𝓋                 rfl fun j _ => ?_
  simp

private lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi
  rw [𝔅                  (not_mem_map_succAbove0 T), Fin.insertNth_apply_same]
  congr 1
  exact chi_map0 T b y

private lemma sum_finset_split0 {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
    (∑ T : Finset (Fin m), F (T.map (Fin.succAboveEmb 0))) +
    (∑ T : Finset (Fin m), F (insert 0 (T.map (Fin.succAboveEmb 0)))) := by
  let e : (Bool × Finset (Fin m)) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.1 then insert 0 (p.2.map (Fin.succAboveEmb 0))
        else p.2.map (Fin.succAboveEmb 0)
      invFun := fun S =>
        (decide ((0 : Fin (m + 1)) ∈ S),
         S.preimage (Fin.succAboveEmb 0) (Fin.succAboveEmb 0).injective.injOn)
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · simp only [𝔑                 , ↓reduceIte, Prod.mk.injEq]
          refine ⟨by simp [not_mem_map_succAbove0], ?_⟩
          ext j
          simp
        · simp only [↓reduceIte, Prod.mk.injEq]
          refine ⟨by simp, ?_⟩
          ext j
          simp [Fin.succAbove_ne]
      right_inv := fun S => by
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · simp only [h0, decide_true, ↓reduceIte]
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [h0]
          · simp [Fin.succAbove_ne]
        · simp only [h0, decide_false, 𝔑                 , ↓reduceIte]
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [h0, Fin.succAbove_ne]
          · simp }
  rw [← Equiv.sum_comp e, 𝓙                    ]
  simp [e, 𝔉               , add_comm]

private lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      fhat (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_map0]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, 𝒷             ]
  congr 1
  refine 𝒜                rfl fun y _ => by ring

private lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      fhat (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_insert_map0]
  have h0 : sgn false = 1 := rfl
  have h1 : sgn true = -1 := rfl
  simp_rw [h0, h1]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, 𝒷             ]
  congr 1
  refine 𝒜                rfl fun y _ => by ring

lemma noise_insertNth0 {m : ℕ} (ρ : ℝ) (g : (Fin (m + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin m → Bool) :
    noise ρ g (Fin.insertNth 0 b y) =
      noise ρ (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) y +
      ρ * sgn b *
        noise ρ (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) y := by
  unfold noise
  rw [sum_finset_split0, 𝒳             ]
  congr 1
  · refine 𝒜                rfl fun T _ => by
      rw [𝓘              , fhat_map0, chi_map0]
  · refine 𝒜                rfl fun T _ => by
      rw [𝓮                            (not_mem_map_succAbove0 T), 𝓘              ,
        fhat_insert_map0, chi_insert_map0, pow_succ]
      ring

lemma parseval_real : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    avg (fun x => g x ^ 2) = ∑ T : Finset (Fin m), fhat g T ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro g
    have huniv : (𝒦           : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [𝒵              , 𝓀                   , true_iff]
      exact 𝓰                          T
    have hfun : (𝒦           : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [𝒵              , 𝓀                   , true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [huniv, 𝒿                   ]
    unfold fhat avg chi
    rw [hfun, 𝒿                   , 𝒿                   ]
    simp
  | succ m ih =>
    intro g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    rw [avg_insertNth0, sum_finset_split0]
    have hL : (avg (fun y => g (Fin.insertNth 0 false y) ^ 2) +
        avg (fun y => g (Fin.insertNth 0 true y) ^ 2)) / 2 =
        avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) := by
      rw [← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm, 𝒷             ]
      congr 1
      refine 𝒜                rfl fun y _ => by dsimp only [u, v]; ring
    rw [hL, ih u, ih v]
    congr 1
    · refine 𝒜                rfl fun T _ => by rw [fhat_map0]
    · refine 𝒜                rfl fun T _ => by rw [fhat_insert_map0]

lemma fhat_noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) :
    fhat (noise ρ g) S = ρ ^ S.card * fhat g S := by
  change (∑ x : Fin m → Bool, noise ρ g x * chi S x) / (2 : ℝ) ^ m = ρ ^ S.card * fhat g S
  unfold noise
  simp_rw [𝓆             ]
  rw [𝓇              , 𝒷             ]
  have hterm : ∀ T : Finset (Fin m),
      (∑ x : Fin m → Bool, ρ ^ T.card * fhat g T * chi T x * chi S x) / (2 : ℝ) ^ m =
      if T = S then ρ ^ T.card * fhat g T else 0 := by
    intro T
    have hfactor : ∑ x : Fin m → Bool, ρ ^ T.card * fhat g T * chi T x * chi S x =
        (ρ ^ T.card * fhat g T) * ∑ x : Fin m → Bool, chi T x * chi S x := by
      rw [𝒳             ]
      refine 𝒜                rfl fun x _ => by ring
    rw [hfactor, mul_div_assoc]
    change (ρ ^ T.card * fhat g T) * avg (fun x => chi T x * chi S x) = _
    rw [avg_chi_mul T S]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

lemma fhat_linear_comb {m : ℕ} (c : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    fhat (fun x => ∑ T : Finset (Fin m), c T * chi T x) S = c S := by
  change (∑ x : Fin m → Bool, (∑ T : Finset (Fin m), c T * chi T x) * chi S x) / (2 : ℝ) ^ m = c S
  simp_rw [𝓆             ]
  rw [𝓇              , 𝒷             ]
  have hterm : ∀ T : Finset (Fin m),
      (∑ x : Fin m → Bool, c T * chi T x * chi S x) / (2 : ℝ) ^ m = if T = S then c T else 0 := by
    intro T
    have hfac : ∑ x : Fin m → Bool, c T * chi T x * chi S x =
        c T * ∑ x : Fin m → Bool, chi T x * chi S x := by
      rw [𝒳             ]
      refine 𝒜                rfl fun x _ => by ring
    rw [hfac, mul_div_assoc]
    change c T * avg (fun x => chi T x * chi S x) = _
    rw [avg_chi_mul T S]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

lemma avg_linear_comb_mul {m : ℕ} (c : Finset (Fin m) → ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      ∑ T : Finset (Fin m), c T * fhat g T := by
  unfold avg
  simp_rw [𝓆             ]
  rw [𝓇              , 𝒷             ]
  refine 𝒜                rfl fun T _ => ?_
  have hfac : ∑ x : Fin m → Bool, c T * chi T x * g x = c T * ∑ x : Fin m → Bool, g x * chi T x := by
    rw [𝒳             ]
    refine 𝒜                rfl fun x _ => by ring
  rw [hfac, mul_div_assoc]
  rfl

/-! ### Part 2: Bonami `(6, 2)` Hypercontractivity -/

/-- Elementary `L³` Minkowski inequality on `avg`. -/
lemma avg_add_cube_le {m : ℕ} (u v : (Fin m → Bool) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    avg (fun x => (u x + v x) ^ 3) ≤
      ((avg (fun x => u x ^ 3)) ^ (1 / 3 : ℝ) + (avg (fun x => v x ^ 3)) ^ (1 / 3 : ℝ)) ^ 3 := by
  set A := avg (fun x => u x ^ 3)
  set B := avg (fun x => v x ^ 3)
  have hA_nn : 0 ≤ A := avg_nonneg fun x => pow_nonneg (hu x) 3
  have hB_nn : 0 ≤ B := avg_nonneg fun x => pow_nonneg (hv x) 3
  have h1 : avg (fun x => u x ^ 2 * v x) ≤ A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by
    have hrew : (fun x => u x ^ 2 * v x) =
        fun x => (u x ^ 3) ^ (2 / 3 : ℝ) * (v x ^ 3) ^ (1 / 3 : ℝ) := by
      funext x
      have hu3 : (u x ^ 3) ^ (2 / 3 : ℝ) = u x ^ 2 := by
        rw [← 𝒪                 (u x) 3, ← 𝒯             (hu x)]
        norm_num
      have hv3 : (v x ^ 3) ^ (1 / 3 : ℝ) = v x := by
        rw [← 𝒪                 (v x) 3, ← 𝒯             (hv x)]
        norm_num
      rw [hu3, hv3]
    rw [hrew]
    exact avg_rpow_mul_le _ _ (fun x => pow_nonneg (hu x) 3) (fun x => pow_nonneg (hv x) 3)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : avg (fun x => u x * v x ^ 2) ≤ A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
    have hrew : (fun x => u x * v x ^ 2) =
        fun x => (u x ^ 3) ^ (1 / 3 : ℝ) * (v x ^ 3) ^ (2 / 3 : ℝ) := by
      funext x
      have hu3 : (u x ^ 3) ^ (1 / 3 : ℝ) = u x := by
        rw [← 𝒪                 (u x) 3, ← 𝒯             (hu x)]
        norm_num
      have hv3 : (v x ^ 3) ^ (2 / 3 : ℝ) = v x ^ 2 := by
        rw [← 𝒪                 (v x) 3, ← 𝒯             (hv x)]
        norm_num
      rw [hu3, hv3]
    rw [hrew]
    exact avg_rpow_mul_le _ _ (fun x => pow_nonneg (hu x) 3) (fun x => pow_nonneg (hv x) 3)
      (by norm_num) (by norm_num) (by norm_num)
  have hexp : avg (fun x => (u x + v x) ^ 3) =
      A + 3 * avg (fun x => u x ^ 2 * v x) + 3 * avg (fun x => u x * v x ^ 2) + B := by
    have hpt : (fun x => (u x + v x) ^ 3) =
        fun x => u x ^ 3 + 3 * (u x ^ 2 * v x) + 3 * (u x * v x ^ 2) + v x ^ 3 := by
      funext x; ring
    rw [hpt, avg_add, avg_add, avg_add, avg_const_mul, avg_const_mul]
  have hA3 : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
    rw [← 𝒪                , ← 𝒯             hA_nn]; norm_num
  have hB3 : (B ^ (1 / 3 : ℝ)) ^ 3 = B := by
    rw [← 𝒪                , ← 𝒯             hB_nn]; norm_num
  have hA2 : (A ^ (1 / 3 : ℝ)) ^ 2 = A ^ (2 / 3 : ℝ) := by
    rw [← 𝒪                , ← 𝒯             hA_nn]; norm_num
  have hB2 : (B ^ (1 / 3 : ℝ)) ^ 2 = B ^ (2 / 3 : ℝ) := by
    rw [← 𝒪                , ← 𝒯             hB_nn]; norm_num
  have hrhs : (A ^ (1 / 3 : ℝ) + B ^ (1 / 3 : ℝ)) ^ 3 =
      A + 3 * (A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ)) + 3 * (A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)) + B := by
    have : (A ^ (1 / 3 : ℝ) + B ^ (1 / 3 : ℝ)) ^ 3 =
        (A ^ (1 / 3 : ℝ)) ^ 3 + 3 * ((A ^ (1 / 3 : ℝ)) ^ 2 * B ^ (1 / 3 : ℝ)) +
        3 * (A ^ (1 / 3 : ℝ) * (B ^ (1 / 3 : ℝ)) ^ 2) + (B ^ (1 / 3 : ℝ)) ^ 3 := by ring
    rw [this, hA3, hB3, hA2, hB2]
  rw [hexp, hrhs]
  linarith

/-- Bonami `(6, 2)` hypercontractivity: for `ρ² = 1/5`, `E[(T_ρ g)⁶] ≤ (E[g²])³`. -/
lemma bonami_6_2 : ∀ (m : ℕ) (ρ : ℝ) (_ : ρ ^ 2 = 1 / 5) (g : (Fin m → Bool) → ℝ),
    avg (fun x => noise ρ g x ^ 6) ≤ avg (fun x => g x ^ 2) ^ 3 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ g
    have huniv : (𝒦           : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [𝒵              , 𝓀                   , true_iff]
      exact 𝓰                          T
    have hfun : (𝒦           : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [𝒵              , 𝓀                   , true_iff]
      exact Subsingleton.elim x Fin.elim0
    have hval : noise ρ g Fin.elim0 = g Fin.elim0 := by
      unfold noise fhat avg chi
      rw [huniv, 𝒿                   , hfun, 𝒿                   ]
      simp
    unfold avg
    rw [hfun, 𝒿                   , 𝒿                   , hval]
    simp
    ring_nf
    exact le_rfl
  | succ m ih =>
    intro ρ hρ g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    let A : (Fin m → Bool) → ℝ := noise ρ u
    let B : (Fin m → Bool) → ℝ := noise ρ v
    have hL : avg (fun x => noise ρ g x ^ 6) =
        avg (fun y => ((A y + ρ * B y) ^ 6 + (A y - ρ * B y) ^ 6) / 2) := by
      rw [avg_insertNth0]
      have h0 : ∀ y, noise ρ g (Fin.insertNth 0 false y) = A y + ρ * B y := by
        intro y
        rw [noise_insertNth0]
        change A y + ρ * 1 * B y = A y + ρ * B y
        ring
      have h1 : ∀ y, noise ρ g (Fin.insertNth 0 true y) = A y - ρ * B y := by
        intro y
        rw [noise_insertNth0]
        change A y + ρ * (-1) * B y = A y - ρ * B y
        ring
      simp_rw [h0, h1]
      rw [← avg_add]
      unfold avg
      rw [div_right_comm, 𝒷             ]
    have hpt : ∀ y, ((A y + ρ * B y) ^ 6 + (A y - ρ * B y) ^ 6) / 2 ≤
        (A y ^ 2 + B y ^ 2) ^ 3 := by
      intro y
      have hρ4 : ρ ^ 4 = 1 / 25 := by nlinarith [hρ]
      have hρ6 : ρ ^ 6 = 1 / 125 := by
        have : ρ ^ 6 = ρ ^ 4 * ρ ^ 2 := by ring
        rw [this, hρ4, hρ]; norm_num
      have hexp : ((A y + ρ * B y) ^ 6 + (A y - ρ * B y) ^ 6) / 2 =
          A y ^ 6 + 15 * ρ ^ 2 * A y ^ 4 * B y ^ 2 +
          15 * ρ ^ 4 * A y ^ 2 * B y ^ 4 + ρ ^ 6 * B y ^ 6 := by ring
      rw [hexp, hρ, hρ4, hρ6]
      have hdiff : (A y ^ 2 + B y ^ 2) ^ 3 -
          (A y ^ 6 + 15 * (1 / 5) * A y ^ 4 * B y ^ 2 +
           15 * (1 / 25) * A y ^ 2 * B y ^ 4 + (1 / 125) * B y ^ 6) =
          (12 / 5) * (A y * B y ^ 2) ^ 2 + (124 / 125) * (B y ^ 3) ^ 2 := by ring
      nlinarith [sq_nonneg (A y * B y ^ 2), sq_nonneg (B y ^ 3)]
    have hstep1 : avg (fun x => noise ρ g x ^ 6) ≤ avg (fun y => (A y ^ 2 + B y ^ 2) ^ 3) := by
      rw [hL]
      exact avg_mono hpt
    have hmink := avg_add_cube_le (fun y => A y ^ 2) (fun y => B y ^ 2)
      (fun y => sq_nonneg _) (fun y => sq_nonneg _)
    have hA6 : (fun y => (A y ^ 2) ^ 3) = fun y => A y ^ 6 := by funext y; ring
    have hB6 : (fun y => (B y ^ 2) ^ 3) = fun y => B y ^ 6 := by funext y; ring
    rw [hA6, hB6] at hmink
    have ihA : avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ) ≤ avg (fun y => u y ^ 2) := by
      have hA := ih ρ hρ u
      have hu2 : 0 ≤ avg (fun y => u y ^ 2) := avg_nonneg fun y => sq_nonneg _
      calc avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ)
          ≤ (avg (fun y => u y ^ 2) ^ 3) ^ (1 / 3 : ℝ) :=
            𝒶                 (avg_nonneg fun y => by positivity) hA (by norm_num)
        _ = avg (fun y => u y ^ 2) := by
            rw [← 𝒪                 _ 3, ← 𝒯             hu2]; norm_num
    have ihB : avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ) ≤ avg (fun y => v y ^ 2) := by
      have hB := ih ρ hρ v
      have hv2 : 0 ≤ avg (fun y => v y ^ 2) := avg_nonneg fun y => sq_nonneg _
      calc avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ)
          ≤ (avg (fun y => v y ^ 2) ^ 3) ^ (1 / 3 : ℝ) :=
            𝒶                 (avg_nonneg fun y => by positivity) hB (by norm_num)
        _ = avg (fun y => v y ^ 2) := by
            rw [← 𝒪                 _ 3, ← 𝒯             hv2]; norm_num
    have hsum2 : avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) = avg (fun x => g x ^ 2) := by
      rw [avg_insertNth0, ← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm]
      congr 1
      rw [𝒷             ]
      refine 𝒜                rfl fun y _ => by dsimp only [u, v]; ring
    have hbase_nn : 0 ≤ avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ) + avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ) :=
      add_nonneg (𝒬                (avg_nonneg fun y => by positivity) _)
        (𝒬                (avg_nonneg fun y => by positivity) _)
    calc avg (fun x => noise ρ g x ^ 6)
        ≤ (avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ) + avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ)) ^ 3 :=
          le_trans hstep1 hmink
      _ ≤ (avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2)) ^ 3 :=
          pow_le_pow_left₀ hbase_nn (by linarith) 3
      _ = avg (fun x => g x ^ 2) ^ 3 := by rw [hsum2]

/-- Degree-`d` homogeneous `(6, 2)` hypercontractivity:
if `P(x) = ∑_{|T| = d} c(T) χ_T(x)`, then `E[P⁶] ≤ (5^d · ∑_{|T| = d} c(T)²)³`. -/
lemma bonami_6_2_homog {m : ℕ} (d : ℕ) (c : Finset (Fin m) → ℝ)
    (hc : ∀ T, T.card ≠ d → c T = 0) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 6) ≤
      ((5 : ℝ) ^ d * ∑ T : Finset (Fin m), c T ^ 2) ^ 3 := by
  let ρ : ℝ := 1 / 𝒱         5
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hρsq : ρ ^ 2 = 1 / 5 := by
    dsimp [ρ]
    rw [div_pow, one_pow, 𝔗            (by norm_num)]
  let P : (Fin m → Bool) → ℝ := fun x => ∑ T : Finset (Fin m), c T * chi T x
  let g : (Fin m → Bool) → ℝ := fun x => (𝒱         5) ^ d * P x
  have hnoise : noise ρ g = P := by
    funext x
    unfold noise
    refine 𝒜                rfl fun T _ => ?_
    have hfg : fhat g T = (𝒱         5) ^ d * c T := by
      unfold fhat
      have hmul : (fun y => g y * chi T y) = fun y => (𝒱         5) ^ d * (P y * chi T y) := by
        funext y; dsimp [g]; ring
      rw [hmul, avg_const_mul]
      change (𝒱         5) ^ d * fhat P T = _
      rw [fhat_linear_comb]
    rw [hfg]
    by_cases hTd : T.card = d
    · rw [hTd]
      have hcancel : ρ ^ d * (𝒱         5) ^ d = 1 := by
        rw [← mul_pow]
        have : ρ * 𝒱         5 = 1 := by
          dsimp [ρ]; field_simp [ne_of_gt (𝕒.mpr             (by norm_num : (0 : ℝ) < 5))]
        rw [this, one_pow]
      have : ρ ^ d * ((𝒱         5) ^ d * c T) * chi T x =
          (ρ ^ d * (𝒱         5) ^ d) * (c T * chi T x) := by ring
      rw [this, hcancel, one_mul]
    · rw [hc T hTd]; ring
  have hg2 : avg (fun x => g x ^ 2) = (5 : ℝ) ^ d * ∑ T : Finset (Fin m), c T ^ 2 := by
    have hrew : (fun x => g x ^ 2) = fun x => (5 : ℝ) ^ d * P x ^ 2 := by
      funext x
      dsimp [g]
      rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, 𝔗            (by norm_num)]
    rw [hrew, avg_const_mul, parseval_real]
    congr 1
    refine 𝒜                rfl fun T _ => by rw [fhat_linear_comb]
  have hbon := bonami_6_2 m ρ hρsq g
  rw [hnoise, hg2] at hbon
  exact hbon

/-! ### Part 3: Coordinate Influence and the 4-Line `(6, 2)` Decoupled Energy Lemma -/

/-- Coordinate influence `I_j(f) = ∑_{S ∋ j} f̂(S)²`. -/
noncomputable def infCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0

lemma infCoord_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    0 ≤ infCoord f j :=
  𝒞                 fun S _ => by split_ifs <;> positivity

lemma sum_infCoord_eq_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ j : Fin n, infCoord f j = totalInfluence f := by
  unfold infCoord totalInfluence
  rw [𝓇              ]
  refine 𝒜                rfl fun S _ => ?_
  rw [𝔤                 , 𝔞                , 𝓉               , nsmul_eq_mul]

lemma fourier_eq_fhat_sgn {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = fhat (fun x => sgn (f x)) S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier fhat avg chi
  rw [one_div_mul_eq_div]

lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_fhat_sgn]
  rw [← parseval_real]
  have h1 : (fun x : Fin n → Bool => sgn (f x) ^ 2) = fun _ => (1 : ℝ) := by
    funext x; rw [sq, sgn_sq]
  rw [h1, avg_const]

lemma infCoord_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    infCoord f j ≤ 1 := by
  calc infCoord f j
      ≤ ∑ S : Finset (Fin n), fourier f S ^ 2 :=
        𝒰                 fun S _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    _ = 1 := parseval_bool f

/-- Discrete coordinate derivative `D_j f(z) = (sgn(f(z)) - sgn(f(z ⊕ e_j))) / 2 ∈ {-1, 0, 1}`. -/
noncomputable def discDeriv {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) (z : Fin n → Bool) : ℝ :=
  (sgn (f z) - sgn (f (𝒥               z j (!z j)))) / 2

lemma abs_discDeriv_eq_sq {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) (z : Fin n → Bool) :
    |discDeriv f j z| = discDeriv f j z ^ 2 := by
  unfold discDeriv
  cases f z <;> cases f (𝒥               z j (!z j)) <;> simp [sgn] <;> norm_num

lemma avg_discDeriv_sq {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun z => discDeriv f j z ^ 2) = infCoord f j := by
  rw [parseval_real]
  unfold infCoord
  refine 𝒜                rfl fun S _ => ?_
  have hfhat : fhat (discDeriv f j) S = if j ∈ S then fourier f S else 0 := by
    unfold fhat discDeriv
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z => 𝒥               z j (!z j)
        invFun := fun z => 𝒥               z j (!z j)
        left_inv := fun z => by
          ext i; by_cases hi : i = j
          · subst hi; simp
          · simp [𝒲                     hi]
        right_inv := fun z => by
          ext i; by_cases hi : i = j
          · subst hi; simp
          · simp [𝒲                     hi] }
    have hterm : avg (fun z => sgn (f (𝒥               z j (!z j))) * chi S z) =
        if j ∈ S then -fourier f S else fourier f S := by
      unfold avg
      rw [← Equiv.sum_comp flip]
      have hrew : ∀ z : Fin n → Bool,
          sgn (f (𝒥               (flip z) j (!(flip z) j))) * chi S (flip z) =
          sgn (f z) * (if j ∈ S then -chi S z else chi S z) := by
        intro z
        have hfl : 𝒥               (flip z) j (!(flip z) j) = z := flip.left_inv z
        rw [hfl]
        change sgn (f z) * chi S (𝒥               z j (!z j)) = _
        rw [chi_update_not]
      simp_rw [hrew]
      split_ifs with hj
      · simp_rw [mul_neg, 𝓖                     , neg_div]
        rw [fourier_eq_fhat_sgn]; rfl
      · rw [fourier_eq_fhat_sgn]; rfl
    have hsplit : avg (fun z => ((sgn (f z) - sgn (f (𝒥               z j (!z j)))) / 2) * chi S z) =
        (avg (fun z => sgn (f z) * chi S z) -
         avg (fun z => sgn (f (𝒥               z j (!z j))) * chi S z)) / 2 := by
      unfold avg
      rw [← sub_div, div_right_comm, ← 𝓷                     ]
      congr 1
      rw [𝒷             ]
      refine 𝒜                rfl fun z _ => by ring
    rw [hsplit, hterm]
    have hfirst : avg (fun z => sgn (f z) * chi S z) = fourier f S := (fourier_eq_fhat_sgn f S).symm
    rw [hfirst]
    split_ifs <;> ring
  rw [hfhat]
  split_ifs <;> simp

lemma abs_fourier_le_infCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (j : Fin n) (hj : j ∈ S) :
    |fourier f S| ≤ infCoord f j := by
  have h1 : fourier f S = avg (fun z => discDeriv f j z * chi S z) := by
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z => 𝒥               z j (!z j)
        invFun := fun z => 𝒥               z j (!z j)
        left_inv := fun z => by
          ext i; by_cases hi : i = j
          · subst hi; simp
          · simp [𝒲                     hi]
        right_inv := fun z => by
          ext i; by_cases hi : i = j
          · subst hi; simp
          · simp [𝒲                     hi] }
    have h2 : avg (fun z => sgn (f (𝒥               z j (!z j))) * chi S z) = -fourier f S := by
      unfold avg
      rw [← Equiv.sum_comp flip]
      have hrew : ∀ z, sgn (f (𝒥               (flip z) j (!(flip z) j))) * chi S (flip z) =
          -(sgn (f z) * chi S z) := by
        intro z
        have hfl : 𝒥               (flip z) j (!(flip z) j) = z := flip.left_inv z
        rw [hfl]
        change sgn (f z) * chi S (𝒥               z j (!z j)) = _
        rw [chi_update_not, if_pos hj]; ring
      simp_rw [hrew, 𝓖                     , neg_div]
      rw [fourier_eq_fhat_sgn]; rfl
    have hsplit : avg (fun z => discDeriv f j z * chi S z) =
        (avg (fun z => sgn (f z) * chi S z) -
         avg (fun z => sgn (f (𝒥               z j (!z j))) * chi S z)) / 2 := by
      unfold discDeriv avg
      rw [← sub_div, div_right_comm, ← 𝓷                     ]
      congr 1
      rw [𝒷             ]
      refine 𝒜                rfl fun z _ => by ring
    have hfirst : avg (fun z => sgn (f z) * chi S z) = fourier f S := (fourier_eq_fhat_sgn f S).symm
    rw [hsplit, h2, hfirst]
    ring
  rw [h1]
  calc |avg (fun z => discDeriv f j z * chi S z)|
      ≤ avg (fun z => |discDeriv f j z * chi S z|) := abs_avg_le _
    _ = avg (fun z => discDeriv f j z ^ 2) := by
      congr 1; funext z
      rw [abs_mul]
      have hchi : |chi S z| = 1 := by
        unfold chi
        rw [𝕐              ]
        exact 𝔇                  fun i _ => abs_sgn (z i)
      rw [hchi, mul_one, abs_discDeriv_eq_sq]
    _ = infCoord f j := avg_discDeriv_sq f j

/-- Per-coordinate `(6, 2)` Bonami + Hölder bound for any real function `g` on the cube. -/
private lemma decoupled_coord_bound {a : ℕ} (d : ℕ) (g : (Fin a → Bool) → ℝ)
    (I_val : ℝ) (hI_nn : 0 ≤ I_val) (hL1 : avg (fun x => |g x|) ≤ I_val) :
    (∑ T ∈ 𝒦.filter           (fun T : Finset (Fin a) => T.card = d), fhat g T ^ 2) ≤
      (5 : ℝ) ^ d * (I_val ^ 2) ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 3 : ℝ) := by
  let s : ℝ := ∑ T ∈ 𝒦.filter           (fun T : Finset (Fin a) => T.card = d), fhat g T ^ 2
  change s ≤ _
  let c : Finset (Fin a) → ℝ := fun T => if T.card = d then fhat g T else 0
  have hc : ∀ T, T.card ≠ d → c T = 0 := fun T hT => if_neg hT
  let P : (Fin a → Bool) → ℝ := fun x => ∑ T : Finset (Fin a), c T * chi T x
  have hc_sq : ∑ T : Finset (Fin a), c T ^ 2 = s := by
    dsimp [c, s]
    rw [𝓅                ]
    refine 𝒜                rfl fun T _ => by split_ifs <;> simp
  have hinner : avg (fun x => P x * g x) = s := by
    dsimp [P]
    rw [avg_linear_comb_mul]
    dsimp [c, s]
    rw [𝓅                ]
    refine 𝒜                rfl fun T _ => by split_ifs <;> simp [sq]
  have hs_nn : 0 ≤ s := 𝒞                 fun T _ => sq_nonneg _
  by_cases hs0 : s = 0
  · rw [hs0]
    exact mul_nonneg (mul_nonneg (by positivity) (𝒬                (sq_nonneg _) _))
      (𝒬                (avg_nonneg fun _ => sq_nonneg _) _)
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hH1 : s ≤ (avg (fun x => P x ^ 6)) ^ (1 / 6 : ℝ) *
        (avg (fun x => |g x| ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ) := by
      have hrew : (fun x => |P x| * |g x|) =
          fun x => (P x ^ 6) ^ (1 / 6 : ℝ) * (|g x| ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
        funext x
        have hP6 : (P x ^ 6) ^ (1 / 6 : ℝ) = |P x| := by
          have : P x ^ 6 = |P x| ^ 6 := by
            rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
          rw [this, ← 𝒪                 |P x| 6, ← 𝒯             (abs_nonneg _)]
          norm_num
        have hg65 : (|g x| ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) = |g x| := by
          rw [← 𝒯             (abs_nonneg _)]; norm_num
        rw [hP6, hg65]
      calc s = avg (fun x => P x * g x) := hinner.symm
        _ ≤ |avg (fun x => P x * g x)| := le_abs_self _
        _ ≤ avg (fun x => |P x * g x|) := abs_avg_le _
        _ = avg (fun x => |P x| * |g x|) := by congr 1; funext x; exact abs_mul _ _
        _ ≤ (avg (fun x => P x ^ 6)) ^ (1 / 6 : ℝ) *
            (avg (fun x => |g x| ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ) := by
          rw [hrew]
          exact avg_rpow_mul_le _ _ (fun x => by positivity)
            (fun x => 𝒬                (abs_nonneg _) _)
            (by norm_num) (by norm_num) (by norm_num)
    have hBon : (avg (fun x => P x ^ 6)) ^ (1 / 6 : ℝ) ≤ ((5 : ℝ) ^ d * s) ^ (1 / 2 : ℝ) := by
      have hb := bonami_6_2_homog d c hc
      rw [hc_sq] at hb
      calc (avg (fun x => P x ^ 6)) ^ (1 / 6 : ℝ)
          ≤ (((5 : ℝ) ^ d * s) ^ 3) ^ (1 / 6 : ℝ) :=
            𝒶                 (avg_nonneg fun x => by positivity) hb (by norm_num)
        _ = ((5 : ℝ) ^ d * s) ^ (1 / 2 : ℝ) := by
            rw [← 𝒪                 _ 3, ← 𝒯             (by positivity)]; norm_num
    have hInterp : (avg (fun x => |g x| ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ) ≤
        (avg (fun x => |g x|)) ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ) := by
      have hrew : (fun x => |g x| ^ (6 / 5 : ℝ)) =
          fun x => (|g x|) ^ (4 / 5 : ℝ) * (g x ^ 2) ^ (1 / 5 : ℝ) := by
        funext x
        have hsq : (g x ^ 2) ^ (1 / 5 : ℝ) = |g x| ^ (2 / 5 : ℝ) := by
          rw [← sq_abs, ← 𝒪                 |g x| 2, ← 𝒯             (abs_nonneg _)]
          norm_num
        rw [hsq, ← 𝓳              (abs_nonneg _)]
        · norm_num
        · norm_num
      have hle : avg (fun x => |g x| ^ (6 / 5 : ℝ)) ≤
          (avg (fun x => |g x|)) ^ (4 / 5 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 5 : ℝ) := by
        rw [hrew]
        exact avg_rpow_mul_le _ _ (fun x => abs_nonneg _) (fun x => sq_nonneg _)
          (by norm_num) (by norm_num) (by norm_num)
      have hL1_nn : 0 ≤ avg (fun x => |g x|) := avg_nonneg fun x => abs_nonneg _
      have hL2_nn : 0 ≤ avg (fun x => g x ^ 2) := avg_nonneg fun x => sq_nonneg _
      calc (avg (fun x => |g x| ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ)
          ≤ ((avg (fun x => |g x|)) ^ (4 / 5 : ℝ) *
             (avg (fun x => g x ^ 2)) ^ (1 / 5 : ℝ)) ^ (5 / 6 : ℝ) :=
            𝒶                 (avg_nonneg fun x => 𝒬                (abs_nonneg _) _) hle (by norm_num)
        _ = (avg (fun x => |g x|)) ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ) := by
            rw [𝓏             (𝒬                hL1_nn _) (𝒬                hL2_nn _),
              ← 𝒯             hL1_nn, ← 𝒯             hL2_nn]
            norm_num
    have hcomb : s ≤ ((5 : ℝ) ^ d * s) ^ (1 / 2 : ℝ) *
        (I_val ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ)) := by
      have hI : (avg (fun x => |g x|)) ^ (2 / 3 : ℝ) ≤ I_val ^ (2 / 3 : ℝ) :=
        𝒶                 (avg_nonneg fun x => abs_nonneg _) hL1 (by norm_num)
      have h12 : (avg (fun x => |g x| ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ) ≤
          I_val ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ) :=
        le_trans hInterp (mul_le_mul_of_nonneg_right hI (𝒬                (avg_nonneg fun x => sq_nonneg _) _))
      exact le_trans hH1 (mul_le_mul hBon h12 (𝒬                (avg_nonneg fun x => 𝒬                (abs_nonneg _) _) _)
        (𝒬                (by positivity) _))
    have hsq_le : s ^ 2 ≤ ((5 : ℝ) ^ d * s) *
        ((I_val ^ 2) ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 3 : ℝ)) := by
      have hsq := pow_le_pow_left₀ hs_nn hcomb 2
      have h5s : (((5 : ℝ) ^ d * s) ^ (1 / 2 : ℝ)) ^ 2 = (5 : ℝ) ^ d * s := by
        rw [← 𝒪                 _ 2, ← 𝒯             (by positivity)]; norm_num
      have hI2 : (I_val ^ (2 / 3 : ℝ)) ^ 2 = (I_val ^ 2) ^ (2 / 3 : ℝ) := by
        rw [← 𝒪                 _ 2, ← 𝒪                 I_val 2,
          ← 𝒯             hI_nn, ← 𝒯             hI_nn]
        ring_nf
      have hL2 : ((avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ)) ^ 2 =
          (avg (fun x => g x ^ 2)) ^ (1 / 3 : ℝ) := by
        rw [← 𝒪                 _ 2, ← 𝒯             (avg_nonneg fun x => sq_nonneg _)]; norm_num
      calc s ^ 2
          ≤ (((5 : ℝ) ^ d * s) ^ (1 / 2 : ℝ) *
              (I_val ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ))) ^ 2 := hsq
        _ = (((5 : ℝ) ^ d * s) ^ (1 / 2 : ℝ)) ^ 2 *
              ((I_val ^ (2 / 3 : ℝ)) ^ 2 * ((avg (fun x => g x ^ 2)) ^ (1 / 6 : ℝ)) ^ 2) := by ring
        _ = ((5 : ℝ) ^ d * s) *
              ((I_val ^ 2) ^ (2 / 3 : ℝ) * (avg (fun x => g x ^ 2)) ^ (1 / 3 : ℝ)) := by rw [h5s, hI2, hL2]
    have hmul : s * s ≤ s * ((5 : ℝ) ^ d * (I_val ^ 2) ^ (2 / 3 : ℝ) *
        (avg (fun x => g x ^ 2)) ^ (1 / 3 : ℝ)) := by
      linarith [hsq_le]
    exact le_of_mul_le_mul_left hmul hs_pos

/-- **4-Line Pure `(6, 2)` Decoupled Level-`k` Energy Lemma**:
For any Boolean function `f : (Fin n → Bool) → Bool`, any `d : ℕ` (representing `k - 1`), and any
subset `J : Finset (Fin n)`:
`∑_{j ∈ J} ∑_{T ⊆ Jᶜ, |T| = d} f̂(insert j T)² ≤ 5^d · (∑_{j ∈ J} I_j(f)²)^{2/3}`. -/
lemma decoupled_energy_6_2 {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) (J : Finset (Fin n)) :
    ∑ j ∈ J, ∑ T ∈ (𝒦           \ J).powersetCard d, fourier f (insert j T) ^ 2 ≤
      (5 : ℝ) ^ d * (∑ j ∈ J, infCoord f j ^ 2) ^ (2 / 3 : ℝ) := by
  let Ic : Finset (Fin n) := 𝒦           \ J
  set a := Ic.card
  set b := J.card
  let eI : Fin a ≃ {i : Fin n // i ∈ Ic} := (𝓲                        (by simp [a])).symm
  let eJ : Fin b ≃ {j : Fin n // j ∈ J} := (𝓲                        (by simp [b])).symm
  let embI : Fin a ↪ Fin n :=
    ⟨fun p => (eI p).1, fun p₁ p₂ h => eI.injective (Subtype.ext h)⟩
  let embJ : Fin b ↪ Fin n :=
    ⟨fun q => (eJ q).1, fun q₁ q₂ h => eJ.injective (Subtype.ext h)⟩
  have hmemI : ∀ p : Fin a, embI p ∈ Ic := fun p => (eI p).2
  have hmemJ : ∀ q : Fin b, embJ q ∈ J := fun q => (eJ q).2
  have hnotJ_I : ∀ p : Fin a, embI p ∉ J := fun p => (𝒴.mp                (hmemI p)).2
  let merge : (Fin a → Bool) → (Fin b → Bool) → (Fin n → Bool) := fun x y idx =>
    if h : idx ∈ J then y (eJ.symm ⟨idx, h⟩)
    else x (eI.symm ⟨idx, 𝒴.mpr                ⟨𝒵               idx, h⟩⟩)
  have hmergeI : ∀ x y (p : Fin a), merge x y (embI p) = x p := by
    intro x y p
    dsimp [merge]
    rw [dif_neg (hnotJ_I p)]
    have hsub : (⟨embI p, 𝒴.mpr                ⟨𝒵               _, hnotJ_I p⟩⟩ : {i // i ∈ Ic}) = eI p :=
      Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
  have hmergeJ : ∀ x y (q : Fin b), merge x y (embJ q) = y q := by
    intro x y q
    dsimp [merge]
    rw [dif_pos (hmemJ q)]
    have hsub : (⟨embJ q, hmemJ q⟩ : {j // j ∈ J}) = eJ q := Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
  let splitEquiv : (Fin n → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) :=
    { toFun := fun z => (fun p => z (embI p), fun q => z (embJ q))
      invFun := fun xy => merge xy.1 xy.2
      left_inv := fun z => by
        funext idx
        dsimp [merge]
        split_ifs with h
        · change z (embJ (eJ.symm ⟨idx, h⟩)) = z idx
          have : embJ (eJ.symm ⟨idx, h⟩) = idx := congrArg Subtype.val (eJ.apply_symm_apply ⟨idx, h⟩)
          rw [this]
        · change z (embI (eI.symm ⟨idx, 𝒴.mpr                ⟨𝒵               idx, h⟩⟩)) = z idx
          have : embI (eI.symm ⟨idx, 𝒴.mpr                ⟨𝒵               idx, h⟩⟩) = idx :=
            congrArg Subtype.val (eI.apply_symm_apply ⟨idx, _⟩)
          rw [this]
      right_inv := fun ⟨x, y⟩ => by
        ext p
        · exact hmergeI x y p
        · exact hmergeJ x y p }
  have hab : a + b = n := by
    have hdisj : Disjoint Ic J := disjoint_sdiff_self_left
    have hunion : Ic ∪ J = 𝒦           := 𝔩                            (𝔧                  J)
    calc a + b = (Ic ∪ J).card := (𝓬                             hdisj).symm
      _ = n := by rw [hunion, 𝔐               , 𝔊               ]
  have havg_split : ∀ H : (Fin n → Bool) → ℝ,
      avg H = avg (fun x : Fin a → Bool => avg (fun y : Fin b → Bool => H (merge x y))) := by
    intro H
    unfold avg
    rw [← Equiv.sum_comp splitEquiv.symm]
    change (∑ xy : (Fin a → Bool) × (Fin b → Bool), H (merge xy.1 xy.2)) / (2 : ℝ) ^ n =
      (∑ x : Fin a → Bool, (∑ y : Fin b → Bool, H (merge x y)) / (2 : ℝ) ^ b) / (2 : ℝ) ^ a
    rw [𝓙                    , ← 𝒷             , div_div, mul_comm ((2 : ℝ) ^ b), ← pow_add, hab]
  -- Define `g q x = E_y[sgn(y q) · sgn(f(merge x y))]` for each `q : Fin b`.
  let g : Fin b → (Fin a → Bool) → ℝ := fun q x =>
    avg (fun y : Fin b → Bool => sgn (y q) * sgn (f (merge x y)))
  -- Fact 1: `fhat (g q) T = fourier f (insert (embJ q) (T.map embI))`.
  have hfhat_g : ∀ (q : Fin b) (T : Finset (Fin a)),
      fhat (g q) T = fourier f (insert (embJ q) (T.map embI)) := by
    intro q T
    rw [fourier_eq_fhat_sgn]
    unfold fhat
    rw [havg_split]
    congr 1; funext x
    dsimp [g]
    have hmul : avg (fun y => sgn (y q) * sgn (f (merge x y))) * chi T x =
        avg (fun y => sgn (f (merge x y)) * (sgn (y q) * chi T x)) := by
      unfold avg
      rw [div_mul_eq_mul_div, 𝓆             ]
      congr 1; refine 𝒜                rfl fun y _ => by ring
    rw [hmul]
    congr 1; funext y
    congr 1
    unfold chi
    have hnotmem : embJ q ∉ T.map embI := by
      simp only [𝓐             , not_exists, not_and]
      intro p _ h
      exact hnotJ_I p (h ▸ hmemJ q)
    rw [𝔅                  hnotmem, 𝔓              , hmergeJ]
    congr 1
    refine 𝓋                 rfl fun p _ => by rw [hmergeI]
  -- Fact 2: `avg |g q| ≤ infCoord f (embJ q)`.
  have hg_L1 : ∀ q : Fin b, avg (fun x => |g q x|) ≤ infCoord f (embJ q) := by
    intro q
    have hg_deriv : ∀ x : Fin a → Bool,
        g q x = avg (fun y : Fin b → Bool => sgn (y q) * discDeriv f (embJ q) (merge x y)) := by
      intro x
      let flipY : (Fin b → Bool) ≃ (Fin b → Bool) :=
        { toFun := fun y => 𝒥               y q (!y q)
          invFun := fun y => 𝒥               y q (!y q)
          left_inv := fun y => by
            ext r; by_cases hr : r = q
            · subst hr; simp
            · simp [𝒲                     hr]
          right_inv := fun y => by
            ext r; by_cases hr : r = q
            · subst hr; simp
            · simp [𝒲                     hr] }
      have hupd : ∀ y : Fin b → Bool,
          merge x (flipY y) = 𝒥               (merge x y) (embJ q) (!(merge x y (embJ q))) := by
        intro y
        funext idx
        by_cases hidx : idx = embJ q
        · subst hidx
          rw [hmergeJ, hmergeJ, 𝓶                   ]
          change 𝒥               y q (!y q) q = !y q
          simp
        · rw [𝒲                     hidx]
          dsimp [merge]
          split_ifs with hJ
          · have hneq : eJ.symm ⟨idx, hJ⟩ ≠ q := by
              intro heq
              apply hidx
              have hval : (eJ (eJ.symm ⟨idx, hJ⟩)).1 = (eJ q).1 := congrArg Subtype.val (congrArg eJ heq)
              rw [Equiv.apply_symm_apply] at hval
              exact hval
            change 𝒥               y q (!y q) (eJ.symm ⟨idx, hJ⟩) = _
            rw [𝒲                     hneq]
          · rfl
      have hsame : avg (fun y => sgn (y q) * sgn (f (merge x y))) =
          avg (fun y => -sgn (y q) * sgn (f (𝒥               (merge x y) (embJ q) (!(merge x y (embJ q)))))) := by
        unfold avg
        rw [← Equiv.sum_comp flipY]
        congr 1
        refine 𝒜                rfl fun y _ => ?_
        rw [hupd]
        have hflq : flipY y q = !y q := by simp [flipY]
        rw [hflq, sgn_not]
      dsimp [g, discDeriv]
      have havg2 : avg (fun y => sgn (y q) * ((sgn (f (merge x y)) -
            sgn (f (𝒥               (merge x y) (embJ q) (!(merge x y (embJ q)))))) / 2)) =
          (avg (fun y => sgn (y q) * sgn (f (merge x y))) +
           avg (fun y => -sgn (y q) * sgn (f (𝒥               (merge x y) (embJ q) (!(merge x y (embJ q))))))) / 2 := by
        rw [← avg_add]
        unfold avg
        rw [div_right_comm]
        congr 1
        rw [𝒷             ]
        refine 𝒜                rfl fun y _ => by ring
      rw [havg2, ← hsame]
      ring
    calc avg (fun x => |g q x|)
        ≤ avg (fun x => avg (fun y => discDeriv f (embJ q) (merge x y) ^ 2)) := by
          refine avg_mono fun x => ?_
          rw [hg_deriv x]
          calc |avg (fun y => sgn (y q) * discDeriv f (embJ q) (merge x y))|
              ≤ avg (fun y => |sgn (y q) * discDeriv f (embJ q) (merge x y)|) := abs_avg_le _
            _ = avg (fun y => discDeriv f (embJ q) (merge x y) ^ 2) := by
              congr 1; funext y
              rw [abs_mul, abs_sgn, one_mul, abs_discDeriv_eq_sq]
      _ = avg (fun z => discDeriv f (embJ q) z ^ 2) :=
          (havg_split (fun z => discDeriv f (embJ q) z ^ 2)).symm
      _ = infCoord f (embJ q) := avg_discDeriv_sq f (embJ q)
  -- Fact 3: `∑ q, avg (g q ^ 2) ≤ 1` (pointwise Parseval on `Fin b → Bool`).
  have hg_L2_sum : ∑ q : Fin b, avg (fun x => g q x ^ 2) ≤ 1 := by
    have hpt : ∀ x : Fin a → Bool, ∑ q : Fin b, g q x ^ 2 ≤ 1 := by
      intro x
      let Fx : (Fin b → Bool) → ℝ := fun y => sgn (f (merge x y))
      have hgq : ∀ q : Fin b, g q x = fhat Fx {q} := by
        intro q
        dsimp [g, fhat, Fx, chi]
        congr 1; funext y; simp [mul_comm]
      simp_rw [hgq]
      have hle : ∑ q : Fin b, fhat Fx {q} ^ 2 ≤ ∑ T : Finset (Fin b), fhat Fx T ^ 2 := by
        have h1 : ∑ q : Fin b, fhat Fx {q} ^ 2 =
            ∑ T ∈ 𝒦.image           (fun q : Fin b => ({q} : Finset (Fin b))), fhat Fx T ^ 2 := by
          rw [𝓔               ]
          intro q₁ _ q₂ _ h
          exact 𝓯                          h
        rw [h1]
        exact 𝓍                                fun T => sq_nonneg _
      have hpar : ∑ T : Finset (Fin b), fhat Fx T ^ 2 = 1 := by
        rw [← parseval_real]
        have : (fun y => Fx y ^ 2) = fun _ => (1 : ℝ) := by
          funext y; dsimp [Fx]; rw [sq, sgn_sq]
        rw [this, avg_const]
      linarith
    calc ∑ q : Fin b, avg (fun x => g q x ^ 2)
        = avg (fun x => ∑ q : Fin b, g q x ^ 2) := by
          unfold avg; rw [← 𝒷             , 𝓇              ]
      _ ≤ avg (fun _ : Fin a → Bool => (1 : ℝ)) := avg_mono hpt
      _ = 1 := avg_const 1
  -- Fact 4: Per-coordinate `(6, 2)` Bonami + Hölder bound via `decoupled_coord_bound`.
  let s : Fin b → ℝ := fun q =>
    ∑ T ∈ 𝒦.filter           (fun T : Finset (Fin a) => T.card = d), fhat (g q) T ^ 2
  have hs_bound : ∀ q : Fin b,
      s q ≤ (5 : ℝ) ^ d * (infCoord f (embJ q) ^ 2) ^ (2 / 3 : ℝ) *
        (avg (fun x => g q x ^ 2)) ^ (1 / 3 : ℝ) := fun q =>
    decoupled_coord_bound d (g q) (infCoord f (embJ q)) (infCoord_nonneg f (embJ q)) (hg_L1 q)
  -- Step 5: Match LHS to `∑ q : Fin b, s q` and sum `hs_bound` via Hölder `(3/2, 3)`.
  have hlhs_eq :
      ∑ j ∈ J, ∑ T ∈ Ic.powersetCard d, fourier f (insert j T) ^ 2 = ∑ q : Fin b, s q := by
    have hJsum : ∀ F : Fin n → ℝ, ∑ j ∈ J, F j = ∑ q : Fin b, F (embJ q) := by
      intro F
      rw [← 𝔍                 J F]
      exact (𝔃                 eJ (fun q => F (embJ q)) (fun x => F x.1) fun _ => rfl).symm
    rw [hJsum]
    refine 𝒜                rfl fun q _ => ?_
    dsimp [s]
    simp_rw [hfhat_g]
    have himg : Ic.powersetCard d =
        (𝒦.filter           (fun T : Finset (Fin a) => T.card = d)).map
          ⟨𝔲          embI, 𝔱                    embI⟩ := by
      ext U
      simp only [𝒻                      , 𝓐             , 𝒩                , 𝒵              ,
        true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hUIc, hUcard⟩
        let T : Finset (Fin a) := U.preimage embI embI.injective.injOn
        refine ⟨T, ?_, ?_⟩
        · have hmap : T.map embI = U := by
            ext idx
            simp only [𝓐             , 𝓿                  , T]
            constructor
            · rintro ⟨p, hp, rfl⟩; exact hp
            · intro hidx
              have hIc : idx ∈ Ic := hUIc hidx
              refine ⟨eI.symm ⟨idx, hIc⟩, ?_, ?_⟩
              · have : embI (eI.symm ⟨idx, hIc⟩) = idx :=
                  congrArg Subtype.val (eI.apply_symm_apply ⟨idx, hIc⟩)
                rwa [this]
              · exact congrArg Subtype.val (eI.apply_symm_apply ⟨idx, hIc⟩)
          rw [← 𝓘               embI, hmap, hUcard]
        · ext idx
          simp only [𝓐             , 𝓿                  , T]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact hp
          · intro hidx
            have hIc : idx ∈ Ic := hUIc hidx
            refine ⟨eI.symm ⟨idx, hIc⟩, ?_, ?_⟩
            · have : embI (eI.symm ⟨idx, hIc⟩) = idx :=
                congrArg Subtype.val (eI.apply_symm_apply ⟨idx, hIc⟩)
              rwa [this]
            · exact congrArg Subtype.val (eI.apply_symm_apply ⟨idx, hIc⟩)
      · rintro ⟨T, hTd, rfl⟩
        refine ⟨fun idx hidx => ?_, by rw [𝓘              , hTd]⟩
        rcases 𝓐.mp              hidx with ⟨p, _, rfl⟩
        exact hmemI p
    rw [himg, 𝔣             ]
    rfl
  have hVJ_eq : ∑ j ∈ J, infCoord f j ^ 2 = ∑ q : Fin b, infCoord f (embJ q) ^ 2 := by
    rw [← 𝔍                 J (fun j => infCoord f j ^ 2)]
    exact (𝔃                 eJ (fun q => infCoord f (embJ q) ^ 2) (fun x => infCoord f x.1 ^ 2)
      fun _ => rfl).symm
  rw [hlhs_eq, hVJ_eq]
  calc ∑ q : Fin b, s q
      ≤ ∑ q : Fin b, (5 : ℝ) ^ d * ((infCoord f (embJ q) ^ 2) ^ (2 / 3 : ℝ) *
          (avg (fun x => g q x ^ 2)) ^ (1 / 3 : ℝ)) := by
        refine 𝒰                 fun q _ => ?_
        have := hs_bound q
        linarith
    _ = (5 : ℝ) ^ d * ∑ q : Fin b, (infCoord f (embJ q) ^ 2) ^ (2 / 3 : ℝ) *
          (avg (fun x => g q x ^ 2)) ^ (1 / 3 : ℝ) := by rw [← 𝒳             ]
    _ ≤ (5 : ℝ) ^ d * ((∑ q : Fin b, infCoord f (embJ q) ^ 2) ^ (2 / 3 : ℝ) *
          (∑ q : Fin b, avg (fun x => g q x ^ 2)) ^ (1 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_rpow_mul_le 𝒦           _ _ (fun _ _ => sq_nonneg _)
          (fun _ _ => avg_nonneg fun _ => sq_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (5 : ℝ) ^ d * ((∑ q : Fin b, infCoord f (embJ q) ^ 2) ^ (2 / 3 : ℝ) * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (𝒬                (𝒞                 fun _ _ => sq_nonneg _) _)) (by positivity)
        calc (∑ q : Fin b, avg (fun x => g q x ^ 2)) ^ (1 / 3 : ℝ)
            ≤ (1 : ℝ) ^ (1 / 3 : ℝ) :=
              𝒶                 (𝒞                 fun _ _ => avg_nonneg fun _ => sq_nonneg _)
                hg_L2_sum (by norm_num)
          _ = 1 := 𝓦             _
    _ = (5 : ℝ) ^ d * (∑ q : Fin b, infCoord f (embJ q) ^ 2) ^ (2 / 3 : ℝ) := by ring

/-! ### Part 4: Weighted Subset Averaging, Dyadic `U_b` Pooling, and Level-`k` `L_{2-1/k}` Bound -/

/-- Binomial sum of product weights `p^{|J|} (1-p)^{|B|-|J|}` over `J ⊆ B` equals `1`. -/
private lemma sum_powerset_bern {α : Type*} [DecidableEq α] (B : Finset α) (p : ℝ) :
    ∑ J ∈ B.powerset, p ^ J.card * (1 - p) ^ (B.card - J.card) = 1 := by
  have h1 : ∀ J ∈ B.powerset,
      p ^ J.card * (1 - p) ^ (B.card - J.card) =
      (∏ _ ∈ J, p) * (∏ _ ∈ B \ J, (1 - p)) := by
    intro J hJ
    have hsub : J ⊆ B := 𝓃.mp                   hJ
    rw [𝔎                , 𝔎                , 𝕄                , 𝔵.mpr                    hsub]
  rw [𝒜                rfl h1, ← 𝔭              ]
  have h2 : ∀ _ ∈ B, p + (1 - p) = 1 := fun _ _ => by ring
  rw [𝓋                 rfl h2, 𝔬                    ]

/-- Probability that a `Bern(p)` subset `J ⊆ B` intersects a fixed `A ⊆ B` in exactly 1 element
is `|A| · p · (1 - p)^{|A| - 1}`. -/
private lemma sum_powerset_bern_inter_one {α : Type*} [DecidableEq α]
    (B A : Finset α) (hAB : A ⊆ B) (p : ℝ) :
    ∑ J ∈ B.powerset.filter (fun J => (J ∩ A).card = 1),
        p ^ J.card * (1 - p) ^ (B.card - J.card) =
      (A.card : ℝ) * p * (1 - p) ^ (A.card - 1) := by
  let R := B \ A
  have hdisj_AR : Disjoint A R := disjoint_sdiff_self_right
  have hunion_AR : A ∪ R = B := 𝔟                            hAB
  have hcard_AR : A.card + R.card = B.card := by
    rw [← 𝓬                             hdisj_AR, hunion_AR]
  have hfilter : B.powerset.filter (fun J => (J ∩ A).card = 1) =
      (A ×ˢ R.powerset).image (fun p => insert p.1 p.2) := by
    ext J
    simp only [𝒩                , 𝓃                  , 𝓎               , 𝓊                 ]
    constructor
    · rintro ⟨hJB, hcard1⟩
      obtain ⟨a, ha⟩ := 𝓢.mp                  hcard1
      have haJA : a ∈ J ∩ A := ha ▸ 𝓓                         a
      have haJ : a ∈ J := (𝒹.mp                haJA).1
      have haA : a ∈ A := (𝒹.mp                haJA).2
      refine ⟨(a, J \ A), ⟨haA, fun x hx => ?_⟩, ?_⟩
      · have hxJ := (𝒴.mp                hx).1
        have hxA := (𝒴.mp                hx).2
        exact 𝒴.mpr                ⟨hJB hxJ, hxA⟩
      · ext x
        simp only [𝓩                , 𝒴               ]
        constructor
        · rintro (rfl | ⟨hxJ, _⟩)
          · exact haJ
          · exact hxJ
        · intro hxJ
          by_cases hxA : x ∈ A
          · left
            have : x ∈ J ∩ A := 𝒹.mpr                ⟨hxJ, hxA⟩
            rw [ha] at this
            exact 𝓀.mp                    this
          · right; exact ⟨hxJ, hxA⟩
    · rintro ⟨⟨a, J2⟩, ⟨haA, hJ2R⟩, rfl⟩
      have hJ2B : J2 ⊆ B := 𝓱                   hJ2R 𝔪                  
      have hnotA : ∀ x ∈ J2, x ∉ A := fun x hx => (𝒴.mp                (hJ2R hx)).2
      refine ⟨𝔶                    (hAB haA) hJ2B, ?_⟩
      have hinter : insert a J2 ∩ A = {a} := by
        ext x
        simp only [𝒹               , 𝓩                , 𝓀                   ]
        constructor
        · rintro ⟨rfl | hxJ2, hxA⟩
          · rfl
          · exact absurd hxA (hnotA x hxJ2)
        · rintro rfl; exact ⟨Or.inl rfl, haA⟩
      rw [hinter, 𝕃                    ]
  rw [hfilter, 𝓔               ]
  · rw [𝔢                 ]
    have hterm : ∀ a ∈ A, ∀ J2 ∈ R.powerset,
        p ^ (insert a J2).card * (1 - p) ^ (B.card - (insert a J2).card) =
        (p * (1 - p) ^ (A.card - 1)) * (p ^ J2.card * (1 - p) ^ (R.card - J2.card)) := by
      intro a haA J2 hJ2
      have hJ2R : J2 ⊆ R := 𝓃.mp                   hJ2
      have haJ2 : a ∉ J2 := fun h => (𝒴.mp                (hJ2R h)).2 haA
      have hApos : 1 ≤ A.card := 𝓗.mpr               ⟨a, haA⟩
      have hJ2le : J2.card ≤ R.card := 𝓠                   hJ2R
      have hcard_ins : (insert a J2).card = J2.card + 1 := 𝓮                            haJ2
      have hdiff : B.card - (J2.card + 1) = (A.card - 1) + (R.card - J2.card) := by omega
      rw [hcard_ins, hdiff, pow_succ, pow_add]
      ring
    calc ∑ a ∈ A, ∑ J2 ∈ R.powerset,
            p ^ (insert a J2).card * (1 - p) ^ (B.card - (insert a J2).card)
        = ∑ a ∈ A, ∑ J2 ∈ R.powerset,
            (p * (1 - p) ^ (A.card - 1)) * (p ^ J2.card * (1 - p) ^ (R.card - J2.card)) :=
          𝒜                rfl fun a ha => 𝒜                rfl fun J2 hJ2 => hterm a ha J2 hJ2
      _ = ∑ _ ∈ A, (p * (1 - p) ^ (A.card - 1)) * 1 := by
          refine 𝒜                rfl fun a _ => ?_
          rw [← 𝒳             , sum_powerset_bern]
      _ = (A.card : ℝ) * p * (1 - p) ^ (A.card - 1) := by
          simp [𝓉               , nsmul_eq_mul, mul_assoc]
  · intro ⟨a₁, J₁⟩ h₁ ⟨a₂, J₂⟩ h₂ heq
    dsimp only at heq
    have ha₁ : a₁ ∈ A := (𝓊.mp                  h₁).1
    have hJ₁ : J₁ ⊆ R := 𝓃.mp                   (𝓊.mp                  h₁).2
    have ha₂ : a₂ ∈ A := (𝓊.mp                  h₂).1
    have hJ₂ : J₂ ⊆ R := 𝓃.mp                   (𝓊.mp                  h₂).2
    have ha_eq : a₁ = a₂ := by
      have hmem : a₁ ∈ insert a₂ J₂ := heq ▸ 𝔰                      a₁ J₁
      rcases 𝓩.mp                 hmem with rfl | hJ
      · rfl
      · exact absurd ha₁ (𝒴.mp                (hJ₂ hJ)).2
    subst ha_eq
    have hnot₁ : a₁ ∉ J₁ := fun h => (𝒴.mp                (hJ₁ h)).2 ha₁
    have hnot₂ : a₁ ∉ J₂ := fun h => (𝒴.mp                (hJ₂ h)).2 ha₁
    have hJ_eq : J₁ = J₂ := by
      have := congrArg (fun S => S.erase a₁) heq
      simpa [𝔂                   hnot₁, 𝔂                   hnot₂] using this
    exact Prod.ext rfl hJ_eq

private lemma one_sub_inv_pow_ge_third {k : ℕ} (hk : 2 ≤ k) :
    (1 / 3 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [ne_of_gt hkpos]
  have h2 : (k : ℝ) / ((k : ℝ) - 1) = 1 + 1 / ((k : ℝ) - 1) := by field_simp [ne_of_gt hk1pos]; ring
  have hexp_le : (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1) ≤ 𝓒        1 := by
    have hstep : 1 + 1 / ((k : ℝ) - 1) ≤ 𝓒        (1 / ((k : ℝ) - 1)) := by
      linarith [𝕟                   (1 / ((k : ℝ) - 1))]
    calc (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1)
        ≤ (𝓒        (1 / ((k : ℝ) - 1))) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) hstep (k - 1)
      _ = 𝓒        (((k - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1))) := by rw [← 𝓭               ]
      _ = 𝓒        1 := by
        congr 1
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [𝔚            (by omega), 𝓾           ]
        rw [hcast]
        field_simp [ne_of_gt hk1pos]
  have hexp3 : 𝓒        1 ≤ 3 := by
    have := 𝕝                 
    linarith
  have hinv_le : ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) ≤ 3 := by
    rw [h2]; exact le_trans hexp_le hexp3
  have hprod : (1 - 1 / (k : ℝ)) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) = 1 := by
    rw [← mul_pow, h1]
    have : ((k : ℝ) - 1) / (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) = 1 := by
      field_simp [ne_of_gt hkpos, ne_of_gt hk1pos]
    rw [this, one_pow]
  have hpos_rhs : 0 < ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) := by positivity
  have hpos_lhs : 0 < (1 - 1 / (k : ℝ)) ^ (k - 1) := by rw [h1]; positivity
  nlinarith

/-- Bucketed energy bound on `F = {S ⊆ U : |S| = k, S ∩ B ≠ ∅}` via `Bern(1/k)` averaging. -/
lemma bucket_energy_bound {n : ℕ} (f : (Fin n → Bool) → Bool) {k : ℕ} (hk : 2 ≤ k)
    (B U : Finset (Fin n)) (_hBU : B ⊆ U) :
    ∑ S ∈ U.powersetCard k |>.filter (fun S => (S ∩ B).Nonempty), fourier f S ^ 2 ≤
      3 * (k : ℝ) * (5 : ℝ) ^ (k - 1) * (∑ j ∈ B, infCoord f j ^ 2) ^ (2 / 3 : ℝ) := by
  set F := (U.powersetCard k).filter (fun S => (S ∩ B).Nonempty)
  let p : ℝ := 1 / (k : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : 0 ≤ 1 - p := by
    dsimp [p]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
    linarith
  have hhit : ∀ S ∈ F,
      (1 / (3 * (k : ℝ))) ≤
      ∑ J ∈ B.powerset.filter (fun J => (J ∩ (S ∩ B)).card = 1),
        p ^ J.card * (1 - p) ^ (B.card - J.card) := by
    intro S hS
    have hSmem := 𝒩.mp                 hS
    have hScard : S.card = k := (𝒻.mp                       hSmem.1).2
    have hSB_ne : (S ∩ B).Nonempty := hSmem.2
    have hSB_sub : S ∩ B ⊆ B := 𝔳                        
    rw [sum_powerset_bern_inter_one B (S ∩ B) hSB_sub p]
    have hm1 : 1 ≤ (S ∩ B).card := 𝓗.mpr               hSB_ne
    have hmk : (S ∩ B).card ≤ k := by
      calc (S ∩ B).card ≤ S.card := 𝓠                   𝔴                       
        _ = k := hScard
    have hm1_r : (1 : ℝ) ≤ ((S ∩ B).card : ℝ) := by exact_mod_cast hm1
    have hpow : (1 - p) ^ (k - 1) ≤ (1 - p) ^ ((S ∩ B).card - 1) :=
      pow_le_pow_of_le_one hp1 (by linarith) (by omega)
    have h13 : (1 / 3 : ℝ) ≤ (1 - p) ^ (k - 1) := one_sub_inv_pow_ge_third hk
    have hstep : (1 / (3 * (k : ℝ))) = 1 * p * (1 / 3) := by dsimp [p]; ring
    rw [hstep]
    have h1 : 1 * p * (1 / 3) ≤ ((S ∩ B).card : ℝ) * p * (1 - p) ^ (k - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm1_r hp0) h13 (by norm_num) (by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hstep1 : (1 / (3 * (k : ℝ))) * ∑ S ∈ F, fourier f S ^ 2 ≤
      ∑ J ∈ B.powerset, (p ^ J.card * (1 - p) ^ (B.card - J.card)) *
        ∑ j ∈ J, ∑ T ∈ (𝒦           \ J).powersetCard (k - 1), fourier f (insert j T) ^ 2 := by
    calc (1 / (3 * (k : ℝ))) * ∑ S ∈ F, fourier f S ^ 2
        = ∑ S ∈ F, (1 / (3 * (k : ℝ))) * fourier f S ^ 2 := by rw [𝒳             ]
      _ ≤ ∑ S ∈ F, (∑ J ∈ B.powerset.filter (fun J => (J ∩ (S ∩ B)).card = 1),
            p ^ J.card * (1 - p) ^ (B.card - J.card)) * fourier f S ^ 2 :=
          𝒰                 fun S hS => mul_le_mul_of_nonneg_right (hhit S hS) (sq_nonneg _)
      _ = ∑ S ∈ F, ∑ J ∈ B.powerset,
            if (J ∩ (S ∩ B)).card = 1 then
              (p ^ J.card * (1 - p) ^ (B.card - J.card)) * fourier f S ^ 2 else 0 := by
          refine 𝒜                rfl fun S _ => ?_
          rw [𝓆             , 𝓅                ]
      _ = ∑ J ∈ B.powerset, (p ^ J.card * (1 - p) ^ (B.card - J.card)) *
            ∑ S ∈ F.filter (fun S => (J ∩ (S ∩ B)).card = 1), fourier f S ^ 2 := by
          rw [𝓇              ]
          refine 𝒜                rfl fun J _ => ?_
          conv_rhs => rw [𝒳             , 𝓅                ]
      _ ≤ ∑ J ∈ B.powerset, (p ^ J.card * (1 - p) ^ (B.card - J.card)) *
            ∑ j ∈ J, ∑ T ∈ (𝒦           \ J).powersetCard (k - 1), fourier f (insert j T) ^ 2 := by
          refine 𝒰                 fun J hJ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hJB : J ⊆ B := 𝓃.mp                   hJ
          let pairSet := J.biUnion (fun j =>
            ((𝒦           \ J).powersetCard (k - 1)).image (fun T => insert j T))
          have hsub : F.filter (fun S => (J ∩ (S ∩ B)).card = 1) ⊆ pairSet := by
            intro S hS
            have hSF := (𝒩.mp                 hS).1
            have hcard1 := (𝒩.mp                 hS).2
            have hScard : S.card = k := (𝒻.mp                       (𝒩.mp                 hSF).1).2
            obtain ⟨j, hj⟩ := 𝓢.mp                  hcard1
            have hjmem : j ∈ J ∩ (S ∩ B) := hj ▸ 𝓓                         j
            have hjJ : j ∈ J := (𝒹.mp                hjmem).1
            have hjS : j ∈ S := (𝒹.mp                (𝒹.mp                hjmem).2).1
            refine 𝓑.mpr                  ⟨j, hjJ, 𝓎.mpr                ⟨S.erase j, ?_, 𝔀                   hjS⟩⟩
            refine 𝒻.mpr                       ⟨fun x hx => ?_, by rw [𝓵                        hjS, hScard]⟩
            refine 𝒴.mpr                ⟨𝒵               x, fun hxJ => ?_⟩
            have hxS : x ∈ S := 𝔯                       hx
            have hxne : x ≠ j := 𝓌                      hx
            have hxB : x ∈ B := hJB hxJ
            have hxinter : x ∈ J ∩ (S ∩ B) := 𝒹.mpr                ⟨hxJ, 𝒹.mpr                ⟨hxS, hxB⟩⟩
            rw [hj] at hxinter
            exact hxne (𝓀.mp                    hxinter)
          calc ∑ S ∈ F.filter (fun S => (J ∩ (S ∩ B)).card = 1), fourier f S ^ 2
              ≤ ∑ S ∈ pairSet, fourier f S ^ 2 :=
                𝓁                                     hsub fun _ _ _ => sq_nonneg _
            _ ≤ ∑ j ∈ J, ∑ S ∈ ((𝒦           \ J).powersetCard (k - 1)).image (fun T => insert j T),
                  fourier f S ^ 2 :=
                sum_biUnion_le_sum _ _ _ (fun _ => sq_nonneg _)
            _ ≤ ∑ j ∈ J, ∑ T ∈ (𝒦           \ J).powersetCard (k - 1), fourier f (insert j T) ^ 2 := by
                refine 𝒰                 fun j _ => ?_
                exact sum_image_le_sum _ _ _ (fun _ => sq_nonneg _)
  have hstep2 :
      ∑ J ∈ B.powerset, (p ^ J.card * (1 - p) ^ (B.card - J.card)) *
        ∑ j ∈ J, ∑ T ∈ (𝒦           \ J).powersetCard (k - 1), fourier f (insert j T) ^ 2 ≤
      (5 : ℝ) ^ (k - 1) * (∑ j ∈ B, infCoord f j ^ 2) ^ (2 / 3 : ℝ) := by
    calc _ ≤ ∑ J ∈ B.powerset, (p ^ J.card * (1 - p) ^ (B.card - J.card)) *
              ((5 : ℝ) ^ (k - 1) * (∑ j ∈ B, infCoord f j ^ 2) ^ (2 / 3 : ℝ)) := by
            refine 𝒰                 fun J hJ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hJB : J ⊆ B := 𝓃.mp                   hJ
            have hdec := decoupled_energy_6_2 f (k - 1) J
            have hVle : ∑ j ∈ J, infCoord f j ^ 2 ≤ ∑ j ∈ B, infCoord f j ^ 2 :=
              𝓁                                     hJB fun _ _ _ => sq_nonneg _
            exact le_trans hdec (mul_le_mul_of_nonneg_left
              (𝒶                 (𝒞                 fun _ _ => sq_nonneg _) hVle (by norm_num))
              (by positivity))
      _ = (∑ J ∈ B.powerset, p ^ J.card * (1 - p) ^ (B.card - J.card)) *
            ((5 : ℝ) ^ (k - 1) * (∑ j ∈ B, infCoord f j ^ 2) ^ (2 / 3 : ℝ)) := by
            rw [← 𝓆             ]
      _ = (5 : ℝ) ^ (k - 1) * (∑ j ∈ B, infCoord f j ^ 2) ^ (2 / 3 : ℝ) := by
            rw [sum_powerset_bern, one_mul]
  have h3k_pos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
  have hcomb := le_trans hstep1 hstep2
  rw [one_div, inv_mul_le_iff₀ h3k_pos] at hcomb
  linarith

/-- Per-bucket `L_{2 - 1/k}` bound combining Hölder, `U_b` pooling cardinality, and `bucket_energy_bound`. -/
private lemma dyadic_bucket_norm_bound {n : ℕ} (f : (Fin n → Bool) → Bool) {k : ℕ} (hk2 : 2 ≤ k)
    (b : ℕ) (Bb Ub : Finset (Fin n)) (Ib Itilde : ℝ)
    (hB_sub_U : Bb ⊆ Ub)
    (hB_hi : ∀ j ∈ Bb, infCoord f j ≤ 1 / (2 : ℝ) ^ b)
    (hIb_eq : Ib = ∑ j ∈ Bb, infCoord f j)
    (hIt_nn : 0 ≤ Itilde)
    (hB_card : (Bb.card : ℝ) ≤ (2 : ℝ) ^ (b + 1) * Ib)
    (hU_card : (Ub.card : ℝ) ≤ (2 : ℝ) ^ (b + 1) * Itilde) :
    ∑ S ∈ (Ub.powersetCard k).filter (fun S => (S ∩ Bb).Nonempty),
        |fourier f S| ^ (2 - 1 / (k : ℝ)) ≤
      𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) *
        Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        Ib ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
  let F : Finset (Finset (Fin n)) := (Ub.powersetCard k).filter (fun S => (S ∩ Bb).Nonempty)
  change ∑ S ∈ F, |fourier f S| ^ (2 - 1 / (k : ℝ)) ≤ _
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hα : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hβ : (0 : ℝ) < (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    positivity
  have hαβ : 1 / (2 * (k : ℝ)) + (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) = 1 := by
    field_simp [ne_of_gt hkpos]; ring
  have hIb_nn : 0 ≤ Ib := hIb_eq ▸ 𝒞                 fun _ _ => infCoord_nonneg f _
  -- Step A: Hölder `(2k, 2k/(2k-1))` over `F`.
  have hHolder :
      ∑ S ∈ F, |fourier f S| ^ (2 - 1 / (k : ℝ)) ≤
        (F.card : ℝ) ^ (1 / (2 * (k : ℝ))) *
          (∑ S ∈ F, fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) := by
    have hrew : ∀ S : Finset (Fin n),
        |fourier f S| ^ (2 - 1 / (k : ℝ)) =
        (1 : ℝ) ^ (1 / (2 * (k : ℝ))) *
          (fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) := by
      intro S
      rw [𝓦            , one_mul, ← sq_abs, ← 𝒪                 |fourier f S| 2,
        ← 𝒯             (abs_nonneg _)]
      congr 1; field_simp [ne_of_gt hkpos]; ring
    simp_rw [hrew]
    have h := sum_rpow_mul_le F (fun _ => (1 : ℝ)) (fun S => fourier f S ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) hα hβ hαβ
    simpa [𝓉               , nsmul_eq_mul] using h
  -- Step B: Cardinality `|F| ≤ |Bb| · |Ub|^{k-1} ≤ 2^{k(b+1)} Itilde^{k-1} Ib`.
  have hcard_F : (F.card : ℝ) ≤ (2 : ℝ) ^ (k * (b + 1)) * Itilde ^ (k - 1) * Ib := by
    have hsub : F ⊆ Bb.biUnion (fun j =>
        (Ub.powersetCard (k - 1)).image (fun T => insert j T)) := by
      intro S hS
      have hSm := 𝒩.mp                 hS
      have hSU : S ⊆ Ub := (𝒻.mp                       hSm.1).1
      have hScard : S.card = k := (𝒻.mp                       hSm.1).2
      obtain ⟨j, hj⟩ := hSm.2
      have hjS := (𝒹.mp                hj).1
      have hjB := (𝒹.mp                hj).2
      refine 𝓑.mpr                  ⟨j, hjB, 𝓎.mpr               
        ⟨S.erase j, 𝒻.mpr                       ⟨𝓱                   (𝕁                   j S) hSU,
          by rw [𝓵                        hjS, hScard]⟩, 𝔀                   hjS⟩⟩
    have hnat : F.card ≤ Bb.card * Ub.card ^ (k - 1) := by
      calc F.card
          ≤ (Bb.biUnion (fun j => (Ub.powersetCard (k - 1)).image (fun T => insert j T))).card :=
            𝓠                   hsub
        _ ≤ ∑ j ∈ Bb, ((Ub.powersetCard (k - 1)).image (fun T => insert j T)).card :=
            𝓹                     
        _ ≤ ∑ _ ∈ Bb, Ub.card ^ (k - 1) := by
            refine 𝒰                 fun j _ => ?_
            calc ((Ub.powersetCard (k - 1)).image (fun T => insert j T)).card
                ≤ (Ub.powersetCard (k - 1)).card := 𝕌                   
              _ = Ub.card.choose (k - 1) := 𝕆                        _ _
              _ ≤ Ub.card ^ (k - 1) := Nat.choose_le_pow Ub.card (k - 1)
        _ = Bb.card * Ub.card ^ (k - 1) := by rw [𝓉               , smul_eq_mul]
    have hreal : (F.card : ℝ) ≤ (Bb.card : ℝ) * (Ub.card : ℝ) ^ (k - 1) := by
      exact_mod_cast hnat
    have hpow_le : (Ub.card : ℝ) ^ (k - 1) ≤ ((2 : ℝ) ^ (b + 1) * Itilde) ^ (k - 1) :=
      pow_le_pow_left₀ (𝓚               _) hU_card (k - 1)
    calc (F.card : ℝ)
        ≤ ((2 : ℝ) ^ (b + 1) * Ib) * ((2 : ℝ) ^ (b + 1) * Itilde) ^ (k - 1) :=
          le_trans hreal (mul_le_mul hB_card hpow_le (by positivity) (by positivity))
      _ = ((2 : ℝ) ^ (b + 1) * ((2 : ℝ) ^ (b + 1)) ^ (k - 1)) * Itilde ^ (k - 1) * Ib := by
          rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (k * (b + 1)) * Itilde ^ (k - 1) * Ib := by
          congr 2
          rw [← pow_succ', ← pow_mul]
          have : (k - 1) + 1 = k := by omega
          rw [this, mul_comm]
  have hcard_rpow : (F.card : ℝ) ^ (1 / (2 * (k : ℝ))) ≤
      𝒱         2 * (2 : ℝ) ^ ((b : ℝ) / 2) *
        Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        Ib ^ (1 / (2 * (k : ℝ))) := by
    calc (F.card : ℝ) ^ (1 / (2 * (k : ℝ)))
        ≤ ((2 : ℝ) ^ (k * (b + 1)) * Itilde ^ (k - 1) * Ib) ^ (1 / (2 * (k : ℝ))) :=
          𝒶                 (𝓚               _) hcard_F (le_of_lt hα)
      _ = ((2 : ℝ) ^ (k * (b + 1))) ^ (1 / (2 * (k : ℝ))) *
          (Itilde ^ (k - 1)) ^ (1 / (2 * (k : ℝ))) *
          Ib ^ (1 / (2 * (k : ℝ))) := by
          rw [𝓏             (by positivity) hIb_nn, 𝓏             (by positivity) (by positivity)]
      _ = 𝒱         2 * (2 : ℝ) ^ ((b : ℝ) / 2) *
          Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
          Ib ^ (1 / (2 * (k : ℝ))) := by
          have h2p : ((2 : ℝ) ^ (k * (b + 1))) ^ (1 / (2 * (k : ℝ))) =
              𝒱         2 * (2 : ℝ) ^ ((b : ℝ) / 2) := by
            rw [← 𝒪                 (2 : ℝ) (k * (b + 1)), ← 𝒯             (by norm_num),
              𝔒                , ← 𝓥             (by norm_num : (0 : ℝ) < 2)]
            congr 1
            push_cast
            field_simp [ne_of_gt hkpos]; ring
          have hItp : (Itilde ^ (k - 1)) ^ (1 / (2 * (k : ℝ))) =
              Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) := by
            rw [← 𝒪                 Itilde (k - 1), ← 𝒯             hIt_nn]
            congr 1
            rw [𝔚            (by omega), 𝓾           ]
            ring
          rw [h2p, hItp]
  -- Step C: Energy bound `(∑_F f̂²)^{(2k-1)/(2k)} ≤ 3 k 5^{k-1} · 2^{-b/2} Ib^{1/2}`.
  set Vb := ∑ j ∈ Bb, infCoord f j ^ 2
  have hVb_nn : 0 ≤ Vb := 𝒞                 fun _ _ => sq_nonneg _
  have hVb_le : Vb ≤ (1 / (2 : ℝ) ^ b) * Ib := by
    rw [hIb_eq, 𝒳             ]
    refine 𝒰                 fun j hj => ?_
    have hj_hi : infCoord f j ≤ 1 / (2 : ℝ) ^ b := hB_hi j hj
    have hj_nn : 0 ≤ infCoord f j := infCoord_nonneg f j
    nlinarith
  have hSb_rpow :
      (∑ S ∈ F, fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) ≤
        (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * (2 : ℝ) ^ (-(b : ℝ) / 2) * Ib ^ (1 / 2 : ℝ) := by
    have hSb_nn : 0 ≤ ∑ S ∈ F, fourier f S ^ 2 := 𝒞                 fun _ _ => sq_nonneg _
    have hC_ge1 : (1 : ℝ) ≤ 3 * (k : ℝ) * (5 : ℝ) ^ (k - 1) := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hβ_le1 : (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hVb_step :
        (∑ S ∈ F, fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) ≤
          (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * Vb ^ (1 / 2 : ℝ) := by
      by_cases hV1 : Vb ≤ 1
      · have hE := bucket_energy_bound f hk2 Bb Ub hB_sub_U
        calc (∑ S ∈ F, fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)))
            ≤ (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1) * Vb ^ (2 / 3 : ℝ)) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) :=
              𝒶                 hSb_nn hE (le_of_lt hβ)
          _ = (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) *
                Vb ^ ((2 * (k : ℝ) - 1) / (3 * (k : ℝ))) := by
              rw [𝓏             (by positivity) (𝒬                hVb_nn _),
                ← 𝒯             hVb_nn]
              congr 2; field_simp [ne_of_gt hkpos]
          _ ≤ (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * Vb ^ (1 / 2 : ℝ) := by
              have h1 : (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) ≤
                  3 * (k : ℝ) * (5 : ℝ) ^ (k - 1) := by
                calc _ ≤ (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) ^ (1 : ℝ) :=
                      𝓫                                hC_ge1 hβ_le1
                  _ = 3 * (k : ℝ) * (5 : ℝ) ^ (k - 1) := 𝓣             _
              have h2 : Vb ^ ((2 * (k : ℝ) - 1) / (3 * (k : ℝ))) ≤ Vb ^ (1 / 2 : ℝ) := by
                by_cases hV0 : Vb = 0
                · rw [hV0]
                  have hexp_pos : (0 : ℝ) < (2 * (k : ℝ) - 1) / (3 * (k : ℝ)) := by
                    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                    have : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
                    positivity
                  rw [𝓈              (ne_of_gt hexp_pos), 𝓈              (by norm_num)]
                · have hexp_ge : (1 / 2 : ℝ) ≤ (2 * (k : ℝ) - 1) / (3 * (k : ℝ)) := by
                    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                    linarith
                  exact 𝕕                                (lt_of_le_of_ne hVb_nn (Ne.symm hV0)) hV1 hexp_ge
              exact mul_le_mul h1 h2 (𝒬                hVb_nn _) (by positivity)
      · push Not at hV1
        have hPar : ∑ S ∈ F, fourier f S ^ 2 ≤ 1 := by
          calc ∑ S ∈ F, fourier f S ^ 2
              ≤ ∑ S : Finset (Fin n), fourier f S ^ 2 :=
                𝓍                                fun _ => sq_nonneg _
            _ = 1 := parseval_bool f
        have h1 : (∑ S ∈ F, fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) ≤ 1 := by
          calc _ ≤ (1 : ℝ) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) :=
                𝒶                 hSb_nn hPar (le_of_lt hβ)
            _ = 1 := 𝓦             _
        have hVge : (1 : ℝ) ≤ Vb ^ (1 / 2 : ℝ) := by
          calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := (𝓦             _).symm
            _ ≤ Vb ^ (1 / 2 : ℝ) := 𝒶                 zero_le_one (le_of_lt hV1) (by norm_num)
        nlinarith
    have hVhalf : Vb ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℝ) / 2) * Ib ^ (1 / 2 : ℝ) := by
      calc Vb ^ (1 / 2 : ℝ)
          ≤ ((1 / (2 : ℝ) ^ b) * Ib) ^ (1 / 2 : ℝ) :=
            𝒶                 hVb_nn hVb_le (by norm_num)
        _ = (1 / (2 : ℝ) ^ b) ^ (1 / 2 : ℝ) * Ib ^ (1 / 2 : ℝ) :=
            𝓏             (by positivity) hIb_nn
        _ = (2 : ℝ) ^ (-(b : ℝ) / 2) * Ib ^ (1 / 2 : ℝ) := by
            congr 1
            rw [one_div, ← 𝒪                 (2 : ℝ) b, ← 𝕔             (by norm_num),
              ← 𝒯             (by norm_num)]
            congr 1; ring
    calc (∑ S ∈ F, fourier f S ^ 2) ^ ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)))
        ≤ (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * Vb ^ (1 / 2 : ℝ) := hVb_step
      _ ≤ (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * ((2 : ℝ) ^ (-(b : ℝ) / 2) * Ib ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hVhalf (by positivity)
      _ = (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * (2 : ℝ) ^ (-(b : ℝ) / 2) * Ib ^ (1 / 2 : ℝ) := by ring
  -- Combine Steps A + B + C (cancelling `2^{b/2} · 2^{-b/2} = 1`).
  have h2cancel : (2 : ℝ) ^ ((b : ℝ) / 2) * (2 : ℝ) ^ (-(b : ℝ) / 2) = 1 := by
    rw [← 𝓥             (by norm_num : (0 : ℝ) < 2)]
    have : (b : ℝ) / 2 + -(b : ℝ) / 2 = 0 := by ring
    rw [this, 𝕓             ]
  have hIb_merge : Ib ^ (1 / (2 * (k : ℝ))) * Ib ^ (1 / 2 : ℝ) =
      Ib ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
    rw [← 𝓳              hIb_nn]
    · congr 1; field_simp [ne_of_gt hkpos]; ring
    · positivity
  calc ∑ S ∈ F, |fourier f S| ^ (2 - 1 / (k : ℝ))
      ≤ (𝒱         2 * (2 : ℝ) ^ ((b : ℝ) / 2) *
          Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * Ib ^ (1 / (2 * (k : ℝ)))) *
        ((3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * (2 : ℝ) ^ (-(b : ℝ) / 2) * Ib ^ (1 / 2 : ℝ)) :=
        le_trans hHolder (mul_le_mul hcard_rpow hSb_rpow
          (𝒬                (𝒞                 fun _ _ => sq_nonneg _) _) (by positivity))
    _ = 𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) *
        ((2 : ℝ) ^ ((b : ℝ) / 2) * (2 : ℝ) ^ (-(b : ℝ) / 2)) *
        Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        (Ib ^ (1 / (2 * (k : ℝ))) * Ib ^ (1 / 2 : ℝ)) := by ring
    _ = 𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) *
        Itilde ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        Ib ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := by rw [h2cancel, mul_one, hIb_merge]

/-- **Single-Exponential Level-`k` `L_{2 - 1/k}` Spectral Norm Theorem**:
For every `n`, every Boolean function `f : (Fin n → Bool) → Bool`, and every `k ≥ 1`:
`∑_{|S| = k} |f̂(S)|^{2 - 1/k} ≤ 2 · k · 5^k · I(f)`. -/
theorem level_k_norm_bound {n : ℕ} (f : (Fin n → Bool) → Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
        |fourier f S| ^ (2 - 1 / (k : ℝ)) ≤
      2 * (k : ℝ) * (5 : ℝ) ^ k * totalInfluence f := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [𝓾           , div_one, pow_one, mul_one]
    have hnorm : (2 : ℝ) - 1 = 1 := by norm_num
    simp_rw [hnorm, 𝓣            ]
    have hfilter : 𝒦.filter           (fun S : Finset (Fin n) => S.card = 1) =
        𝒦.image           (fun i : Fin n => ({i} : Finset (Fin n))) := by
      ext S
      simp only [𝒩                , 𝒵              , true_and, 𝓎               ,
        𝓢                 ]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    rw [hfilter, 𝓔                (fun _ _ _ _ h => 𝓯                          h)]
    calc ∑ i : Fin n, |fourier f {i}|
        ≤ ∑ i : Fin n, infCoord f i :=
          𝒰                 fun i _ => abs_fourier_le_infCoord f {i} i (𝓓                         i)
      _ = totalInfluence f := sum_infCoord_eq_totalInfluence f
      _ ≤ 2 * 5 * totalInfluence f := by
          have hI := sum_infCoord_eq_totalInfluence f ▸ 𝒞                 fun i _ => infCoord_nonneg f i
          linarith
  · have hk2 : 2 ≤ k := by omega
    -- Choose finite bucket horizon `M` covering all coordinates with `infCoord f i > 0`.
    have hexM : ∃ M : ℕ, ∀ i : Fin n, 0 < infCoord f i → (1 / (2 : ℝ) ^ M) < infCoord f i := by
      let posSet := 𝒦.filter           (fun i : Fin n => 0 < infCoord f i)
      by_cases hne : posSet.Nonempty
      · obtain ⟨i₀, hi₀, hmin⟩ := 𝔾                       posSet (infCoord f) hne
        have hpos : 0 < infCoord f i₀ := (𝒩.mp                 hi₀).2
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / infCoord f i₀)
        refine ⟨M, fun i hi => ?_⟩
        have hle : infCoord f i₀ ≤ infCoord f i := hmin i (𝒩.mpr                 ⟨𝒵               i, hi⟩)
        have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
        have hgt : 1 / infCoord f i₀ < (2 : ℝ) ^ M := lt_trans hM hpow
        have h1 : 1 / (2 : ℝ) ^ M < infCoord f i₀ := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hgt
          linarith
        exact lt_of_lt_of_le h1 hle
      · refine ⟨1, fun i hi => ?_⟩
        exact absurd ⟨i, 𝒩.mpr                 ⟨𝒵               i, hi⟩⟩ hne
    obtain ⟨M, hM⟩ := hexM
    -- Define dyadic buckets `B b = {i : 2^{-(b+1)} < I_i ≤ 2^{-b}}` for `b < M`, and `U b = ⋃_{a ≤ b} B a`.
    let B : ℕ → Finset (Fin n) := fun b =>
      𝒦.filter           (fun i => (1 / (2 : ℝ) ^ (b + 1)) < infCoord f i ∧ infCoord f i ≤ 1 / (2 : ℝ) ^ b)
    let U : ℕ → Finset (Fin n) := fun b => (𝒢            (b + 1)).biUnion B
    let Ib : ℕ → ℝ := fun b => ∑ i ∈ B b, infCoord f i
    let Itilde : ℕ → ℝ := fun b => ∑ a ∈ 𝒢            (b + 1), (1 / (2 : ℝ) ^ (b - a)) * Ib a
    -- Every coordinate with `I_i > 0` lies in a unique bucket `b < M`.
    have hB_cover : ∀ i : Fin n, 0 < infCoord f i → ∃ b ∈ 𝒢            M, i ∈ B b := by
      intro i hi
      have hex : ∃ b : ℕ, b < M ∧ (1 / (2 : ℝ) ^ (b + 1)) < infCoord f i := by
        by_cases hM0 : M = 0
        · subst hM0
          have h1 := hM i hi
          have h2 := infCoord_le_one f i
          norm_num at h1; linarith
        · refine ⟨M - 1, by omega, ?_⟩
          have hEq : M - 1 + 1 = M := by omega
          rw [hEq]
          exact hM i hi
      let b := Nat.find hex
      have hb_spec := Nat.find_spec hex
      have hb_lt : b < M := hb_spec.1
      have hb_lo : 1 / (2 : ℝ) ^ (b + 1) < infCoord f i := hb_spec.2
      have hb_hi : infCoord f i ≤ 1 / (2 : ℝ) ^ b := by
        by_cases hb0 : b = 0
        · rw [hb0]; norm_num; exact infCoord_le_one f i
        · have hprev := Nat.find_min hex (show b - 1 < b by omega)
          push Not at hprev
          have := hprev (by omega)
          have hEq : b - 1 + 1 = b := by omega
          rwa [hEq] at this
      exact ⟨b, 𝒽.mpr                hb_lt, 𝒩.mpr                 ⟨𝒵               i, hb_lo, hb_hi⟩⟩
    have hB_disj : Set.PairwiseDisjoint (↑(𝒢            M) : Set ℕ) B := by
      intro a _ b _ hab
      change Disjoint (B a) (B b)
      rw [𝕂                   ]
      intro i ha hb
      have ha' := (𝒩.mp                 ha).2
      have hb' := (𝒩.mp                 hb).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := by
          exact_mod_cast 𝔈                    (by norm_num) (show a + 1 ≤ b by omega)
        have hdiv : 1 / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ (a + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        linarith
      · have hle : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := by
          exact_mod_cast 𝔈                    (by norm_num) (show b + 1 ≤ a by omega)
        have hdiv : 1 / (2 : ℝ) ^ a ≤ 1 / (2 : ℝ) ^ (b + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        linarith
    have hIb_sum : ∑ b ∈ 𝒢            M, Ib b ≤ totalInfluence f := by
      rw [← sum_infCoord_eq_totalInfluence]
      dsimp [Ib]
      rw [← 𝔦                  hB_disj]
      exact 𝓍                                (infCoord_nonneg f)
    have hItilde_sum : ∑ b ∈ 𝒢            M, Itilde b ≤ 2 * totalInfluence f := by
      have hgeom : ∀ a ∈ 𝒢            M,
          ∑ b ∈ (𝒢            M).filter (fun b => a ≤ b), (1 / (2 : ℝ) ^ (b - a)) ≤ 2 := by
        intro a _
        have hsub : (𝒢            M).filter (fun b => a ≤ b) =
            (𝒢            (M - a)).image (fun d => a + d) := by
          ext b
          simp only [𝒩                , 𝒽               , 𝓎               ]
          constructor
          · rintro ⟨hbM, hab⟩; exact ⟨b - a, by omega, by omega⟩
          · rintro ⟨d, hd, rfl⟩; omega
        rw [hsub, 𝓔                (fun _ _ _ _ h => by omega)]
        have hrew : ∀ d : ℕ, (1 / (2 : ℝ) ^ (a + d - a)) = ((1 / 2 : ℝ)) ^ d := by
          intro d; rw [Nat.add_sub_cancel_left, one_div_pow]
        simp_rw [hrew]
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hgeom_eq : ((1 / 2 : ℝ) ^ (M - a) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (M - a) := by ring
        rw [hgeom_eq]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M - a) := by positivity
        linarith
      have hswap : ∑ b ∈ 𝒢            M, Itilde b =
          ∑ a ∈ 𝒢            M, Ib a *
            ∑ b ∈ (𝒢            M).filter (fun b => a ≤ b), (1 / (2 : ℝ) ^ (b - a)) := by
        dsimp [Itilde]
        have h1 : ∀ b ∈ 𝒢            M,
            ∑ a ∈ 𝒢            (b + 1), (1 / (2 : ℝ) ^ (b - a)) * Ib a =
            ∑ a ∈ 𝒢            M, if a ≤ b then (1 / (2 : ℝ) ^ (b - a)) * Ib a else 0 := by
          intro b hb
          have hM' : b < M := 𝒽.mp                hb
          rw [← 𝓅                ]
          congr 1; ext a; simp only [𝒽               , 𝒩                ]; omega
        rw [𝒜                rfl h1, 𝓇              ]
        refine 𝒜                rfl fun a _ => ?_
        rw [← 𝓅                , 𝒳             ]
        refine 𝒜                rfl fun b _ => by ring
      rw [hswap]
      calc ∑ a ∈ 𝒢            M, Ib a *
              ∑ b ∈ (𝒢            M).filter (fun b => a ≤ b), (1 / (2 : ℝ) ^ (b - a))
          ≤ ∑ a ∈ 𝒢            M, Ib a * 2 :=
            𝒰                 fun a ha => mul_le_mul_of_nonneg_left (hgeom a ha)
              (𝒞                 fun _ _ => infCoord_nonneg f _)
        _ = 2 * ∑ a ∈ 𝒢            M, Ib a := by rw [← 𝓆             , mul_comm]
        _ ≤ 2 * totalInfluence f := by linarith
    -- Bucket cardinality bounds: `|B b| ≤ 2^{b+1} Ib b` and `|U b| ≤ 2^{b+1} Itilde b`.
    have hB_card : ∀ b : ℕ, ((B b).card : ℝ) ≤ (2 : ℝ) ^ (b + 1) * Ib b := by
      intro b
      have h1 : ((B b).card : ℝ) * (1 / (2 : ℝ) ^ (b + 1)) ≤ Ib b := by
        dsimp [Ib]
        rw [← nsmul_eq_mul, ← 𝓉               ]
        exact 𝒰                 fun i hi => le_of_lt (𝒩.mp                 hi).2.1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (b + 1) := by positivity
      calc ((B b).card : ℝ) = ((B b).card : ℝ) * (1 / (2 : ℝ) ^ (b + 1)) * (2 : ℝ) ^ (b + 1) := by
            field_simp [ne_of_gt hpos]
        _ ≤ Ib b * (2 : ℝ) ^ (b + 1) := mul_le_mul_of_nonneg_right h1 hpos.le
        _ = (2 : ℝ) ^ (b + 1) * Ib b := mul_comm _ _
    have hU_card : ∀ b : ℕ, ((U b).card : ℝ) ≤ (2 : ℝ) ^ (b + 1) * Itilde b := by
      intro b
      have hnat : (U b).card ≤ ∑ a ∈ 𝒢            (b + 1), (B a).card := 𝓹                     
      have hreal : ((U b).card : ℝ) ≤ ∑ a ∈ 𝒢            (b + 1), ((B a).card : ℝ) := by
        exact_mod_cast hnat
      calc ((U b).card : ℝ)
          ≤ ∑ a ∈ 𝒢            (b + 1), (2 : ℝ) ^ (a + 1) * Ib a :=
            le_trans hreal (𝒰                 fun a _ => hB_card a)
        _ = (2 : ℝ) ^ (b + 1) * Itilde b := by
            dsimp [Itilde]
            rw [𝒳             ]
            refine 𝒜                rfl fun a ha => ?_
            have hab : a ≤ b := Nat.lt_succ_iff.mp (𝒽.mp                ha)
            have hpow : (2 : ℝ) ^ (b + 1) * (1 / (2 : ℝ) ^ (b - a)) = (2 : ℝ) ^ (a + 1) := by
              have hEq : b + 1 = (b - a) + (a + 1) := by omega
              rw [hEq, pow_add]
              have hpos : (2 : ℝ) ^ (b - a) ≠ 0 := by positivity
              field_simp [hpos]
            rw [← mul_assoc, hpow]
    -- Every size-`k` set `S` with `fourier f S ≠ 0` belongs to `F b` for some `b < M`
    -- (taking `b` = max bucket index of coordinates in `S`).
    let Fb : ℕ → Finset (Finset (Fin n)) := fun b =>
      ((U b).powersetCard k).filter (fun S => (S ∩ B b).Nonempty)
    have hcover_S : ∀ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
        fourier f S ≠ 0 → ∃ b ∈ 𝒢            M, S ∈ Fb b := by
      intro S hS hne
      have hScard : S.card = k := (𝒩.mp                 hS).2
      have hSne : S.Nonempty := 𝓗.mp               (by omega)
      have hall_pos : ∀ i ∈ S, 0 < infCoord f i := by
        intro i hi
        have hpos : 0 < |fourier f S| := abs_pos.mpr hne
        exact lt_of_lt_of_le hpos (abs_fourier_le_infCoord f S i hi)
      let buck : Fin n → ℕ := fun i =>
        if h : 0 < infCoord f i then Classical.choose (hB_cover i h) else 0
      have hbuck_spec : ∀ i ∈ S, buck i < M ∧ i ∈ B (buck i) := by
        intro i hi
        have hpos := hall_pos i hi
        dsimp [buck]
        rw [dif_pos hpos]
        have hs := Classical.choose_spec (hB_cover i hpos)
        exact ⟨𝒽.mp                hs.1, hs.2⟩
      obtain ⟨i₀, hi₀S, hmax⟩ := 𝕀                       S buck hSne
      let b := buck i₀
      refine ⟨b, 𝒽.mpr                (hbuck_spec i₀ hi₀S).1, ?_⟩
      refine 𝒩.mpr                 ⟨𝒻.mpr                       ⟨fun j hj => ?_, hScard⟩,
        ⟨i₀, 𝒹.mpr                ⟨hi₀S, (hbuck_spec i₀ hi₀S).2⟩⟩⟩
      exact 𝓑.mpr                  ⟨buck j, 𝒽.mpr                (Nat.lt_succ_of_le (hmax j hj)),
        (hbuck_spec j hj).2⟩
    -- Per-bucket bound on `∑_{S ∈ Fb b} |f̂(S)|^{2 - 1/k}` via `dyadic_bucket_norm_bound`.
    have hFb_bound : ∀ b ∈ 𝒢            M,
        ∑ S ∈ Fb b, |fourier f S| ^ (2 - 1 / (k : ℝ)) ≤
          𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) *
            (Itilde b) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
            (Ib b) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := fun b _ =>
      dyadic_bucket_norm_bound f hk2 b (B b) (U b) (Ib b) (Itilde b)
        (𝔨                            B (𝒽.mpr                (Nat.lt_succ_self b)))
        (fun j hj => (𝒩.mp                 hj).2.2)
        rfl
        (𝒞                 fun a _ => mul_nonneg (by positivity)
          (𝒞                 fun _ _ => infCoord_nonneg f _))
        (hB_card b) (hU_card b)
    -- Final sum over `b ∈ range M` via Hölder `(2k/(k-1), 2k/(k+1))`.
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hsum_cover :
        ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
            |fourier f S| ^ (2 - 1 / (k : ℝ)) ≤
        ∑ b ∈ 𝒢            M, ∑ S ∈ Fb b, |fourier f S| ^ (2 - 1 / (k : ℝ)) := by
      let nz := (𝒦.filter           (fun S : Finset (Fin n) => S.card = k)).filter
        (fun S => fourier f S ≠ 0)
      have hnz : ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
            |fourier f S| ^ (2 - 1 / (k : ℝ)) =
          ∑ S ∈ nz, |fourier f S| ^ (2 - 1 / (k : ℝ)) := by
        conv_rhs =>
          dsimp [nz]
          rw [𝓅                ]
        refine 𝒜                rfl fun S _ => ?_
        by_cases h0 : fourier f S = 0
        · have hexp : (2 : ℝ) - 1 / (k : ℝ) ≠ 0 := by
            have : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast (show 1 ≤ k by omega))
            linarith
          rw [if_neg (not_not.mpr h0), h0, abs_zero, 𝓈              hexp]
        · simp [h0]
      rw [hnz]
      have hsub : nz ⊆ (𝒢            M).biUnion Fb := by
        intro S hS
        have h1 := 𝒩.mp                 hS
        obtain ⟨b, hbM, hSFb⟩ := hcover_S S h1.1 h1.2
        exact 𝓑.mpr                  ⟨b, hbM, hSFb⟩
      calc ∑ S ∈ nz, |fourier f S| ^ (2 - 1 / (k : ℝ))
          ≤ ∑ S ∈ (𝒢            M).biUnion Fb, |fourier f S| ^ (2 - 1 / (k : ℝ)) :=
            𝓁                                     hsub fun _ _ _ => 𝒬                (abs_nonneg _) _
        _ ≤ ∑ b ∈ 𝒢            M, ∑ S ∈ Fb b, |fourier f S| ^ (2 - 1 / (k : ℝ)) :=
            sum_biUnion_le_sum _ _ _ fun _ => 𝒬                (abs_nonneg _) _
    have hInn : 0 ≤ totalInfluence f :=
      sum_infCoord_eq_totalInfluence f ▸ 𝒞                 fun _ _ => infCoord_nonneg f _
    have hHolder_b :
        ∑ b ∈ 𝒢            M,
            (Itilde b) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
            (Ib b) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) ≤
          𝒱         2 * totalInfluence f := by
      have hp : (0 : ℝ) < ((k : ℝ) - 1) / (2 * (k : ℝ)) := by positivity
      have hq : (0 : ℝ) < ((k : ℝ) + 1) / (2 * (k : ℝ)) := by positivity
      have hpq : ((k : ℝ) - 1) / (2 * (k : ℝ)) + ((k : ℝ) + 1) / (2 * (k : ℝ)) = 1 := by
        field_simp [ne_of_gt hkpos]; ring
      have h1 := sum_rpow_mul_le (𝒢            M) Itilde Ib
        (fun b _ => 𝒞                 fun a _ => mul_nonneg (by positivity)
          (𝒞                 fun _ _ => infCoord_nonneg f _))
        (fun b _ => 𝒞                 fun _ _ => infCoord_nonneg f _) hp hq hpq
      calc ∑ b ∈ 𝒢            M,
              (Itilde b) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
              (Ib b) ^ (((k : ℝ) + 1) / (2 * (k : ℝ)))
          ≤ (∑ b ∈ 𝒢            M, Itilde b) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
            (∑ b ∈ 𝒢            M, Ib b) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := h1
        _ ≤ (2 * totalInfluence f) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
            (totalInfluence f) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) :=
            mul_le_mul
              (𝒶                 (𝒞                 fun b _ => 𝒞                 fun a _ =>
                mul_nonneg (by positivity) (𝒞                 fun _ _ => infCoord_nonneg f _))
                hItilde_sum (le_of_lt hp))
              (𝒶                 (𝒞                 fun b _ => 𝒞                 fun _ _ => infCoord_nonneg f _)
                hIb_sum (le_of_lt hq))
              (𝒬                (𝒞                 fun b _ => 𝒞                 fun _ _ => infCoord_nonneg f _) _)
              (𝒬                (by positivity) _)
        _ = (2 : ℝ) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * totalInfluence f := by
            rw [𝓏             (by norm_num) hInn, mul_assoc, ← 𝓳              hInn (by linarith),
              hpq, 𝓣            ]
        _ ≤ 𝒱         2 * totalInfluence f := by
            refine mul_le_mul_of_nonneg_right ?_ hInn
            rw [𝔒                ]
            refine 𝓫                                (by norm_num) ?_
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hconst : 𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * 𝒱         2 ≤
        2 * (k : ℝ) * (5 : ℝ) ^ k := by
      have hsq2 : 𝒱         2 * 𝒱         2 = 2 := 𝕗                  (by norm_num)
      have h5k : (5 : ℝ) ^ k = 5 * (5 : ℝ) ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hrew : 𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * 𝒱         2 =
          (𝒱         2 * 𝒱         2) * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) := by ring
      rw [hrew, hsq2, h5k]
      have : (0 : ℝ) ≤ (k : ℝ) * (5 : ℝ) ^ (k - 1) := by positivity
      linarith
    calc ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
            |fourier f S| ^ (2 - 1 / (k : ℝ))
        ≤ ∑ b ∈ 𝒢            M,
            𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) *
              ((Itilde b) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
               (Ib b) ^ (((k : ℝ) + 1) / (2 * (k : ℝ)))) := by
          refine le_trans hsum_cover (𝒰                 fun b hb => ?_)
          have := hFb_bound b hb
          linarith
      _ = 𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) *
            ∑ b ∈ 𝒢            M,
              (Itilde b) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
              (Ib b) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) := by rw [← 𝒳             ]
      _ ≤ 𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * (𝒱         2 * totalInfluence f) :=
          mul_le_mul_of_nonneg_left hHolder_b (by positivity)
      _ = (𝒱         2 * (3 * (k : ℝ) * (5 : ℝ) ^ (k - 1)) * 𝒱         2) * totalInfluence f := by ring
      _ ≤ 2 * (k : ℝ) * (5 : ℝ) ^ k * totalInfluence f :=
          mul_le_mul_of_nonneg_right hconst hInn

/-! ### Part 5: Super-Quadratic Tail Closure (`H1` with `C₁ = 77760`) -/

private lemma tail_term_le {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu0 : 0 ≤ u) :
    u ^ 2 * max 0 (𝒾         2 (1 / u ^ 2) - 6 * (k : ℝ) ^ 2) ≤
      10 * (k : ℝ) ^ 2 * (1 / (8 : ℝ) ^ k) * u ^ (2 - 1 / (k : ℝ)) := by
  by_cases hu : u = 0
  · subst hu; simp; positivity
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    by_cases hlog : 𝒾         2 (1 / u ^ 2) ≤ 6 * (k : ℝ) ^ 2
    · rw [max_eq_left (by linarith), mul_zero]
      positivity
    · push Not at hlog
      have hmax : max 0 (𝒾         2 (1 / u ^ 2) - 6 * (k : ℝ) ^ 2) ≤ 𝒾         2 (1 / u ^ 2) := by
        rw [max_eq_right (by linarith)]
        have : (0 : ℝ) ≤ 6 * (k : ℝ) ^ 2 := by positivity
        linarith
      -- Since `log₂(1/u²) > 6 k²`, we have `u² < 2^{-6 k²}`, so `t = u^{1/k} < 8^{-k}`.
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      set t := u ^ (1 / (k : ℝ))
      have htpos : 0 < t := 𝓜                    hupos _
      have ht_pow : t ^ (2 * k) = u ^ 2 := by
        dsimp [t]
        rw [← 𝒪                 _ (2 * k), ← 𝒯             hu0]
        have : (1 / (k : ℝ)) * ((2 * k : ℕ) : ℝ) = 2 := by
          push_cast; field_simp [ne_of_gt hkpos]
        rw [this, 𝔖            ]
      have ht_le : t ≤ 1 / (8 : ℝ) ^ k := by
        have h2pow : (2 : ℝ) ^ (6 * k ^ 2) < 1 / u ^ 2 := by
          have h1 : (6 * (k : ℝ) ^ 2) * 𝒸        2 < 𝒸        (1 / u ^ 2) := by
            rw [𝒾        ] at hlog
            exact (lt_div_iff₀ (𝔙            (by norm_num))).mp hlog
          have h2 := 𝕞.mpr               h1
          rw [𝓼            (one_div_pos.mpr (sq_pos_of_pos hupos))] at h2
          have h3 : 𝓒        ((6 * (k : ℝ) ^ 2) * 𝒸        2) = (2 : ℝ) ^ (6 * k ^ 2) := by
            rw [show (6 * (k : ℝ) ^ 2) = ((6 * k ^ 2 : ℕ) : ℝ) by push_cast; ring,
              𝓭               , 𝓼            (by norm_num)]
          rwa [h3] at h2
        have hlt : t ^ (2 * k) < (1 / (8 : ℝ) ^ k) ^ (2 * k) := by
          rw [ht_pow]
          have h8 : (1 / (8 : ℝ) ^ k) ^ (2 * k) = 1 / (2 : ℝ) ^ (6 * k ^ 2) := by
            rw [one_div_pow, ← pow_mul]
            have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            rw [this, ← pow_mul]
            congr 2; ring
          rw [h8]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (6 * k ^ 2) := by positivity
          have hu2pos : (0 : ℝ) < u ^ 2 := sq_pos_of_pos hupos
          rw [lt_div_iff₀ hu2pos] at h2pow
          rw [lt_div_iff₀ h2pos]
          linarith
        have h2k_ne : 2 * k ≠ 0 := by omega
        by_contra hgt
        push Not at hgt
        have := pow_le_pow_left₀ (by positivity) (le_of_lt hgt) (2 * k)
        linarith
      -- Elementary bound: `t * log₂(1/t) ≤ 5 k · 8^{-k}` for `0 < t ≤ 8^{-k}`.
      have htlog : t * 𝒾         2 (1 / t) ≤ 5 * (k : ℝ) * (1 / (8 : ℝ) ^ k) := by
        set s := (1 / (8 : ℝ) ^ k) / t
        have hs1 : 1 ≤ s := (one_le_div htpos).mpr ht_le
        have h8pos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
        have h1t : 1 / t = (8 : ℝ) ^ k * s := by
          dsimp [s]; field_simp [ne_of_gt htpos, ne_of_gt h8pos]
        have hln : 𝒸        (1 / t) ≤ 3 * (k : ℝ) * 𝒸        2 + s := by
          rw [h1t, 𝕚            (ne_of_gt h8pos) (by linarith), 𝔘           ]
          have hln8 : 𝒸        8 = 3 * 𝒸        2 := by
            have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            rw [this, 𝔘           ]; norm_num
          have hls : 𝒸        s ≤ s - 1 := 𝓴                          (by linarith)
          rw [hln8]
          linarith
        have ht_eq : t = (1 / (8 : ℝ) ^ k) / s := by
          dsimp [s]; field_simp [ne_of_gt htpos, ne_of_gt h8pos]
        have hprod : t * 𝒸        (1 / t) ≤ (1 / (8 : ℝ) ^ k) * (3 * (k : ℝ) * 𝒸        2 + 1) := by
          calc t * 𝒸        (1 / t)
              ≤ t * (3 * (k : ℝ) * 𝒸        2 + s) := mul_le_mul_of_nonneg_left hln htpos.le
            _ = (1 / (8 : ℝ) ^ k) * (3 * (k : ℝ) * 𝒸        2 / s + 1) := by
                rw [ht_eq]; field_simp [show s ≠ 0 by linarith]
            _ ≤ (1 / (8 : ℝ) ^ k) * (3 * (k : ℝ) * 𝒸        2 + 1) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hdiv : 3 * (k : ℝ) * 𝒸        2 / s ≤ 3 * (k : ℝ) * 𝒸        2 :=
                  div_le_self (by positivity) hs1
                linarith
        have hlog2_pos : (0 : ℝ) < 𝒸        2 := 𝔙            (by norm_num)
        have hlog2_gt : (1 / 2 : ℝ) < 𝒸        2 := by linarith [𝕙                 ]
        rw [𝒾        , ← mul_div_assoc, div_le_iff₀ hlog2_pos]
        have h5k : (1 / (8 : ℝ) ^ k) * (3 * (k : ℝ) * 𝒸        2 + 1) ≤
            5 * (k : ℝ) * (1 / (8 : ℝ) ^ k) * 𝒸        2 := by
          have : 1 ≤ 2 * (k : ℝ) * 𝒸        2 := by nlinarith
          have h8nn : (0 : ℝ) ≤ 1 / (8 : ℝ) ^ k := by positivity
          nlinarith
        exact le_trans hprod h5k
      have hlog_u : 𝒾         2 (1 / u ^ 2) = 2 * (k : ℝ) * 𝒾         2 (1 / t) := by
        rw [← ht_pow, ← one_div_pow, 𝕘            ]
        push_cast; ring
      have hu_split : u ^ 2 = u ^ (2 - 1 / (k : ℝ)) * t := by
        dsimp [t]
        rw [← 𝓥             hupos]
        have : (2 - 1 / (k : ℝ)) + 1 / (k : ℝ) = 2 := by ring
        rw [this, 𝔖            ]
      calc u ^ 2 * max 0 (𝒾         2 (1 / u ^ 2) - 6 * (k : ℝ) ^ 2)
          ≤ u ^ 2 * 𝒾         2 (1 / u ^ 2) := mul_le_mul_of_nonneg_left hmax (sq_nonneg u)
        _ = u ^ (2 - 1 / (k : ℝ)) * (2 * (k : ℝ) * (t * 𝒾         2 (1 / t))) := by
            rw [hlog_u, hu_split]; ring
        _ ≤ u ^ (2 - 1 / (k : ℝ)) * (2 * (k : ℝ) * (5 * (k : ℝ) * (1 / (8 : ℝ) ^ k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htlog (by positivity))
              (𝒬                hu0 _)
        _ = 10 * (k : ℝ) ^ 2 * (1 / (8 : ℝ) ^ k) * u ^ (2 - 1 / (k : ℝ)) := by ring

private lemma cube_mul_five_sixths_le (k : ℕ) :
    (k : ℝ) ^ 3 * (5 / 6 : ℝ) ^ k ≤ 1296 := by
  have hlog : (1 / 6 : ℝ) ≤ 𝒸        (6 / 5 : ℝ) := by
    have h1 := 𝓴                          (show (0 : ℝ) < 5 / 6 by norm_num)
    have h2 : 𝒸        (5 / 6 : ℝ) = -𝒸        (6 / 5 : ℝ) := by
      have : (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ := by norm_num
      rw [this, 𝕛           ]
    linarith
  have hexp : ((k : ℝ) * 𝒸        (6 / 5 : ℝ)) ^ 3 / (𝓺             3 : ℝ) ≤
      𝓒        ((k : ℝ) * 𝒸        (6 / 5 : ℝ)) :=
    𝕖                             ((k : ℝ) * 𝒸        (6 / 5 : ℝ))
      (mul_nonneg (𝓚               k) (by linarith)) 3
  have hexp_eq : 𝓒        ((k : ℝ) * 𝒸        (6 / 5 : ℝ)) = (6 / 5 : ℝ) ^ k := by
    rw [𝓭               , 𝓼            (by norm_num)]
  rw [hexp_eq] at hexp
  have hfact : (𝓺             3 : ℝ) = 6 := by norm_num [𝓺            ]
  rw [hfact] at hexp
  have hlow : (k : ℝ) ^ 3 / 1296 ≤ ((k : ℝ) * 𝒸        (6 / 5 : ℝ)) ^ 3 / 6 := by
    have hcube : ((k : ℝ) * (1 / 6 : ℝ)) ^ 3 ≤ ((k : ℝ) * 𝒸        (6 / 5 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlog (𝓚               k)) 3
    have : ((k : ℝ) * (1 / 6 : ℝ)) ^ 3 / 6 = (k : ℝ) ^ 3 / 1296 := by ring
    linarith
  have h65 : (k : ℝ) ^ 3 / 1296 ≤ (6 / 5 : ℝ) ^ k := le_trans hlow hexp
  have hprod : (6 / 5 : ℝ) ^ k * (5 / 6 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_right h65 (by positivity : (0 : ℝ) ≤ (5 / 6 : ℝ) ^ k)
  rw [hprod] at hmul
  linarith

private lemma sum_cube_five_eighths_le (n : ℕ) :
    ∑ k ∈ 𝓂          1 n, (k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k ≤ 3888 := by
  have hterm : ∀ k ∈ 𝓂          1 n, (k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k ≤ 1296 * (3 / 4 : ℝ) ^ k := by
    intro k _
    have hsplit : (5 / 8 : ℝ) ^ k = (5 / 6 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cube_mul_five_sixths_le k) (by positivity)
  have hgeom : ∑ k ∈ 𝓂          1 n, (3 / 4 : ℝ) ^ k ≤ 3 := by
    have hsub : 𝓂          1 n ⊆ (𝒢            (n + 1)).erase 0 := by
      intro k hk
      simp only [𝓛             ] at hk
      simp only [𝔏               , 𝒽               ]
      omega
    have hle1 : ∑ k ∈ 𝓂          1 n, (3 / 4 : ℝ) ^ k ≤
        ∑ k ∈ (𝒢            (n + 1)).erase 0, (3 / 4 : ℝ) ^ k :=
      𝓁                                     hsub fun _ _ _ => by positivity
    have hsum0 : 1 + ∑ k ∈ (𝒢            (n + 1)).erase 0, (3 / 4 : ℝ) ^ k =
        ∑ k ∈ 𝒢            (n + 1), (3 / 4 : ℝ) ^ k := by
      have := 𝓽                    (𝒢            (n + 1)) (fun k => (3 / 4 : ℝ) ^ k)
        (𝒽.mpr                (Nat.succ_pos n))
      simp only [pow_zero] at this
      exact this
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)] at hsum0
    have hgeom_eq : ((3 / 4 : ℝ) ^ (n + 1) - 1) / (3 / 4 - 1) =
        4 - 4 * (3 / 4 : ℝ) ^ (n + 1) := by ring
    rw [hgeom_eq] at hsum0
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (n + 1) := by positivity
    linarith
  calc ∑ k ∈ 𝓂          1 n, (k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k
      ≤ ∑ k ∈ 𝓂          1 n, 1296 * (3 / 4 : ℝ) ^ k := 𝒰                 hterm
    _ = 1296 * ∑ k ∈ 𝓂          1 n, (3 / 4 : ℝ) ^ k := by rw [← 𝒳             ]
    _ ≤ 1296 * 3 := by linarith
    _ = 3888 := by norm_num

/-- Main theorem proving `OMA.R_wpc_entropy_influence_conjecture_R4.H1` with `C₁ = 77760`. -/
theorem r4_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R4.H1 := by
  refine ⟨77760, fun n f => ?_⟩
  -- Group nonzero terms by cardinality `k ∈ Icc 1 n`.
  have hsplit :
      (∑ S : Finset (Fin n),
        if S = ∅ then (0 : ℝ)
        else fourier f S ^ 2 *
          max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (S.card : ℝ) ^ 2)) =
      ∑ k ∈ 𝓂          1 n,
        ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
          fourier f S ^ 2 *
            max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (k : ℝ) ^ 2) := by
    have hfib := 𝔥                              
      (s := (𝒦           : Finset (Finset (Fin n))).erase ∅)
      (t := 𝓂          1 n)
      (g := 𝕍          )
      (f := fun S => fourier f S ^ 2 *
        max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (S.card : ℝ) ^ 2))
      (fun S hS => by
        simp only [𝓛             ]
        have hne : S ≠ ∅ := 𝓌                      hS
        exact ⟨𝓗.mpr               (𝔮.mpr                            hne),
          le_trans (𝕊                   S) (by simp)⟩)
    rw [← 𝓽                    _ _ (𝒵               (∅ : Finset (Fin n))), if_pos rfl, zero_add]
    have hcongr1 :
        ∑ S ∈ (𝒦           : Finset (Finset (Fin n))).erase ∅,
          (if S = ∅ then (0 : ℝ)
           else fourier f S ^ 2 *
             max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (S.card : ℝ) ^ 2)) =
        ∑ S ∈ (𝒦           : Finset (Finset (Fin n))).erase ∅,
          fourier f S ^ 2 *
            max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (S.card : ℝ) ^ 2) :=
      𝒜                rfl fun S hS => if_neg (𝓌                      hS)
    rw [hcongr1, ← hfib]
    refine 𝒜                rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (𝓛.mp              hk).1
    have hfilt_eq :
        ((𝒦           : Finset (Finset (Fin n))).erase ∅).filter (fun S => S.card = k) =
        𝒦.filter           (fun S => S.card = k) := by
      ext S
      simp only [𝒩                , 𝔏               , 𝒵              , and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro hcard
        refine ⟨?_, hcard⟩
        intro h0; subst h0; simp at hcard; omega
    rw [hfilt_eq]
    refine 𝒜                rfl fun S hS => ?_
    rw [(𝒩.mp                 hS).2]
  rw [hsplit]
  have hInn : 0 ≤ totalInfluence f :=
    sum_infCoord_eq_totalInfluence f ▸ 𝒞                 fun _ _ => infCoord_nonneg f _
  have hlevel : ∀ k ∈ 𝓂          1 n,
      ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
        fourier f S ^ 2 * max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (k : ℝ) ^ 2) ≤
      20 * ((k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k) * totalInfluence f := by
    intro k hk
    have hk1 : 1 ≤ k := (𝓛.mp              hk).1
    calc ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
            fourier f S ^ 2 * max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (k : ℝ) ^ 2)
        ≤ ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
            10 * (k : ℝ) ^ 2 * (1 / (8 : ℝ) ^ k) * |fourier f S| ^ (2 - 1 / (k : ℝ)) := by
          refine 𝒰                 fun S _ => ?_
          have hsq : fourier f S ^ 2 = |fourier f S| ^ 2 := (sq_abs _).symm
          rw [hsq]
          exact tail_term_le hk1 (abs_nonneg _)
      _ = 10 * (k : ℝ) ^ 2 * (1 / (8 : ℝ) ^ k) *
            ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
              |fourier f S| ^ (2 - 1 / (k : ℝ)) := by rw [← 𝒳             ]
      _ ≤ 10 * (k : ℝ) ^ 2 * (1 / (8 : ℝ) ^ k) * (2 * (k : ℝ) * (5 : ℝ) ^ k * totalInfluence f) :=
          mul_le_mul_of_nonneg_left (level_k_norm_bound f hk1) (by positivity)
      _ = 20 * ((k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k) * totalInfluence f := by
          rw [div_pow]; ring
  calc ∑ k ∈ 𝓂          1 n,
          ∑ S ∈ 𝒦.filter           (fun S : Finset (Fin n) => S.card = k),
            fourier f S ^ 2 * max 0 (𝒾         2 (1 / fourier f S ^ 2) - 6 * (k : ℝ) ^ 2)
      ≤ ∑ k ∈ 𝓂          1 n, 20 * ((k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k) * totalInfluence f :=
        𝒰                 hlevel
    _ = 20 * (∑ k ∈ 𝓂          1 n, (k : ℝ) ^ 3 * (5 / 8 : ℝ) ^ k) * totalInfluence f := by
        rw [← 𝓆             , ← 𝒳             ]
    _ ≤ 20 * 3888 * totalInfluence f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_cube_five_eighths_le n) (by norm_num)) hInn
    _ = 77760 * totalInfluence f := by norm_num

end OMA.FEIR4H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R4.H1 :=
  OMA.FEIR4H1.r4_h1_proof

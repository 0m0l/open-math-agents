import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Merikoski four-block second-moment sieve inequality into
effective Landau-Page-Walfisz prime distribution, Maynard-Chen-Selberg moment
realization with pair constant below four, and discrete simplex variational profile existence.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1

open Filter Real Finset
open scoped Topology BigOperators

-- Effective Landau-Page-Walfisz prime distribution with at most one exceptional prime p₀.
def H1 : Prop :=
  ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ᶠ X : ℕ in atTop, ∃ p₀ : ℕ,
      (p₀ = 1 ∨ (p₀.Prime ∧ c * log (log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ exp (c₀ * sqrt (log (X : ℝ))) →
        (p₀.Prime → ¬ p₀ ∣ q) → ∀ a : ℕ, Nat.Coprime a q →
        ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
          |(∑ p ∈ (Iic ⌊y⌋₊).filter (fun p => p.Prime ∧ p % q = a % q), log (p : ℝ)) -
            y / (q.totient : ℝ)| ≤ y * exp (-c₀ * sqrt (log (X : ℝ)))

-- Multidimensional Maynard-Chen-Selberg sieve moment realization with pair constant C₂ < 4.
def H2 : Prop :=
  ∀ c c₀ : ℝ, 0 < c → 0 < c₀ → c₀ ≤ 1 →
    ∃ C₂ τ₀ ε₀ : ℝ, 0 < C₂ ∧ C₂ < 4 ∧ 0 < τ₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
      ∀ k : ℕ, 2 ≤ k → ∀ F : (Fin k → Fin (k + 1)) → ℝ,
        (∀ t, 0 ≤ F t) → (∀ t, k < (∑ l, (t l).val) → F t = 0) → 0 < (∑ t, (F t) ^ 2) →
        ∀ τ ε η : ℝ, 0 < τ → τ ≤ τ₀ → 0 < ε → ε ≤ ε₀ → 0 < η →
          ∀ᶠ X : ℕ in atTop, ∀ p₀ : ℕ,
            (p₀ = 1 ∨ (p₀.Prime ∧ c * log (log (X : ℝ)) ≤ (p₀ : ℝ))) →
            (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ exp (c₀ * sqrt (log (X : ℝ))) →
              (p₀.Prime → ¬ p₀ ∣ q) → ∀ a : ℕ, Nat.Coprime a q →
              ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
                |(∑ p ∈ (Iic ⌊y⌋₊).filter (fun p => p.Prime ∧ p % q = a % q), log (p : ℝ)) -
                  y / (q.totient : ℝ)| ≤ y * exp (-c₀ * sqrt (log (X : ℝ)))) →
            ∀ (W b : ℕ) (h : Fin k → ℕ),
              1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ) ^ ε → (p₀.Prime → ¬ p₀ ∣ W) →
              (∀ p : ℕ, p.Prime → (p : ℝ) ≤ log (log (X : ℝ)) → p ≠ p₀ → p ∣ W) →
              StrictMono h → (∀ l, (h l : ℝ) ≤ (log (X : ℝ)) ^ 2) →
              (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ l, h l % p ≠ r % p) →
              (∀ i j, i < j → ∀ p : ℕ, p.Prime → p ≠ p₀ → p ∣ h j - h i → p ∣ W) →
              (∀ l, Nat.Coprime (b + h l) W) →
              let S := (Icc X (2 * X)).filter (fun n => n % W = b % W)
              ∃ w : ℕ → ℝ, (∀ n ∈ S, 0 ≤ w n) ∧
                (∑ n ∈ S, w n) ≤ (1 + η) * (∑ t, (F t) ^ 2) ∧
                (∀ l, (1 - η) * (τ / (k : ℝ)) *
                  (∑ t, if (t l).val = 0 then (∑ s, F (Function.update t l s)) ^ 2 else 0) ≤
                  ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) ∧
                (∀ i j, i < j →
                  ∑ n ∈ S.filter (fun n => (n + h i).Prime ∧ (n + h j).Prime), w n ≤
                  (C₂ + η) * (τ / (k : ℝ)) ^ 2 *
                    (∑ t, if (t i).val = 0 ∧ (t j).val = 0 then
                      (∑ s₁, ∑ s₂, F (Function.update (Function.update t i s₁) j s₂)) ^ 2 else 0))

-- Discrete multidimensional Maynard-Tao-Merikoski variational simplex profile existence.
def H3 : Prop :=
  ∀ M_min δ : ℝ, 0 < M_min → 0 < δ →
    ∃ K : ℕ, 1 ≤ K ∧ ∃ M : ℝ, M_min ≤ M ∧
      ∃ F : (Fin (4 * K) → Fin (4 * K + 1)) → ℝ,
        (∀ t, 0 ≤ F t) ∧
        (∀ t, 4 * K < (∑ l, (t l).val) → F t = 0) ∧
        0 < (∑ t, (F t) ^ 2) ∧
        M * (4 * (K : ℝ)) * (∑ t, (F t) ^ 2) ≤
          (∑ l : Fin (4 * K), ∑ t,
            if (t l).val = 0 then (∑ s, F (Function.update t l s)) ^ 2 else 0) ∧
        (∀ i j : Fin (4 * K), i < j →
          (∑ t, if (t i).val = 0 ∧ (t j).val = 0 then
            (∑ s₁, ∑ s₂, F (Function.update (Function.update t i s₁) j s₂)) ^ 2 else 0) ≤
            (1 + δ) * M ^ 2 * (∑ t, (F t) ^ 2))

lemma two_mul_choose_two_le_sq (m : ℕ) : 2 * m.choose 2 ≤ m * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma card_same_block_pairs_le {K : ℕ} (hK : 1 ≤ K) :
    (((univ ×ˢ univ).filter
      (fun pr : Fin (4 * K) × Fin (4 * K) =>
        pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K)).card : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
  have hKpos : 0 < K := by omega
  set P := (univ ×ˢ univ).filter
    (fun pr : Fin (4 * K) × Fin (4 * K) => pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K)
  let U : Finset (Fin K) := univ
  let Q : Finset (Fin 4 × (Fin K × Fin K)) :=
    (univ : Finset (Fin 4)) ×ˢ ((U ×ˢ U).filter (fun p : Fin K × Fin K => p.1 < p.2))
  let φ : Fin (4 * K) × Fin (4 * K) → Fin 4 × (Fin K × Fin K) := fun pr =>
    (⟨pr.1.val / K, Nat.div_lt_of_lt_mul (by linarith [pr.1.isLt])⟩,
     (⟨pr.1.val % K, Nat.mod_lt _ hKpos⟩, ⟨pr.2.val % K, Nat.mod_lt _ hKpos⟩))
  have hmaps : ∀ pr ∈ P, φ pr ∈ Q := by
    intro pr hpr
    obtain ⟨_, hlt, hdiv⟩ := mem_filter.mp hpr
    have hlt_val : pr.1.val < pr.2.val := hlt
    have hd1 := Nat.div_add_mod pr.1.val K
    have hd2 := Nat.div_add_mod pr.2.val K
    rw [hdiv] at hd1
    have hmod_lt : pr.1.val % K < pr.2.val % K := by omega
    refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩⟩
    exact hmod_lt
  have hinj : Set.InjOn φ (P : Set (Fin (4 * K) × Fin (4 * K))) := by
    intro pr₁ h₁ pr₂ h₂ heq
    obtain ⟨_, _, hdiv₁⟩ := mem_filter.mp h₁
    obtain ⟨_, _, hdiv₂⟩ := mem_filter.mp h₂
    have hq : pr₁.1.val / K = pr₂.1.val / K := congrArg (fun z => z.1.val) heq
    have hr1 : pr₁.1.val % K = pr₂.1.val % K := congrArg (fun z => z.2.1.val) heq
    have hr2 : pr₁.2.val % K = pr₂.2.val % K := congrArg (fun z => z.2.2.val) heq
    have hd11 := Nat.div_add_mod pr₁.1.val K
    have hd21 := Nat.div_add_mod pr₂.1.val K
    have hd12 := Nat.div_add_mod pr₁.2.val K
    have hd22 := Nat.div_add_mod pr₂.2.val K
    have hv1 : pr₁.1.val = pr₂.1.val := by rw [← hd11, ← hd21, hq, hr1]
    have hv2 : pr₁.2.val = pr₂.2.val := by rw [← hd12, ← hd22, ← hdiv₁, ← hdiv₂, hq, hr2]
    exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
  have hcard_le : P.card ≤ Q.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have hU_lt : ((U ×ˢ U).filter (fun p : Fin K × Fin K => p.1 < p.2)).card = K.choose 2 := by
    rw [Finset.card_product_filter_lt]
    dsimp [U]
    rw [Fintype.card_fin]
  have hQ_card : Q.card = 4 * K.choose 2 := by
    dsimp [Q]
    rw [Finset.card_product, Finset.card_fin, hU_lt]
  have hchoose := two_mul_choose_two_le_sq K
  have hnat : P.card ≤ 2 * (K * K) := by omega
  have hreal : (P.card : ℝ) ≤ ((2 * (K * K) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

theorem main :
    H1 → H2 → H3 →
      OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨c, c₀, hc_pos, hc₀_pos, hc₀_le1, h1_ev⟩ := h1
  obtain ⟨C₂, τ₀, ε₀, hC₂_pos, hC₂_lt4, hτ₀_pos, hε₀_pos, hε₀_le, h2_all⟩ :=
    h2 c c₀ hc_pos hc₀_pos hc₀_le1
  have hgap_pos : 0 < 4 - C₂ := by linarith
  set g : ℝ := (4 - C₂) / 4
  have hg_pos : 0 < g := by dsimp [g]; linarith
  have hg_lt1 : g < 1 := by dsimp [g]; linarith
  have hC₂_eq : C₂ = 4 - 4 * g := by dsimp [g]; ring
  set δ : ℝ := g / 16
  set η : ℝ := g / 16
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h1_sub_η_pos : 0 < 1 - η := by dsimp [η]; linarith
  let r : ℕ := ⌊16 / (4 - C₂)⌋₊ + 3
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hgr_gt4 : 4 < g * (r : ℝ) := by
    have hfl : 16 / (4 - C₂) < (⌊16 / (4 - C₂)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_gt : 16 / (4 - C₂) < (r : ℝ) := by
      dsimp [r]
      push_cast
      linarith
    have h16 : 16 < (r : ℝ) * (4 - C₂) := (div_lt_iff₀ hgap_pos).mp hr_gt
    dsimp [g]
    linarith
  set M_min : ℝ := (r : ℝ) / τ₀
  have hM_min_pos : 0 < M_min := div_pos hr_pos hτ₀_pos
  obtain ⟨K, hK1, M, hM_ge, F, hF_nn, hF_supp, hI_pos, hJ_ge, hK_le⟩ :=
    h3 M_min δ hM_min_pos hδ_pos
  have hM_pos : 0 < M := lt_of_lt_of_le hM_min_pos hM_ge
  set τ : ℝ := (r : ℝ) / M
  have hτ_pos : 0 < τ := div_pos hr_pos hM_pos
  have hτ_le : τ ≤ τ₀ := by
    dsimp [τ]
    rw [div_le_iff₀ hM_pos]
    have h1' : (r : ℝ) ≤ M * τ₀ := (div_le_iff₀ hτ₀_pos).mp hM_ge
    linarith
  have hτM : τ * M = (r : ℝ) := div_mul_cancel₀ (r : ℝ) hM_pos.ne'
  refine ⟨K, hK1, ε₀, c, hε₀_pos, hε₀_le, hc_pos, ?_⟩
  have hk2 : 2 ≤ 4 * K := by omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have h4K_cast : ((4 * K : ℕ) : ℝ) = 4 * (K : ℝ) := by push_cast; ring
  have h2_ev := h2_all (4 * K) hk2 F hF_nn hF_supp hI_pos τ ε₀ η
    hτ_pos hτ_le hε₀_pos le_rfl hη_pos
  filter_upwards [h1_ev, h2_ev] with X h1X h2X
  obtain ⟨p₀, hp₀_cond, hp₀_lp⟩ := h1X
  refine ⟨p₀, hp₀_cond, ?_⟩
  intro W b h hW1 hWsq hW_le hp₀W hW_small hh_mono hh_le hh_adm hW_diff hh_cop
  obtain ⟨w, hw_nn, hS0_le, hS1_ge, hS2_le⟩ :=
    h2X p₀ hp₀_cond hp₀_lp W b h hW1 hWsq hW_le hp₀W hW_small hh_mono hh_le hh_adm hW_diff hh_cop
  refine ⟨r, w, hr1, hw_nn, ?_⟩
  set S := (Icc X (2 * X)).filter (fun n => n % W = b % W)
  set I_val : ℝ := ∑ t, (F t) ^ 2
  set P_same := (univ ×ˢ univ).filter
    (fun pr : Fin (4 * K) × Fin (4 * K) => pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K)
  have hterm0 : (r : ℝ) * ((r : ℝ) + 1) * (∑ n ∈ S, w n) ≤
      (r : ℝ) * ((r : ℝ) + 1) * ((1 + η) * I_val) :=
    mul_le_mul_of_nonneg_left hS0_le (by positivity)
  have hpair_each : ∀ pr ∈ P_same,
      (∑ n ∈ S.filter (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) ≤
        (C₂ + η) * ((1 + δ) * (r : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * I_val := by
    intro pr hpr
    have hlt : pr.1 < pr.2 := (mem_filter.mp hpr).2.1
    have h1p := hS2_le pr.1 pr.2 hlt
    have h2p := hK_le pr.1 pr.2 hlt
    rw [h4K_cast] at h1p
    have h3p : (C₂ + η) * (τ / (4 * (K : ℝ))) ^ 2 *
        (∑ t, if (t pr.1).val = 0 ∧ (t pr.2).val = 0 then
          (∑ s₁, ∑ s₂, F (Function.update (Function.update t pr.1 s₁) pr.2 s₂)) ^ 2 else 0) ≤
        (C₂ + η) * (τ / (4 * (K : ℝ))) ^ 2 * ((1 + δ) * M ^ 2 * I_val) :=
      mul_le_mul_of_nonneg_left h2p (by positivity)
    have hrew : (C₂ + η) * (τ / (4 * (K : ℝ))) ^ 2 * ((1 + δ) * M ^ 2 * I_val) =
        (C₂ + η) * ((1 + δ) * (τ * M) ^ 2 / (16 * (K : ℝ) ^ 2)) * I_val := by
      field_simp [hK_posR.ne']
      ring
    rw [hrew, hτM] at h3p
    exact h1p.trans h3p
  have hterm2 : 2 * (∑ pr ∈ P_same,
      ∑ n ∈ S.filter (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) ≤
      (((C₂ + η) / 4) * (1 + δ) * (r : ℝ) ^ 2) * I_val := by
    have hsum_le := Finset.sum_le_sum hpair_each
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard := card_same_block_pairs_le hK1
    have hunit_nn : 0 ≤ (C₂ + η) * ((1 + δ) * (r : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * I_val := by
      positivity
    calc 2 * (∑ pr ∈ P_same,
            ∑ n ∈ S.filter (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n)
        ≤ 2 * ((P_same.card : ℝ) *
            ((C₂ + η) * ((1 + δ) * (r : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * I_val)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ 2 * ((2 * (K : ℝ) ^ 2) *
            ((C₂ + η) * ((1 + δ) * (r : ℝ) ^ 2 / (16 * (K : ℝ) ^ 2)) * I_val)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hunit_nn) (by norm_num)
      _ = (((C₂ + η) / 4) * (1 + δ) * (r : ℝ) ^ 2) * I_val := by
          field_simp [hK_posR.ne']
          ring
  have hterm1 : (2 * (1 - η) * (r : ℝ) ^ 2) * I_val ≤
      2 * (r : ℝ) * (∑ l : Fin (4 * K), ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) := by
    have hsum_ge := Finset.sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin (4 * K)))) => hS1_ge l
    rw [← Finset.mul_sum, h4K_cast] at hsum_ge
    have hJ_mul : (1 - η) * (τ / (4 * (K : ℝ))) * (M * (4 * (K : ℝ)) * I_val) ≤
        (1 - η) * (τ / (4 * (K : ℝ))) *
          (∑ l : Fin (4 * K), ∑ t,
            if (t l).val = 0 then (∑ s, F (Function.update t l s)) ^ 2 else 0) :=
      mul_le_mul_of_nonneg_left hJ_ge (by positivity)
    have hJ_rew : (1 - η) * (τ / (4 * (K : ℝ))) * (M * (4 * (K : ℝ)) * I_val) =
        (1 - η) * (r : ℝ) * I_val := by
      have h1' : (τ / (4 * (K : ℝ))) * (M * (4 * (K : ℝ))) = τ * M := by
        field_simp [hK_posR.ne']
      calc (1 - η) * (τ / (4 * (K : ℝ))) * (M * (4 * (K : ℝ)) * I_val)
          = (1 - η) * ((τ / (4 * (K : ℝ))) * (M * (4 * (K : ℝ)))) * I_val := by ring
        _ = (1 - η) * (τ * M) * I_val := by rw [h1']
        _ = (1 - η) * (r : ℝ) * I_val := by rw [hτM]
    rw [hJ_rew] at hJ_mul
    have hlin := hJ_mul.trans hsum_ge
    calc (2 * (1 - η) * (r : ℝ) ^ 2) * I_val
        = 2 * (r : ℝ) * ((1 - η) * (r : ℝ) * I_val) := by ring
      _ ≤ 2 * (r : ℝ) * (∑ l : Fin (4 * K), ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
  have hcoef_lt :
      (r : ℝ) * ((r : ℝ) + 1) * (1 + η) + ((C₂ + η) / 4) * (1 + δ) * (r : ℝ) ^ 2 <
        2 * (1 - η) * (r : ℝ) ^ 2 := by
    rw [hC₂_eq]
    dsimp [δ, η]
    have hgr_pos : 0 < g * (r : ℝ) := mul_pos hg_pos hr_pos
    have hg2r_nn : 0 ≤ g ^ 2 * (r : ℝ) ^ 2 := by positivity
    nlinarith [sq_nonneg g, mul_pos hg_pos hr_pos, hg2r_nn,
      mul_lt_mul_of_pos_right hgr_gt4 hr_pos]
  have hstrict :
      ((r : ℝ) * ((r : ℝ) + 1) * (1 + η) + ((C₂ + η) / 4) * (1 + δ) * (r : ℝ) ^ 2) * I_val <
        (2 * (1 - η) * (r : ℝ) ^ 2) * I_val :=
    mul_lt_mul_of_pos_right hcoef_lt hI_pos
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1

import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Merikoski's four-block partitioned sieve theorem into:
- Gallagher-Landau-Page small/medium-conductor unweighted primitive-character bound avoiding p₀,
- Vaughan large-conductor polynomial-saving primitive-character mean-value bound,
- Multidimensional Maynard-Chen-Selberg sieve moment realization with pair constant C₂ < 4,
- Discrete multidimensional Maynard-Tao-Merikoski variational simplex profile existence,
combined via the quadratic Bonferroni cross-block prime-pair criterion.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Gallagher-Landau-Page unweighted primitive-character sum avoiding at most one prime p₀.
def H1 : Prop :=
  ∃ c c_LP C_LP ε_LP : ℝ, 0 < c ∧ 0 < c_LP ∧ 0 < C_LP ∧ 0 < ε_LP ∧ ε_LP ≤ 1 / 100 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ ε_LP →
  ∀ᶠ X : ℕ in atTop, ∃ p₀ : ℕ,
    (p₀ = 1 ∨ (p₀.Prime ∧ c * log (log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
    ∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
      (∑ q ∈ (Ico 2 ⌊(X : ℝ) ^ (10 * ε)⌋₊).filter (fun q => p₀.Prime → ¬ p₀ ∣ q + 1),
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤
        C_LP * exp (-c_LP / ε) * y

-- Large-conductor polynomial-saving primitive-character mean-value bound.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
  ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, (X : ℝ) / 2 ≤ y → y ≤ 3 * (X : ℝ) →
    (∑ q ∈ Ico ⌊(X : ℝ) ^ (10 * ε)⌋₊ ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊,
      ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤
      y * (X : ℝ) ^ (-2 * ε)

-- Multidimensional Maynard-Chen-Selberg sieve moment realization with pair constant C < 4.
def H3 : Prop :=
 ∀ c a B : ℝ, 0 < c → 0 < a → 0 < B → ∃ C T : ℝ, 0 < C ∧ C < 4 ∧ 0 < T ∧ T ≤ 1 / 16 ∧
 ∀ k : ℕ, 2 ≤ k → ∀ F : (Fin k → Fin (k + 1)) → ℝ, (∀ t, 0 ≤ F t) →
 (∀ t, k < (∑ l, (t l).val) → F t = 0) → 0 < (∑ t, (F t) ^ 2) → ∀ τ η : ℝ, 0 < τ → τ ≤ T →
 0 < η → ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 100 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e → ∀ᶠ X : ℕ in atTop, ∀ z : ℕ,
 (z = 1 ∨ (z.Prime ∧ c * log (log (X : ℝ)) ≤ (z : ℝ))) →
 (∀ y : ℝ, (X : ℝ) ^ (1 / 20 : ℝ) ≤ y → y ≤ 3 * (X : ℝ) →
  (∑ q ∈ (Ico 2 ⌊(X : ℝ) ^ (10 * ε)⌋₊).filter (fun q => z.Prime → ¬ z ∣ q + 1),
   ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
    ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ B * exp (-a / ε) * y) →
 (∀ y : ℝ, (X : ℝ) / 2 ≤ y → y ≤ 3 * (X : ℝ) →
  (∑ q ∈ Ico ⌊(X : ℝ) ^ (10 * ε)⌋₊ ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊, ((q + 1).totient : ℝ)⁻¹ *
   ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
    ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ y * (X : ℝ) ^ (-2 * ε)) →
 ∀ (W b : ℕ) (h : Fin k → ℕ), 1 ≤ W → Squarefree W → (W : ℝ) ≤ (X : ℝ) ^ ε → (z.Prime → ¬ z ∣ W) →
 (∀ p : ℕ, p.Prime → (p : ℝ) ≤ log (log (X : ℝ)) → p ≠ z → p ∣ W) → StrictMono h →
 (∀ l, (h l : ℝ) ≤ (log (X : ℝ)) ^ 2) → (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ l, h l % p ≠ r % p) →
 (∀ i j, i < j → ∀ p : ℕ, p.Prime → p ≠ z → p ∣ h j - h i → p ∣ W) → (∀ l, (b + h l).Coprime W) →
 let S := (Icc X (2 * X)).filter (fun n => n % W = b % W)
 ∃ w : ℕ → ℝ, (∀ n ∈ S, 0 ≤ w n) ∧ (∑ n ∈ S, w n) ≤ (1 + η) * (∑ t, (F t) ^ 2) ∧
 (∀ l, (1 - η) * (τ / (k : ℝ)) * (∑ t, if (t l).val = 0 then (∑ s, F (update t l s)) ^ 2 else 0) ≤
  ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) ∧
 (∀ i j, i < j → ∑ n ∈ S.filter (fun n => (n + h i).Prime ∧ (n + h j).Prime), w n ≤
  (C + η) * (τ / (k : ℝ)) ^ 2 * (∑ t, if (t i).val = 0 ∧ (t j).val = 0 then
   (∑ u, ∑ v, F (update (update t i u) j v)) ^ 2 else 0))

-- Discrete multidimensional Maynard-Tao-Merikoski variational simplex profile existence.
def H4 : Prop :=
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

lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hc : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    rw [hc, Nat.choose_one_right]
    nlinarith

lemma quad_bonferroni_real (r m : ℕ) :
    2 * (r : ℝ) * (m : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) + 2 * (m.choose 2 : ℝ) := by
  have hchooseZ : (2 : ℤ) * (m.choose 2 : ℤ) + (m : ℤ) = (m : ℤ) * (m : ℤ) := by
    exact_mod_cast two_mul_choose_two_add m
  have hsqZ : (0 : ℤ) ≤ ((m : ℤ) - (r : ℤ)) * ((m : ℤ) - (r : ℤ) - 1) := by
    by_cases hmr : (m : ℤ) ≤ (r : ℤ)
    · nlinarith
    · have hrm : (r : ℤ) + 1 ≤ (m : ℤ) := by omega
      nlinarith
  have hineqZ : 2 * (r : ℤ) * (m : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) + 2 * (m.choose 2 : ℤ) := by
    nlinarith
  have hineqN : 2 * r * m ≤ r * (r + 1) + 2 * m.choose 2 := by
    exact_mod_cast hineqZ
  have hineqR : ((2 * r * m : ℕ) : ℝ) ≤ ((r * (r + 1) + 2 * m.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hineqN
  push_cast at hineqR
  linarith

lemma sum_double_filter {ι : Type} (t : Finset ι) (S : Finset ℕ)
    (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)] (w : ℕ → ℝ) :
    (∑ i ∈ t, ∑ n ∈ S.filter (P i), w n) =
      ∑ n ∈ S, ((t.filter (fun i => P i n)).card : ℝ) * w n := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma bonferroni_four_blocks {K X W b r : ℕ} {h : Fin (4 * K) → ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ (Icc X (2 * X)).filter (fun n => n % W = b % W), 0 ≤ w n)
    (hsieve :
      (r : ℝ) * ((r : ℝ) + 1) *
        (∑ n ∈ (Icc X (2 * X)).filter (fun n => n % W = b % W), w n) +
      2 * (∑ pr ∈ (univ ×ˢ univ).filter
              (fun pr : Fin (4 * K) × Fin (4 * K) =>
                pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K),
            ∑ n ∈ ((Icc X (2 * X)).filter (fun n => n % W = b % W)).filter
              (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) <
      2 * (r : ℝ) *
        (∑ l : Fin (4 * K),
          ∑ n ∈ ((Icc X (2 * X)).filter (fun n => n % W = b % W)).filter
            (fun n => (n + h l).Prime), w n)) :
    ∃ n : ℕ, X ≤ n ∧ n ≤ 2 * X ∧ n % W = b % W ∧
      ∃ i j : Fin (4 * K), i.val / K ≠ j.val / K ∧ (n + h i).Prime ∧ (n + h j).Prime := by
  set S : Finset ℕ := (Icc X (2 * X)).filter (fun n => n % W = b % W)
  set pairs : Finset (Fin (4 * K) × Fin (4 * K)) :=
    (univ ×ˢ univ).filter
      (fun pr : Fin (4 * K) × Fin (4 * K) => pr.1 < pr.2 ∧ pr.1.val / K = pr.2.val / K)
  by_contra hno
  have hpoint : ∀ n ∈ S,
      2 * (r : ℝ) *
        (((univ.filter (fun l : Fin (4 * K) => (n + h l).Prime)).card : ℝ) * w n) ≤
      (r : ℝ) * ((r : ℝ) + 1) * w n +
        2 * (((pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime)).card : ℝ) *
          w n) := by
    intro n hnS
    have hnIcc : X ≤ n ∧ n ≤ 2 * X := mem_Icc.mp (mem_filter.mp hnS).1
    have hnMod : n % W = b % W := (mem_filter.mp hnS).2
    have hsingle : ∀ i j : Fin (4 * K), (n + h i).Prime → (n + h j).Prime →
        i.val / K = j.val / K := by
      intro i j hpi hpj
      by_contra hne
      exact hno ⟨n, hnIcc.1, hnIcc.2, hnMod, i, j, hne, hpi, hpj⟩
    set Pn : Finset (Fin (4 * K)) := univ.filter (fun l => (n + h l).Prime)
    have hpair_eq :
        pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime) =
          (Pn ×ˢ Pn).filter (fun pr => pr.1 < pr.2) := by
      ext ⟨i, j⟩
      simp only [pairs, Pn, mem_filter, mem_product, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hij, _⟩, hpi, hpj⟩
        exact ⟨⟨hpi, hpj⟩, hij⟩
      · rintro ⟨⟨hpi, hpj⟩, hij⟩
        exact ⟨⟨hij, hsingle i j hpi hpj⟩, hpi, hpj⟩
    have hpair_card :
        (pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime)).card =
          Pn.card.choose 2 := by
      rw [hpair_eq, Finset.card_product_filter_lt]
    rw [hpair_card]
    have hqb := mul_le_mul_of_nonneg_right (quad_bonferroni_real r Pn.card) (hw n hnS)
    linarith
  have hsum := Finset.sum_le_sum hpoint
  have hlin_rw :
      (∑ l : Fin (4 * K), ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) =
        ∑ n ∈ S, ((univ.filter (fun l : Fin (4 * K) => (n + h l).Prime)).card : ℝ) * w n :=
    sum_double_filter univ S (fun l n => (n + h l).Prime) w
  have hpair_rw :
      (∑ pr ∈ pairs, ∑ n ∈ S.filter (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) =
        ∑ n ∈ S,
          ((pairs.filter (fun pr => (n + h pr.1).Prime ∧ (n + h pr.2).Prime)).card : ℝ) * w n :=
    sum_double_filter pairs S (fun pr n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime) w
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hlin_rw, ← hpair_rw] at hsum
  linarith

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
    H1 → H2 → H3 → H4 →
      OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨c, c_LP, C_LP, ε_LP, hc_pos, hcLP_pos, hCLP_pos, hεLP_pos, hεLP_le, h1_all⟩ := h1
  obtain ⟨C₂, τ₀, hC₂_pos, hC₂_lt4, hτ₀_pos, hτ₀_le, h3_all⟩ :=
    h3 c c_LP C_LP hc_pos hcLP_pos hCLP_pos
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
    h4 M_min δ hM_min_pos hδ_pos
  have hM_pos : 0 < M := lt_of_lt_of_le hM_min_pos hM_ge
  set τ : ℝ := (r : ℝ) / M
  have hτ_pos : 0 < τ := div_pos hr_pos hM_pos
  have hτ_le : τ ≤ τ₀ := by
    dsimp [τ]
    rw [div_le_iff₀ hM_pos]
    have h1' : (r : ℝ) ≤ M * τ₀ := (div_le_iff₀ hτ₀_pos).mp hM_ge
    linarith
  have hτM : τ * M = (r : ℝ) := div_mul_cancel₀ (r : ℝ) hM_pos.ne'
  have hk2 : 2 ≤ 4 * K := by omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have h4K_cast : ((4 * K : ℕ) : ℝ) = 4 * (K : ℝ) := by push_cast; ring
  obtain ⟨ε₁, hε₁_pos, hε₁_le, h3_eps⟩ :=
    h3_all (4 * K) hk2 F hF_nn hF_supp hI_pos τ η hτ_pos hτ_le hη_pos
  set ε : ℝ := min ε_LP ε₁
  have hε_pos : 0 < ε := lt_min hεLP_pos hε₁_pos
  have hε_le_LP : ε ≤ ε_LP := min_le_left _ _
  have hε_le_1 : ε ≤ ε₁ := min_le_right _ _
  have hε_le_100 : ε ≤ 1 / 100 := hε_le_LP.trans hεLP_le
  refine ⟨K, hK1, ε, c, hε_pos, hε_le_100, hc_pos, ?_⟩
  have h1_ev := h1_all ε hε_pos hε_le_LP
  have h2_ev := h2 ε hε_pos hε_le_100
  have h3_ev := h3_eps ε hε_pos hε_le_1
  filter_upwards [h1_ev, h2_ev, h3_ev] with X h1X h2X h3X
  obtain ⟨p₀, hp₀_cond, hp₀_lp⟩ := h1X
  refine ⟨p₀, hp₀_cond, ?_⟩
  intro W b h hW1 hWsq hW_le hp₀W hW_small hh_mono hh_le hh_adm hW_diff hh_cop
  obtain ⟨w, hw_nn, hS0_le, hS1_ge, hS2_le⟩ :=
    h3X p₀ hp₀_cond hp₀_lp h2X W b h hW1 hWsq hW_le hp₀W hW_small hh_mono hh_le hh_adm hW_diff hh_cop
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
    nlinarith [sq_nonneg g, hgr_pos, hg2r_nn,
      mul_lt_mul_of_pos_right hgr_gt4 hr_pos]
  have hstrict :
      ((r : ℝ) * ((r : ℝ) + 1) * (1 + η) + ((C₂ + η) / 4) * (1 + δ) * (r : ℝ) ^ 2) * I_val <
        (2 * (1 - η) * (r : ℝ) ^ 2) * I_val :=
    mul_lt_mul_of_pos_right hcoef_lt hI_pos
  have hsieve :
      (r : ℝ) * ((r : ℝ) + 1) * (∑ n ∈ S, w n) +
        2 * (∑ pr ∈ P_same,
          ∑ n ∈ S.filter (fun n => (n + h pr.1).Prime ∧ (n + h pr.2).Prime), w n) <
        2 * (r : ℝ) *
          (∑ l : Fin (4 * K), ∑ n ∈ S.filter (fun n => (n + h l).Prime), w n) := by
    linarith
  exact bonferroni_four_blocks hw_nn hsieve

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1

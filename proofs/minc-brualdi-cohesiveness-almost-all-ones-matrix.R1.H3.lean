import OMAReductions.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace BrualdiH3

open Finset Equiv Matrix Polynomial OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1
open OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix

/-! ### 1. Basic definitions and derangement identities -/

def ZeroMargins {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, V i j = 0) ∧ (∀ j, ∑ i, V i j = 0)

def InTangent {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ZeroMargins V ∧ ∀ i j, ¬ Allowed i j → V i j = 0

noncomputable def uniformMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (n : ℝ)⁻¹

noncomputable def alpha (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n : ℝ) ^ n

def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-! ### 2. The stationary matrix `Xstar` -/

def denomD (n : ℕ) : ℕ :=
  (n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2)

noncomputable def tStar (n : ℕ) : ℝ :=
  (((n - 2) * numDerangements (n - 2) : ℕ) : ℝ) / (denomD n : ℝ)

noncomputable def aStar (n : ℕ) : ℝ :=
  (numDerangements (n - 1) : ℝ) / (denomD n : ℝ)

noncomputable def bStar (n : ℕ) : ℝ :=
  ((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) / (denomD n : ℝ)

noncomputable def Xstar (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then tStar n else aStar n
    else
      if j.val = 0 then aStar n else if i = j then 0 else bStar n

noncomputable def pStar (n : ℕ) : ℝ :=
  (numDerangements (n - 1) : ℝ) * (bStar n) ^ (n - 1)

/-! ### 1. Centered matching expansion `per(P + Y) / α_n = ∑ H_k(Y)` -/

noncomputable def Acoeff (n k : ℕ) : ℝ :=
  (n : ℝ) ^ k * ((n - k).factorial : ℝ) / (n.factorial : ℝ)

noncomputable def sigma (k : ℕ) {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
        ∏ t : Fin k, Y (r t) (c t)

noncomputable def Hterm (k : ℕ) {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Acoeff n k * sigma k Y

lemma Acoeff_pos {n k : ℕ} (hn : 0 < n) : 0 < Acoeff n k := by
  unfold Acoeff
  positivity

lemma Acoeff_zero (n : ℕ) : Acoeff n 0 = 1 := by
  unfold Acoeff
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp [hf]

lemma sigma_zero {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : sigma 0 Y = 1 := by
  unfold sigma
  have huniq : Finset.univ.filter (Function.Injective : (Fin 0 → Fin n) → Prop) = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => funext fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩
  rw [huniq]
  simp

lemma Hterm_zero {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : Hterm 0 Y = 1 := by
  rw [Hterm, Acoeff_zero, sigma_zero, mul_one]

lemma sigma_one_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    sigma 1 Y = 0 := by
  unfold sigma
  have hinj : Finset.univ.filter (Function.Injective : (Fin 1 → Fin n) → Prop) = Finset.univ := by
    ext f; simp [Function.Injective]
  rw [hinj]
  have hsum : (∑ r : Fin 1 → Fin n, ∑ c : Fin 1 → Fin n, ∏ t : Fin 1, Y (r t) (c t)) =
      ∑ i : Fin n, ∑ j : Fin n, Y i j := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun r => ?_
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun c => ?_
    simp
  rw [hsum]
  simp [hY.1]

lemma Hterm_one_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Hterm 1 Y = 0 := by
  rw [Hterm, sigma_one_of_zeroMargins hY, mul_zero]

lemma sigma_smul (k : ℕ) {n : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    sigma k (c • Y) = c ^ k * sigma k Y := by
  unfold sigma
  have hprod : ∀ (r f : Fin k → Fin n),
      (∏ t : Fin k, (c • Y) (r t) (f t)) = c ^ k * ∏ t : Fin k, Y (r t) (f t) := by
    intro r f
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
               Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod, ← Finset.mul_sum]
  ring

lemma Hterm_smul (k : ℕ) {n : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Hterm k (c • Y) = c ^ k * Hterm k Y := by
  unfold Hterm
  rw [sigma_smul]
  ring

/-- Number of permutations of `Fin n` agreeing with a given pair of `k`-injections `(r, c)`. -/
private lemma card_perm_extending {n k : ℕ} (_hk : k ≤ n)
    {r c : Fin k → Fin n} (hr : Function.Injective r) (hc : Function.Injective c) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t)).card =
      (n - k).factorial := by
  let S_c := {j : Fin n // j ∉ Finset.univ.image c}
  let S_r := {i : Fin n // i ∉ Finset.univ.image r}
  have hcard_c : Fintype.card S_c = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have hcard_r : Fintype.card S_r = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hbij : (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t)).card =
      Fintype.card (S_c ≃ S_r) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ =>
        let hσ' := (Finset.mem_filter.mp hσ).2
        { toFun := fun ⟨j, hj⟩ => ⟨σ j, by
            rw [Finset.mem_image]; rintro ⟨t, _, ht⟩
            exact hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, σ.injective (hσ' t |>.trans ht)⟩)⟩
          invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by
            rw [Finset.mem_image]; rintro ⟨t, _, ht⟩
            have := congrArg σ ht
            rw [hσ' t, σ.apply_symm_apply] at this
            exact hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, this⟩)⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) })
      (fun _ _ => Finset.mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ hEq => by
        have h1 := (Finset.mem_filter.mp hσ₁).2
        have h2 := (Finset.mem_filter.mp hσ₂).2
        refine Equiv.ext fun j => ?_
        by_cases hj : j ∈ Finset.univ.image c
        · rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
          exact (h1 t).trans (h2 t).symm
        · exact congrArg (fun e : S_c ≃ S_r => (e ⟨j, hj⟩).1) hEq)
      (fun e _ => by
        classical
        -- Construct σ : Perm (Fin n) sending c t ↦ r t and j ∉ im c ↦ (e ⟨j, hj⟩).1
        let f : Fin n → Fin n := fun j =>
          if hj : j ∈ Finset.univ.image c then
            r (Classical.choose (Finset.mem_image.mp hj))
          else (e ⟨j, hj⟩).1
        have hf_c : ∀ t : Fin k, f (c t) = r t := fun t => by
          have hmem : c t ∈ Finset.univ.image c := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
          simp only [f, hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hc hspec]
        have hf_inj : Function.Injective f := by
          intro j₁ j₂ hEq
          by_cases h1 : j₁ ∈ Finset.univ.image c <;> by_cases h2 : j₂ ∈ Finset.univ.image c
          · rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨t₂, _, rfl⟩
            rw [hf_c, hf_c] at hEq
            rw [hr hEq]
          · rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
            rw [hf_c] at hEq
            simp only [f, h2, ↓reduceDIte] at hEq
            exact ((e ⟨j₂, h2⟩).2 (Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, hEq⟩)).elim
          · rcases Finset.mem_image.mp h2 with ⟨t₂, _, rfl⟩
            rw [hf_c] at hEq
            simp only [f, h1, ↓reduceDIte] at hEq
            exact ((e ⟨j₁, h1⟩).2 (Finset.mem_image.mpr ⟨t₂, Finset.mem_univ _, hEq.symm⟩)).elim
          · simp only [f, h1, h2, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
        let σ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => hf_c t⟩, ?_⟩
        refine Equiv.ext fun ⟨j, hj⟩ => Subtype.ext ?_
        dsimp only [Equiv.coe_fn_mk]
        simp only [σ, Equiv.ofBijective_apply, f, hj, ↓reduceDIte])
  rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (hcard_c.trans hcard_r.symm)), hcard_c]

/-- Centered matching expansion: `per(P + Y) / α_n = ∑_{k=0}^n H_k(Y)`. -/
theorem permanent_add_uniform_div_alpha {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (uniformMat n + Y).permanent / alpha n = ∑ k ∈ Finset.range (n + 1), Hterm k Y := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have halpha_ne : alpha n ≠ 0 := (alpha_pos hn).ne'
  rw [div_eq_iff halpha_ne]
  -- Expand `(uniformMat n + Y).permanent` by `Finset.prod_add` over `S ⊆ Fin n`:
  have hexp : (uniformMat n + Y).permanent =
      ∑ k ∈ Finset.range (n + 1),
        ((n : ℝ)⁻¹) ^ (n - k) *
          ∑ S ∈ Finset.univ.powersetCard k,
            ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j := by
    unfold Matrix.permanent
    have h1 : ∀ σ : Perm (Fin n),
        (∏ j : Fin n, (uniformMat n + Y) (σ j) j) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            ((n : ℝ)⁻¹) ^ (n - S.card) * ∏ j ∈ S, Y (σ j) j := by
      intro σ
      have : (∏ j : Fin n, (uniformMat n + Y) (σ j) j) =
          ∏ j : Fin n, (Y (σ j) j + (n : ℝ)⁻¹) := by
        refine Finset.prod_congr rfl fun j _ => by simp [uniformMat, add_comm]
      rw [this, Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS),
          Finset.card_univ, Fintype.card_fin, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    -- Partition powerset by cardinality k ∈ range (n + 1)
    have hpart : (Finset.univ : Finset (Fin n)).powerset =
        (Finset.range (n + 1)).biUnion (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
                 Finset.mem_range, Finset.mem_powersetCard, true_and]
      exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2, ← Finset.mul_sum]
    · intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hexp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  -- Relate `∑ S (card k), ∑ σ, ∏ j ∈ S, Y (σ j) j` to `∑ r inj, ∑ c inj, ∏ t, Y (r t) (c t)`!
  -- Multiply both sides by `k!`: each `(S, σ)` has `k!` orderings `c : Fin k ↪ Fin n` of `S`,
  -- and each `(r, c)` has `(n - k)!` extensions `σ`!
  have hcount :
      (k.factorial : ℝ) * (∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j) =
      ((n - k).factorial : ℝ) *
        ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ∏ t : Fin k, Y (r t) (c t) := by
    -- Show BOTH sides equal `∑ c inj, ∑ σ : Perm (Fin n), ∏ t : Fin k, Y (σ (c t)) (c t)`!
    let Mid := ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      ∑ σ : Perm (Fin n), ∏ t : Fin k, Y (σ (c t)) (c t)
    have hL : (k.factorial : ℝ) * (∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j) = Mid := by
      unfold Mid
      -- Partition `c inj` by `Finset.univ.image c = S`!
      have hpart_c : Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop) =
          (Finset.univ.powersetCard k).biUnion (fun S =>
            (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
              (fun c => Finset.univ.image c = S)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                   Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hc
          exact ⟨Finset.univ.image c, Finset.card_image_of_injective _ hc |>.trans (by simp), hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      rw [hpart_c, Finset.sum_biUnion]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hterm : ∀ c ∈ (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
            (fun c => Finset.univ.image c = S),
            (∑ σ : Perm (Fin n), ∏ t : Fin k, Y (σ (c t)) (c t)) =
            ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j := by
          intro c hc
          have hcinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          have hcimg := (Finset.mem_filter.mp hc).2
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← hcimg, Finset.prod_image (fun a _ b _ hab => hcinj hab)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        -- Number of injections c : Fin k → Fin n with image S equals k!
        have hbij_S : ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
            (fun c => Finset.univ.image c = S)).card = Fintype.card (Fin k ≃ S) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun c hc =>
              let h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
              let h2 := (Finset.mem_filter.mp hc).2
              Equiv.ofBijective
                (fun t => ⟨c t, h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ t)⟩)
                ⟨fun a b hab => h1 (congrArg Subtype.val hab),
                 fun ⟨x, hx⟩ => by
                   rw [← h2] at hx
                   rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
                   exact ⟨t, rfl⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ _ c₂ _ hEq => funext fun t => congrArg (fun e : Fin k ≃ S => (e t).1) hEq)
            (fun e _ => ⟨fun t => (e t).1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨t, ht⟩ => ht ▸ (e t).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩,
              by ext t; rfl⟩)
        rw [hbij_S, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
      · intro S₁ _ S₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro c h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hR : ((n - k).factorial : ℝ) *
        ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ∏ t : Fin k, Y (r t) (c t) = Mid := by
      unfold Mid
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcinj := (Finset.mem_filter.mp hc).2
      -- Partition `σ : Perm (Fin n)` by `r = σ ∘ c`!
      have hpart_σ : (Finset.univ : Finset (Perm (Fin n))) =
          (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).biUnion
            (fun r => Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t)) := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨fun t => σ (c t), σ.injective.comp hcinj, fun _ => rfl⟩
      conv_rhs => rw [hpart_σ, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => by
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro σ h1 h2
        exact hne (funext fun t => ((Finset.mem_filter.mp h1).2 t).symm.trans ((Finset.mem_filter.mp h2).2 t)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrinj := (Finset.mem_filter.mp hr).2
      have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t),
          (∏ t : Fin k, Y (σ (c t)) (c t)) = ∏ t : Fin k, Y (r t) (c t) := by
        intro σ hσ
        refine Finset.prod_congr rfl fun t _ => by rw [(Finset.mem_filter.mp hσ).2 t]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_perm_extending hkn hrinj hcinj,
          nsmul_eq_mul]
    exact hL.trans hR.symm
  -- Combine algebra: `((n:ℝ)⁻¹)^(n-k) * (S-sum) = Hterm k Y * alpha n`!
  unfold Hterm Acoeff sigma alpha
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnpow : (n : ℝ) ^ k / (n : ℝ) ^ n = ((n : ℝ)⁻¹) ^ (n - k) := by
    rw [inv_pow]
    have h1 : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [h1]
    have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_ne
    have hnmk_ne : (n : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hn_ne
    field_simp [hnk_ne, hnmk_ne]
  have hS_eq : ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j =
      (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ) *
        ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ∏ t : Fin k, Y (r t) (c t) := by
    have hmul := congrArg ((k.factorial : ℝ)⁻¹ * ·) hcount
    rw [← mul_assoc, inv_mul_cancel₀ hkf_ne, one_mul, ← mul_assoc] at hmul
    exact hmul
  rw [hS_eq, ← hnpow]
  field_simp [hnf_ne, hkf_ne, pow_ne_zero n hn_ne]

/-! ### 2. Signed permutation distinctness expansion -/

/-- Inclusion-exclusion on injectivity via alternating sum over `Perm (Fin k)`. -/
lemma sum_inj_eq_sum_perm_sign {n k : ℕ} (F : (Fin k → Fin n) → ℝ) :
    ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), F r =
    ∑ π : Perm (Fin k), ((Perm.sign π : ℤ) : ℝ) *
      ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t), F r := by
  have hstab : ∀ r : Fin k → Fin n,
      (∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t),
        ((Perm.sign π : ℤ) : ℝ)) = if Function.Injective r then 1 else 0 := by
    intro r
    by_cases hr : Function.Injective r
    · simp only [hr, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t) = {1} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Equiv.ext fun t => hr (h t), fun h t => by rw [h]; rfl⟩
      rw [hfilt]; simp
    · simp only [hr, ↓reduceIte]
      unfold Function.Injective at hr
      push Not at hr
      rcases hr with ⟨a, b, hrab, hab⟩
      let τ : Perm (Fin k) := Equiv.swap a b
      have hτ_pres : ∀ t, r (τ t) = r t := fun t => by
        by_cases hta : t = a
        · subst hta; simp [τ, hrab]
        · by_cases htb : t = b
          · subst htb; simp [τ, hrab]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hta htb]
      let S := Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t)
      have hneg : ∑ π ∈ S, ((Perm.sign π : ℤ) : ℝ) = -(∑ π ∈ S, ((Perm.sign π : ℤ) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun π _ => τ * π) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          intro t; simp only [Perm.coe_mul, Function.comp_apply, hτ_pres, hπ t]
        · intro π₁ _ π₂ _ h; exact mul_left_cancel h
        · intro π hπ
          refine ⟨τ * π, ?_, by simp [τ, ← mul_assoc]⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          intro t; simp only [Perm.coe_mul, Function.comp_apply, hτ_pres, hπ t]
        · intro π _
          rw [map_mul, Perm.sign_swap hab]
          push_cast
          ring
      linarith
  have hlhs : ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), F r =
      ∑ r : Fin k → Fin n, (if Function.Injective r then (1 : ℝ) else 0) * F r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  rw [hlhs]
  simp_rw [← hstab, Finset.sum_mul]
  have h1 : ∀ r : Fin k → Fin n,
      (∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t),
        ((Perm.sign π : ℤ) : ℝ) * F r) =
      ∑ π : Perm (Fin k), if (∀ t, r (π t) = r t) then ((Perm.sign π : ℤ) : ℝ) * F r else 0 :=
    fun r => Finset.sum_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- If `π` has a fixed point `t₀` and `Z` has zero column sums, the fixed-point sum vanishes. -/
lemma sum_fix_vanish_of_fixedPoint {n k : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZcol : ∀ j, ∑ i, Z i j = 0) (π : Perm (Fin k)) {t₀ : Fin k} (hfix : π t₀ = t₀)
    (c : Fin k → Fin n) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
      ∏ t : Fin k, Z (r t) (c t) = 0 := by
  -- Split `r` into its value `i = r t₀` (completely unconstrained!) and its values on `univ.erase t₀`.
  let Rrest := Finset.univ.filter (fun f : {t : Fin k // t ≠ t₀} → Fin n =>
    ∀ t : {t : Fin k // t ≠ t₀}, f ⟨π t.1, fun h => t.2 (π.injective (h.trans hfix.symm))⟩ = f t)
  have hbij :
      ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
        ∏ t : Fin k, Z (r t) (c t) =
      ∑ f ∈ Rrest, ∑ i : Fin n,
        Z i (c t₀) * ∏ t : {t : Fin k // t ≠ t₀}, Z (f t) (c t.1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun r _ => (fun t => r t.1, r t₀)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_product, Rrest, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hr ⊢
      intro t; exact hr t.1
    · intro r₁ _ r₂ _ hEq
      funext t
      by_cases ht : t = t₀
      · subst ht; exact congrArg Prod.snd hEq
      · exact congrFun (congrArg Prod.fst hEq) ⟨t, ht⟩
    · rintro ⟨f, i⟩ hfi
      simp only [Finset.mem_product, Rrest, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hfi
      let r : Fin k → Fin n := fun t => if ht : t = t₀ then i else f ⟨t, ht⟩
      refine ⟨r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro t
        by_cases ht : t = t₀
        · subst ht; simp [r, hfix]
        · have hπt : π t ≠ t₀ := fun h => ht (π.injective (h.trans hfix.symm))
          simp only [r, ht, hπt, ↓reduceDIte]
          exact hfi ⟨t, ht⟩
      · ext t
        · simp [r, t.2]
        · simp [r]
    · intro r _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      congr 1
      refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨t, ht⟩ _ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
  rw [hbij]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [← Finset.sum_mul, hZcol (c t₀), zero_mul]

/-- Exact derangement expansion of `k! * σ_k(Z)` for any zero-margin matrix `Z`. -/
theorem factorial_mul_sigma_eq_derangements {n k : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) :
    (k.factorial : ℝ) * sigma k Z =
    ∑ π₁ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t),
      ∑ π₂ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t),
        ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin k, Z (r t) (c t) := by
  unfold sigma
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul]
  rw [sum_inj_eq_sum_perm_sign]
  -- Swap sum over c and expand inner injectivity too
  have hinner : ∀ π₁ : Perm (Fin k),
      (∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∏ t : Fin k, Z (r t) (c t)) =
      ∑ π₂ : Perm (Fin k), ((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t) := by
    intro π₁
    simp_rw [sum_inj_eq_sum_perm_sign]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π₂ _ => by rw [← Finset.mul_sum]
  have hmul_out : ∀ π₁ : Perm (Fin k),
      ((Perm.sign π₁ : ℤ) : ℝ) *
        (∑ π₂ : Perm (Fin k), ((Perm.sign π₂ : ℤ) : ℝ) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin k, Z (r t) (c t)) =
      ∑ π₂ : Perm (Fin k), ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) :=
    fun π₁ => Finset.mul_sum _ _ _
  simp_rw [hinner, hmul_out]
  -- Drop any π₁ or π₂ with a fixed point!
  have hdrop1 : ∀ π₁ : Perm (Fin k), (∃ t₀, π₁ t₀ = t₀) →
      (∑ π₂ : Perm (Fin k), ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t))) = 0 := by
    intro π₁ ⟨t₀, ht₀⟩
    refine Finset.sum_eq_zero fun π₂ _ => ?_
    rw [Finset.sum_comm]
    have h0 : ∀ c : Fin k → Fin n,
        (∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∏ t : Fin k, Z (r t) (c t)) = 0 :=
      fun c => sum_fix_vanish_of_fixedPoint hZ.2 π₁ ht₀ c
    simp [h0]
  have hdrop2 : ∀ π₁ π₂ : Perm (Fin k), (∃ t₀, π₂ t₀ = t₀) →
      ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) = 0 := by
    intro π₁ π₂ ⟨t₀, ht₀⟩
    have h0 : ∀ r : Fin k → Fin n,
        (∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin k, Z (r t) (c t)) = 0 := by
      intro r
      have := sum_fix_vanish_of_fixedPoint (Z := Zᵀ) (fun j => hZ.1 j) π₂ ht₀ r
      simpa [Matrix.transpose_apply] using this
    simp [h0]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Perm (Fin k) => ∀ t, π t ≠ t)]
  have hz1 : ∑ π₁ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ¬ ∀ t, π t ≠ t),
      ∑ π₂ : Perm (Fin k), ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) = 0 := by
    refine Finset.sum_eq_zero fun π₁ hπ₁ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hπ₁
    exact hdrop1 π₁ hπ₁
  rw [hz1, add_zero]
  refine Finset.sum_congr rfl fun π₁ _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Perm (Fin k) => ∀ t, π t ≠ t)]
  have hz2 : ∑ π₂ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ¬ ∀ t, π t ≠ t),
      ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) = 0 := by
    refine Finset.sum_eq_zero fun π₂ hπ₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hπ₂
    exact hdrop2 π₁ π₂ hπ₂
  rw [hz2, add_zero]
  refine Finset.sum_congr rfl fun π₂ _ => by ring

/-! ### 3. Low-degree formulas: `σ_2`, `σ_3`, and `σ_4 ≥ -3/8 + 3/4 * V` -/

lemma sigma_two {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ZeroMargins Z) :
    sigma 2 Z = (1 / 2 : ℝ) * frobNormSq Z := by
  have h := factorial_mul_sigma_eq_derangements (k := 2) hZ
  have hder : Finset.univ.filter (fun π : Perm (Fin 2) => ∀ t, π t ≠ t) = {Equiv.swap 0 1} := by
    decide
  rw [hder, Finset.sum_singleton, Finset.sum_singleton, Perm.sign_swap (by decide)] at h
  have hconst : ∀ f : Fin 2 → Fin n, (∀ t, f (Equiv.swap 0 1 t) = f t) ↔ f 0 = f 1 := by
    intro f
    constructor
    · intro hf; simpa using hf 1
    · intro h01 t; fin_cases t <;> simp [h01]
  have hsum : (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → Fin n => ∀ t, r (Equiv.swap 0 1 t) = r t),
      ∑ c ∈ Finset.univ.filter (fun c : Fin 2 → Fin n => ∀ t, c (Equiv.swap 0 1 t) = c t),
        ∏ t : Fin 2, Z (r t) (c t)) = frobNormSq Z := by
    unfold frobNormSq
    refine Finset.sum_bij (fun r _ => r 0) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq => by
        have h1 := (hconst r₁).mp (Finset.mem_filter.mp hr₁).2
        have h2 := (hconst r₂).mp (Finset.mem_filter.mp hr₂).2
        funext t; fin_cases t; exact hEq; exact h1.symm.trans (hEq.trans h2))
      (fun i _ => ⟨fun _ => i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      (fun r hr => by
        have hr01 := (hconst r).mp (Finset.mem_filter.mp hr).2
        refine Finset.sum_bij (fun c _ => c 0) (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ hEq => by
            have h1 := (hconst c₁).mp (Finset.mem_filter.mp hc₁).2
            have h2 := (hconst c₂).mp (Finset.mem_filter.mp hc₂).2
            funext t; fin_cases t; exact hEq; exact h1.symm.trans (hEq.trans h2))
          (fun j _ => ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
          (fun c hc => by
            have hc01 := (hconst c).mp (Finset.mem_filter.mp hc).2
            rw [Fin.prod_univ_two, ← hr01, ← hc01, sq]))
  rw [hsum] at h
  norm_num [Nat.factorial] at h
  linarith

noncomputable def innerRadius (n : ℕ) : ℝ :=
  (27 : ℝ) / (25 * Real.sqrt ((n - 1 : ℕ) : ℝ))

lemma Acoeff_two_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Acoeff n 2 := by
  unfold Acoeff
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hfac : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2]
    ring
  have hfacR : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by exact_mod_cast hfac
  have h2f : ((n - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 2)
  rw [hfacR, sq]
  have hsimp : (n : ℝ) * (n : ℝ) * ((n - 2).factorial : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ)) =
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by field_simp [hn_pos.ne', hm_pos.ne', h2f]
  rw [hsimp, one_le_div hm_pos]
  exact_mod_cast Nat.sub_le n 1


/-! ### 1. Elementary tensor calculus on `(Fin k → Fin n) → ℝ` -/

def tInner {n : ℕ} (k : ℕ) (u v : (Fin k → Fin n) → ℝ) : ℝ :=
  ∑ α : Fin k → Fin n, u α * v α

def tNormSq {n : ℕ} (k : ℕ) (u : (Fin k → Fin n) → ℝ) : ℝ :=
  tInner k u u

def tApply {n : ℕ} (k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin k → Fin n) → ℝ) : (Fin k → Fin n) → ℝ :=
  fun α => ∑ β : Fin k → Fin n, (∏ t : Fin k, M t (α t) (β t)) * v β

def singleSlot {n : ℕ} {k : ℕ} (t₀ : Fin k) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun t => if t = t₀ then A else 1

def OpBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x : Fin n → ℝ, ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2 ≤ L ^ 2 * ∑ j : Fin n, (x j) ^ 2

lemma tNormSq_nonneg {n : ℕ} (k : ℕ) (u : (Fin k → Fin n) → ℝ) : 0 ≤ tNormSq k u :=
  Finset.sum_nonneg fun α _ => mul_self_nonneg (u α)

lemma frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma abs_tInner_le {n : ℕ} (k : ℕ) (u v : (Fin k → Fin n) → ℝ) :
    |tInner k u v| ≤ Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu : 0 ≤ tNormSq k u := tNormSq_nonneg k u
  have hv : 0 ≤ tNormSq k v := tNormSq_nonneg k v
  have hsq : (tInner k u v) ^ 2 ≤ (Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    unfold tNormSq tInner
    simp only [← sq]
    exact hCS
  have hrhs : 0 ≤ Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((tInner k u v) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v) := Real.sqrt_sq hrhs

lemma tApply_one {n : ℕ} (k : ℕ) (v : (Fin k → Fin n) → ℝ) :
    tApply k (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) v = v := by
  funext α
  unfold tApply
  have hterm : ∀ β : Fin k → Fin n,
      (∏ t : Fin k, (1 : Matrix (Fin n) (Fin n) ℝ) (α t) (β t)) * v β =
        if β = α then v α else 0 := fun β => by
    by_cases h : β = α
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ t : Fin k, α t ≠ β t := by
        by_contra hall; push Not at hall; exact h (funext fun t => (hall t).symm)
      rcases hex with ⟨t₀, ht₀⟩
      have hp0 : ∏ t : Fin k, (1 : Matrix (Fin n) (Fin n) ℝ) (α t) (β t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
      rw [hp0, zero_mul]
  rw [Finset.sum_congr rfl (fun β _ => hterm β), Finset.sum_ite_eq']
  simp

lemma tApply_mul {n : ℕ} (k : ℕ) (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin k → Fin n) → ℝ) :
    tApply k (fun t => A t * B t) v = tApply k A (tApply k B v) := by
  funext α
  unfold tApply
  have hprod : ∀ γ : Fin k → Fin n,
      (∏ t : Fin k, (A t * B t) (α t) (γ t)) =
      ∑ β : Fin k → Fin n, (∏ t : Fin k, A t (α t) (β t)) * (∏ t : Fin k, B t (β t) (γ t)) := fun γ => by
    have h1 : (∏ t : Fin k, (A t * B t) (α t) (γ t)) =
        ∏ t : Fin k, ∑ j : Fin n, A t (α t) j * B t j (γ t) :=
      Finset.prod_congr rfl fun t _ => by simp [Matrix.mul_apply]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => by ring

lemma tInner_tApply {n : ℕ} (k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (u v : (Fin k → Fin n) → ℝ) :
    tInner k u (tApply k M v) = tInner k (tApply k (fun t => (M t)ᵀ) u) v := by
  unfold tInner tApply
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  have ht : ∀ t : Fin k, (M t)ᵀ (β t) (α t) = M t (α t) (β t) := fun _ => rfl
  simp_rw [ht]; ring

lemma tApply_singleSlot {n : ℕ} {k : ℕ} (t₀ : Fin k) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin k → Fin n) → ℝ) (α : Fin k → Fin n) :
    tApply k (singleSlot t₀ A) v α = ∑ j : Fin n, A (α t₀) j * v (Function.update α t₀ j) := by
  unfold tApply
  let S := Finset.univ.filter (fun β : Fin k → Fin n => ∀ t ≠ t₀, β t = α t)
  have hdrop : ∑ β : Fin k → Fin n, (∏ t : Fin k, singleSlot t₀ A t (α t) (β t)) * v β =
      ∑ β ∈ S, (∏ t : Fin k, singleSlot t₀ A t (α t) (β t)) * v β := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hβ => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hβ
    rcases hβ with ⟨t₁, ht₁, hne⟩
    have hp0 : ∏ t : Fin k, singleSlot t₀ A t (α t) (β t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₁) (by
        simp [singleSlot, ht₁, Ne.symm hne])
    rw [hp0, zero_mul]
  rw [hdrop]
  refine Finset.sum_bij (fun β _ => β t₀) (fun _ _ => Finset.mem_univ _)
    (fun β₁ h1 β₂ h2 hEq => by
      funext t
      by_cases ht : t = t₀
      · subst ht; exact hEq
      · exact ((Finset.mem_filter.mp h1).2 t ht).trans ((Finset.mem_filter.mp h2).2 t ht).symm)
    (fun j _ => ⟨Function.update α t₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => Function.update_of_ne ht _ _⟩,
      Function.update_self t₀ j α⟩)
    (fun β hβ => by
      have hupd : Function.update α t₀ (β t₀) = β := by
        funext t
        by_cases ht : t = t₀
        · subst ht; simp
        · rw [Function.update_of_ne ht]; exact ((Finset.mem_filter.mp hβ).2 t ht).symm
      rw [hupd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      have hrest : ∏ t ∈ Finset.univ.erase t₀, singleSlot t₀ A t (α t) (β t) = 1 :=
        Finset.prod_eq_one fun t ht => by
          have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
          simp [singleSlot, hne, Matrix.one_apply, (Finset.mem_filter.mp hβ).2 t hne]
      rw [hrest, mul_one]; simp [singleSlot])

def slotE {n k : ℕ} (t₀ : Fin k) : (Fin k → Fin n) ≃ Fin n × ({t : Fin k // t ≠ t₀} → Fin n) :=
  { toFun := fun α => (α t₀, fun t => α t.1)
    invFun := fun p t => if h : t = t₀ then p.1 else p.2 ⟨t, h⟩
    left_inv := fun α => funext fun t => by by_cases h : t = t₀ <;> simp [h]
    right_inv := fun ⟨i, γ⟩ => Prod.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht]) }

lemma tApply_slotE {n k : ℕ} (t₀ : Fin k) (A : Matrix (Fin n) (Fin n) ℝ) (v : (Fin k → Fin n) → ℝ)
    (i : Fin n) (γ : {t : Fin k // t ≠ t₀} → Fin n) :
    tApply k (singleSlot t₀ A) v ((slotE t₀).symm (i, γ)) = ∑ j : Fin n, A i j * v ((slotE t₀).symm (j, γ)) := by
  rw [tApply_singleSlot]
  have h0 : (slotE t₀).symm (i, γ) t₀ = i := by simp [slotE]
  rw [h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hupd : Function.update ((slotE t₀).symm (i, γ)) t₀ j = (slotE t₀).symm (j, γ) := by
    funext t; by_cases h : t = t₀ <;> simp [slotE, h]
  rw [hupd]

lemma tNormSq_singleSlot_le {n : ℕ} {k : ℕ} (t₀ : Fin k) {A : Matrix (Fin n) (Fin n) ℝ}
    {L : ℝ} (hL : OpBound A L) (v : (Fin k → Fin n) → ℝ) :
    tNormSq k (tApply k (singleSlot t₀ A) v) ≤ L ^ 2 * tNormSq k v := by
  let R := {t : Fin k // t ≠ t₀}
  let e : (Fin k → Fin n) ≃ Fin n × (R → Fin n) := slotE t₀
  have hsum_split : ∀ f : (Fin k → Fin n) → ℝ,
      ∑ α : Fin k → Fin n, f α = ∑ γ : R → Fin n, ∑ i : Fin n, f (e.symm (i, γ)) := fun f => by
    rw [Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun α => by simp),
        Fintype.sum_prod_type_right]
  unfold tNormSq tInner
  simp_rw [← sq]
  rw [hsum_split, hsum_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  have hlhs : ∀ i : Fin n, tApply k (singleSlot t₀ A) v (e.symm (i, γ)) =
      ∑ j : Fin n, A i j * v (e.symm (j, γ)) := fun i => tApply_slotE t₀ A v i γ
  simp_rw [hlhs]
  exact hL.2 (fun j => v (e.symm (j, γ)))

lemma tNormSq_tApply_le {n : ℕ} (k : ℕ) {M : Fin k → Matrix (Fin n) (Fin n) ℝ}
    {L : Fin k → ℝ} (hL : ∀ t : Fin k, OpBound (M t) (L t)) (v : (Fin k → Fin n) → ℝ) :
    tNormSq k (tApply k M v) ≤ (∏ t : Fin k, (L t) ^ 2) * tNormSq k v := by
  have hind : ∀ s : Finset (Fin k),
      tNormSq k (tApply k (fun t => if t ∈ s then M t else 1) v) ≤
        (∏ t ∈ s, (L t) ^ 2) * tNormSq k v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tApply_one]
    | @insert a s ha ih =>
      have hfac : (fun t => if t ∈ insert a s then M t else (1 : Matrix (Fin n) (Fin n) ℝ)) =
          fun t => singleSlot a (M a) t * (if t ∈ s then M t else 1) := by
        funext t
        by_cases hta : t = a
        · subst hta; simp [singleSlot, ha]
        · simp [singleSlot, hta]
      rw [hfac, tApply_mul, Finset.prod_insert ha, mul_assoc]
      calc tNormSq k (tApply k (singleSlot a (M a)) (tApply k (fun t => if t ∈ s then M t else 1) v))
          ≤ (L a) ^ 2 * tNormSq k (tApply k (fun t => if t ∈ s then M t else 1) v) :=
            tNormSq_singleSlot_le a (hL a) _
        _ ≤ (L a) ^ 2 * ((∏ t ∈ s, (L t) ^ 2) * tNormSq k v) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
  simpa using hind Finset.univ

lemma opBound_one {n : ℕ} : OpBound (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  refine ⟨by norm_num, fun x => ?_⟩
  simp [Matrix.one_apply]

lemma opBound_of_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OpBound A (Real.sqrt (frobNormSq A)) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rw [Real.sq_sqrt (frobNormSq_nonneg A)]
  calc ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (x j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
    _ = frobNormSq A * ∑ j : Fin n, (x j) ^ 2 := by rw [← Finset.sum_mul]; rfl

private lemma Xstar_00 {n : ℕ} {i j : Fin n} (hi : i.val = 0) (hj : j.val = 0) :
    Xstar n i j = tStar n := by unfold Xstar; simp [hi, hj]

private lemma Xstar_0j {n : ℕ} {i j : Fin n} (hi : i.val = 0) (hj : j.val ≠ 0) :
    Xstar n i j = aStar n := by unfold Xstar; simp [hi, hj]

private lemma Xstar_i0 {n : ℕ} {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val = 0) :
    Xstar n i j = aStar n := by unfold Xstar; simp [hi, hj]

private lemma Xstar_ii {n : ℕ} {i : Fin n} (hi : i.val ≠ 0) :
    Xstar n i i = 0 := by unfold Xstar; simp [hi]

private lemma Xstar_ij {n : ℕ} {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j) :
    Xstar n i j = bStar n := by unfold Xstar; simp [hi, hj, hij]

/-! ### 2. `B₀ = Xstar n - uniformMat n` satisfies `OpBound B₀ (bStar n)` -/

noncomputable def B0Mat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Xstar n - uniformMat n

lemma zeroMargins_B0Mat {n : ℕ} (hn : 4 ≤ n) : ZeroMargins (B0Mat n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact zeroMargins_sub (doublyStochastic_of_inFace (inFace_Xstar hn))
    ⟨fun _ _ => by dsimp [uniformMat]; positivity,
     fun _ => by dsimp [uniformMat]; simp [mul_inv_cancel₀ hnR],
     fun _ => by dsimp [uniformMat]; simp [mul_inv_cancel₀ hnR]⟩

lemma opBound_B0Mat {n : ℕ} (hn : 4 ≤ n) : OpBound (B0Mat n) (bStar n) := by
  have hb_pos : 0 < bStar n := bStar_pos hn
  refine ⟨hb_pos.le, fun x => ?_⟩
  have hzm := zeroMargins_B0Mat hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  -- Project `x` to centered `y`: `y i = x i - (∑ x) / n`!
  let μ : ℝ := (∑ j : Fin n, x j) / (n : ℝ)
  let y : Fin n → ℝ := fun i => x i - μ
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    dsimp [y, μ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hy_norm : ∑ i : Fin n, (y i) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 := by
    have hdiff : ∑ i : Fin n, (x i) ^ 2 - ∑ i : Fin n, (y i) ^ 2 = (n : ℝ) * μ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin n, (x i) ^ 2 - (y i) ^ 2 = 2 * μ * x i - μ ^ 2 := fun i => by dsimp [y]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
               Fintype.card_fin, nsmul_eq_mul]
      have hsx : ∑ i : Fin n, x i = (n : ℝ) * μ := by dsimp [μ]; field_simp [hn_pos.ne']
      rw [hsx]; ring
    nlinarith [mul_nonneg hn_pos.le (sq_nonneg μ)]
  have hBy_eq : ∀ i : Fin n, ∑ j : Fin n, B0Mat n i j * x j = ∑ j : Fin n, B0Mat n i j * y j := fun i => by
    have hsub : ∑ j : Fin n, B0Mat n i j * y j =
        ∑ j : Fin n, B0Mat n i j * x j - μ * ∑ j : Fin n, B0Mat n i j := by
      dsimp [y]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]
    rw [hsub, hzm.1 i, mul_zero, sub_zero]
  simp_rw [hBy_eq]
  -- Evaluate `B0Mat n * y` using `y_0` and zero-sum tail `z i = y i + y 0 / m` for `i ≠ 0`!
  let z0 : Fin n := ⟨0, by omega⟩
  have hrow0 : tStar n + (m : ℝ) * aStar n = 1 := tStar_add_mul_aStar hn
  have hrow1 : aStar n + ((m : ℝ) - 1) * bStar n = 1 := by
    have hc : ((n - 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show n - 2 + 1 = m by dsimp [m]; omega)
    rw [← hc, add_sub_cancel_right]; exact aStar_add_mul_bStar hn
  have htail_sum : ∑ j ∈ Finset.univ.erase z0, y j = -y z0 := by
    have h := hy_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
  have hBy0 : ∑ j : Fin n, B0Mat n z0 j * y j = (tStar n - aStar n) * y z0 := by
    have h1 : ∑ j : Fin n, B0Mat n z0 j * y j = ∑ j : Fin n, Xstar n z0 j * y j := by
      have hU : ∑ j : Fin n, uniformMat n z0 j * y j = 0 := by
        dsimp [uniformMat]; rw [← Finset.mul_sum, hy_sum, mul_zero]
      change ∑ j : Fin n, (Xstar n z0 j - uniformMat n z0 j) * y j = _
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hU, sub_zero]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have h0 : Xstar n z0 z0 = tStar n := Xstar_00 (by simp [z0]) (by simp [z0])
    have hr : ∑ j ∈ Finset.univ.erase z0, Xstar n z0 j * y j = aStar n * ∑ j ∈ Finset.univ.erase z0, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      rw [Xstar_0j (by simp [z0]) hj0]
    rw [h0, hr, htail_sum]; ring
  let z : Fin n → ℝ := fun i => y i + y z0 / (m : ℝ)
  have hz_sum : ∑ i ∈ Finset.univ.erase z0, z i = 0 := by
    dsimp [z]
    rw [Finset.sum_add_distrib, htail_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']; ring
  have hByi : ∀ i ∈ Finset.univ.erase z0,
      ∑ j : Fin n, B0Mat n i j * y j = (tStar n - aStar n) * (-y z0 / (m : ℝ)) - bStar n * z i := by
    intro i hi
    have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
    have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
    have h1 : ∑ j : Fin n, B0Mat n i j * y j = ∑ j : Fin n, Xstar n i j * y j := by
      have hU : ∑ j : Fin n, uniformMat n i j * y j = 0 := by
        dsimp [uniformMat]; rw [← Finset.mul_sum, hy_sum, mul_zero]
      change ∑ j : Fin n, (Xstar n i j - uniformMat n i j) * y j = _
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hU, sub_zero]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
    have h0 : Xstar n i z0 = aStar n := Xstar_i0 hi0v (by simp [z0])
    have hii : Xstar n i i = 0 := Xstar_ii hi0v
    have hr : ∑ j ∈ (Finset.univ.erase z0).erase i, Xstar n i j * y j =
        bStar n * ∑ j ∈ (Finset.univ.erase z0).erase i, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
      rw [Xstar_ij hi0v hj0 hji.symm]
    have hrem : ∑ j ∈ (Finset.univ.erase z0).erase i, y j = -y z0 - y i := by
      have h := htail_sum
      rw [← Finset.add_sum_erase _ _ hi] at h; linarith
    rw [h0, hii, zero_mul, zero_add, hr, hrem]
    dsimp [z]
    have hrel : aStar n - bStar n + bStar n / (m : ℝ) = -(tStar n - aStar n) / (m : ℝ) := by
      field_simp [hm_pos.ne']; linarith [hrow0, hrow1]
    have hlin : aStar n * y z0 + bStar n * (-y z0 - y i) =
        (aStar n - bStar n + bStar n / (m : ℝ)) * y z0 - bStar n * (y i + y z0 / (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    rw [hlin, hrel]; ring
  -- Orthogonal norm decomposition:
  have hnorm_y : ∑ i : Fin n, (y i) ^ 2 =
      (y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2 + ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have h1 : ∀ i ∈ Finset.univ.erase z0, (y i) ^ 2 = (z i) ^ 2 - 2 * (y z0 / (m : ℝ)) * z i + (y z0 / (m : ℝ)) ^ 2 :=
      fun i _ => by dsimp [z]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hz_sum, mul_zero, sub_zero, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnorm_By : ∑ i : Fin n, (∑ j : Fin n, B0Mat n i j * y j) ^ 2 =
      (tStar n - aStar n) ^ 2 * ((y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2) +
      (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hBy0]
    have h1 : ∀ i ∈ Finset.univ.erase z0,
        (∑ j : Fin n, B0Mat n i j * y j) ^ 2 =
          (tStar n - aStar n) ^ 2 * (y z0 / (m : ℝ)) ^ 2 +
          2 * (tStar n - aStar n) * (y z0 / (m : ℝ)) * bStar n * z i +
          (bStar n) ^ 2 * (z i) ^ 2 := fun i hi => by rw [hByi i hi]; ring
    have hs1 : ∑ i ∈ Finset.univ.erase z0, 2 * (tStar n - aStar n) * (y z0 / (m : ℝ)) * bStar n * z i = 0 := by
      rw [← Finset.mul_sum, hz_sum, mul_zero]
    have hs2 : ∑ i ∈ Finset.univ.erase z0, (bStar n) ^ 2 * (z i) ^ 2 =
        (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hs1, add_zero, hs2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have ht_pos : 0 < tStar n := tStar_pos hn
  have hta : tStar n ≤ aStar n := tStar_le_aStar hn
  have hab : aStar n ≤ bStar n := aStar_le_bStar hn
  have hsq_le : (tStar n - aStar n) ^ 2 ≤ (bStar n) ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ (y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2 := by positivity
  rw [hnorm_By]
  calc (tStar n - aStar n) ^ 2 * ((y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2) +
        (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2
      ≤ (bStar n) ^ 2 * ((y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2) +
        (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := by
        gcongr
    _ = (bStar n) ^ 2 * ∑ i : Fin n, (y i) ^ 2 := by rw [hnorm_y]; ring
    _ ≤ (bStar n) ^ 2 * ∑ i : Fin n, (x i) ^ 2 := mul_le_mul_of_nonneg_left hy_norm (sq_nonneg _)

/-! ### 3. Projected tensor `w_k`, 1-slot trace identity, and slot bound (Eq. 6.2) -/

noncomputable def Qmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - uniformMat n

lemma Qmat_transpose (n : ℕ) : (Qmat n)ᵀ = Qmat n := by
  ext i j; simp [Qmat, uniformMat, Matrix.one_apply, eq_comm]

lemma zeroMargins_Qmat {n : ℕ} (hn : 0 < n) : ZeroMargins (Qmat n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro i; simp [Qmat, uniformMat, Finset.sum_sub_distrib, Matrix.one_apply, mul_inv_cancel₀ hnR]
  · intro j; simp [Qmat, uniformMat, Finset.sum_sub_distrib, Matrix.one_apply, mul_inv_cancel₀ hnR]

lemma Qmat_mul_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Qmat n * Y = Y := by
  ext i j
  rw [Qmat, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, uniformMat]
  rw [← Finset.mul_sum, hY.2 j, mul_zero, sub_zero]

lemma mul_Qmat_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Y * Qmat n = Y := by
  ext i j
  rw [Qmat, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, uniformMat]
  rw [← Finset.sum_mul, hY.1 i, zero_mul, sub_zero]

lemma Qmat_mul_Qmat {n : ℕ} (hn : 0 < n) : Qmat n * Qmat n = Qmat n :=
  Qmat_mul_of_zeroMargins (zeroMargins_Qmat hn)

noncomputable def vSum (n k : ℕ) : (Fin k → Fin n) → ℝ :=
  fun α => if Function.Injective α then Real.sqrt (Acoeff n k / (k.factorial : ℝ)) else 0

noncomputable def wVec (n k : ℕ) : (Fin k → Fin n) → ℝ :=
  tApply k (fun _ => Qmat n) (vSum n k)

noncomputable def ckVal (n k : ℕ) : ℝ :=
  tNormSq k (wVec n k)

lemma ckVal_nonneg (n k : ℕ) : 0 ≤ ckVal n k := tNormSq_nonneg k _

lemma Hterm_eq_tInner_wVec {n k : ℕ} (hn : 0 < n) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Hterm k Y = tInner k (wVec n k) (tApply k (fun _ => Y) (wVec n k)) := by
  unfold wVec
  rw [← tApply_mul,
      show (fun _ : Fin k => Y * Qmat n) = fun _ => Y from funext fun _ => mul_Qmat_of_zeroMargins hY,
      show (fun _ : Fin k => Qmat n) = fun _ => (Qmat n)ᵀ from funext fun _ => (Qmat_transpose n).symm,
      ← tInner_tApply, ← tApply_mul,
      show (fun _ : Fin k => Qmat n * Y) = fun _ => Y from funext fun _ => Qmat_mul_of_zeroMargins hY]
  unfold Hterm sigma tInner tApply vSum
  have hA : 0 ≤ Acoeff n k / (k.factorial : ℝ) := div_nonneg (Acoeff_pos hn).le (Nat.cast_nonneg _)
  have hsq : Real.sqrt (Acoeff n k / (k.factorial : ℝ)) * Real.sqrt (Acoeff n k / (k.factorial : ℝ)) =
      Acoeff n k / (k.factorial : ℝ) := Real.mul_self_sqrt hA
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hα : Function.Injective α
  · simp only [hα, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : Function.Injective β
    · simp only [hβ, ↓reduceIte]
      have : Real.sqrt (Acoeff n k / (k.factorial : ℝ)) *
          ((∏ t : Fin k, Y (α t) (β t)) * Real.sqrt (Acoeff n k / (k.factorial : ℝ))) =
          (Real.sqrt (Acoeff n k / (k.factorial : ℝ)) * Real.sqrt (Acoeff n k / (k.factorial : ℝ))) *
          (∏ t : Fin k, Y (α t) (β t)) := by ring
      rw [this, hsq]; ring
    · simp [hβ]
  · simp [hα]

lemma ckVal_eq_Hterm_Qmat {n k : ℕ} (hn : 0 < n) : ckVal n k = Hterm k (Qmat n) := by
  unfold ckVal tNormSq
  rw [Hterm_eq_tInner_wVec hn (zeroMargins_Qmat hn)]
  unfold wVec
  rw [← tApply_mul]
  have hQ : (fun _ : Fin k => Qmat n * Qmat n) = (fun _ : Fin k => Qmat n) := by
    funext _; exact Qmat_mul_Qmat hn
  rw [hQ]

lemma wVec_perm_inv {n k : ℕ} (π : Perm (Fin n)) (α : Fin k → Fin n) :
    wVec n k (π ∘ α) = wVec n k α := by
  unfold wVec tApply
  refine Finset.sum_bij (fun β _ => π.symm ∘ β) (fun _ _ => Finset.mem_univ _)
    (fun β₁ _ β₂ _ h => funext fun t => π.symm.injective (congrFun h t))
    (fun β _ => ⟨π ∘ β, Finset.mem_univ _, funext fun t => by simp⟩)
    (fun β _ => ?_)
  have hv : vSum n k β = vSum n k (π.symm ∘ β) := by
    unfold vSum
    have hiff : Function.Injective β ↔ Function.Injective (π.symm ∘ β) :=
      ⟨fun h => π.symm.injective.comp h, fun h x y hxy => h (by simp [hxy])⟩
    by_cases hβ : Function.Injective β
    · simp only [hβ, hiff.mp hβ, ↓reduceIte]
    · simp only [hβ, mt hiff.mpr hβ, ↓reduceIte]
  have hp : ∀ t : Fin k, Qmat n (π (α t)) (β t) = Qmat n (α t) (π.symm (β t)) := fun t => by
    simp only [Qmat, Matrix.sub_apply, Matrix.one_apply, uniformMat]
    have hiff : π (α t) = β t ↔ α t = π.symm (β t) := by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [h, Equiv.apply_symm_apply]
    simp [hiff]
  simp_rw [Function.comp_apply, hp, hv]

lemma wVec_sum_slot_zero {n k : ℕ} (hn : 0 < n) (t₀ : Fin k) (α : Fin k → Fin n) :
    ∑ i : Fin n, wVec n k (Function.update α t₀ i) = 0 := by
  unfold wVec tApply
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [← Finset.sum_mul]
  have hzm := (zeroMargins_Qmat hn).2 (β t₀)
  have hprod : ∀ i : Fin n,
      ∏ t : Fin k, Qmat n (Function.update α t₀ i t) (β t) =
      Qmat n i (β t₀) * ∏ t ∈ Finset.univ.erase t₀, Qmat n (α t) (β t) := fun i => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  simp_rw [hprod, ← Finset.sum_mul, hzm, zero_mul]

/-- **1-slot trace identity (Section 6)**:
for `2 ≤ n` and any `ZeroMargins A`, `‖(A at slot t₀) w_k‖² = (c_k / (n - 1)) * ‖A‖_F²`. -/
lemma tNormSq_singleSlot_wVec {n k : ℕ} (hn : 2 ≤ n) (t₀ : Fin k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ZeroMargins A) :
    tNormSq k (tApply k (singleSlot t₀ A) (wVec n k)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * frobNormSq A := by
  let R := {t : Fin k // t ≠ t₀}
  let e : (Fin k → Fin n) ≃ Fin n × (R → Fin n) := slotE t₀
  let G : Matrix (Fin n) (Fin n) ℝ := fun j r =>
    ∑ γ : R → Fin n, wVec n k (e.symm (j, γ)) * wVec n k (e.symm (r, γ))
  have hG_perm : ∀ (π : Perm (Fin n)) (j r : Fin n), G (π j) (π r) = G j r := fun π j r => by
    dsimp [G]
    refine Finset.sum_bij (fun γ _ => fun t => π.symm (γ t)) (fun _ _ => Finset.mem_univ _)
      (fun γ₁ _ γ₂ _ h => funext fun t => π.symm.injective (congrFun h t))
      (fun γ _ => ⟨fun t => π (γ t), Finset.mem_univ _, funext fun t => by simp⟩)
      (fun γ _ => ?_)
    have h1 : ∀ a : Fin n, e.symm (π a, γ) = π ∘ e.symm (a, fun t => π.symm (γ t)) := fun a => by
      funext t; by_cases h : t = t₀ <;> simp [e, slotE, h]
    rw [h1 j, h1 r, wVec_perm_inv, wVec_perm_inv]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  have hG_diag : ∀ j : Fin n, G j j = G z0 z0 := fun j => by
    have h := hG_perm (Equiv.swap z0 j) z0 z0
    simpa [Equiv.swap_apply_left] using h
  have hG_off : ∀ j r : Fin n, j ≠ r → G j r = G z0 z1 := fun j r hjr => by
    -- Build perm `π` with `π z0 = j` and `π z1 = r`!
    let σ1 : Perm (Fin n) := Equiv.swap z0 j
    let σ2 : Perm (Fin n) := Equiv.swap (σ1 z1) r
    have hσ2j : σ2 j = j := by
      have h1 : j ≠ σ1 z1 := fun h => hz01 (σ1.injective (by rw [← h]; simp [σ1]))
      exact Equiv.swap_apply_of_ne_of_ne h1 hjr
    have h := hG_perm (σ2 * σ1) z0 z1
    have h0' : (σ2 * σ1) z0 = j := by simp [σ1, hσ2j]
    have h1' : (σ2 * σ1) z1 = r := by simp [σ2]
    rwa [h0', h1'] at h
  have hG_trace : ∑ j : Fin n, G j j = ckVal n k := by
    unfold ckVal tNormSq tInner
    rw [Fintype.sum_equiv e _ (fun p => wVec n k (e.symm p) * wVec n k (e.symm p)) (fun α => by simp),
        Fintype.sum_prod_type]
  have hG_rowsum : ∀ j : Fin n, ∑ r : Fin n, G j r = 0 := fun j => by
    dsimp [G]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [← Finset.mul_sum]
    have hupd : ∀ r : Fin n, e.symm (r, γ) = Function.update (e.symm (j, γ)) t₀ r := fun r => by
      funext t; by_cases h : t = t₀ <;> simp [e, slotE, h]
    rw [Finset.sum_congr rfl (fun r _ => congrArg (wVec n k) (hupd r)), wVec_sum_slot_zero (by omega), mul_zero]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmR : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hdiag_val : G z0 z0 = ckVal n k / (n : ℝ) := by
    have h := hG_trace
    simp_rw [hG_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    field_simp [hnR]; linarith
  have hoff_val : G z0 z1 = -(ckVal n k / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
    have h := hG_rowsum z0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h
    have hrest : ∑ r ∈ Finset.univ.erase z0, G z0 r = ((n - 1 : ℕ) : ℝ) * G z0 z1 := by
      have ht : ∀ r ∈ Finset.univ.erase z0, G z0 r = G z0 z1 := fun r hr =>
        hG_off z0 r (Finset.mem_erase.mp hr).1.symm
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrest, hdiag_val] at h
    field_simp [hnR, hmR] at h ⊢; linarith
  have hG_formula : ∀ j r : Fin n,
      G j r = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹) := fun j r => by
    by_cases hjr : j = r
    · subst hjr; rw [hG_diag, hdiag_val]; simp only [↓reduceIte]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      rw [hcast]; field_simp [hnR, show (n : ℝ) - 1 ≠ 0 by rw [← hcast]; exact hmR]
    · rw [hG_off j r hjr, hoff_val]; simp only [hjr, ↓reduceIte]
      field_simp [hnR, hmR]; ring
  -- Now expand `tNormSq k (tApply k (singleSlot t₀ A) (wVec n k))` using `G`!
  unfold tNormSq tInner
  rw [Fintype.sum_equiv e _ (fun p =>
      tApply k (singleSlot t₀ A) (wVec n k) (e.symm p) * tApply k (singleSlot t₀ A) (wVec n k) (e.symm p))
      (fun α => by simp),
      Fintype.sum_prod_type]
  have hslice : ∀ i : Fin n, ∀ γ : R → Fin n,
      tApply k (singleSlot t₀ A) (wVec n k) (e.symm (i, γ)) =
      ∑ j : Fin n, A i j * wVec n k (e.symm (j, γ)) := fun i γ => tApply_slotE t₀ A _ i γ
  simp_rw [hslice]
  have hrow_eval : ∀ i : Fin n,
      ∑ γ : R → Fin n, (∑ j : Fin n, A i j * wVec n k (e.symm (j, γ))) *
        (∑ r : Fin n, A i r * wVec n k (e.symm (r, γ))) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin n, (A i j) ^ 2 := fun i => by
    have h1 : ∑ γ : R → Fin n, (∑ j : Fin n, A i j * wVec n k (e.symm (j, γ))) *
          (∑ r : Fin n, A i r * wVec n k (e.symm (r, γ))) =
        ∑ j : Fin n, ∑ r : Fin n, A i j * A i r * G j r := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [G]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    rw [h1]
    simp_rw [hG_formula]
    have h2 : ∑ j : Fin n, ∑ r : Fin n, A i j * A i r *
          ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) =
        (ckVal n k / ((n - 1 : ℕ) : ℝ)) *
          (∑ j : Fin n, (A i j) ^ 2 - (n : ℝ)⁻¹ * (∑ j : Fin n, A i j) ^ 2) := by
      have hterm : ∀ j : Fin n, ∑ r : Fin n, A i j * A i r *
            ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) =
          (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((A i j) ^ 2 - (n : ℝ)⁻¹ * A i j * ∑ r : Fin n, A i r) := fun j => by
        have ht : ∀ r : Fin n, A i j * A i r *
            ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) =
            (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (A i j) ^ 2 else 0) - (n : ℝ)⁻¹ * A i j * A i r) := fun r => by
          split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl (fun r _ => ht r), ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_ite_eq, if_pos (Finset.mem_univ j), ← Finset.mul_sum]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      have : ∑ j : Fin n, (n : ℝ)⁻¹ * A i j * ∑ r : Fin n, A i r =
          (n : ℝ)⁻¹ * (∑ j : Fin n, A i j) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
      rw [this]
    rw [h2, hA.1 i, zero_pow two_ne_zero, mul_zero, sub_zero]
  simp_rw [hrow_eval, ← Finset.mul_sum]; rfl

/-- **General Tensor-Slot Bound (Eq. 6.2)**:
For `2 ≤ n`, `S ⊆ Fin k` with `2 ≤ S.card`, `ZeroMargins Δ`, and `OpBound B L`:
`|⟨w_k, (⊗_{t ∈ S} Δ ⊗_{t ∉ S} B) w_k⟩| ≤ (c_k / (n - 1)) * (√‖Δ‖_F²)^|S| * L^(k - |S|)`. -/
theorem abs_tInner_slot_bound {n k : ℕ} (hn : 2 ≤ n) (S : Finset (Fin k)) (hS2 : 2 ≤ S.card)
    {Δ B : Matrix (Fin n) (Fin n) ℝ} (hΔ : ZeroMargins Δ) {L : ℝ} (hB : OpBound B L) :
    |tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B) (wVec n k))| ≤
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * (Real.sqrt (frobNormSq Δ)) ^ S.card * L ^ (k - S.card) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hS_ne with ⟨t₁, ht₁⟩
  have hS1_ne : (S.erase t₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht₁]; omega)
  rcases hS1_ne with ⟨t₂, ht₂_er⟩
  have ht₁₂ : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂_er).1
  have ht₂ : t₂ ∈ S := (Finset.mem_erase.mp ht₂_er).2
  set s := Real.sqrt (frobNormSq Δ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hcm_nn : 0 ≤ ckVal n k / ((n - 1 : ℕ) : ℝ) := div_nonneg (ckVal_nonneg n k) (Nat.cast_nonneg _)
  let M_mid : Fin k → Matrix (Fin n) (Fin n) ℝ := fun t =>
    if t = t₁ ∨ t = t₂ then 1 else if t ∈ S then Δ else B
  have hfac : (fun t => if t ∈ S then Δ else B) =
      fun t => singleSlot t₁ Δ t * (M_mid t * singleSlot t₂ Δ t) := by
    funext t
    by_cases h1 : t = t₁
    · subst h1; simp [singleSlot, M_mid, ht₁, ht₁₂.symm]
    · by_cases h2 : t = t₂
      · subst h2; simp [singleSlot, M_mid, ht₂, h1]
      · simp [singleSlot, M_mid, h1, h2]
  rw [hfac, tApply_mul, tApply_mul, tInner_tApply]
  have htr_single : (fun t => (singleSlot t₁ Δ t)ᵀ) = singleSlot t₁ Δᵀ := by
    funext t; unfold singleSlot; split_ifs <;> simp
  rw [htr_single]
  have hΔT : ZeroMargins Δᵀ := ⟨hΔ.2, hΔ.1⟩
  have hnorm_ΔT : frobNormSq Δᵀ = frobNormSq Δ := by
    unfold frobNormSq; rw [Finset.sum_comm]; rfl
  have hL_left : tNormSq k (tApply k (singleSlot t₁ Δᵀ) (wVec n k)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2 := by
    rw [tNormSq_singleSlot_wVec hn t₁ hΔT, hnorm_ΔT]
    dsimp [s]; rw [Real.sq_sqrt (frobNormSq_nonneg Δ)]
  have hL_right0 : tNormSq k (tApply k (singleSlot t₂ Δ) (wVec n k)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2 := by
    rw [tNormSq_singleSlot_wVec hn t₂ hΔ]
    dsimp [s]; rw [Real.sq_sqrt (frobNormSq_nonneg Δ)]
  let L_mid : Fin k → ℝ := fun t => if t = t₁ ∨ t = t₂ then 1 else if t ∈ S then s else L
  have hOp_mid : ∀ t : Fin k, OpBound (M_mid t) (L_mid t) := fun t => by
    dsimp [M_mid, L_mid]; split_ifs
    · exact opBound_one
    · exact opBound_of_frob Δ
    · exact hB
  have hR_le : tNormSq k (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k))) ≤
      (∏ t : Fin k, (L_mid t) ^ 2) * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2) := by
    rw [← hL_right0]; exact tNormSq_tApply_le k hOp_mid _
  have hprod_mid : ∏ t : Fin k, (L_mid t) ^ 2 = (s ^ (S.card - 2) * L ^ (k - S.card)) ^ 2 := by
    have hsplit : (Finset.univ : Finset (Fin k)) =
        ({t₁, t₂} : Finset (Fin k)) ∪ ((S.erase t₁).erase t₂) ∪ (Finset.univ \ S) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                        Finset.mem_erase, Finset.mem_sdiff, true_and, true_iff]
      tauto
    have hd1 : Disjoint ({t₁, t₂} : Finset (Fin k)) ((S.erase t₁).erase t₂) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; tauto
    have hd2 : Disjoint (({t₁, t₂} : Finset (Fin k)) ∪ ((S.erase t₁).erase t₂)) (Finset.univ \ S) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; rcases h1 with (rfl | rfl) | ⟨_, _, ht⟩ <;> tauto
    rw [hsplit, Finset.prod_union hd2, Finset.prod_union hd1]
    have hp1 : ∏ t ∈ ({t₁, t₂} : Finset (Fin k)), (L_mid t) ^ 2 = 1 :=
      Finset.prod_eq_one fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp [L_mid]
    have hp2 : ∏ t ∈ (S.erase t₁).erase t₂, (L_mid t) ^ 2 = (s ^ 2) ^ (S.card - 2) := by
      have hterm : ∀ t ∈ (S.erase t₁).erase t₂, (L_mid t) ^ 2 = s ^ 2 := fun t ht => by
        simp only [Finset.mem_erase] at ht; simp [L_mid, ht.1, ht.2.1, ht.2.2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
          Finset.card_erase_of_mem ht₂_er, Finset.card_erase_of_mem ht₁, Nat.sub_sub]
    have hp3 : ∏ t ∈ Finset.univ \ S, (L_mid t) ^ 2 = (L ^ 2) ^ (k - S.card) := by
      have hterm : ∀ t ∈ Finset.univ \ S, (L_mid t) ^ 2 = L ^ 2 := fun t ht => by
        have hnot : t ∉ S := (Finset.mem_sdiff.mp ht).2
        have h1 : t ≠ t₁ := fun h => hnot (h ▸ ht₁)
        have h2 : t ≠ t₂ := fun h => hnot (h ▸ ht₂)
        simp [L_mid, h1, h2, hnot]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hp1, hp2, hp3, one_mul, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm 2 (S.card - 2), mul_comm 2 (k - S.card)]
  have hCS := abs_tInner_le k (tApply k (singleSlot t₁ Δᵀ) (wVec n k))
    (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k)))
  have hsq1 : Real.sqrt ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2) *
      Real.sqrt ((s ^ (S.card - 2) * L ^ (k - S.card)) ^ 2 * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ S.card * L ^ (k - S.card) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (pow_nonneg hs_nn _) (pow_nonneg hB.1 _)),
        mul_left_comm, Real.mul_self_sqrt (mul_nonneg hcm_nn (sq_nonneg s))]
    have hs_pow : s ^ 2 * s ^ (S.card - 2) = s ^ S.card := by
      rw [← pow_add, Nat.add_sub_cancel' hS2]
    calc (s ^ (S.card - 2) * L ^ (k - S.card)) * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2)
        = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * (s ^ 2 * s ^ (S.card - 2)) * L ^ (k - S.card) := by ring
      _ = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ S.card * L ^ (k - S.card) := by rw [hs_pow]
  calc |tInner k (tApply k (singleSlot t₁ Δᵀ) (wVec n k)) (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k)))|
      ≤ Real.sqrt (tNormSq k (tApply k (singleSlot t₁ Δᵀ) (wVec n k))) *
        Real.sqrt (tNormSq k (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k)))) := hCS
    _ ≤ Real.sqrt ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2) *
        Real.sqrt ((s ^ (S.card - 2) * L ^ (k - S.card)) ^ 2 * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2)) := by
        rw [hL_left, ← hprod_mid]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR_le) (Real.sqrt_nonneg _)
    _ = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ S.card * L ^ (k - S.card) := hsq1

/-! ### 4. Slot expansion of `per(Xstar + Δ) / alpha` and exported `taylorTerm` bound -/

noncomputable def taylorTerm (n j : ℕ) (Δ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc j n,
    ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
      tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r))

lemma Hterm_add_smul_expand {n r : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ZeroMargins Δ) (x : ℝ) :
    Hterm r (B0Mat n + x • Δ) =
      ∑ j ∈ Finset.range (r + 1), x ^ j *
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) := by
  have hB0 : ZeroMargins (B0Mat n) := zeroMargins_B0Mat hn
  have hzm : ZeroMargins (B0Mat n + x • Δ) :=
    ⟨fun i => by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hB0.1 i, hΔ.1 i],
     fun j => by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hB0.2 j, hΔ.2 j]⟩
  rw [Hterm_eq_tInner_wVec (by omega) hzm]
  have hpow_exp : ∀ α β : Fin r → Fin n,
      ∏ t : Fin r, (B0Mat n + x • Δ) (α t) (β t) =
      ∑ S : Finset (Fin r), x ^ S.card * ∏ t : Fin r, (if t ∈ S then Δ else B0Mat n) (α t) (β t) := fun α β => by
    have h1 : ∀ t : Fin r, (B0Mat n + x • Δ) (α t) (β t) = x * Δ (α t) (β t) + B0Mat n (α t) (β t) := fun t => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_sdiff (Finset.subset_univ S), Finset.prod_mul_distrib, Finset.prod_const]
    have h2 : ∏ t ∈ Finset.univ \ S, (if t ∈ S then Δ else B0Mat n) (α t) (β t) =
        ∏ t ∈ Finset.univ \ S, B0Mat n (α t) (β t) :=
      Finset.prod_congr rfl fun t ht => by
        have hnot : t ∉ S := (Finset.mem_sdiff.mp ht).2
        rw [if_neg hnot]
    have h3 : ∏ t ∈ S, (if t ∈ S then Δ else B0Mat n) (α t) (β t) =
        ∏ t ∈ S, Δ (α t) (β t) :=
      Finset.prod_congr rfl fun t ht => by rw [if_pos ht]
    rw [h2, h3]; ring
  have hsum_all : tInner r (wVec n r) (tApply r (fun _ => B0Mat n + x • Δ) (wVec n r)) =
      ∑ S : Finset (Fin r), x ^ S.card *
        tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) := by
    unfold tInner tApply
    have hstepA : ∀ α : Fin r → Fin n,
        wVec n r α * ∑ β : Fin r → Fin n, (∏ t : Fin r, (B0Mat n + x • Δ) (α t) (β t)) * wVec n r β =
        ∑ S : Finset (Fin r), x ^ S.card *
          (wVec n r α * ∑ β : Fin r → Fin n, (∏ t : Fin r, (if t ∈ S then Δ else B0Mat n) (α t) (β t)) * wVec n r β) := by
      intro α
      rw [Finset.mul_sum]
      have h1 : ∀ β : Fin r → Fin n,
          wVec n r α * ((∏ t : Fin r, (B0Mat n + x • Δ) (α t) (β t)) * wVec n r β) =
          ∑ S : Finset (Fin r),
            wVec n r α * (x ^ S.card * (∏ t : Fin r, (if t ∈ S then Δ else B0Mat n) (α t) (β t)) * wVec n r β) := by
        intro β
        rw [hpow_exp α β, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun β _ => h1 β), Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [Finset.sum_congr rfl (fun α _ => hstepA α), Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
  rw [hsum_all]
  -- Group `S : Finset (Fin r)` by `j = S.card ∈ range (r + 1)`!
  have hpart : (Finset.univ : Finset (Finset (Fin r))) =
      (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset (Fin r)).powersetCard j) := by
    ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
                      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]

lemma permanent_Xstar_add_smul_div_alpha {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ZeroMargins Δ) (x : ℝ) :
    (Xstar n + x • Δ).permanent / alpha n =
      ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ := by
  have hX : Xstar n + x • Δ = uniformMat n + (B0Mat n + x • Δ) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B0Mat, Matrix.sub_apply]; ring
  rw [hX, permanent_add_uniform_div_alpha (by omega)]
  have h1 : ∀ r ∈ Finset.range (n + 1),
      Hterm r (B0Mat n + x • Δ) =
      ∑ j ∈ Finset.range (n + 1), if j ≤ r then
        x ^ j * ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r))
      else 0 := fun r hr => by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Hterm_add_smul_expand hn hΔ x, ← Finset.sum_filter]
    congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold taylorTerm
  rw [← Finset.sum_filter, Finset.mul_sum]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

lemma taylorTerm_zero {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : ZeroMargins Δ) :
    taylorTerm n 0 Δ = pStar n / alpha n := by
  have h := permanent_Xstar_add_smul_div_alpha hn hΔ 0
  rw [zero_smul, add_zero, show (Xstar n).permanent = pStar n from permanent_Xstar hn] at h
  have hrhs : ∑ j ∈ Finset.range (n + 1), (0 : ℝ) ^ j * taylorTerm n j Δ = taylorTerm n 0 Δ := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  linarith

lemma taylorTerm_one_eq_zero {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : InTangent Δ) :
    taylorTerm n 1 Δ = 0 := by
  have hpoly : ∀ x : ℝ, (Xstar n + x • Δ).permanent / alpha n =
      ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ :=
    permanent_Xstar_add_smul_div_alpha hn hΔ.1
  have hd1 := (hasDerivAt_permanent_line (Xstar n) Δ).div_const (alpha n)
  have hd2 : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ)
      (taylorTerm n 1 Δ) 0 := by
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ)
        (∑ j ∈ Finset.range (n + 1), ((j : ℝ) * (0 : ℝ) ^ (j - 1)) * taylorTerm n j Δ) 0 :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j (0 : ℝ)).mul_const (taylorTerm n j Δ)
    refine hsum.congr_deriv ?_
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj
      cases j with
      | zero => simp
      | succ m =>
        have hm : m ≠ 0 := fun h => hj (by omega)
        simp [zero_pow hm]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hfun : (fun x : ℝ => (Xstar n + x • Δ).permanent / alpha n) =
      (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ) := funext hpoly
  rw [hfun] at hd1
  have heq := hd1.unique hd2
  erw [first_variation_Xstar_eq_zero hn Δ hΔ, zero_div] at heq
  exact heq.symm

lemma permanent_Xstar_add_div_alpha {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : InTangent Δ) :
    (Xstar n + Δ).permanent / alpha n = pStar n / alpha n + ∑ j ∈ Finset.Icc 2 n, taylorTerm n j Δ := by
  have h := permanent_Xstar_add_smul_div_alpha hn hΔ.1 1
  simp only [one_smul, one_pow, one_mul] at h
  have hsplit : Finset.range (n + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [h, hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega)]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
             taylorTerm_zero hn hΔ.1, taylorTerm_one_eq_zero hn hΔ, add_zero]

/-! ### 5. Exact closed formula & ODE recurrence for `c_k = H_k(Q)` -/

/-- Exact polynomial `P_n(X) = ∑_{j=0}^n (n^j / j!) X^j (1 - X)^{n - j}` generating `c_k = H_k(Q)`. -/
noncomputable def ckPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)

lemma ckPoly_eval_eq_permanent {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (ckPoly n).eval y = (uniformMat n + y • Qmat n).permanent / alpha n := by
  have hmat : uniformMat n + y • Qmat n = (1 - y) • uniformMat n + y • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [Qmat, uniformMat]; ring
  rw [hmat, Matrix.permanent]
  -- Expand `∏ i, ((1 - y)/n + y * δ_{i, σ i})` over the subset `S ⊆ Fix(σ)` choosing the diagonal `y`!
  have hexp : ∀ σ : Perm (Fin n),
      ∏ i : Fin n, (((1 - y) • uniformMat n + y • (1 : Matrix (Fin n) (Fin n) ℝ)) (σ i) i) =
      ∑ S ∈ Finset.univ.powerset,
        (∏ i ∈ S, if i = σ i then y else 0) * ((1 - y) / (n : ℝ)) ^ (n - S.card) := fun σ => by
    have h1 : ∀ i : Fin n, (((1 - y) • uniformMat n + y • (1 : Matrix (Fin n) (Fin n) ℝ)) (σ i) i) =
        (if i = σ i then y else 0) + (1 - y) / (n : ℝ) := fun i => by
      change (1 - y) * (n : ℝ)⁻¹ + y * (if σ i = i then (1 : ℝ) else 0) = _
      by_cases h : i = σ i
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun σ _ => hexp σ)]
  rw [Finset.sum_comm]
  -- For a fixed `S`, `∑ σ, ∏ i ∈ S, (if i = σ i then y else 0) = y^|S| * (n - |S|)!`!
  have hfix : ∀ S : Finset (Fin n),
      ∑ σ : Perm (Fin n), (∏ i ∈ S, if i = σ i then y else 0) * ((1 - y) / (n : ℝ)) ^ (n - S.card) =
      ((n - S.card).factorial : ℝ) * y ^ S.card * ((1 - y) / (n : ℝ)) ^ (n - S.card) := fun S => by
    rw [← Finset.sum_mul]
    have hdrop : ∑ σ : Perm (Fin n), (∏ i ∈ S, if i = σ i then y else 0) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i), y ^ S.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i)]
      have h0 : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ¬ ∀ i ∈ S, σ i = i),
          (∏ i ∈ S, if i = σ i then y else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
        rcases hσ with ⟨i₀, hi₀, hne⟩
        exact Finset.prod_eq_zero hi₀ (by simp [Ne.symm hne])
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hfixS := (Finset.mem_filter.mp hσ).2
      have hp1 : ∀ i ∈ S, (if i = σ i then y else 0) = y := fun i hi => if_pos (hfixS i hi).symm
      rw [Finset.prod_congr rfl hp1, Finset.prod_const]
    rw [hdrop, Finset.sum_const, nsmul_eq_mul]
    -- Count perms fixing `S`: bijection with `Perm {i // i ∉ S}`, card `(n - S.card)!`!
    have hcard : (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i)).card = (n - S.card).factorial := by
      let T := {i : Fin n // i ∉ S}
      have hT : Fintype.card T = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have hbij : (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i)).card = Fintype.card (Perm T) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun σ hσ =>
          let hf := (Finset.mem_filter.mp hσ).2
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun h => hi (by have := hf (σ i) h; exact (σ.injective this) ▸ h)⟩
            invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, fun h => hj (by have := hf (σ.symm j) h; rw [Equiv.apply_symm_apply] at this; exact this ▸ h)⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) })
          (fun _ _ => Finset.mem_univ _)
          (fun σ₁ h1 σ₂ h2 hEq => Equiv.ext fun i => by
            by_cases hi : i ∈ S
            · exact ((Finset.mem_filter.mp h1).2 i hi).trans ((Finset.mem_filter.mp h2).2 i hi).symm
            · exact congrArg (fun τ : Perm T => (τ ⟨i, hi⟩).1) hEq)
          (fun τ _ => ⟨Perm.ofSubtype τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi =>
              Perm.ofSubtype_apply_of_not_mem τ (by simpa using hi)⟩,
            Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (Perm.ofSubtype_apply_of_mem τ hi)⟩)
      rw [hbij, Fintype.card_perm, hT]
    rw [hcard]
  rw [Finset.sum_congr rfl (fun S _ => hfix S)]
  -- Group `S` by `j = S.card ∈ range (n + 1)` and divide by `alpha n = n! / n^n`!
  have hpart : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.range (n + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext S; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
                      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
      Finset.sum_div]
  unfold ckPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ((n - S.card).factorial : ℝ) * y ^ S.card * ((1 - y) / (n : ℝ)) ^ (n - S.card) =
      (n.choose j : ℝ) * ((n - j).factorial : ℝ) * y ^ j * ((1 - y) / (n : ℝ)) ^ (n - j) := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hconst]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
             Polynomial.eval_sub, Polynomial.eval_one]
  unfold alpha
  have hch : (n.choose j : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) / (j.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjn
    have hR : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hnat
    have hjf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp [hjf]; linarith
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ j * (n : ℝ) ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hch, div_pow, hpow]
  field_simp [hnf, pow_ne_zero j hn_ne, pow_ne_zero (n - j) hn_ne]

lemma ckVal_eq_ckPoly_coeff {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ckVal n k = (ckPoly n).coeff k := by
  let Qp : ℝ[X] := ∑ r ∈ Finset.range (n + 1), Polynomial.C (ckVal n r) * Polynomial.X ^ r
  have heval : ∀ y : ℝ, Qp.eval y = (ckPoly n).eval y := fun y => by
    rw [ckPoly_eval_eq_permanent hn y, permanent_add_uniform_div_alpha hn]
    dsimp [Qp]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Hterm_smul, ← ckVal_eq_Hterm_Qmat hn]; ring
  have hpoly : Qp = ckPoly n := Polynomial.funext heval
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff k) hpoly
  dsimp [Qp] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hlhs : ∑ r ∈ Finset.range (n + 1), (Polynomial.C (ckVal n r) * Polynomial.X ^ r).coeff k = ckVal n k := by
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))]
  linarith

/-- **Exact polynomial ODE for `ckPoly n`**: `(1 - X)^2 * P_n'(X) = n X P_n(X) - n (n^n / n!) X^n`. -/
private lemma ckPoly_deriv_eq (n : ℕ) :
    (1 - Polynomial.X) ^ 2 * (ckPoly n).derivative =
      Polynomial.C (n : ℝ) * Polynomial.X * ckPoly n -
      Polynomial.C ((n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * Polynomial.X ^ n := by
  unfold ckPoly
  rw [map_sum, Finset.mul_sum]
  have hfac (m : ℕ) : ((m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
      (n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ)) := by
    rw [Nat.factorial_succ, pow_succ]; push_cast
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp [hm1, hmf]
  -- Compute `(1 - X) * P_n'(X)` first, then multiply by `(1 - X)`!
  have hstep1 : (1 - Polynomial.X) * (∑ j ∈ Finset.range (n + 1),
        (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).derivative) =
      ∑ j ∈ Finset.range n,
        Polynomial.C ((n : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ (j + 1) * (1 - Polynomial.X) ^ (n - 1 - j) -
      Polynomial.C ((n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * Polynomial.X ^ n := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).derivative =
        (if j = 0 then 0 else Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) *
          Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (n + 1 - j)) -
        Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
      have hpart1 : (1 - Polynomial.X) *
          (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (n - j)) =
          if j = 0 then 0 else Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) *
            Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (n + 1 - j) := by
        cases j with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hpow1 : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ (n - (m + 1)) = ((1 : ℝ[X]) - Polynomial.X) ^ (n - m) := by
            rw [← pow_succ', show n - (m + 1) + 1 = n - m by omega]
          calc (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
                (Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m) * (1 - Polynomial.X) ^ (n - (m + 1)))
              = Polynomial.C (((m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
                Polynomial.X ^ m * ((1 - Polynomial.X) * (1 - Polynomial.X) ^ (n - (m + 1))) := by rw [map_mul]; ring
            _ = Polynomial.C ((n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ))) *
                Polynomial.X ^ m * (1 - Polynomial.X) ^ (n + 1 - (m + 1)) := by
                rw [hfac m, hpow1, Nat.succ_sub_succ]
      have hpart2 : (1 - Polynomial.X) *
          (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
            (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1)) =
          -Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
        by_cases hjn' : j = n
        · subst hjn'; simp
        · have hpow2 : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ (n - j - 1) = ((1 : ℝ[X]) - Polynomial.X) ^ (n - j) := by
            rw [← pow_succ', show n - j - 1 + 1 = n - j by omega]
          calc (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
                (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1))
              = -Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) *
                Polynomial.X ^ j * ((1 - Polynomial.X) * (1 - Polynomial.X) ^ (n - j - 1)) := by rw [map_mul]; ring
            _ = _ := by rw [hpow2]
      calc (1 - Polynomial.X) *
            (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (n - j) +
             Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
               (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1))
          = (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (n - j)) +
            (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
               (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1)) := mul_add _ _ _
        _ = _ := by rw [hpart1, hpart2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hshift : ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then (0 : ℝ[X]) else Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) *
          Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (n + 1 - j)) =
        ∑ j ∈ Finset.range n,
          Polynomial.C ((n : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ]
    have hsub_end : ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) =
        ∑ j ∈ Finset.range n,
          Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      rw [Finset.sum_range_succ]; simp
    rw [hshift, hsub_end, ← Finset.sum_sub_distrib]
    have hcomb : ∀ j ∈ Finset.range n,
        Polynomial.C ((n : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) -
        Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) =
        if j = 0 then 0 else
          Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hdiff : (n : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) -
            ((n - (m + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
            (n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [hnj]; linarith [hfac m]
        calc Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) * Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (n - (m + 1)) -
              Polynomial.C (((n - (m + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) * Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (n - (m + 1))
            = Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) -
                ((n - (m + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
                Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (n - (m + 1)) := by rw [map_sub]; ring
          _ = _ := by rw [hdiff]
    rw [Finset.sum_congr rfl hcomb]
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', if_pos rfl, add_zero]
      rw [Finset.sum_range_succ]
      have heq : ∑ x ∈ Finset.range m,
          (if x + 1 = 0 then (0 : ℝ[X]) else Polynomial.C ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ (x + 1 - 1) / ((x + 1 - 1).factorial : ℝ))) *
            Polynomial.X ^ (x + 1) * (1 - Polynomial.X) ^ (m + 1 - (x + 1))) =
          ∑ x ∈ Finset.range m,
            Polynomial.C ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ x / (x.factorial : ℝ))) * Polynomial.X ^ (x + 1) * (1 - Polynomial.X) ^ (m - x) := by
        refine Finset.sum_congr rfl fun x _ => by simp [Nat.succ_sub_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at heq ⊢
      rw [heq, Nat.sub_self, pow_zero, mul_one]
      have htop : ((m : ℝ) + 1) ^ m / (m.factorial : ℝ) = ((m : ℝ) + 1) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        field_simp [hm1, hmf]
      rw [htop]; ring
  -- Multiply `hstep1` by `(1 - X)`!
  have hstep2 := congrArg ((1 - Polynomial.X) * ·) hstep1
  rw [← mul_assoc, ← sq, Finset.mul_sum] at hstep2
  rw [hstep2, mul_sub, Finset.mul_sum]
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hmain : ∑ x ∈ Finset.range n,
      (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) * ((n : ℝ) ^ x / (x.factorial : ℝ))) *
        Polynomial.X ^ (x + 1) * (1 - Polynomial.X) ^ (n - 1 - x)) =
      ∑ x ∈ Finset.range n,
        Polynomial.C (n : ℝ) * Polynomial.X *
          (Polynomial.C ((n : ℝ) ^ x / (x.factorial : ℝ)) * Polynomial.X ^ x * (1 - Polynomial.X) ^ (n - x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxn : x < n := Finset.mem_range.mp hx
    have hpow : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ (n - 1 - x) = ((1 : ℝ[X]) - Polynomial.X) ^ (n - x) := by
      rw [← pow_succ', show n - 1 - x + 1 = n - x by omega]
    rw [map_mul, pow_succ]
    calc (1 - Polynomial.X) * (Polynomial.C (n : ℝ) * Polynomial.C ((n : ℝ) ^ x / (x.factorial : ℝ)) *
            (Polynomial.X ^ x * Polynomial.X) * (1 - Polynomial.X) ^ (n - 1 - x))
        = Polynomial.C (n : ℝ) * Polynomial.X *
            (Polynomial.C ((n : ℝ) ^ x / (x.factorial : ℝ)) * Polynomial.X ^ x * ((1 - Polynomial.X) * (1 - Polynomial.X) ^ (n - 1 - x))) := by ring
      _ = _ := by rw [hpow]
  rw [hmain]
  simp only [Nat.sub_self, pow_zero, mul_one, map_mul]
  ring

/-- **Exact positive recurrence for `c_k`** (`1 ≤ k ≤ n`):
`k * c_k = n * ∑_{r=1}^{k-1} r * c_{k - 1 - r}`. -/
lemma ckVal_recurrence {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * ckVal n k = (n : ℝ) * ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * ckVal n (k - 1 - r) := by
  have hstep3 : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      (m : ℝ) * ckVal n m - 2 * ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) + ((m - 2 : ℕ) : ℝ) * ckVal n (m - 2) =
      (n : ℝ) * ckVal n (m - 2) := by
    intro m hm2 hmn
    have hde := congrArg (fun p : ℝ[X] => p.coeff (m - 1)) (ckPoly_deriv_eq n)
    have hX2 : (Polynomial.X ^ 2 * (ckPoly n).derivative).coeff (m - 1) =
        ((m - 2 : ℕ) : ℝ) * ckVal n (m - 2) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, sq, mul_assoc, Polynomial.coeff_X_mul]
      cases hm2' : m - 2 with
      | zero => simp
      | succ s =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ← ckVal_eq_ckPoly_coeff hn (by omega)]
        push_cast; ring
    have hlhs : ((1 - Polynomial.X) ^ 2 * (ckPoly n).derivative).coeff (m - 1) =
        (m : ℝ) * ckVal n m - 2 * ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) + ((m - 2 : ℕ) : ℝ) * ckVal n (m - 2) := by
      have hexp : (1 - Polynomial.X) ^ 2 * (ckPoly n).derivative =
          (ckPoly n).derivative - Polynomial.C (2 : ℝ) * (Polynomial.X * (ckPoly n).derivative) +
          Polynomial.X ^ 2 * (ckPoly n).derivative := by
        rw [map_ofNat]; ring
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, hX2, Polynomial.coeff_C_mul,
          Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, ← ckVal_eq_ckPoly_coeff hn hmn]
      conv_lhs => rw [hm1, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      rw [show m - 2 + 1 = m - 1 by omega, ← ckVal_eq_ckPoly_coeff hn (by omega)]
      have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
      have hm2R : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m - 2 + 1 = m - 1 by omega)
      linear_combination ckVal n m * hm1R - 2 * ckVal n (m - 1) * hm2R
    have hrhs : (Polynomial.C (n : ℝ) * Polynomial.X * ckPoly n -
        Polynomial.C ((n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * Polynomial.X ^ n).coeff (m - 1) =
        (n : ℝ) * ckVal n (m - 2) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hne : n ≠ m - 1 := by omega
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_neg hne.symm, sub_zero,
          mul_assoc, Polynomial.coeff_C_mul, hm1, Polynomial.coeff_X_mul, ← ckVal_eq_ckPoly_coeff hn (by omega)]
    rw [hlhs, hrhs] at hde
    exact hde
  have hc1 : ckVal n 1 = 0 := by
    rw [ckVal_eq_Hterm_Qmat hn, Hterm_one_of_zeroMargins (zeroMargins_Qmat hn)]
  -- Telescope 1: `m * c_m - (m - 1) * c_{m - 1} = n * ∑_{j=0}^{m-2} c_j` for `1 ≤ m ≤ n`!
  have htel1 : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (m : ℝ) * ckVal n m - ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) =
      (n : ℝ) * ∑ j ∈ Finset.range (m - 1), ckVal n j := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base => simp [hc1]
    | succ m hm1 ih =>
      have h1 := ih (by omega)
      have h2 := hstep3 (m + 1) (by omega) hmn
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 - 2 = m - 1 := by omega
      rw [hsub1, hsub2] at h2
      rw [hsub1]
      have hrange : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp), mul_add]
      linarith
  -- Telescope 2: `k * c_k = ∑_{m=1}^k (m c_m - (m-1) c_{m-1}) = n * ∑_{m=1}^k ∑_{j=0}^{m-2} c_j`!
  have htel2 : (k : ℝ) * ckVal n k =
      ∑ m ∈ Finset.Icc 1 k, ((m : ℝ) * ckVal n m - ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1)) := by
    induction k, hk1 using Nat.le_induction with
    | base => simp [hc1]
    | succ m hm1 ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih (by omega)]
      simp only [Nat.add_sub_cancel]; ring
  rw [htel2]
  have hsub : ∀ m ∈ Finset.Icc 1 k,
      (m : ℝ) * ckVal n m - ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) =
      (n : ℝ) * ∑ j ∈ Finset.range (m - 1), ckVal n j := fun m hm =>
    htel1 m (Finset.mem_Icc.mp hm).1 ((Finset.mem_Icc.mp hm).2.trans hkn)
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  congr 1
  -- Swap `∑_{m=1}^k ∑_{j=0}^{m-2} c_j = ∑_{j=0}^{k-2} (k - 1 - j) c_j = ∑_{r=1}^{k-1} r c_{k - 1 - r}`!
  have hswap : ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range (m - 1), ckVal n j =
      ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * ckVal n j := by
    have h1 : ∀ m ∈ Finset.Icc 1 k,
        ∑ j ∈ Finset.range (m - 1), ckVal n j =
        ∑ j ∈ Finset.range (k - 1), if j < m - 1 then ckVal n j else 0 := fun m hm => by
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k - 1 := Finset.mem_range.mp hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.Icc 1 k).filter (fun m => j < m - 1) = Finset.Icc (j + 2) k := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; exact_mod_cast (show k + 1 - (j + 2) = k - 1 - j by omega)
  rw [hswap]
  refine Finset.sum_bij (fun j _ => k - 1 - j)
    (fun j hj => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
    (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
    (fun r hr => ⟨k - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun j hj => by have := Finset.mem_range.mp hj; rw [show k - 1 - (k - 1 - j) = j by omega])

/-! ### 6. Uniform analytic inner comparison for `n ≥ 21` (`inner_ge_21`) -/

noncomputable def Aconst : ℝ := 21 / 20
noncomputable def vConst : ℝ := 9 / 40
noncomputable def zConst : ℝ := 47 / 100

noncomputable def Cseq : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Aconst / ((k + 1 : ℕ) : ℝ)) *
      ∑ r ∈ (Finset.Icc 1 k).attach, (r.1 : ℝ) * vConst ^ (r.1 - 1) * Cseq (k - r.1)
termination_by k => k
decreasing_by
  have h1 : 1 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
  omega

lemma Cseq_zero : Cseq 0 = 1 := by simp [Cseq]

lemma Cseq_succ (k : ℕ) :
    Cseq (k + 1) = (Aconst / ((k + 1 : ℕ) : ℝ)) *
      ∑ r ∈ Finset.Icc 1 k, (r : ℝ) * vConst ^ (r - 1) * Cseq (k - r) := by
  rw [Cseq]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) (fun r => (r : ℝ) * vConst ^ (r - 1) * Cseq (k - r))

lemma Cseq_nonneg (k : ℕ) : 0 ≤ Cseq k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [Cseq_zero]
    | m + 1 =>
      rw [Cseq_succ]
      refine mul_nonneg (by unfold Aconst; positivity) (Finset.sum_nonneg fun r hr => ?_)
      have h1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hC := ih (m - r) (by omega)
      unfold vConst; positivity

lemma Cseq_one : Cseq 1 = 0 := by rw [Cseq_succ]; simp
lemma Cseq_two : Cseq 2 = Aconst / 2 := by rw [Cseq_succ]; simp [Cseq_zero]
lemma Cseq_three : Cseq 3 = 2 * Aconst * vConst / 3 := by
  rw [Cseq_succ]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Cseq_one, Cseq_zero]; ring

lemma Cseq_four_ge : Aconst ^ 2 / 8 ≤ Cseq 4 := by
  rw [Cseq_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_zero, pow_one, Cseq_two, Cseq_one, Cseq_zero]
  unfold Aconst vConst; norm_num

lemma ckVal_div_le_Cseq {n : ℕ} (hn : 21 ≤ n) :
    ∀ k ≤ n, ckVal n k / (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ k ≤ Cseq k := by
  let m : ℕ := n - 1
  have hm : 20 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hnm : (n : ℝ) / (m : ℝ) ≤ Aconst := by
    unfold Aconst
    rw [div_le_div_iff₀ hmR (by norm_num)]
    have h1 : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show m + 1 = n by omega)
    have h2 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hinv_sm : (Real.sqrt (m : ℝ))⁻¹ ≤ vConst := by
    unfold vConst
    rw [inv_le_comm₀ hsm_pos (by norm_num)]
    have hsq : ((40 / 9 : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have h2 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [show ((40 / 9 : ℝ)) ^ 2 < 20 by norm_num]
    calc (9 / 40 : ℝ)⁻¹ = 40 / 9 := by norm_num
      _ ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hsq
  intro k hkn
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [Cseq_zero, pow_zero, div_one, ckVal_eq_Hterm_Qmat (by omega), Hterm_zero]
    | j + 1 =>
      rw [Cseq_succ]
      have hrec := ckVal_recurrence (n := n) (k := j + 1) (by omega) (by omega) hkn
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hck : ckVal n (j + 1) = ((n : ℝ) / ((j + 1 : ℕ) : ℝ)) *
          ∑ r ∈ Finset.Icc 1 j, (r : ℝ) * ckVal n (j - r) := by
        have h1 : ((j + 1 : ℕ) : ℝ) * ckVal n (j + 1) = (n : ℝ) * ∑ r ∈ Finset.Icc 1 j, (r : ℝ) * ckVal n (j - r) := by
          simpa using hrec
        field_simp [hj1]; linarith
      rw [hck, mul_div_assoc, Finset.sum_div]
      have hsplit_term : ∀ r ∈ Finset.Icc 1 j,
          (r : ℝ) * ckVal n (j - r) / (Real.sqrt (m : ℝ)) ^ (j + 1) =
          (m : ℝ)⁻¹ * ((r : ℝ) * ((Real.sqrt (m : ℝ))⁻¹) ^ (r - 1) *
            (ckVal n (j - r) / (Real.sqrt (m : ℝ)) ^ (j - r))) := fun r hr => by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
        have hpow : (Real.sqrt (m : ℝ)) ^ (j + 1) =
            (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt (m : ℝ)) ^ (r - 1) * (Real.sqrt (m : ℝ)) ^ (j - r) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow, Real.sq_sqrt hmR.le, inv_pow]
        field_simp [hmR.ne', pow_ne_zero (r - 1) hsm_pos.ne', pow_ne_zero (j - r) hsm_pos.ne']
      rw [Finset.sum_congr rfl hsplit_term, ← Finset.mul_sum]
      have hcoef : (n : ℝ) / ((j + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ = ((n : ℝ) / (m : ℝ)) / ((j + 1 : ℕ) : ℝ) := by ring
      rw [← mul_assoc, hcoef]
      refine mul_le_mul (div_le_div_of_nonneg_right hnm (Nat.cast_nonneg _)) ?_
        (Finset.sum_nonneg fun r _ => by have := ckVal_nonneg n (j - r); positivity)
        (div_nonneg (by unfold Aconst; positivity) (Nat.cast_nonneg _))
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
      have hih := ih (j - r) (by omega) (by omega)
      have hpow_le : ((Real.sqrt (m : ℝ))⁻¹) ^ (r - 1) ≤ vConst ^ (r - 1) :=
        pow_le_pow_left₀ (by positivity) hinv_sm (r - 1)
      have hnn1 : 0 ≤ ckVal n (j - r) / (Real.sqrt (m : ℝ)) ^ (j - r) :=
        div_nonneg (ckVal_nonneg n (j - r)) (pow_nonneg hsm_pos.le _)
      have hnn2 : 0 ≤ (r : ℝ) * vConst ^ (r - 1) := by unfold vConst; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg r)) hih hnn1 hnn2

/-- Bound `∑_{k=0}^N Cseq k * x^k ≤ exp(φ x)` via `antitoneOn_of_deriv_nonpos`,
with `φ(x) = (A / v^2) * (1 / (1 - v x) + log(1 - v x) - 1)`. -/
private lemma sum_Cseq_pow_le_exp (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hvx : vConst * x < 1) :
    ∑ k ∈ Finset.range (N + 1), Cseq k * x ^ k ≤
      Real.exp ((Aconst / vConst ^ 2) * (1 / (1 - vConst * x) + Real.log (1 - vConst * x) - 1)) := by
  let G : ℝ → ℝ := fun y => ∑ k ∈ Finset.range (N + 1), Cseq k * y ^ k
  let φ : ℝ → ℝ := fun y => (Aconst / vConst ^ 2) * (1 / (1 - vConst * y) + Real.log (1 - vConst * y) - 1)
  let H : ℝ → ℝ := fun y => G y * Real.exp (-φ y)
  have hv_pos : 0 < vConst := by unfold vConst; norm_num
  have hA_pos : 0 < Aconst := by unfold Aconst; norm_num
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1)) y := fun y => by
    have h1 : HasDerivAt G (∑ k ∈ Finset.range (N + 1), Cseq k * ((k : ℝ) * y ^ (k - 1))) y :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k y).const_mul (Cseq k)
    refine h1.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_bij (fun m _ => m + 1)
      (fun m hm => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun m₁ _ m₂ _ h => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun m _ => by simp only [Nat.add_sub_cancel]; ring)
  have hφ_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt φ (Aconst * y / (1 - vConst * y) ^ 2) y := fun y hy => by
    have h1vy : 0 < 1 - vConst * y := by nlinarith [hy.2]
    have hlin : HasDerivAt (fun t : ℝ => 1 - vConst * t) (-vConst) y := by
      have h0 := ((hasDerivAt_id y).const_mul vConst).const_sub (1 : ℝ)
      exact h0.congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ => 1 / (1 - vConst * t)) (vConst / (1 - vConst * y) ^ 2) y := by
      have h0 : HasDerivAt (fun t : ℝ => (1 - vConst * t)⁻¹) (-(-vConst) / (1 - vConst * y) ^ 2) y :=
        hlin.inv h1vy.ne'
      have h0' : HasDerivAt (fun t : ℝ => 1 / (1 - vConst * t)) (-(-vConst) / (1 - vConst * y) ^ 2) y := by
        simpa only [one_div] using h0
      exact h0'.congr_deriv (by ring)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - vConst * t)) (-vConst / (1 - vConst * y)) y := by
      simpa [div_eq_mul_inv] using hlin.log h1vy.ne'
    have hsub : HasDerivAt (fun t : ℝ => 1 / (1 - vConst * t) + Real.log (1 - vConst * t) - 1)
        (vConst / (1 - vConst * y) ^ 2 + (-vConst / (1 - vConst * y))) y :=
      (hinv.add hlog).sub_const 1
    have hmul := hsub.const_mul (Aconst / vConst ^ 2)
    refine hmul.congr_deriv ?_
    field_simp [hv_pos.ne', h1vy.ne']; ring
  have hH_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt H ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1) -
        (Aconst * y / (1 - vConst * y) ^ 2) * G y) * Real.exp (-φ y)) y := fun y hy => by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-φ t))
        (Real.exp (-φ y) * -(Aconst * y / (1 - vConst * y) ^ 2)) y :=
      ((hφ_deriv y hy).neg).exp
    have hm : HasDerivAt H
        ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1)) * Real.exp (-φ y) +
         G y * (Real.exp (-φ y) * -(Aconst * y / (1 - vConst * y) ^ 2))) y :=
      (hG_deriv y).mul he
    refine hm.congr_deriv ?_; ring
  -- Show `G'(y) ≤ (A * y / (1 - v y)^2) * G(y)` for `y ∈ [0, x]`!
  have hG'_le : ∀ y ∈ Set.Icc (0 : ℝ) x,
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1) ≤ (Aconst * y / (1 - vConst * y) ^ 2) * G y := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have h1vy : 0 < 1 - vConst * y := by nlinarith [hy.2]
    have hrec : ∀ k ∈ Finset.Icc 1 N,
        (k : ℝ) * Cseq k * y ^ (k - 1) =
        Aconst * ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      cases k with
      | zero => omega
      | succ m =>
        rw [Cseq_succ]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        set S := ∑ r ∈ Finset.Icc 1 m, (r : ℝ) * vConst ^ (r - 1) * Cseq (m - r)
        have hmul : ((m + 1 : ℕ) : ℝ) * (Aconst / ((m + 1 : ℕ) : ℝ) * S) = Aconst * S := by
          field_simp [hm1]
        rw [hmul, Nat.add_sub_cancel, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
        have hpow : y ^ r * y ^ (m - r) = y ^ m := by rw [← pow_add, Nat.add_sub_of_le hrm]
        calc (r : ℝ) * vConst ^ (r - 1) * Cseq (m - r) * y ^ m
            = (r : ℝ) * vConst ^ (r - 1) * Cseq (m - r) * (y ^ r * y ^ (m - r)) := by rw [hpow]
          _ = (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (m - r) * y ^ (m - r)) := by ring
    rw [Finset.sum_congr rfl hrec, ← Finset.mul_sum]
    -- Swap sums: `∑_{k=1}^N ∑_{r=1}^{k-1} f(r) * g(k-1-r) = ∑_{r=1}^{N-1} f(r) * (∑_{j=0}^{N-1-r} g(j))`!
    have hswap : ∑ k ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) ≤
        (∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r) * G y := by
      have h1 : ∀ k ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) =
          ∑ r ∈ Finset.Icc 1 N, if r ≤ k - 1 then
            (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) else 0 := fun k hk => by
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub_sum : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => r ≤ k - 1), Cseq (k - 1 - r) * y ^ (k - 1 - r) =
          ∑ j ∈ Finset.range (N - r), Cseq j * y ^ j := by
        refine Finset.sum_bij (fun k _ => k - 1 - r)
          (fun k hk => Finset.mem_range.mpr (by
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
            have h2 := (Finset.mem_filter.mp hk).2; omega))
          (fun k₁ h1 k₂ h2 hEq => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
          (fun j hj => ⟨j + r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩, by omega⟩)
          (fun _ _ => rfl)
      rw [hsub_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j _ _ => mul_nonneg (Cseq_nonneg j) (pow_nonneg hy0 j))
    -- Bound finite geometric derivative sum `∑_{r=1}^N r * u^(r-1) ≤ 1 / (1 - u)^2` for `u = v * y ∈ [0, 1)`!
    have hgeom : ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r ≤ y / (1 - vConst * y) ^ 2 := by
      set u := vConst * y
      have hu0 : 0 ≤ u := mul_nonneg hv_pos.le hy0
      have hu1 : u < 1 := by linarith
      have hfactor : ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r =
          y * ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * u ^ (r - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hpy : y ^ r = y * y ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        dsimp [u]; rw [mul_pow, hpy]; ring
      -- Exact identity: `(1 - u)^2 * ∑_{r=1}^N r u^(r-1) = 1 - (N + 1) u^N + N u^(N + 1) ≤ 1`!
      have hid : ∀ M : ℕ, (1 - u) ^ 2 * ∑ r ∈ Finset.Icc 1 M, (r : ℝ) * u ^ (r - 1) =
          1 - ((M + 1 : ℕ) : ℝ) * u ^ M + (M : ℝ) * u ^ (M + 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, Nat.add_sub_cancel]
          push_cast; rw [pow_succ, pow_succ]; ring
      have hle1 : (1 - u) ^ 2 * ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * u ^ (r - 1) ≤ 1 := by
        rw [hid N]
        have hdiff : ((N + 1 : ℕ) : ℝ) * u ^ N - (N : ℝ) * u ^ (N + 1) =
            u ^ N * ((N : ℝ) * (1 - u) + 1) := by push_cast; rw [pow_succ]; ring
        have hnn : 0 ≤ u ^ N * ((N : ℝ) * (1 - u) + 1) := by positivity
        linarith
      rw [hfactor, show y / (1 - u) ^ 2 = y * (1 / (1 - u) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos h1vy 2)).mpr (by linarith)) hy0
    have hG_nn : 0 ≤ G y := Finset.sum_nonneg fun k _ => mul_nonneg (Cseq_nonneg k) (pow_nonneg hy0 k)
    calc Aconst * ∑ k ∈ Finset.Icc 1 N,
            ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r))
        ≤ Aconst * ((∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r) * G y) :=
          mul_le_mul_of_nonneg_left hswap hA_pos.le
      _ ≤ Aconst * ((y / (1 - vConst * y) ^ 2) * G y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hG_nn) hA_pos.le
      _ = (Aconst * y / (1 - vConst * y) ^ 2) * G y := by ring
  have hanti : AntitoneOn H (Set.Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun y hy => (hH_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hH_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc 0 x := interior_subset hy
      rw [(hH_deriv y hy').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hG'_le y hy')) (Real.exp_pos _).le
  have hle : H x ≤ H 0 := hanti (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hH0 : H 0 = 1 := by
    dsimp [H, G, φ]
    have hG0 : ∑ k ∈ Finset.range (N + 1), Cseq k * (0 : ℝ) ^ k = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [Cseq_zero]
      · intro k _ hk; simp [zero_pow hk]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    simp [hG0]
  rw [hH0] at hle
  dsimp [H] at hle
  rw [Real.exp_neg] at hle
  have hexp_pos : 0 < Real.exp (φ x) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_right hle hexp_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at this
  exact this

private lemma log_one_sub_le_poly4 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4 := by
  let f : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4
  have hf0 : f 0 = 0 := by simp [f]
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (-(t ^ 4 / (1 - t))) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hl : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using hl.log h1t.ne'
    have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4) (1 + t + t ^ 2 + t ^ 3) t := by
      have d1 := hasDerivAt_id t
      have d2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 t).div_const (4 : ℝ)
      exact (((d1.add d2).add d3).add d4).congr_deriv (by ring)
    have hs : HasDerivAt f (-1 / (1 - t) + (1 + t + t ^ 2 + t ^ 3)) t := by
      have hadd := h1.fun_add h2
      have hfeq : (fun s : ℝ => Real.log (1 - s) + (s + s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4)) = f :=
        funext fun s => by dsimp [f]; ring
      rwa [hfeq] at hadd
    refine hs.congr_deriv ?_
    field_simp [h1t.ne']; ring
  have hanti : AntitoneOn f (Set.Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have h1t : 0 < 1 - t := by linarith [ht'.2]
      exact neg_nonpos.mpr (div_nonneg (pow_nonneg ht'.1 4) h1t.le)
  have hle := hanti (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  rw [hf0] at hle; dsimp [f] at hle; linarith

/-- **Orthogonal projection radius bound (Eq. 5.1–5.2)**:
For `4 ≤ n` and `InFace X` with `‖X - P‖_F ≤ R`:
`s = ‖X - Xstar n‖_F ≤ √(R^2 - q) + d`. -/
lemma frob_sub_Xstar_le_S {n : ℕ} (hn : 4 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ} (hX : InFace X)
    {R : ℝ} (hR : frobNormSq (X - uniformMat n) ≤ R ^ 2) :
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let β : ℝ := (m ^ 2 + m - 1) / (m * (m - 1))
    let t0 : ℝ := (m - 1) / (m ^ 2 + m - 1)
    let q : ℝ := 1 / m - β * t0 ^ 2
    let d : ℝ := Real.sqrt β * |tStar n - t0|
    q ≤ R ^ 2 ∧ Real.sqrt (frobNormSq (X - Xstar n)) ≤ Real.sqrt (R ^ 2 - q) + d := by
  intro m β t0 q d
  have hm_ge3 : (3 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 3 ≤ n - 1 by omega)
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hden_pos : 0 < m ^ 2 + m - 1 := by nlinarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm1_ne : m - 1 ≠ 0 := hm1_pos.ne'
  have hden_ne : m ^ 2 + m - 1 ≠ 0 := hden_pos.ne'
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  -- Define the extended line matrix `X0 = X(t0)`!
  let a0 : ℝ := (1 - t0) / m
  let b0 : ℝ := (m - 1 + t0) / (m * (m - 1))
  let X0 : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i.val = 0 then (if j.val = 0 then t0 else a0)
    else (if j.val = 0 then a0 else if i = j then 0 else b0)
  have hX0_00 : ∀ {i j : Fin n}, i.val = 0 → j.val = 0 → X0 i j = t0 := fun hi hj => by
    dsimp [X0]; simp [hi, hj]
  have hX0_0j : ∀ {i j : Fin n}, i.val = 0 → j.val ≠ 0 → X0 i j = a0 := fun hi hj => by
    dsimp [X0]; simp [hi, hj]
  have hX0_i0 : ∀ {i j : Fin n}, i.val ≠ 0 → j.val = 0 → X0 i j = a0 := fun hi hj => by
    dsimp [X0]; simp [hi, hj]
  have hX0_ii : ∀ {i : Fin n}, i.val ≠ 0 → X0 i i = 0 := fun hi => by
    dsimp [X0]; simp [hi]
  have hX0_ij : ∀ {i j : Fin n}, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → X0 i j = b0 := fun hi hj hij => by
    dsimp [X0]; simp [hi, hj, hij]
  have hcast_m1 : ((n - 1 - 1 : ℕ) : ℝ) = m - 1 := by
    have h1 : n - 1 - 1 + 1 = n - 1 := by omega
    have h2 : ((n - 1 - 1 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    change ((n - 1 - 1 : ℕ) : ℝ) + 1 = m at h2
    linarith
  have hnR : (n : ℝ) = m + 1 := by dsimp [m]; exact_mod_cast (show n = n - 1 + 1 by omega)
  -- Helper: Frobenius inner product of `X(u) - P` with any `V ∈ InTangent` is proportional to `u - t0`!
  -- Specifically, `frobInner (X0 - P) V = 0` for ALL `InTangent V`!
  have horth : ∀ V : Matrix (Fin n) (Fin n) ℝ, InTangent V → frobInner (X0 - uniformMat n) V = 0 := by
    intro V hV
    unfold frobInner
    have hV00 : ∀ i : Fin n, i.val ≠ 0 → V i i = 0 := fun i hi =>
      hV.2 i i (by intro h; rcases h with hne | h0; exact hne rfl; exact hi h0)
    let z0 : Fin n := ⟨0, by omega⟩
    have hP0 : ∑ i : Fin n, ∑ j : Fin n, uniformMat n i j * V i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change ∑ j : Fin n, (n : ℝ)⁻¹ * V i j = 0
      rw [← Finset.mul_sum, hV.1.1 i, mul_zero]
    have hsub : ∑ i : Fin n, ∑ j : Fin n, (X0 - uniformMat n) i j * V i j =
        ∑ i : Fin n, ∑ j : Fin n, X0 i j * V i j := by
      change ∑ i : Fin n, ∑ j : Fin n, (X0 i j - uniformMat n i j) * V i j = _
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (X0 i j - uniformMat n i j) * V i j =
          (∑ j : Fin n, X0 i j * V i j) - ∑ j : Fin n, uniformMat n i j * V i j := fun i => by
        simp_rw [sub_mul]; exact Finset.sum_sub_distrib _ _
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, hP0, sub_zero]
    rw [hsub]
    have hrow0 : ∑ j : Fin n, X0 z0 j * V z0 j = (t0 - a0) * V z0 z0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h0 : X0 z0 z0 = t0 := hX0_00 (by simp [z0]) (by simp [z0])
      have hr : ∑ j ∈ Finset.univ.erase z0, X0 z0 j * V z0 j = a0 * ∑ j ∈ Finset.univ.erase z0, V z0 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        rw [hX0_0j (by simp [z0]) hj0]
      have htail : ∑ j ∈ Finset.univ.erase z0, V z0 j = -V z0 z0 := by
        have h := hV.1.1 z0; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
      rw [h0, hr, htail]; ring
    have hcol0 : ∑ i ∈ Finset.univ.erase z0, V i z0 = -V z0 z0 := by
      have h := hV.1.2 z0; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
    have hrowi : ∀ i ∈ Finset.univ.erase z0,
        ∑ j : Fin n, X0 i j * V i j = (a0 - b0) * V i z0 := fun i hi => by
      have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
      have h0 : X0 i z0 = a0 := hX0_i0 hi0v (by simp [z0])
      have hii : V i i = 0 := hV00 i hi0v
      have hr : ∑ j ∈ (Finset.univ.erase z0).erase i, X0 i j * V i j =
          b0 * ∑ j ∈ (Finset.univ.erase z0).erase i, V i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        rw [hX0_ij hi0v hj0 hji.symm]
      have hrem : ∑ j ∈ (Finset.univ.erase z0).erase i, V i j = -V i z0 := by
        have h := hV.1.1 i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩), hii, zero_add] at h
        linarith
      rw [h0, hii, mul_zero, zero_add, hr, hrem]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hrow0,
        Finset.sum_congr rfl hrowi, ← Finset.mul_sum, hcol0]
    have hcoef : (t0 - a0) - (a0 - b0) = 0 := by
      dsimp [a0, b0, t0]
      have hprod_ne : m * (m - 1) * (m ^ 2 + m - 1) ≠ 0 := mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hden_ne
      apply mul_left_cancel₀ hprod_ne
      rw [mul_zero]
      have hd_cancel : (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1)) = m - 1 :=
        mul_div_cancel₀ _ hden_ne
      have h1 : m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1)) = m * (m - 1) ^ 2 := by
        calc m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1))
            = m * (m - 1) * ((m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1))) := by ring
          _ = m * (m - 1) * (m - 1) := by rw [hd_cancel]
          _ = m * (m - 1) ^ 2 := by ring
      have h2 : m * (m - 1) * (m ^ 2 + m - 1) * ((1 - (m - 1) / (m ^ 2 + m - 1)) / m) =
          (m - 1) * (m ^ 2 + m - 1 - (m - 1)) := by
        calc m * (m - 1) * (m ^ 2 + m - 1) * ((1 - (m - 1) / (m ^ 2 + m - 1)) / m)
            = (m - 1) * (m ^ 2 + m - 1) * (m * ((1 - (m - 1) / (m ^ 2 + m - 1)) / m)) := by ring
          _ = (m - 1) * (m ^ 2 + m - 1) * (1 - (m - 1) / (m ^ 2 + m - 1)) := by rw [mul_div_cancel₀ _ hm_ne]
          _ = (m - 1) * (m ^ 2 + m - 1 - (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1))) := by ring
          _ = (m - 1) * (m ^ 2 + m - 1 - (m - 1)) := by rw [hd_cancel]
      have h3 : m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1 + (m - 1) / (m ^ 2 + m - 1)) / (m * (m - 1))) =
          (m - 1) * (m ^ 2 + m - 1) + (m - 1) := by
        calc m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1 + (m - 1) / (m ^ 2 + m - 1)) / (m * (m - 1)))
            = (m ^ 2 + m - 1) * ((m * (m - 1)) * ((m - 1 + (m - 1) / (m ^ 2 + m - 1)) / (m * (m - 1)))) := by ring
          _ = (m ^ 2 + m - 1) * (m - 1 + (m - 1) / (m ^ 2 + m - 1)) := by
              rw [mul_div_cancel₀ _ (mul_ne_zero hm_ne hm1_ne)]
          _ = (m - 1) * (m ^ 2 + m - 1) + (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1)) := by ring
          _ = (m - 1) * (m ^ 2 + m - 1) + (m - 1) := by rw [hd_cancel]
      linear_combination h1 - 2 * h2 + h3
    rw [show (t0 - a0) * V z0 z0 + (a0 - b0) * -V z0 z0 = ((t0 - a0) - (a0 - b0)) * V z0 z0 by ring, hcoef, zero_mul]
  have hX0_rowsum : ∀ i : Fin n, ∑ j : Fin n, X0 i j = 1 := fun i => by
    let z0 : Fin n := ⟨0, by omega⟩
    by_cases hi0 : i = z0
    · subst hi0; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h1 : ∀ j ∈ Finset.univ.erase z0, X0 z0 j = a0 := fun j hj => by
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        exact hX0_0j (by simp [z0]) hj0
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hX0_00 (by simp [z0]) (by simp [z0])]
      change t0 + m * a0 = 1
      dsimp [a0]; field_simp; ring
    · have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
      have h1 : ∀ j ∈ (Finset.univ.erase z0).erase i, X0 i j = b0 := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        exact hX0_ij hi0v hj0 hji.symm
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hcast_m1, hX0_i0 hi0v (by simp [z0]), hX0_ii hi0v, zero_add]
      dsimp [a0, b0]; field_simp; ring
  -- Compute `frobNormSq (X0 - P) = q` and `frobNormSq (Xstar n - X0) = d^2`!
  have hnorm_X0 : frobNormSq (X0 - uniformMat n) = q := by
    unfold frobNormSq
    let z0 : Fin n := ⟨0, by omega⟩
    have hsum_X0 : ∑ i : Fin n, ∑ j : Fin n, (X0 i j) ^ 2 =
        t0 ^ 2 + 2 * m * a0 ^ 2 + m * (m - 1) * b0 ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hr0 : ∑ j : Fin n, (X0 z0 j) ^ 2 = t0 ^ 2 + m * a0 ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        have h1 : ∀ j ∈ Finset.univ.erase z0, (X0 z0 j) ^ 2 = a0 ^ 2 := fun j hj => by
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
          rw [hX0_0j (by simp [z0]) hj0]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hX0_00 (by simp [z0]) (by simp [z0])]
      have hri : ∀ i ∈ Finset.univ.erase z0, ∑ j : Fin n, (X0 i j) ^ 2 = a0 ^ 2 + (m - 1) * b0 ^ 2 := fun i hi => by
        have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
        have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
        have h1 : ∀ j ∈ (Finset.univ.erase z0).erase i, (X0 i j) ^ 2 = b0 ^ 2 := fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
          rw [hX0_ij hi0v hj0 hji.symm]
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            hcast_m1, hX0_i0 hi0v (by simp [z0]), hX0_ii hi0v]
        ring
      rw [hr0, Finset.sum_congr rfl hri, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change t0 ^ 2 + m * a0 ^ 2 + m * (a0 ^ 2 + (m - 1) * b0 ^ 2) = _; ring
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (X0 i j - (n : ℝ)⁻¹) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, (X0 i j) ^ 2) - 1 := by
      have h1 : ∀ i j : Fin n, (X0 i j - (n : ℝ)⁻¹) ^ 2 =
          (X0 i j) ^ 2 - 2 * (n : ℝ)⁻¹ * X0 i j + ((n : ℝ)⁻¹) ^ 2 := fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hX0_rowsum,
               Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn_ne]; ring
    change ∑ i : Fin n, ∑ j : Fin n, (X0 i j - (n : ℝ)⁻¹) ^ 2 = q
    rw [hexp, hsum_X0]
    have hquad : t0 ^ 2 + 2 * m * a0 ^ 2 + m * (m - 1) * b0 ^ 2 - 1 =
        1 / m - 2 * t0 / m + β * t0 ^ 2 := by
      dsimp [a0, b0, β]; field_simp; ring
    rw [hquad]
    have hlin_t0 : β * t0 = 1 / m := by
      dsimp [β, t0]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hden_ne) hm_ne]
      ring
    dsimp [q]
    have hmul_t0 : β * t0 ^ 2 = t0 / m := by
      calc β * t0 ^ 2 = (β * t0) * t0 := by ring
        _ = (1 / m) * t0 := by rw [hlin_t0]
        _ = t0 / m := by ring
    rw [show 2 * t0 / m = 2 * (t0 / m) by ring, ← hmul_t0]; ring
  -- Compute `frobNormSq (Xstar n - X0) = d^2`!
  have hnorm_diff : frobNormSq (Xstar n - X0) = d ^ 2 := by
    let z0 : Fin n := ⟨0, by omega⟩
    have ha_star : aStar n = (1 - tStar n) / m := by
      have h : tStar n + m * aStar n = 1 := tStar_add_mul_aStar hn
      field_simp; linarith
    have hb_star : bStar n = (m - 1 + tStar n) / (m * (m - 1)) := by
      have h : aStar n + ((n - 2 : ℕ) : ℝ) * bStar n = 1 := aStar_add_mul_bStar hn
      rw [show n - 2 = n - 1 - 1 by omega, hcast_m1, ha_star] at h
      field_simp at h ⊢; linarith
    unfold frobNormSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hr0 : ∑ j : Fin n, ((Xstar n - X0) z0 j) ^ 2 = (tStar n - t0) ^ 2 + m * (aStar n - a0) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h1 : ∀ j ∈ Finset.univ.erase z0, ((Xstar n - X0) z0 j) ^ 2 = (aStar n - a0) ^ 2 := fun j hj => by
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        rw [Matrix.sub_apply, Xstar_0j (by simp [z0]) hj0, hX0_0j (by simp [z0]) hj0]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Matrix.sub_apply, Xstar_00 (by simp [z0]) (by simp [z0]), hX0_00 (by simp [z0]) (by simp [z0])]
    have hri : ∀ i ∈ Finset.univ.erase z0,
        ∑ j : Fin n, ((Xstar n - X0) i j) ^ 2 = (aStar n - a0) ^ 2 + (m - 1) * (bStar n - b0) ^ 2 := fun i hi => by
      have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
      have h1 : ∀ j ∈ (Finset.univ.erase z0).erase i, ((Xstar n - X0) i j) ^ 2 = (bStar n - b0) ^ 2 := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        rw [Matrix.sub_apply, Xstar_ij hi0v hj0 hji.symm, hX0_ij hi0v hj0 hji.symm]
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hcast_m1, Matrix.sub_apply, Xstar_i0 hi0v (by simp [z0]), hX0_i0 hi0v (by simp [z0]),
          Matrix.sub_apply, Xstar_ii hi0v, hX0_ii hi0v]
      ring
    rw [hr0, Finset.sum_congr rfl hri, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (tStar n - t0) ^ 2 + m * (aStar n - a0) ^ 2 + m * ((aStar n - a0) ^ 2 + (m - 1) * (bStar n - b0) ^ 2) = d ^ 2
    dsimp [d]; rw [mul_pow, Real.sq_sqrt hβ_pos.le, sq_abs, ha_star, hb_star]
    dsimp [a0, b0, β]
    field_simp; ring
  -- Pythagoras on `X - P = (X0 - P) + (X - X0)` since `X - X0 ∈ InTangent`!
  have hX_X0 : InTangent (X - X0) := by
    have hX0_symm : ∀ i j, X0 i j = X0 j i := fun i j => by
      dsimp [X0]; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, eq_comm]
    refine ⟨⟨fun i => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hX.2.1 i, hX0_rowsum i, sub_self],
             fun j => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hX.2.2.1 j, show ∑ i, X0 i j = 1 by
               simp_rw [hX0_symm _ j]; exact hX0_rowsum j, sub_self]⟩,
            fun i j hij => by
              have h1 : X i j = 0 := hX.2.2.2 i j hij
              have h2 : X0 i j = 0 := by
                have hne : i = j ∧ i.val ≠ 0 := by
                  by_contra hc; apply hij; by_cases h : i = j
                  · right; by_contra h0; exact hc ⟨h, h0⟩
                  · exact Or.inl h
                rw [hne.1]; exact hX0_ii (hne.1 ▸ hne.2)
              simp only [Matrix.sub_apply, h1, h2, sub_self]⟩
  have hpyth : frobNormSq (X - uniformMat n) = q + frobNormSq (X - X0) := by
    have hsplit : X - uniformMat n = (X0 - uniformMat n) + (X - X0) := by ext i j; simp
    rw [hsplit, ← hnorm_X0]
    unfold frobNormSq
    have h1 : ∀ i j, ((X0 - uniformMat n) i j + (X - X0) i j) ^ 2 =
        ((X0 - uniformMat n) i j) ^ 2 + 2 * ((X0 - uniformMat n) i j * (X - X0) i j) + ((X - X0) i j) ^ 2 :=
      fun _ _ => by ring
    simp_rw [Matrix.add_apply, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ho : ∑ i : Fin n, ∑ j : Fin n, (X0 - uniformMat n) i j * (X - X0) i j = 0 := horth (X - X0) hX_X0
    rw [ho, mul_zero, add_zero]
  have hq_le : q ≤ R ^ 2 := by
    have hnn : 0 ≤ frobNormSq (X - X0) := frobNormSq_nonneg _
    linarith
  have hXX0_le : Real.sqrt (frobNormSq (X - X0)) ≤ Real.sqrt (R ^ 2 - q) :=
    Real.sqrt_le_sqrt (by linarith)
  -- Triangle inequality: `√‖X - Xstar‖² ≤ √‖X - X0‖² + √‖Xstar - X0‖²`!
  have htri : Real.sqrt (frobNormSq (X - Xstar n)) ≤
      Real.sqrt (frobNormSq (X - X0)) + Real.sqrt (frobNormSq (Xstar n - X0)) := by
    have hsq : frobNormSq (X - Xstar n) ≤
        (Real.sqrt (frobNormSq (X - X0)) + Real.sqrt (frobNormSq (Xstar n - X0))) ^ 2 := by
      have hnn1 : 0 ≤ frobNormSq (X - X0) := frobNormSq_nonneg _
      have hnn2 : 0 ≤ frobNormSq (Xstar n - X0) := frobNormSq_nonneg _
      rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      have hdiff : X - Xstar n = (X - X0) - (Xstar n - X0) := by ext i j; simp
      have hexp : frobNormSq (X - Xstar n) =
          frobNormSq (X - X0) - 2 * frobInner (X - X0) (Xstar n - X0) + frobNormSq (Xstar n - X0) := by
        rw [hdiff]; unfold frobNormSq frobInner
        have hsqsub : ∀ i j, ((X - X0) i j - (Xstar n - X0) i j) ^ 2 =
            ((X - X0) i j) ^ 2 - 2 * ((X - X0) i j * (Xstar n - X0) i j) + ((Xstar n - X0) i j) ^ 2 :=
          fun _ _ => by ring
        simp_rw [Matrix.sub_apply]
        have h1 : ∀ i j, (X i j - X0 i j - (Xstar n i j - X0 i j)) ^ 2 =
            (X i j - X0 i j) ^ 2 - 2 * ((X i j - X0 i j) * (Xstar n i j - X0 i j)) + (Xstar n i j - X0 i j) ^ 2 :=
          fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hCS : |frobInner (X - X0) (Xstar n - X0)| ≤
          Real.sqrt (frobNormSq (X - X0)) * Real.sqrt (frobNormSq (Xstar n - X0)) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
          (fun p => (X - X0) p.1 p.2) (fun p => (Xstar n - X0) p.1 p.2)
        have h1 : (frobInner (X - X0) (Xstar n - X0)) ^ 2 ≤ frobNormSq (X - X0) * frobNormSq (Xstar n - X0) := by
          unfold frobInner frobNormSq
          simpa only [Fintype.sum_prod_type] using hcs
        have h2 : (frobInner (X - X0) (Xstar n - X0)) ^ 2 ≤
            (Real.sqrt (frobNormSq (X - X0)) * Real.sqrt (frobNormSq (Xstar n - X0))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]; exact h1
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      have hneg := (abs_le.mp hCS).1
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hd_nn : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [hnorm_diff, Real.sqrt_sq hd_nn] at htri
  exact ⟨hq_le, by linarith⟩

/-- Helper 1 for `inner_ge_21`: parameter bounds `√m * bStar n < vConst` and `√m * s < zConst`. -/
private lemma inner_ge_21_params {n : ℕ} (hn : 21 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hball : frobNormSq (X - uniformMat n) ≤ (innerRadius n) ^ 2) :
    Real.sqrt ((n - 1 : ℕ) : ℝ) * bStar n < vConst ∧
    Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (frobNormSq (X - Xstar n)) < zConst := by
  let m : ℕ := n - 1
  have hm : 20 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hR_eq : innerRadius n = 27 / (25 * Real.sqrt (m : ℝ)) := rfl
  have hR_sq : (innerRadius n) ^ 2 = (27 / 25 : ℝ) ^ 2 / (m : ℝ) := by
    rw [hR_eq, div_pow, mul_pow, Real.sq_sqrt hmR.le]; ring
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hcast : ((n - 2 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : n - 2 + 1 = m := by dsimp [m]; omega
    have : ((n - 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
    linarith
  have hm1_eq : n - 2 = m - 1 := by dsimp [m]; omega
  have hmb : Real.sqrt (m : ℝ) * bStar n < vConst := by
    have hrow : tStar n + (m : ℝ) * aStar n = 1 := tStar_add_mul_aStar (n := n) (by omega)
    have ht_le : tStar n ≤ 1 / ((m : ℝ) + 1) := by
      have hta : tStar n ≤ aStar n := tStar_le_aStar (n := n) (by omega)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hb_eq : bStar n = ((m : ℝ) - 1 + tStar n) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hrow1 : aStar n + ((n - 2 : ℕ) : ℝ) * bStar n = 1 := aStar_add_mul_bStar (by omega)
      rw [hcast] at hrow1
      field_simp [hmR.ne', hm1_pos.ne']
      nlinarith [hrow, hrow1]
    have hb_le : bStar n ≤ (1 + 1 / (((m : ℝ) - 1) * ((m : ℝ) + 1))) / (m : ℝ) := by
      rw [hb_eq]
      have h1 : (m : ℝ) - 1 + tStar n ≤ (m : ℝ) - 1 + 1 / ((m : ℝ) + 1) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (mul_nonneg hmR.le hm1_pos.le)
      refine h2.trans_eq ?_
      field_simp [hmR.ne', hm1_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
    have hnum_le : 1 + 1 / (((m : ℝ) - 1) * ((m : ℝ) + 1)) ≤ 1 + 1 / 399 := by
      have h399 : (399 : ℝ) ≤ ((m : ℝ) - 1) * ((m : ℝ) + 1) := by nlinarith
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 399) h399]
    have hsm_ge : Real.sqrt 20 ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm20
    have hmb_le : Real.sqrt (m : ℝ) * bStar n ≤ (1 + 1 / 399) / Real.sqrt 20 := by
      calc Real.sqrt (m : ℝ) * bStar n
          ≤ Real.sqrt (m : ℝ) * ((1 + 1 / 399) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (hb_le.trans (div_le_div_of_nonneg_right hnum_le hmR.le)) hsm_pos.le
        _ = (1 + 1 / 399) / Real.sqrt (m : ℝ) := by
            rw [show (1 + 1 / 399 : ℝ) / (m : ℝ) = (1 + 1 / 399) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) by
              rw [Real.mul_self_sqrt hmR.le]]
            field_simp [hsm_pos.ne']
        _ ≤ (1 + 1 / 399) / Real.sqrt 20 :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsm_ge
    have hlt_v : (1 + 1 / 399 : ℝ) / Real.sqrt 20 < vConst := by
      unfold vConst
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (1 + 1 / 399 : ℝ) ^ 2 < ((9 / 40 : ℝ) * Real.sqrt 20) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 20 by norm_num)]
    linarith
  have hms : Real.sqrt (m : ℝ) * Real.sqrt (frobNormSq (X - Xstar n)) < zConst := by
    rcases frob_sub_Xstar_le_S (by omega) hX hball with ⟨hq_le, hs_le⟩
    set β : ℝ := ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1))
    set t0 : ℝ := ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)
    set q : ℝ := 1 / (m : ℝ) - β * t0 ^ 2
    set d : ℝ := Real.sqrt β * |tStar n - t0|
    have hden_ne : (m : ℝ) ^ 2 + (m : ℝ) - 1 ≠ 0 := by nlinarith
    have hmq : 1 - 1 / (m : ℝ) < (m : ℝ) * q := by
      have h1 : (m : ℝ) * q = 1 - ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
        dsimp [q, β, t0]
        have hbt : β * t0 = 1 / (m : ℝ) := by
          dsimp [β, t0]
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hmR.ne' hm1_pos.ne') hden_ne) hmR.ne']
          ring
        calc (m : ℝ) * (1 / (m : ℝ) - ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) *
                (((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)) ^ 2)
            = (m : ℝ) * (1 / (m : ℝ) - (β * t0) * t0) := by dsimp [β, t0]; ring
          _ = (m : ℝ) * (1 / (m : ℝ) - (1 / (m : ℝ)) * t0) := by rw [hbt]
          _ = 1 - t0 := by field_simp [hmR.ne']
      rw [h1]
      have hlt : ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) < 1 / (m : ℝ) := by
        rw [div_lt_div_iff₀ (by nlinarith) hmR]; nlinarith
      linarith
    have hsm_rad : Real.sqrt (m : ℝ) * Real.sqrt ((innerRadius n) ^ 2 - q) < Real.sqrt ((27 / 25 : ℝ) ^ 2 - 1 + 1 / 20) := by
      rw [← Real.sqrt_mul hmR.le]
      refine Real.sqrt_lt_sqrt (mul_nonneg hmR.le (sub_nonneg.mpr hq_le)) ?_
      rw [mul_sub, hR_sq, mul_div_cancel₀ _ hmR.ne']
      have h1m : 1 / (m : ℝ) ≤ 1 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm20
      linarith
    have hdiff_t : |tStar n - t0| = ((m : ℝ) * ((m : ℝ) - 1)) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) := by
      have hd_rec : (numDerangements m : ℝ) = (m : ℝ) * (numDerangements (m - 1) : ℝ) + (-1 : ℝ) ^ m := by
        have h := numDerangements_succ (m - 1)
        have hm' : m - 1 + 1 = m := by omega
        rw [hm'] at h
        have hR : (numDerangements m : ℝ) = ((m - 1 : ℕ) + 1 : ℝ) * (numDerangements (m - 1) : ℝ) - (-1 : ℝ) ^ (m - 1) := by
          exact_mod_cast h
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm'
        have hsign : -((-1 : ℝ) ^ (m - 1)) = (-1 : ℝ) ^ m := by
          conv_rhs => rw [← hm', pow_succ]
          ring
        rw [hcast] at hR; linarith
      have hD_pos : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real (by omega)
      have hsub_eq : tStar n - t0 = -((-1 : ℝ) ^ m * ((m : ℝ) * ((m : ℝ) - 1))) /
          ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) := by
        have hD_eq : (denomD n : ℝ) = (m : ℝ) * (numDerangements m : ℝ) + ((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ) := by
          unfold denomD
          push_cast; rw [show n - 1 = m from rfl, ← hm1_eq, hcast]
        have ht_eq : tStar n = (((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ)) / (denomD n : ℝ) := by
          unfold tStar
          push_cast; rw [← hm1_eq, hcast]
        rw [ht_eq, eq_div_iff (mul_ne_zero hD_pos.ne' hden_ne)]
        dsimp [t0]
        rw [sub_mul]
        have h1 : (((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ)) / (denomD n : ℝ) *
            ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) =
            (((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ)) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hD_pos.ne']
        have h2 : ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) *
            ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) =
            ((m : ℝ) - 1) * (denomD n : ℝ) := by
          rw [mul_comm (denomD n : ℝ), ← mul_assoc, div_mul_cancel₀ _ hden_ne]
        rw [h1, h2, hD_eq, hd_rec]; ring
      rw [hsub_eq, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by nlinarith : 0 < (m : ℝ) * ((m : ℝ) - 1)),
          abs_of_pos (by nlinarith : 0 < (denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))]
    have hD_ge : (m : ℝ) * ((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ) ≤ (denomD n : ℝ) := by
      have h1 : m * (m - 1) * numDerangements (m - 1) ≤ denomD n := by
        unfold denomD
        have h2 : (m - 1) * numDerangements (m - 1) ≤ numDerangements m := numDerangements_ge_mul_pred m (by omega)
        calc m * (m - 1) * numDerangements (m - 1) = m * ((m - 1) * numDerangements (m - 1)) := by ring
          _ ≤ m * numDerangements m := Nat.mul_le_mul_left m h2
          _ ≤ (n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) := Nat.le_add_right _ _
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : m - 1 + 1 = m := by omega
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      rw [← hcast]; exact_mod_cast h1
    have hdm1_big : (100000 : ℝ) ≤ (numDerangements (m - 1) : ℝ) := by
      have h10 : 10 ≤ m - 1 := by omega
      have hmono : ∀ a b : ℕ, 2 ≤ a → a ≤ b → numDerangements a ≤ numDerangements b := by
        intro a b ha hab
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ k hak ih =>
          calc numDerangements a ≤ numDerangements k := ih
            _ ≤ k * numDerangements k := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ numDerangements (k + 1) := by
                have := numDerangements_ge_mul_pred (k + 1) (by omega)
                simpa using this
      have hd10 : 100000 ≤ numDerangements 10 := by
        decide
      exact_mod_cast (hd10.trans (hmono 10 (m - 1) (by omega) h10))
    have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith only [hm20]
    have hβ_pos : 0 < β := by dsimp [β]; exact div_pos hden_pos (mul_pos hmR hm1_pos)
    have hβ_lt2 : β < 2 := by
      dsimp [β]; rw [div_lt_iff₀ (mul_pos hmR hm1_pos)]; nlinarith only [hm20]
    have hsm_d : Real.sqrt (m : ℝ) * d < 1 / 10000 := by
      dsimp [d]; rw [hdiff_t]
      have hdm1_pos : (0 : ℝ) < (numDerangements (m - 1) : ℝ) := by linarith only [hdm1_big]
      have h1 : (m : ℝ) * ((m : ℝ) - 1) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) ≤
          1 / ((numDerangements (m - 1) : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) := by
        have hD : (0 : ℝ) < denomD n := denomD_pos_real (by omega)
        rw [div_le_div_iff₀ (mul_pos hD hden_pos) (mul_pos hdm1_pos hden_pos)]
        have hmul := mul_le_mul_of_nonneg_right hD_ge hden_pos.le
        linarith only [hmul]
      have h2 : Real.sqrt (m : ℝ) * Real.sqrt β * (1 / ((numDerangements (m - 1) : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))) <
          1 / 10000 := by
        have hsq_m : Real.sqrt (m : ℝ) < (m : ℝ) := by
          have : (m : ℝ) < (m : ℝ) ^ 2 := by nlinarith only [hm20]
          exact (Real.sqrt_lt_sqrt hmR.le this).trans_eq (Real.sqrt_sq hmR.le)
        have hsq_β : Real.sqrt β < 2 :=
          (Real.sqrt_lt_sqrt hβ_pos.le (by linarith only [hβ_lt2] : β < 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
        have hm2 : (m : ℝ) < (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith only [hm20]
        have hratio : Real.sqrt (m : ℝ) * Real.sqrt β / ((m : ℝ) ^ 2 + (m : ℝ) - 1) < 2 := by
          rw [div_lt_iff₀ hden_pos]
          have hpm := mul_lt_mul hsq_m hsq_β.le (Real.sqrt_pos.mpr hβ_pos) hmR.le
          linarith only [hpm, hm2]
        calc Real.sqrt (m : ℝ) * Real.sqrt β * (1 / ((numDerangements (m - 1) : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)))
            = (Real.sqrt (m : ℝ) * Real.sqrt β / ((m : ℝ) ^ 2 + (m : ℝ) - 1)) / (numDerangements (m - 1) : ℝ) := by
              rw [mul_one_div, mul_comm (numDerangements (m - 1) : ℝ), ← div_div]
          _ < 2 / (numDerangements (m - 1) : ℝ) := div_lt_div_of_pos_right hratio hdm1_pos
          _ ≤ 2 / 100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdm1_big
          _ < 1 / 10000 := by norm_num
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hsm_pos.le (Real.sqrt_nonneg β))
      have hassoc : Real.sqrt (m : ℝ) * (Real.sqrt β *
          ((m : ℝ) * ((m : ℝ) - 1) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)))) =
          Real.sqrt (m : ℝ) * Real.sqrt β *
          ((m : ℝ) * ((m : ℝ) - 1) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))) := by ring
      linarith only [h2, h3, hassoc]
    have hnum_z : Real.sqrt ((27 / 25 : ℝ) ^ 2 - 1 + 1 / 20) + 1 / 10000 < zConst := by
      unfold zConst
      have hsq : (27 / 25 : ℝ) ^ 2 - 1 + 1 / 20 < (47 / 100 - 1 / 10000 : ℝ) ^ 2 := by norm_num
      have hlt := (Real.sqrt_lt_sqrt (by norm_num) hsq).trans_eq (Real.sqrt_sq (by norm_num))
      linarith only [hlt]
    have hprod_le := mul_le_mul_of_nonneg_left hs_le hsm_pos.le
    rw [mul_add] at hprod_le
    linarith only [hprod_le, hsm_rad, hsm_d, hnum_z]
  exact ⟨hmb, hms⟩

/-- Helper 2 for `inner_ge_21`: numerical upper bound on the finite `Cseq` tail sum (`< 12 / 25`). -/
private lemma inner_ge_21_Csum_lt {n : ℕ} (hn : 21 ≤ n) :
    ∑ k ∈ Finset.Icc 3 n, Cseq k *
      (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2) < 12 / 25 := by
  set x := vConst + zConst
  have hx_val : x = 139 / 200 := by dsimp [x]; unfold vConst zConst; norm_num
  have h1 : ∑ k ∈ Finset.Icc 3 n, Cseq k * ((x ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2) =
      ((∑ k ∈ Finset.range (n + 1), Cseq k * x ^ k) - 1 - Cseq 2 * x ^ 2 -
        ∑ k ∈ Finset.Icc 3 n, Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1))) / zConst ^ 2 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    have hsplit : Finset.range (n + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 n := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega)]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
               Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
               Cseq_zero, Cseq_one, pow_zero, mul_one, zero_mul, zero_add]
    have h2 : (1 + Cseq 2 * x ^ 2 + ∑ k ∈ Finset.Icc 3 n, Cseq k * x ^ k) - 1 - Cseq 2 * x ^ 2 -
        ∑ k ∈ Finset.Icc 3 n, Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1)) =
        ∑ k ∈ Finset.Icc 3 n, (Cseq k * x ^ k - Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsub_ge : Cseq 3 * (vConst ^ 3 + 3 * zConst * vConst ^ 2) +
      Cseq 4 * (vConst ^ 4 + 4 * zConst * vConst ^ 3) ≤
      ∑ k ∈ Finset.Icc 3 n, Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1)) := by
    have hsub34 : ({3, 4} : Finset ℕ) ⊆ Finset.Icc 3 n := by
      intro k hk; simp at hk; rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub34
      (f := fun k => Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1))) fun k _ _ =>
      mul_nonneg (Cseq_nonneg k) (by unfold vConst zConst; positivity)
    simpa only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
                Nat.cast_ofNat, Nat.reduceSub] using hle
  have hF_lt : ∑ k ∈ Finset.range (n + 1), Cseq k * x ^ k < 11 / 8 := by
    have hux : vConst * x < 1 := by rw [hx_val]; unfold vConst; norm_num
    have hexp := sum_Cseq_pow_le_exp n (by rw [hx_val]; norm_num) hux
    set u := vConst * x
    have hu_val : u = 1251 / 8000 := by dsimp [u]; rw [hx_val]; unfold vConst; norm_num
    have hlog := log_one_sub_le_poly4 (u := u) (by rw [hu_val]; norm_num) (by rw [hu_val]; norm_num)
    have hφ_lt : (Aconst / vConst ^ 2) * (1 / (1 - u) + Real.log (1 - u) - 1) < 7 / 22 := by
      have hstep : 1 / (1 - u) + Real.log (1 - u) - 1 ≤
          1 / (1 - u) + (-u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4) - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (a := Aconst / vConst ^ 2) (by unfold Aconst vConst; positivity)
      have hnum : (Aconst / vConst ^ 2) * (1 / (1 - u) + (-u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4) - 1) < 7 / 22 := by
        rw [hu_val]; unfold Aconst vConst; norm_num
      linarith
    have hexp_lt : Real.exp (7 / 22 : ℝ) < 11 / 8 := by
      have hbd := Real.exp_bound (x := (7 / 22 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      have hle := (abs_le.mp hbd).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hle
      norm_num at hle
      linarith
    exact hexp.trans_lt ((Real.exp_lt_exp.mpr hφ_lt).trans hexp_lt)
  rw [h1, div_lt_iff₀ (by unfold zConst; positivity)]
  have hC4 := Cseq_four_ge
  have h4nn : 0 ≤ vConst ^ 4 + 4 * zConst * vConst ^ 3 := by unfold vConst zConst; positivity
  have hC4_mul := mul_le_mul_of_nonneg_right hC4 h4nn
  rw [Cseq_two]
  rw [Cseq_three] at hsub_ge
  rw [hx_val] at hF_lt ⊢
  unfold Aconst vConst zConst at hC4_mul hsub_ge ⊢
  linarith [show (11 / 8 : ℝ) - 1 - (21 / 20) / 2 * (139 / 200) ^ 2 -
      ((2 * (21 / 20) * (9 / 40) / 3) * ((9 / 40) ^ 3 + 3 * (47 / 100) * (9 / 40) ^ 2) +
       ((21 / 20) ^ 2 / 8) * ((9 / 40) ^ 4 + 4 * (47 / 100) * (9 / 40) ^ 3)) < (12 / 25) * (47 / 100) ^ 2 by norm_num]

/-- **Inner comparison for `n ≥ 21` (McBee Section 6)**:
For `21 ≤ n` and `InFace X` with `‖X - P‖_F ≤ 27 / (25 * √(n - 1))`, `pStar n ≤ X.permanent`. -/
theorem inner_ge_21 {n : ℕ} (hn : 21 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hball : frobNormSq (X - uniformMat n) ≤ (innerRadius n) ^ 2) :
    pStar n ≤ X.permanent := by
  let Δ : Matrix (Fin n) (Fin n) ℝ := X - Xstar n
  have hΔ : InTangent Δ := inTangent_sub hX (inFace_Xstar (by omega))
  have hX_eq : X = Xstar n + Δ := by ext i j; simp [Δ]
  set s := Real.sqrt (frobNormSq Δ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  by_cases hs0 : s = 0
  · have hΔ0 : Δ = 0 := by
      have hf0 : frobNormSq Δ = 0 := by
        have hsq := congrArg (· ^ 2) hs0
        dsimp [s] at hsq
        rw [Real.sq_sqrt (frobNormSq_nonneg Δ)] at hsq
        simpa using hsq
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun c _ => sq_nonneg (Δ r c)).mp hf0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (Δ i c)).mp hi j (Finset.mem_univ j))
    rw [hX_eq, hΔ0, add_zero]; exact (permanent_Xstar (by omega)).ge
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
  let m : ℕ := n - 1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  rcases inner_ge_21_params hn hX hball with ⟨hmb, hms⟩
  have hCsum_lt := inner_ge_21_Csum_lt hn
  -- Now expand `X.permanent / alpha n` and keep `H_2(Δ) ≥ s^2 / 2` minus all `k ≥ 3, j ≥ 2` losses!
  have hexp : X.permanent / alpha n = pStar n / alpha n + Hterm 2 Δ +
      ∑ k ∈ Finset.Icc 3 n, ∑ j ∈ Finset.Icc 2 k,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k)) := by
    rw [hX_eq, permanent_Xstar_add_div_alpha (by omega) hΔ]
    unfold taylorTerm
    have hswap : ∑ j ∈ Finset.Icc 2 n, ∑ r ∈ Finset.Icc j n,
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
            tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) =
        ∑ r ∈ Finset.Icc 2 n, ∑ j ∈ Finset.Icc 2 r,
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
            tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) := by
      have h1 : ∀ j ∈ Finset.Icc 2 n,
          ∑ r ∈ Finset.Icc j n,
            ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
              tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) =
          ∑ r ∈ Finset.Icc 2 n, if j ≤ r then
            ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
              tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) else 0 := fun j hj => by
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
      rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hswap]
    have hsplit2 : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit2, Finset.sum_insert (by simp)]
    have h2eq : ∑ j ∈ Finset.Icc 2 2, ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard j,
        tInner 2 (wVec n 2) (tApply 2 (fun t => if t ∈ S then Δ else B0Mat n) (wVec n 2)) = Hterm 2 Δ := by
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hcard2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
        ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by subst h; simp⟩
      rw [hcard2, Finset.sum_singleton, Hterm_eq_tInner_wVec (by omega) hΔ.1]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [h2eq]; ring
  have hloss : |∑ k ∈ Finset.Icc 3 n, ∑ j ∈ Finset.Icc 2 k,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| ≤
      s ^ 2 * (∑ k ∈ Finset.Icc 3 n, Cseq k *
        (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2)) := by
    have hB := opBound_B0Mat (n := n) (by omega)
    have hterm : ∀ k ∈ Finset.Icc 3 n,
        |∑ j ∈ Finset.Icc 2 k, ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| ≤
        s ^ 2 * (Cseq k * (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2)) := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have h1 : |∑ j ∈ Finset.Icc 2 k, ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
            tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| ≤
          s ^ 2 * ((ckVal n k / (Real.sqrt (m : ℝ)) ^ k) *
            ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
              (Real.sqrt (m : ℝ) * s) ^ (j - 2)) := by
        calc _ ≤ ∑ j ∈ Finset.Icc 2 k, ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
              |tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ j ∈ Finset.Icc 2 k, ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
              (ckVal n k / (m : ℝ)) * s ^ j * (bStar n) ^ (k - j) := by
              refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun S hS => ?_
              have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
              have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
              have hb := abs_tInner_slot_bound (by omega) S (by omega) hΔ.1 hB
              rwa [hSc] at hb
          _ = s ^ 2 * ((ckVal n k / (Real.sqrt (m : ℝ)) ^ k) *
                ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
                  (Real.sqrt (m : ℝ) * s) ^ (j - 2)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [mul_pow, mul_pow]
              have hpm : (Real.sqrt (m : ℝ)) ^ k = (m : ℝ) * (Real.sqrt (m : ℝ)) ^ (k - j) * (Real.sqrt (m : ℝ)) ^ (j - 2) := by
                calc (Real.sqrt (m : ℝ)) ^ k
                    = (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt (m : ℝ)) ^ (k - j) * (Real.sqrt (m : ℝ)) ^ (j - 2) := by
                      rw [← pow_add, ← pow_add]; congr 1; omega
                  _ = (m : ℝ) * (Real.sqrt (m : ℝ)) ^ (k - j) * (Real.sqrt (m : ℝ)) ^ (j - 2) := by
                      rw [Real.sq_sqrt hmR.le]
              have hps : s ^ j = s ^ 2 * s ^ (j - 2) := by rw [← pow_add, Nat.add_sub_cancel' hj2]
              rw [hpm, hps]
              field_simp [hmR.ne', pow_ne_zero (k - j) hsm_pos.ne', pow_ne_zero (j - 2) hsm_pos.ne']
      have hbin : ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) =
          ((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2 := by
        have hz_ne : zConst ≠ 0 := by unfold zConst; norm_num
        rw [eq_div_iff (pow_ne_zero 2 hz_ne), Finset.sum_mul]
        have hadd := add_pow zConst vConst k
        rw [add_comm zConst vConst] at hadd
        have hsplit : Finset.range (k + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 k := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
        rw [hadd, hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega)]
        simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
                   pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
                   pow_one, Nat.choose_one_right]
        have hterm' : ∀ j ∈ Finset.Icc 2 k,
            (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) * zConst ^ 2 =
            zConst ^ j * vConst ^ (k - j) * (k.choose j : ℝ) := fun j hj => by
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have : zConst ^ (j - 2) * zConst ^ 2 = zConst ^ j := by rw [← pow_add, Nat.sub_add_cancel hj2]
          calc (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) * zConst ^ 2
              = (zConst ^ (j - 2) * zConst ^ 2) * vConst ^ (k - j) * (k.choose j : ℝ) := by ring
            _ = zConst ^ j * vConst ^ (k - j) * (k.choose j : ℝ) := by rw [this]
        rw [Finset.sum_congr rfl hterm']; ring
      have hsum_le : ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
            (Real.sqrt (m : ℝ) * s) ^ (j - 2) ≤
          ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1' : (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) ≤ vConst ^ (k - j) :=
          pow_le_pow_left₀ (mul_nonneg hsm_pos.le hB.1) hmb.le _
        have h2' : (Real.sqrt (m : ℝ) * s) ^ (j - 2) ≤ zConst ^ (j - 2) :=
          pow_le_pow_left₀ (mul_nonneg hsm_pos.le hs_nn) hms.le _
        have hnn1 : 0 ≤ (Real.sqrt (m : ℝ) * s) ^ (j - 2) := pow_nonneg (mul_nonneg hsm_pos.le hs_nn) _
        have hnn2 : 0 ≤ (k.choose j : ℝ) * vConst ^ (k - j) := by unfold vConst; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2' hnn1 hnn2
      have hck_le := ckVal_div_le_Cseq hn k hkn
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
          (Real.sqrt (m : ℝ) * s) ^ (j - 2) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hsm_pos.le hB.1) _))
          (pow_nonneg (mul_nonneg hsm_pos.le hs_nn) _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s))
      rw [← hbin]
      exact mul_le_mul hck_le hsum_le hsum_nn (Cseq_nonneg k)
    calc |∑ k ∈ Finset.Icc 3 n, _|
        ≤ ∑ k ∈ Finset.Icc 3 n, |∑ j ∈ Finset.Icc 2 k, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 3 n, s ^ 2 * (Cseq k *
            (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = s ^ 2 * _ := (Finset.mul_sum _ _ _).symm
  have hH2 : (1 / 2 : ℝ) * s ^ 2 ≤ Hterm 2 Δ := by
    rw [Hterm, sigma_two hΔ.1]
    have hA2 := Acoeff_two_ge_one (show 2 ≤ n by omega)
    have hsq : frobNormSq Δ = s ^ 2 := (Real.sq_sqrt (frobNormSq_nonneg Δ)).symm
    rw [hsq]; nlinarith
  have hloss_strict : |∑ k ∈ Finset.Icc 3 n, ∑ j ∈ Finset.Icc 2 k,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| < (12 / 25 : ℝ) * s ^ 2 := by
    have := mul_lt_mul_of_pos_left hCsum_lt (pow_pos hs_pos 2)
    linarith
  have hloss_neg := (abs_lt.mp hloss_strict).1
  have hdiv : pStar n / alpha n < X.permanent / alpha n := by
    rw [hexp]; linarith [pow_pos hs_pos 2]
  exact ((div_lt_div_iff_of_pos_right (alpha_pos (by omega))).mp hdiv).le

end BrualdiH3

theorem OMA.solution : OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1.H3 := by
  intro n hn X hX hball
  have hRsq : BrualdiH3.frobNormSq (X - BrualdiH3.uniformMat n) ≤ (BrualdiH3.innerRadius n) ^ 2 := by
    have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    rw [BrualdiH3.innerRadius, div_pow, mul_pow, Real.sq_sqrt hm.le]
    change (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) ≤ _
    linarith
  change BrualdiH3.pStar n ≤ X.permanent
  exact BrualdiH3.inner_ge_21 hn hX hRsq

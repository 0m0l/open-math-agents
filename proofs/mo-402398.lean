import OMAStatements.S_mo_402398
import Mathlib

open OMA.S_mo_402398

private lemma gap_mono {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a - a ^ θ ≤ b - b ^ θ := by
  have hf_diff : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t : ℝ ↦ t - t ^ θ) (1 - θ * x ^ (θ - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos (ha.trans hx.1)
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ θ) (θ * x ^ (θ - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := θ)
    exact h1.sub h2
  have hf_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ 1 - θ * x ^ (θ - 1) := by
    intro x hx
    have hx1 : 1 ≤ x := ha.trans hx.1.le
    have hpow_le : x ^ (θ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    nlinarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t - t ^ θ) (Set.Icc a b) :=
    fun x hx ↦ (hf_diff x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t - t ^ θ) (Set.Ioo a b) :=
    fun x hx ↦ (hf_diff x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (fun t : ℝ ↦ t - t ^ θ) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont (by simpa [interior_Icc] using hdiff) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hf_diff x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact hf_nn x hx
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem OMA.solution : type_of% @OMA.S_mo_402398.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Real Bertrand's postulate for all x >= 1
    intro x hx
    by_cases hx2 : x ≤ 2
    · exact ⟨2, Nat.prime_two, by norm_num; linarith, by norm_num; linarith⟩
    · push_neg at hx2
      let n : ℕ := Nat.ceil x - 1
      have hceil_ge : 3 ≤ Nat.ceil x := by
        have : (2 : ℕ) < Nat.ceil x := by
          exact_mod_cast (lt_of_lt_of_le hx2 (Nat.le_ceil x))
        omega
      have hn_ge : 2 ≤ n := by dsimp only [n]; omega
      have hn_lt : (n : ℝ) < x := by
        have hlt : n < Nat.ceil x := by dsimp only [n]; omega
        exact Nat.lt_ceil.mp hlt
      have hx_le : x ≤ ((n + 1 : ℕ) : ℝ) := by
        have heq : n + 1 = Nat.ceil x := by dsimp only [n]; omega
        rw [heq]; exact Nat.le_ceil x
      obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
      refine ⟨p, hp, ?_, ?_⟩
      · have hle : n + 1 ≤ p := hnp
        exact hx_le.trans (by exact_mod_cast hle)
      · have hle : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2n
        linarith
  · -- 2. Monotonicity in theta
    intro x θ₁ θ₂ hx hθ ⟨p, hp, hlo, hhi⟩
    refine ⟨p, hp, ?_, hhi⟩
    have hpow : x ^ θ₁ ≤ x ^ θ₂ := Real.rpow_le_rpow_of_exponent_le hx hθ
    linarith
  · -- 3. Finite-gap lowering lemma
    intro θ x₀ ps k hθ0 hθ1 hasymp hpr hmono hgap hk_ge x hx
    by_cases hgt : x₀ < x
    · exact hasymp x hgt
    · have hle_k : x ≤ (ps k : ℝ) := (le_of_not_gt hgt).trans hk_ge
      have hcov : ∀ m : ℕ, m ≤ k → (ps 0 : ℝ) ≤ x → x ≤ (ps m : ℝ) →
          ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
        intro m
        induction m with
        | zero =>
          intro hm hlo hhi
          have hxe : x = (ps 0 : ℝ) := le_antisymm hhi hlo
          refine ⟨ps 0, hpr 0 hm, ?_, hlo⟩
          rw [hxe]
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (ps 0)) θ]
        | succ m ih =>
          intro hm hlo hhi
          by_cases hlem : x ≤ (ps m : ℝ)
          · exact ih (by omega) hlo hlem
          · push_neg at hlem
            have hp0_ge1 : (1 : ℝ) ≤ (ps m : ℝ) := by
              have := (hpr m (by omega)).two_le
              exact_mod_cast (by omega : 1 ≤ ps m)
            have hx_ge1 : (1 : ℝ) ≤ x := hp0_ge1.trans hlem.le
            have hmg := gap_mono hθ0 hθ1 hx_ge1 hhi
            have hg := hgap m (by omega)
            exact ⟨ps m, hpr m (by omega), by linarith, hlem.le⟩
      exact hcov k le_rfl hx hle_k
  · -- 4. Explicit BHP (theta = 21/40) counterexample at x = 126
    have hno : ∀ p : ℕ, Nat.Prime p →
        ¬ ((126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 126) := by
      have hpow_lt : (126 : ℝ) ^ ((21 : ℝ) / 40) < 13 := by
        have hpos : (0 : ℝ) ≤ (126 : ℝ) ^ ((21 : ℝ) / 40) := Real.rpow_nonneg (by norm_num) _
        have h40 : ((126 : ℝ) ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) < (13 : ℝ) ^ (40 : ℕ) := by
          rw [← Real.rpow_natCast ((126 : ℝ) ^ ((21 : ℝ) / 40)) 40,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 126),
            show ((21 : ℝ) / 40) * (40 : ℕ) = ((21 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          norm_num
        by_contra hge
        push_neg at hge
        exact not_lt.mpr (pow_le_pow_left₀ (by norm_num) hge 40) h40
      intro p hp ⟨hlo, hhi⟩
      have hp_gt : 113 < p := by
        have : (113 : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
      have hp_le : p ≤ 126 := by exact_mod_cast hhi
      have hcomp : ∀ q : ℕ, 113 < q → q ≤ 126 → ¬ Nat.Prime q := by
        intro q h1 h2
        interval_cases q <;> norm_num
      exact hcomp p hp_gt hp_le hp
    refine ⟨hno, fun x₀ hx₀ ↦ ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨p, hp, hmem⟩ := hx₀ 126 hlt
    exact hno p hp hmem

import OMAStatements.S_mo_221224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221224.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Constrained quadratic energy minimization: W⁻¹ <= sum w_i c_i^2 with exact equality iff
    intro n hn w c hw hsum W
    have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hw i))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hW_ne : W ≠ 0 := hW_pos.ne'
    have hdiff : ∑ i : Fin n, w i * c i ^ 2 - W⁻¹ =
        ∑ i : Fin n, w i * (c i - (w i)⁻¹ / W) ^ 2 := by
      symm
      have hexp : ∀ i : Fin n, w i * (c i - (w i)⁻¹ / W) ^ 2 =
          w i * c i ^ 2 - 2 * c i / W + (w i)⁻¹ / W ^ 2 := fun i ↦ by
        have hwi : w i ≠ 0 := (hw i).ne'
        field_simp [hwi, hW_ne]; ring
      calc ∑ i : Fin n, w i * (c i - (w i)⁻¹ / W) ^ 2
          = ∑ i : Fin n, (w i * c i ^ 2 - 2 * c i / W + (w i)⁻¹ / W ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hexp i
        _ = (∑ i : Fin n, w i * c i ^ 2) - (∑ i : Fin n, 2 * c i) / W +
            (∑ i : Fin n, (w i)⁻¹) / W ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
        _ = ∑ i : Fin n, w i * c i ^ 2 - W⁻¹ := by
            rw [← Finset.mul_sum, hsum, show ∑ i : Fin n, (w i)⁻¹ = W from rfl]
            field_simp [hW_ne]; ring
    have hnn : 0 ≤ ∑ i : Fin n, w i * (c i - (w i)⁻¹ / W) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have h0 : ∑ i : Fin n, w i * (c i - (w i)⁻¹ / W) ^ 2 = 0 := by linarith
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))).mp h0 i (Finset.mem_univ i)
      have hsq0 : (c i - (w i)⁻¹ / W) ^ 2 = 0 :=
        (mul_eq_zero.mp hi).resolve_left (hw i).ne'
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
    · intro hopt
      have h0 : ∑ i : Fin n, w i * (c i - (w i)⁻¹ / W) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hopt i, sub_self]; ring
      linarith
  · -- 2. Euler-Lagrange optimality and strict uniqueness
    intro n w x y lam hw hel h hh
    have hexp : ∑ i : Fin n, w i * (x i + h i - y i) ^ 2 =
        ∑ i : Fin n, w i * (x i - y i) ^ 2 + ∑ i : Fin n, w i * h i ^ 2 := by
      calc ∑ i : Fin n, w i * (x i + h i - y i) ^ 2
          = ∑ i : Fin n, (w i * (x i - y i) ^ 2 + 2 * (w i * (x i - y i)) * h i + w i * h i ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin n, w i * (x i - y i) ^ 2) +
            (2 * lam) * (∑ i : Fin n, h i) + (∑ i : Fin n, w i * h i ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hel i]
        _ = ∑ i : Fin n, w i * (x i - y i) ^ 2 + ∑ i : Fin n, w i * h i ^ 2 := by
            rw [hh, mul_zero, add_zero]
    refine ⟨hexp, fun hne ↦ ?_⟩
    rw [hexp]
    have hex : ∃ i : Fin n, h i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    have hpos : 0 < ∑ i : Fin n, w i * h i ^ 2 :=
      lt_of_lt_of_le (mul_pos (hw i0) (sq_pos_of_ne_zero hi0))
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i0))
    linarith
  · -- 3. Heat-trace positivity, monotonicity, and convexity
    intro n hn lam Z
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨fun t ↦ Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hne, ?_, ?_⟩
    · intro hlam t₁ t₂ ht
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
      · exact (Real.exp_lt_exp.mpr (by nlinarith [hlam i])).le
      · exact Real.exp_lt_exp.mpr (by nlinarith [hlam ⟨0, hn⟩])
    · intro t₁ t₂
      have hterm : ∀ i : Fin n,
          Real.exp (-((t₁ + t₂) / 2) * lam i) ≤
          (Real.exp (-t₁ * lam i) + Real.exp (-t₂ * lam i)) / 2 := fun i ↦ by
        have hmid : -((t₁ + t₂) / 2) * lam i =
            (-t₁ * lam i + (-t₂ * lam i)) / 2 := by ring
        rw [hmid]
        let u : ℝ := Real.exp (-t₁ * lam i / 2)
        let v : ℝ := Real.exp (-t₂ * lam i / 2)
        have hu2 : u ^ 2 = Real.exp (-t₁ * lam i) := by
          dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring
        have hv2 : v ^ 2 = Real.exp (-t₂ * lam i) := by
          dsimp [v]; rw [sq, ← Real.exp_add]; congr 1; ring
        have huv : u * v = Real.exp ((-t₁ * lam i + (-t₂ * lam i)) / 2) := by
          dsimp [u, v]; rw [← Real.exp_add]; congr 1; ring
        rw [← huv, ← hu2, ← hv2]
        nlinarith [sq_nonneg (u - v)]
      calc ∑ i : Fin n, Real.exp (-((t₁ + t₂) / 2) * lam i)
          ≤ ∑ i : Fin n, (Real.exp (-t₁ * lam i) + Real.exp (-t₂ * lam i)) / 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Z t₁ + Z t₂) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
  · -- 4. Pythagorean energy orthogonality
    intro n w c h horth
    calc ∑ i : Fin n, w i * (c i + h i) ^ 2
        = ∑ i : Fin n, (w i * c i ^ 2 + 2 * (w i * c i * h i) + w i * h i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, w i * c i ^ 2) + 2 * (∑ i : Fin n, w i * c i * h i) +
          (∑ i : Fin n, w i * h i ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin n, w i * c i ^ 2 + ∑ i : Fin n, w i * h i ^ 2 := by
          rw [horth, mul_zero, add_zero]

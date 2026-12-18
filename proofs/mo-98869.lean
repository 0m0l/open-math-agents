import OMAStatements.S_mo_98869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · let m0 : (G → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => (∑ x, f x) / Fintype.card G
        map_add' := by intro f g; simp [Finset.sum_add_distrib, add_div]
        map_smul' := by
          intro c f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [← Finset.mul_sum, mul_div_assoc] }
    refine ⟨m0, fun f => rfl, ?_, ?_, ?_⟩
    · show (∑ x : G, (1:ℝ)) / _ = 1
      simp [hn]
    · intro f hf
      exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)
    · intro g f
      show (∑ x, f (g * x)) / _ = (∑ x, f x) / _
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  · intro m h1 hinv f
    have hsum : ∑ g : G, m (fun x => f (g * x)) = (Fintype.card G : ℝ) * m f := by
      simp [hinv, Finset.sum_const]
    have hfun : (∑ g : G, (fun x => f (g * x))) = (∑ y, f y) • (fun _ : G => (1:ℝ)) := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
    have key : m (∑ g : G, (fun x => f (g * x))) = ∑ y, f y := by
      rw [hfun, map_smul, h1, smul_eq_mul, mul_one]
    rw [map_sum, hsum] at key
    rw [eq_div_iff hn, mul_comm]; exact key
  · intro W μ ν _ hμ _ hν
    have LA : ∀ x : G, ∑ y, (if x * y ∈ W then (1:ℝ) else 0) = W.card := by
      intro x
      refine (Fintype.sum_equiv (Equiv.mulLeft x) _ (fun z => if z ∈ W then (1:ℝ) else 0)
        (fun _ => rfl)).trans ?_
      simp [Finset.sum_boole]
    have LB : ∀ y : G, ∑ x, (if x * y ∈ W then (1:ℝ) else 0) = W.card := by
      intro y
      refine (Fintype.sum_equiv (Equiv.mulRight y) _ (fun z => if z ∈ W then (1:ℝ) else 0)
        (fun _ => rfl)).trans ?_
      simp [Finset.sum_boole]
    have hA : ∀ (μ : G → ℝ) (c : ℝ), OMA.S_mo_98869.payoff W μ (fun _ => c) =
        c * W.card * ∑ x, μ x := by
      intro μ c
      unfold OMA.S_mo_98869.payoff
      calc _ = ∑ x, μ x * c * ∑ y, (if x * y ∈ W then (1:ℝ) else 0) := by
              simp only [Finset.mul_sum]
        _ = ∑ x, μ x * c * W.card := by simp only [LA]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    have hB : ∀ (ν : G → ℝ) (c : ℝ), OMA.S_mo_98869.payoff W (fun _ => c) ν =
        c * W.card * ∑ x, ν x := by
      intro ν c
      unfold OMA.S_mo_98869.payoff
      rw [Finset.sum_comm]
      calc _ = ∑ y, c * ν y * ∑ x, (if x * y ∈ W then (1:ℝ) else 0) := by
              simp only [Finset.mul_sum]
        _ = ∑ y, c * ν y * W.card := by simp only [LB]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    have hu : ∑ x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
      simp [Finset.sum_const, hn]
    refine ⟨le_of_eq ?_, le_of_eq ?_⟩
    · rw [hA, hA, hμ, hu]
    · rw [hB, hB, hν, hu]

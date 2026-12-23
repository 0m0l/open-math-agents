import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2_H2_R1
-- Step Erdos963.erdos_963.parts.ii.R2.H2.R1.H1: hypothesis H1 of reduction Erdos963.erdos_963.parts.ii.R2.H2.R1
-- Credit: @lennyRug

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1.H1 := by
  intro A
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (M := ℝ)
    (ι := {p : A × A // p.1 ≠ p.2}) (fun p => ((p.1.1 : ℝ) - (p.1.2 : ℝ)))
    (fun p => sub_ne_zero.mpr (fun h => p.2 (Subtype.ext h)))
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ a ∈ A, (f a).den := ⟨_, rfl⟩
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]
    exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun a _ => (f a).den_nz)
  have hE : ∀ a : A, (((f a).num * ((D / (f a).den : ℕ) : ℤ) : ℤ) : ℚ) = f a * D := by
    intro a
    have hdvd : (f a).den ∣ D := by
      rw [hD]
      exact Finset.dvd_prod_of_mem (fun x : ℝ => (f x).den) a.2
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.mul_div_cancel_left c (Rat.den_pos _)]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hinj : Function.Injective (fun a : A => (f a).num * ((D / (f a).den : ℕ) : ℤ)) := by
    intro a b hab
    have h1 : f a * D = f b * D := by
      rw [← hE a, ← hE b]
      exact congrArg _ hab
    have h2 : f a = f b := mul_right_cancel₀ hD0 h1
    by_contra hne
    exact hf ⟨(a, b), hne⟩ (by rw [map_sub, h2, sub_self])
  refine ⟨⟨_, hinj⟩, fun U V hUV => ?_⟩
  have h1 := congrArg f hUV
  rw [map_sum, map_sum] at h1
  have h2 : ((∑ a ∈ U, (f a).num * ((D / (f a).den : ℕ) : ℤ) : ℤ) : ℚ) =
      ((∑ a ∈ V, (f a).num * ((D / (f a).den : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [Int.cast_sum, Int.cast_sum]
    simp_rw [hE]
    rw [← Finset.sum_mul, ← Finset.sum_mul, h1]
  exact Int.cast_injective h2

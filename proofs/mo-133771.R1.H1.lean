import OMAReductions.R_mo_133771_R1

/-!
# Step H1 of reduction R1 for mo-133771

Credit: @bigdegenenergy

For curves whose `ℚ_p`-points yield nontrivial solutions of `x² - u y² = p z²`
(`u` a nonsquare mod `p`), there are no `ℚ_p`-points at all, so the local condition at `p`
fails for every embedding; `n = 1` works.
-/

namespace OMA.P_mo_133771_R1_H1

open AlgebraicGeometry CategoryTheory Limits

/-- Descent step: an integral solution has all coordinates divisible by `p`, and dividing
by `p` gives another integral solution. -/
theorem descent_step (p : ℕ) [hp : Fact p.Prime] (u : ℤ)
    (hu : ∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) (x y z : ℤ_[p])
    (h : x ^ 2 - (u : ℤ_[p]) * y ^ 2 = (p : ℤ_[p]) * z ^ 2) :
    ∃ x' y' z' : ℤ_[p], x = p * x' ∧ y = p * y' ∧ z = p * z' ∧
      x' ^ 2 - (u : ℤ_[p]) * y' ^ 2 = (p : ℤ_[p]) * z' ^ 2 := by
  have hmod := congrArg (PadicInt.toZMod (p := p)) h
  simp only [map_sub, map_mul, map_pow, map_intCast, map_natCast, ZMod.natCast_self,
    zero_mul] at hmod
  have hY : PadicInt.toZMod y = 0 := by
    by_contra hY
    apply hu (PadicInt.toZMod x / PadicInt.toZMod y)
    rw [div_pow]
    field_simp
    linear_combination hmod
  have hX : PadicInt.toZMod x = 0 := by
    rw [hY] at hmod
    have : PadicInt.toZMod x ^ 2 = 0 := by linear_combination hmod
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have dvd_of : ∀ w : ℤ_[p], PadicInt.toZMod w = 0 → (p : ℤ_[p]) ∣ w := by
    intro w hw
    have : w ∈ RingHom.ker (PadicInt.toZMod (p := p)) := hw
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at this
    exact Ideal.mem_span_singleton.mp this
  obtain ⟨x', rfl⟩ := dvd_of x hX
  obtain ⟨y', rfl⟩ := dvd_of y hY
  have hp0 : (p : ℤ_[p]) ≠ 0 := by
    exact_mod_cast hp.out.ne_zero
  have h2 : (p : ℤ_[p]) * (p * (x' ^ 2 - u * y' ^ 2)) = (p : ℤ_[p]) * z ^ 2 := by
    linear_combination h
  have h3 := mul_left_cancel₀ hp0 h2
  have hz : (p : ℤ_[p]) ∣ z := by
    apply PadicInt.prime_p.dvd_of_dvd_pow (n := 2)
    exact ⟨_, h3.symm⟩
  obtain ⟨z', rfl⟩ := hz
  refine ⟨x', y', z', rfl, rfl, rfl, ?_⟩
  have h4 : (p : ℤ_[p]) * (x' ^ 2 - u * y' ^ 2) = (p : ℤ_[p]) * (p * z' ^ 2) := by
    linear_combination h3
  exact mul_left_cancel₀ hp0 h4

theorem all_dvd (p : ℕ) [hp : Fact p.Prime] (u : ℤ)
    (hu : ∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) (k : ℕ) :
    ∀ x y z : ℤ_[p], x ^ 2 - (u : ℤ_[p]) * y ^ 2 = (p : ℤ_[p]) * z ^ 2 →
      (p : ℤ_[p]) ^ k ∣ x ∧ (p : ℤ_[p]) ^ k ∣ y ∧ (p : ℤ_[p]) ^ k ∣ z := by
  induction k with
  | zero => intro x y z _; simp
  | succ k ih =>
    intro x y z h
    obtain ⟨x', y', z', rfl, rfl, rfl, h'⟩ := descent_step p u hu x y z h
    obtain ⟨a, b, c⟩ := ih x' y' z' h'
    refine ⟨?_, ?_, ?_⟩ <;> rw [pow_succ'] <;> exact mul_dvd_mul_left _ ‹_›

theorem eq_zero_of_all_dvd (p : ℕ) [hp : Fact p.Prime] (x : ℤ_[p])
    (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp
    (Ideal.mem_span_singleton.mpr (h _))
  omega

theorem int_no_sol (p : ℕ) [hp : Fact p.Prime] (u : ℤ)
    (hu : ∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) (x y z : ℤ_[p])
    (h : x ^ 2 - (u : ℤ_[p]) * y ^ 2 = (p : ℤ_[p]) * z ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨eq_zero_of_all_dvd p x (fun k => (all_dvd p u hu k x y z h).1),
   eq_zero_of_all_dvd p y (fun k => (all_dvd p u hu k x y z h).2.1),
   eq_zero_of_all_dvd p z (fun k => (all_dvd p u hu k x y z h).2.2)⟩

theorem no_sol (p : ℕ) [hp : Fact p.Prime] (u : ℤ)
    (hu : ∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) (x y z : ℚ_[p])
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : x ^ 2 - (u : ℚ_[p]) * y ^ 2 = (p : ℚ_[p]) * z ^ 2) : False := by
  set S : ℝ := ‖x‖ + ‖y‖ + ‖z‖ + 1 with hS
  have hSpos : 0 < S := by positivity
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p (inv_pos.mpr hSpos)
  have hpN : (0 : ℝ) ≤ (p : ℝ) ^ (-(N : ℤ)) := by positivity
  have hlt : (p : ℝ) ^ (-(N : ℤ)) * S < 1 := by
    have := mul_lt_mul_of_pos_right hN hSpos
    rwa [inv_mul_cancel₀ hSpos.ne'] at this
  have bound : ∀ w : ℚ_[p], ‖w‖ ≤ S - 1 → ‖(p : ℚ_[p]) ^ N * w‖ ≤ 1 := by
    intro w hw
    rw [norm_mul, Padic.norm_p_pow]
    have : (p : ℝ) ^ (-(N : ℤ)) * ‖w‖ ≤ (p : ℝ) ^ (-(N : ℤ)) * S :=
      mul_le_mul_of_nonneg_left (by linarith) hpN
    linarith
  have hx := bound x (by rw [hS]; linarith [norm_nonneg y, norm_nonneg z])
  have hy := bound y (by rw [hS]; linarith [norm_nonneg x, norm_nonneg z])
  have hz := bound z (by rw [hS]; linarith [norm_nonneg x, norm_nonneg y])
  obtain ⟨X, cX⟩ : ∃ X : ℤ_[p], (X : ℚ_[p]) = (p : ℚ_[p]) ^ N * x := ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨Y, cY⟩ : ∃ Y : ℤ_[p], (Y : ℚ_[p]) = (p : ℚ_[p]) ^ N * y := ⟨⟨_, hy⟩, rfl⟩
  obtain ⟨Z, cZ⟩ : ∃ Z : ℤ_[p], (Z : ℚ_[p]) = (p : ℚ_[p]) ^ N * z := ⟨⟨_, hz⟩, rfl⟩
  have hXYZ : X ^ 2 - (u : ℤ_[p]) * Y ^ 2 = (p : ℤ_[p]) * Z ^ 2 := by
    apply Subtype.ext
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_intCast, PadicInt.coe_natCast,
      cX, cY, cZ]
    linear_combination ((p : ℚ_[p]) ^ N) ^ 2 * h
  obtain ⟨h1, h2, h3⟩ := int_no_sol p u hu X Y Z hXYZ
  have hp0 : ((p : ℚ_[p]) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have e1 : (p : ℚ_[p]) ^ N * x = 0 := by rw [← cX, h1]; rfl
  have e2 : (p : ℚ_[p]) ^ N * y = 0 := by rw [← cY, h2]; rfl
  have e3 : (p : ℚ_[p]) ^ N * z = 0 := by rw [← cZ, h3]; rfl
  rcases hne with h' | h' | h'
  · exact h' ((mul_eq_zero.mp e1).resolve_left hp0)
  · exact h' ((mul_eq_zero.mp e2).resolve_left hp0)
  · exact h' ((mul_eq_zero.mp e3).resolve_left hp0)

end OMA.P_mo_133771_R1_H1

theorem OMA.solution : OMA.R_mo_133771_R1.H1 := by
  intro C sC _ _ _ D_P _ _ _ p u hp _ hu htr
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨1, one_pos, fun c => Or.inl ⟨p, ⟨hp⟩, fun ι h => ?_⟩⟩
  obtain ⟨Q, -⟩ := h
  obtain ⟨x, y, z, hne, heq⟩ := htr (Padic p) ⟨Q⟩
  exact OMA.P_mo_133771_R1_H1.no_sol p u hu x y z hne heq

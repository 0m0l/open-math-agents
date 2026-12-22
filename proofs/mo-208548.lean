import OMAStatements.S_mo_208548

open OMA.S_mo_208548
open scoped Padic

namespace OMA.P_mo_208548

lemma residue_no_square : ∀ d : ZMod 3, d ^ 2 + 1 ≠ 0 := by decide

section
variable [Fact (Nat.Prime 3)]

lemma norm_three : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
  simpa using (Padic.norm_p (p := 3))

lemma small (x : ℚ_[3]) (h : ‖x‖ < 1) : ‖x‖ ≤ 1 / 3 := by
  have hh := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p := 3) x (-1)).2 (by simpa using h)
  norm_num at hh ⊢
  exact hh

lemma no_half (x : ℚ_[3]) : ‖x‖ ^ 2 ≠ 1 / 3 := by
  intro h
  have hn := norm_nonneg x
  by_cases hx : ‖x‖ < 1
  · have hh := small x hx
    nlinarith
  · have hh : 1 ≤ ‖x‖ := le_of_not_gt hx
    nlinarith

lemma no_square (r : ℚ_[3]) : r ^ 2 ≠ 3 + 0 * r := by
  intro h
  simp only [zero_mul, add_zero] at h
  have hh := congrArg (fun x : ℚ_[3] => ‖x‖) h
  rw [norm_pow, norm_three] at hh
  exact no_half r hh

lemma integral_plus (b : ℚ_[3]) (hb : ‖b‖ ≤ 1) : ‖b ^ 2 + 1‖ = 1 := by
  let c : ℤ_[3] := ⟨b, hb⟩
  change ‖((c ^ 2 + 1 : ℤ_[3]) : ℚ_[3])‖ = 1
  apply PadicInt.isUnit_iff.mp
  by_contra h
  have hm : c ^ 2 + 1 ∈ IsLocalRing.maximalIdeal ℤ_[3] := h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_pow, map_one] at hm
  exact residue_no_square _ hm

lemma no_norm (a b : ℚ_[3]) : a ^ 2 - 3 * b ^ 2 ≠ 3 := by
  intro h
  have he : a ^ 2 = 3 * (b ^ 2 + 1) := by linear_combination h
  have hn := congrArg (fun x : ℚ_[3] => ‖x‖) he
  rw [norm_pow, norm_mul, norm_three] at hn
  by_cases hb : ‖b‖ ≤ 1
  · rw [integral_plus b hb, mul_one] at hn
    exact no_half a hn
  · have hb' : 1 < ‖b‖ := lt_of_not_ge hb
    have hbb : 1 < ‖b ^ 2‖ := by rw [norm_pow]; nlinarith
    have hadd := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := b ^ 2) (y := (1 : ℚ_[3])) (by rw [norm_one]; exact hbb.ne')
    rw [norm_one, max_eq_left hbb.le, norm_pow] at hadd
    rw [hadd] at hn
    apply no_half (a / b)
    rw [norm_div, div_pow]
    apply (div_eq_iff (by positivity)).2
    linarith

end
end OMA.P_mo_208548

open OMA.P_mo_208548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208548.main) := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := ℚ_[3]
  letI : Fact (∀ r : K, r ^ 2 ≠ (3 : K) + 0 * r) := ⟨no_square⟩
  let L := QuadraticAlgebra K (3 : K) 0
  have hr : Module.finrank K L = 2 := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (3 : K) 0)]
    simp
  letI : Algebra.IsQuadraticExtension K L := ⟨hr⟩
  have hu : IsUniformizer 3 (3 : K) := by
    refine ⟨by norm_num, ?_, ?_⟩
    · change spectralNorm K K (algebraMap K K 3) < 1
      rw [spectralNorm_extends, norm_three]
      norm_num
    · intro x hx
      change spectralNorm K K (algebraMap K K x) < 1 at hx
      change spectralNorm K K (algebraMap K K x) ≤ spectralNorm K K (algebraMap K K 3)
      rw [spectralNorm_extends] at hx
      rw [spectralNorm_extends, spectralNorm_extends, norm_three]
      exact small x hx
  have res := h 3 K L (3 : K) hu
  let r : L := ⟨0, 1⟩
  have hrs : r ^ 2 = algebraMap K L 3 := by
    ext <;> simp [r, L, pow_two]
  have hn : ∀ y : K, spectralNorm K L r ≠ spectralNorm K L (algebraMap K L y) := by
    intro y hy
    have hh := isPowMul_spectralNorm (K := K) (L := L) r (n := 2) (by decide)
    rw [hrs, spectralNorm_extends, hy, spectralNorm_extends, norm_three] at hh
    exact no_half y hh.symm
  have hb : maximalUnramified 3 K L = ⊥ := by
    apply le_antisymm _ bot_le
    unfold maximalUnramified
    apply sSup_le
    intro M hm
    letI := IntermediateField.isSimpleOrder_of_finrank_prime K L (by rw [hr]; exact Nat.prime_two)
    rcases eq_bot_or_eq_top M with he | he
    · exact he.le
    · subst M
      obtain ⟨y, hy⟩ := hm ⟨r, IntermediateField.mem_top⟩
      exact (hn y hy).elim
  dsimp only at res
  rw [hb] at res
  obtain ⟨x, hx⟩ := res.2
  have hh : Algebra.norm K x = (3 : K) := by
    rw [← Algebra.norm_norm (S := (⊥ : IntermediateField K L)), hx,
      Algebra.norm_algebraMap, IntermediateField.finrank_bot, pow_one]
  rw [Algebra.norm_apply] at hh
  change (DistribSMul.toLinearMap K L x).det = 3 at hh
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def] at hh
  apply no_norm x.re x.im
  linear_combination hh

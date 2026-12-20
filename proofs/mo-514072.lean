import OMAStatements.S_mo_514072

open OMA.S_mo_514072

private lemma diff_self_top (p : ℕ) [Fact p.Prime] :
    differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
  have halg : FractionRing.liftAlgebra ℤ_[p] (FractionRing ℤ_[p]) = Algebra.id (FractionRing ℤ_[p]) := by
    apply Algebra.algebra_ext
    intro r
    have hring : @algebraMap (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) _ _
        (FractionRing.liftAlgebra ℤ_[p] (FractionRing ℤ_[p])) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
      ext a
      exact IsLocalization.lift_eq (M := nonZeroDivisors ℤ_[p]) _ a
    exact RingHom.congr_fun hring r
  rw [eq_top_iff]
  intro x _
  rw [differentIdeal, Submodule.mem_comap, Submodule.mem_div_iff_forall_mul_mem]
  intro y hy
  have h1 := hy 1 (by simp [Submodule.mem_one])
  rw [Algebra.traceForm_apply, halg, Algebra.trace_self, LinearMap.id_apply, mul_one] at h1
  rcases h1 with ⟨a, ha⟩
  simp only [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one] at ha
  rw [Submodule.mem_one]
  exact ⟨a * x, by simp [Algebra.linearMap_apply, map_mul, ha, mul_comm]⟩

private lemma finiteFactor_eq_one (s : ℂ) (p : Nat.Primes) :
    finiteFactor s p = 1 := by
  have : Fact (Nat.Prime p.val) := ⟨p.property⟩
  unfold finiteFactor
  simp only [diff_self_top p.val]
  have hcard : (⊤ : Ideal ℤ_[p.val]).cardQuot = 1 := by
    simp [Submodule.cardQuot]
  rw [hcard]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  have h1 : ∀ (p : ℕ) [Fact p.Prime], differentIdeal ℤ_[p] ℤ_[p] = ⊤ :=
    fun p _ => diff_self_top p
  have h2 : ∀ s : ℂ, HasProd (finiteFactor s) 1 := fun s => by
    have : finiteFactor s = fun _ => (1 : ℂ) := funext (finiteFactor_eq_one s)
    rw [this]
    exact hasProd_one
  refine ⟨h1, h2, fun s hs hs1 => ?_⟩
  have hfeq : riemannZeta (1 - s) =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
        Complex.cos (Real.pi * s / 2) * Complex.Gamma s * riemannZeta s := by
    have h := riemannZeta_one_sub hs hs1
    have hmul : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have h2pos : (0 : ℝ) ≤ 2 := by positivity
      have hpipos : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
      simpa using Complex.mul_cpow_ofReal_nonneg h2pos hpipos (-s)
    have hpow : (2 : ℂ) ^ (1 - s) = (2 : ℂ) * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    rw [h, hmul, hpow]
    ring
  have hprod : (∏' p, finiteFactor s p) = 1 := (h2 s).tprod_eq
  refine ⟨?_, hfeq⟩
  rw [hprod, mul_one]
  exact hfeq

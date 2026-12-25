import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Depleting the coefficients at multiples of a prime

When p² divides M, the matrices with rows (p, i), (0, p) are permuted modulo left multiplication
by Γ₀(M) under its right action, so the sum of the weight-two translates of a cusp form of
level M is again one; its coefficients are p·a(n) at multiples of p and 0 elsewhere.
Subtracting a 1/p multiple of it kills the coefficients at multiples of p.
-/
noncomputable section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
namespace HasseWeilUp

abbrev G (N : ℕ) := (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)
variable {p M N : ℕ} [NeZero p] [NeZero M]

def Wq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), i.val; 0, p] (by simp [NeZero.ne p])

def W (i : Fin p) : GL (Fin 2) ℝ := GeneralLinearGroup.map (Rat.castHom ℝ) (Wq i)

lemma matrixW (i : Fin p) : (W i).val = !![(p : ℝ), i.val; 0, p] := by
  ext a b
  rw [W, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p : ℚ), i.val; 0, p] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma actW (i : Fin p) (z : ℍ) : ((W i • z : ℍ) : ℂ) = z + i.val / p := by
  simp [UpperHalfPlane.coe_smul, σ, num, denom, matrixW, NeZero.ne p, add_div]

lemma slashW (f : ℍ → ℂ) (i : Fin p) (z : ℍ) : (f ∣[(2 : ℤ)] W i) z = f (W i • z) := by
  have : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp [ModularForm.slash_apply, σ, denom, matrixW, NeZero.ne p]
  field_simp

lemma q_act (i : Fin p) (z : ℍ) (m : ℕ) : qParam 1 ((W i • z : ℍ) : ℂ) ^ m =
    qParam 1 z ^ m * (Complex.exp (2 * Real.pi * Complex.I / p) ^ m) ^ i.val := by
  rw [← pow_mul, mul_comm m, pow_mul, ← mul_pow, ← Complex.exp_nat_mul]
  simp only [qParam, actW, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 2
  ring

/-- The sum of the translates of `f` by the matrices with rows (p, i), (0, p). -/
def S (f : CuspForm (G M) 2) (h : p * p ∣ M) : CuspForm (G M) 2 where
  toFun := ∑ i : Fin p, ⇑f ∣[(2 : ℤ)] W i
  slash_action_eq' := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨t, ht⟩ := (Int.natCast_dvd_natCast.2 h).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hA))
    push_cast at ht
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using A.det_coe
    have had : (A 0 0 * A 1 1 : ZMod p) = 1 := by
      simpa [ht] using congrArg (Int.cast : ℤ → ZMod p) hd
    let e (i : Fin p) : Fin p := ⟨(i.val * A 1 1 * A 1 1 : ZMod p).val, ZMod.val_lt _⟩
    have he (i : Fin p) : ((e i).val : ZMod p) = i.val * A 1 1 * A 1 1 :=
      ZMod.natCast_zmod_val _
    rw [SlashAction.sum_slash]
    refine Fintype.sum_bijective e (Finite.injective_iff_bijective.1 fun i j hij => Fin.ext ?_)
      _ _ fun i => ?_
    · have := he i
      rw [hij, he j] at this
      rw [← ZMod.val_cast_of_lt i.2, ← ZMod.val_cast_of_lt j.2]
      congr 1
      linear_combination -(A 0 0 : ZMod p) ^ 2 * this +
        (j.val - i.val : ZMod p) * (A 0 0 * A 1 1 + 1) * had
    obtain ⟨u, hu⟩ : (p : ℤ) ∣ i.val * A 1 1 - (e i).val * A 0 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
        push_cast [he]
        linear_combination -(i.val * A 1 1 : ZMod p) * had)
    let B : SL(2, ℤ) := ⟨!![A 0 0 + i.val * p * t, A 0 1 + u - i.val * (e i).val * t;
      A 1 0, A 1 1 - (e i).val * p * t], by
        rw [Matrix.det_fin_two_of]
        linear_combination hd + p * t * hu + (i.val * (e i).val * t - u) * ht⟩
    have hu' := congrArg (Int.cast : ℤ → ℝ) hu
    push_cast at hu'
    rw [← SlashAction.slash_mul, show W i * _ = SpecialLinearGroup.mapGL ℝ B * W (e i) from ?_,
      SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _
        (⟨B, Gamma0_mem.2 (Gamma0_mem.1 hA), rfl⟩ : _ ∈ G M)]
    refine GeneralLinearGroup.ext fun r s => ?_
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [GeneralLinearGroup.coe_mul, matrixW, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [B, ht] <;> first | ring1 | linear_combination hu'
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p)))
    fun i _ => (CuspFormClass.holo f).slash 2 (W i)
  zero_at_cusps' {c} hc := Finset.sum_induction _ (c.IsZeroAt · 2) (fun _ _ h h' => h.add h')
    (CuspFormClass.zero_at_cusps (0 : CuspForm (G M) 2) hc) fun i _ => by
      apply OnePoint.IsZeroAt.smul_iff.mp
      apply CuspFormClass.zero_at_cusps
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
      obtain ⟨x, rfl⟩ := hc
      exact ⟨Wq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Wq i) x⟩

/-- Kill precisely the coefficients at multiples of `p`, keeping the level `M`. -/
theorem deplete (f : CuspForm (G M) 2) (h : p * p ∣ M) :
    ∃ g : CuspForm (G M) 2, ∀ n : ℕ, (qExpansion 1 g).coeff n =
      if p ∣ n then 0 else (qExpansion 1 f).coeff n := by
  have period : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have H := ModularForm.hasSum_qExpansion f one_pos period
  have hζ := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  refine ⟨f - (p : ℂ)⁻¹ • S f h, fun n => ?_⟩
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos period _ n
  intro z
  rw [show (f - (p : ℂ)⁻¹ • S f h) z = f z - (∑ i : Fin p, f (W i • z)) / p by
    change f z - (p : ℂ)⁻¹ • (∑ i : Fin p, ⇑f ∣[(2 : ℤ)] W i) z = _
    simp [slashW, div_eq_inv_mul]]
  refine ((H z).sub ((hasSum_sum (s := Finset.univ) fun (i : Fin p) _ =>
    H (W i • z)).div_const (p : ℂ))).congr_fun fun m => ?_
  simp_rw [q_act, ← mul_assoc, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((_ : ℂ) ^ m) ^ i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).2 h]
    simp [NeZero.ne p]
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).1 h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

lemma hle : G (N * N) ≤ G N := Subgroup.map_mono fun A hA => Gamma0_mem.2 (by
  simpa only [map_intCast, map_zero] using
    congrArg (ZMod.castHom (dvd_mul_left N N) (ZMod N)) (Gamma0_mem.1 hA))

/-- A cusp form of level `N` seen at level `N * N`. -/
def old (f : CuspForm (G N) 2) : CuspForm (G (N * N)) 2 where
  toFun := f
  slash_action_eq' _ h := SlashInvariantFormClass.slash_action_eq f _ (hle h)
  holo' := CuspFormClass.holo f
  zero_at_cusps' h := CuspFormClass.zero_at_cusps f (h.mono hle)

/-- Every finite set of divisors of the level can be depleted simultaneously at level `N * N`. -/
theorem depleteSet [NeZero N] (s : Finset ℕ) (hs : ∀ p ∈ s, p ∣ N) (f : CuspForm (G (N * N)) 2) :
    ∃ g : CuspForm (G (N * N)) 2,
      (∀ n : ℕ, (∃ p ∈ s, p ∣ n) → (qExpansion 1 g).coeff n = 0) ∧
      ∀ n : ℕ, (∀ p ∈ s, ¬ p ∣ n) → (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, by simp, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨g, hz, hk⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hp := hs p (Finset.mem_insert_self _ _)
    have : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hp⟩
    obtain ⟨r, hr⟩ := deplete g (mul_dvd_mul hp hp)
    refine ⟨r, ?_, ?_⟩
    · rintro n ⟨q, hq, hn⟩
      rw [hr]
      rcases Finset.mem_insert.mp hq with rfl | h
      · rw [if_pos hn]
      · rw [hz n ⟨q, h, hn⟩, ite_self]
    · intro n hn
      rw [hr, if_neg (hn p (Finset.mem_insert_self _ _))]
      exact hk n fun q hq => hn q (Finset.mem_insert_of_mem hq)

end HasseWeilUp
end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.H4 := by
  intro N hN f
  let : NeZero N := ⟨hN.ne'⟩
  exact ⟨N * N, mul_pos hN hN, fun q hq => hq.dvd_mul.trans or_self_iff,
    HasseWeilUp.depleteSet N.primeFactors (fun _ => Nat.dvd_of_mem_primeFactors) (HasseWeilUp.old f)⟩

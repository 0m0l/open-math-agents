import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Quadratic twists at arbitrary level

Rational translations permuted by multiplication by unit squares give a
weight-two cusp form. Discrete Fourier inversion gives its coefficients.
-/

/-
# Rational translations and the square action on residues

An element of Γ₀(L) with N dividing L and m² dividing L permutes the
translations of denominator m modulo Γ₀(N) by multiplying their indices
by the square of its lower-right entry.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
noncomputable section
namespace SquareTwist

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)



variable {N m L : ℕ}

def transQ (i : ZMod m) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ) / m; 0, 1]
    (by simp [Matrix.det_fin_two])

def trans (i : ZMod m) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (transQ i)

lemma matrix_trans (i : ZMod m) :
    (trans i).val = !![1, (i.val : ℝ) / m; 0, 1] := by
  ext a b
  rw [trans, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ) / m; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp [-ZMod.natCast_val]

lemma det_trans (i : ZMod m) : ((trans i).det.val : ℝ) = 1 := by
  change (trans i).val.det = _
  rw [matrix_trans]
  simp [Matrix.det_fin_two]

lemma act_trans (i : ZMod m) (z : ℍ) :
    ((trans i • z : ℍ) : ℂ) = z + (i.val : ℂ) / m := by
  rw [coe_smul_of_det_pos (show 0 < (trans i).det.val by rw [det_trans]; norm_num)]
  simp [num, denom, matrix_trans, -ZMod.natCast_val]

lemma slash_trans (f : ℍ → ℂ) (i : ZMod m) (z : ℍ) :
    (f ∣[(2 : ℤ)] trans i) z = f (trans i • z) := by
  rw [ModularForm.slash_def]
  simp [σ, denom, matrix_trans]

variable [NeZero m]

lemma q_trans (i : ZMod m) (z : ℍ) (n : ℕ) :
    qParam 1 ((trans i • z : ℍ) : ℂ) ^ n =
      ZMod.stdAddChar (i * (n : ZMod m)) * qParam 1 (z : ℂ) ^ n := by
  have eq : i * (n : ZMod m) = ((i.val * (n : ℤ) : ℤ) : ZMod m) := by simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [eq, ZMod.stdAddChar_coe]
  simp only [qParam, act_trans, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    ← Complex.exp_add, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

/-- Factor the action through a unit square on translation indices. -/
lemma permute (hN : N ∣ L) (hm : m ^ 2 ∣ L)
    (A : SL(2, ℤ)) (hA : A ∈ Gamma0 L) :
    ∃ u : (ZMod m)ˣ, ∀ i : ZMod m, ∃ B ∈ G N,
      trans i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * trans (u.val ^ 2 * i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod L) = 0 := Gamma0_mem.mp hA
  have hcN := ((show (N : ℤ) ∣ (L : ℤ) by exact_mod_cast hN).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd c L).mp hc))
  obtain ⟨t, ht⟩ := ((show (m : ℤ) ^ 2 ∣ (L : ℤ) by exact_mod_cast hm).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd c L).mp hc))
  have hcm : (c : ZMod m) = 0 := by simp [ht]
  have had : (a : ZMod m) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod m)) hd
    simpa [hcm] using h
  let u : (ZMod m)ˣ := ⟨d, a, by rw [mul_comm]; exact had, had⟩
  refine ⟨u, ?_⟩
  intro i
  let x : ℤ := i.val
  let y : ℤ := (u.val ^ 2 * i).val
  have divis : (m : ℤ) ∣ x * d - a * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hu : u.val = (d : ZMod m) := rfl
    simp only [x, y, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hu]
    rw [sq, ← mul_assoc, ← mul_assoc, had, one_mul, mul_comm, sub_self]
  obtain ⟨s, hs⟩ := divis
  let B : SL(2, ℤ) :=
    ⟨!![a + x*m*t, b + s - x*y*t; c, d - m*t*y], by
      simp [Matrix.det_fin_two]
      rw [ht] at hd ⊢
      linear_combination hd + (m : ℤ)*t*hs⟩
  have hB : B ∈ Gamma0 N := by
    rw [Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mpr hcN
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have hs' := congrArg (fun z : ℤ => (z : ℝ)) hs
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  dsimp [x, y, a, b, c, d] at hs' ht'
  push_cast at hs' ht'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  apply GeneralLinearGroup.ext
  intro r w
  simp only [GeneralLinearGroup.coe_mul, matrix_trans, Matrix.mul_apply, Fin.sum_univ_two]
  have cast (C : SL(2, ℤ)) (j k : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val j k = (C j k : ℝ) := rfl
  simp only [cast]
  fin_cases r <;> fin_cases w <;> simp [B, a, b, c, d, x, y, ht', -ZMod.natCast_val] <;>
    field_simp <;> first | ring1 | linear_combination hs'

end SquareTwist
end

/-
# Twisting weight-two cusp forms at controlled level

For a complex-valued periodic multiplier invariant under multiplication
by squares of units, the termwise twisted coefficients belong to a
weight-two cusp form of level lcm(N, m²). No primitivity of characters
or non-vanishing of a Gauss sum is needed.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
noncomputable section
namespace SquareTwist
variable {N m L : ℕ} [NeZero m] [NeZero N]

def weight (φ : ZMod m → ℂ) (i : ZMod m) : ℂ := (m : ℂ)⁻¹ * ZMod.dft φ i

lemma weight_mul_square (φ : ZMod m → ℂ)
    (hφ : ∀ (u : (ZMod m)ˣ) j, φ (u.val ^ 2 * j) = φ j)
    (u : (ZMod m)ˣ) (i : ZMod m) : weight φ (u.val ^ 2 * i) = weight φ i := by
  have he := ZMod.dft_comp_unitMul φ (u⁻¹ ^ 2) i
  have hf : (fun j => φ ((u⁻¹ ^ 2).val * j)) = φ := funext (hφ u⁻¹)
  rw [hf, ← inv_pow, inv_inv, Units.val_pow_eq_pow_val] at he
  exact congrArg (fun z => (m : ℂ)⁻¹ * z) he.symm

lemma inversion (φ : ZMod m → ℂ) (k : ZMod m) :
    (∑ i, weight φ i * ZMod.stdAddChar (i * k)) = φ k := by
  have h := (congrFun (ZMod.dft.symm_apply_apply φ) k)
  rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [weight, smul_eq_mul]
  ring

def series (φ : ZMod m → ℂ) (f : CuspForm (G N) 2) : ℍ → ℂ :=
  ∑ i, ((weight φ i • f : CuspForm (G N) 2) : ℍ → ℂ) ∣[(2 : ℤ)] trans i

omit [NeZero N] in
lemma series_invariant (φ : ZMod m → ℂ)
    (hφ : ∀ (u : (ZMod m)ˣ) j, φ (u.val ^ 2 * j) = φ j)
    (f : CuspForm (G N) 2) (hN : N ∣ L) (hm : m ^ 2 ∣ L)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G L) :
    series φ f ∣[(2 : ℤ)] γ = series φ f := by
  obtain ⟨A,hA,rfl⟩ := hγ
  obtain ⟨u,hu⟩ := permute hN hm A hA
  unfold series
  rw [SlashAction.sum_slash]
  let e : ZMod m → ZMod m := fun i => u.val ^ 2 * i
  have bij : Function.Bijective e := Finite.injective_iff_bijective.mp (by
    intro i j hij
    exact (u.isUnit.pow 2).mul_left_cancel hij)
  apply Finset.sum_bijective e bij (by simp)
  intro i _
  obtain ⟨B,hB,h⟩ := hu i
  rw [← SlashAction.slash_mul, h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq (weight φ i • f) B hB]
  dsimp [e]
  rw [weight_mul_square φ hφ]

lemma series_zero [NeZero L] (φ : ZMod m → ℂ) (f : CuspForm (G N) 2)
    {c : OnePoint ℝ} (hc : IsCusp c (G L)) :
    c.IsZeroAt (series φ f) 2 := by
  have aux (i : ZMod m) :
      c.IsZeroAt (((weight φ i • f : CuspForm (G N) 2) : ℍ → ℂ) ∣[(2 : ℤ)] trans i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨transQ i • x, OnePoint.map_smul (Rat.castHom ℝ) (transQ i) x⟩
  unfold series
  induction (Finset.univ : Finset (ZMod m)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G L) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

def twist [NeZero L] (φ : ZMod m → ℂ)
    (hφ : ∀ (u : (ZMod m)ˣ) j, φ (u.val ^ 2 * j) = φ j)
    (f : CuspForm (G N) 2) (hN : N ∣ L) (hm : m ^ 2 ∣ L) : CuspForm (G L) 2 where
  toFun := series φ f
  slash_action_eq' := series_invariant φ hφ f hN hm
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (ZMod m))) (fun i _ =>
    (CuspFormClass.holo (weight φ i • f)).slash 2 (trans i))
  zero_at_cusps' hc := series_zero φ f hc


/-- The q-expansion of the twisted cusp form at level L. -/
theorem coeff_twist [NeZero L] (φ : ZMod m → ℂ)
    (hφ : ∀ (u : (ZMod m)ˣ) j, φ (u.val ^ 2 * j) = φ j)
    (f : CuspForm (G N) 2) (hN : N ∣ L) (hm : m ^ 2 ∣ L) (n : ℕ) :
    (qExpansion 1 (twist φ hφ f hN hm)).coeff n =
      φ (n : ZMod m) * (qExpansion 1 f).coeff n := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have period' : (1 : ℝ) ∈ (G L).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun k => φ (k : ZMod m) * (qExpansion 1 f).coeff k)
    (f := twist φ hφ f hN hm) (by norm_num : (0 : ℝ) < 1) period' _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : ZMod m) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period
      (trans i • z)).mul_left (weight φ i))
  have e (k : ℕ) :
      (∑ i : ZMod m, weight φ i * ((qExpansion 1 f).coeff k *
        qParam 1 ((trans i • z : ℍ) : ℂ) ^ k)) =
      φ (k : ZMod m) * (qExpansion 1 f).coeff k * qParam 1 (z : ℂ) ^ k := by
    rw [← inversion φ (k : ZMod m), Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [q_trans]
    ring
  simp_rw [e] at S
  change HasSum _ (series φ f z)
  simpa only [series, Finset.sum_apply, slash_trans, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] using S

omit [NeZero m] [NeZero N] in
lemma sq_on_unit (χ : MulChar (ZMod m) ℤ) (hχ : χ.IsQuadratic)
    {x : ZMod m} (hx : IsUnit x) : χ x ^ 2 = 1 := by
  rw [← MulChar.pow_apply' χ (by decide : (2 : ℕ) ≠ 0), hχ.sq_eq_one,
    MulChar.one_apply hx]

omit [NeZero m] [NeZero N] in
lemma invariant (χ : MulChar (ZMod m) ℤ) (hχ : χ.IsQuadratic)
    (u : (ZMod m)ˣ) (x : ZMod m) :
    (χ (u.val ^ 2 * x) : ℂ) = χ x := by
  rw [map_mul, map_pow, sq_on_unit χ hχ u.isUnit, one_mul]


end SquareTwist
end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro N m L hN hm hL hn hsq ψ hψ f
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero L := ⟨hL.ne'⟩
  exact ⟨_, SquareTwist.coeff_twist (fun x => (ψ x : ℂ)) (SquareTwist.invariant ψ hψ) f hn hsq⟩

import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-!
# Atkin–Lehner signs at exactly dividing primes

The good and bad Hecke operators preserve cusp forms at arbitrary
positive level. Any weak eigenvector at lower level would give a
normalised simultaneous eigenform there. Vanishing of the trace
then ties the Atkin–Lehner involution to the U eigenvalue. Only the
prime under consideration needs to divide the level exactly.
-/

namespace ExactPrimeSign

section PartUp

/-
# The U operator on weight-two cusp forms

When p divides N, the matrices with rows (1,i), (0,p) are permuted
modulo left multiplication by Γ₀(N) under its right action.
The sum of their weight-two translates has coefficients a(pn).
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseWeilUp

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
variable {p N : ℕ} [NeZero p]

def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (U p f) 2 := by
  have aux (i : Fin p) : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Dq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Dq i) x⟩
  unfold U
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G N) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

lemma permute (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  have hc' : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr <|
      dvd_trans (by exact_mod_cast hpN : (p : ℤ) ∣ (N : ℤ))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
  have had : (a : ZMod p) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hc'] using h
  let e : Fin p → Fin p := fun i =>
    ⟨(((b : ZMod p) + i.val * d) * d).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = ((b : ZMod p) + i.val * d) * d :=
    ZMod.natCast_zmod_val _
  have hrel (i : Fin p) : (a : ZMod p) * (e i).val = b + (i.val : ZMod p) * d := by
    rw [he, mul_left_comm, had, mul_one]
  refine ⟨e, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro i j hij
    have h := hrel i
    rw [hij, hrel j] at h
    have h' := congrArg (fun x : ZMod p => (a : ZMod p) * x) (add_left_cancel h)
    have heq : (j.val : ZMod p) = i.val := by
      rwa [mul_left_comm, had, mul_one, mul_left_comm, had, mul_one] at h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq.symm) i.isLt j.isLt)
  · intro i
    let x : ℤ := i.val
    let y : ℤ := (e i).val
    have divis : (p : ℤ) ∣ b + x*d - (a+x*c)*y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
      simp [Matrix.det_fin_two]
      linear_combination hd + c * ht⟩
    have hB : B ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod N) = 0
      simp [hc]
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
    dsimp [x, y, a, b, c, d] at ht'
    push_cast at ht'
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [cast]
    fin_cases r <;> fin_cases s <;> simp [B, a,c,d,x,y] <;>
      first | ring1 | linear_combination ht'

lemma invariant (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def up [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) : CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariant f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p))) (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc


open Function.Periodic

lemma q_act (i : Fin p) (z : ℍ) :
    qParam 1 ((D i • z : ℍ) : ℂ) = qParam 1 ((z : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I / p) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  simp only [qParam, actD, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma q_pow (z : ℍ) : qParam 1 ((z : ℂ) / p) ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp

lemma sum_q (z : ℍ) (m : ℕ) (a : ℂ) :
    (∑ i : Fin p, a * qParam 1 ((D i • z : ℍ) : ℂ) ^ m / p) =
      if p ∣ m then a * qParam 1 ((z : ℂ) / p) ^ m else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have pow (i : Fin p) : qParam 1 ((D i • z : ℍ) : ℂ) ^ m =
      qParam 1 ((z : ℂ) / p) ^ m * (ζ ^ m) ^ i.val := by
    rw [q_act, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [pow, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m)^i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).mp h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

lemma coeff [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (up f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun n => (qExpansion 1 f).coeff (p*n))
    (f := up f hpN) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  change HasSum _ ((U p f) z)
  simp only [U, Finset.sum_apply, slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow, smul_eq_mul] using S'

theorem stability :
  ∀ N : ℕ, 0 < N → Squarefree N → ∀ p : ℕ, p.Prime → p ∣ N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 g).coeff n =
        (UpperHalfPlane.qExpansion 1 f).coeff (p * n) := by
  intro N hN _ p hp hpN f
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨up f hpN, coeff f hpN⟩

end HasseWeilUp
end
end PartUp

section LiftPrime

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp
noncomputable section
namespace WeakModularity
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]

def Vq (p : ℕ) [NeZero p] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def V (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Vq p)

lemma matrixV (p : ℕ) [NeZero p] : (V p).val = !![(p : ℝ), 0; 0, 1] := by
  ext a b
  rw [V, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p : ℚ), 0; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detV (p : ℕ) [NeZero p] : ((V p).det.val : ℝ) = (p : ℝ) := by
  change (V p).val.det = _
  rw [matrixV]
  simp [Matrix.det_fin_two]

lemma actV (p : ℕ) [NeZero p] (z : ℍ) : ((V p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixV]

lemma slashV (p : ℕ) [NeZero p] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] V p) z = f (V p • z) * p := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixV, Nat.cast_pos, NeZero.pos p]

omit [NeZero N] in
lemma conjV (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p*N)) :
    ∃ B ∈ G N, V p * Matrix.SpecialLinearGroup.mapGL ℝ A = B * V p := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod (p*N)) = 0 := Gamma0_mem.mp hA
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c (p*N)).mp hc
  push_cast at ht
  let B : SL(2, ℤ) := ⟨!![a, p * b; N * t, d], by
    simp [Matrix.det_fin_two]
    rw [ht] at hd
    linear_combination hd⟩
  have hB : B ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (((N : ℤ) * t : ℤ) : ZMod N) = 0
    simp
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  dsimp [c] at ht'
  push_cast at ht'
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matrixV, Matrix.mul_apply, Fin.sum_univ_two]
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  simp only [cast]
  fin_cases r <;> fin_cases s <;> simp [B,a,b,d,ht'] <;> ring

def old (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    apply SlashInvariantFormClass.slash_action_eq f
    refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((show (N : ℤ) ∣ ((p*N : ℕ) : ℤ) by simp).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p*N)).mp (Gamma0_mem.mp hA)))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

def shifted (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] V p
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨B,hB,e⟩ := conjV A hA
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f B hB]
  holo' := (CuspFormClass.holo f).slash 2 (V p)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Vq p • x, OnePoint.map_smul (Rat.castHom ℝ) (Vq p) x⟩

lemma shifted_coeff (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) (m : ℕ) :
    (qExpansion 1 (shifted p f)).coeff m =
    if p ∣ m then (qExpansion 1 f).coeff (m/p) * p else 0 := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have period' : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun n => if p ∣ n then (qExpansion 1 f).coeff (n/p) * p else 0)
    (f := shifted p f) (by norm_num : (0 : ℝ) < 1) period' _ m
  intro z
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  apply (hi.hasSum_iff (by
    intro n hn
    have h : ¬ p ∣ n := fun h => hn (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)
    simp [h])).mp
  have hq : qParam 1 ((V p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
    simp only [qParam, actV, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  change HasSum _ (((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) z)
  rw [slashV]
  simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
    pow_mul, hq, smul_eq_mul, mul_right_comm _ (p : ℂ)] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (V p • z)).mul_right (p : ℂ)

end WeakModularity
end
end LiftPrime
namespace Primitive


abbrev Form (N : ℕ) :=
  CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

noncomputable def coeff {N : ℕ} (f : Form N) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 f).coeff n

def Eigen {N : ℕ} (f : Form N) : Prop :=
  coeff f 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      coeff f (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * coeff f (n/p) else 0) =
        coeff f p * coeff f n

def New {N : ℕ} (f : Form N) : Prop :=
  ∀ D : ℕ, 0 < D → D ∣ N → D < N → ∀ g : Form D, Eigen g →
    ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → coeff g p = coeff f p)


end Primitive


/-
# Vanishing at lower levels

The good Hecke construction and simultaneous eigenvector extraction adapt
the local multiplicity-one work (Combined.lean), generalised here to all
positive levels. No diagonalisation assumption is needed at bad primes.
-/

namespace HasseDimension
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
def ArbitraryDimension : Prop :=
  ∀ N : ℕ, 0 < N → 
    ∃ V : Submodule ℂ (ℕ → ℂ), FiniteDimensional ℂ V ∧
      (∀ a ∈ V, a 0 = 0) ∧
      ∀ a : ℕ → ℂ, a ∈ V ↔ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        a = fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n

/-- The q-expansion image has finite dimension, and its constant terms vanish. -/

theorem arbitraryFinite : ArbitraryDimension := by
  intro N hN
  let : NeZero N := ⟨hN.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : Γ.IsArithmetic := by unfold Γ; infer_instance
  have : Γ.HasDetOne := by unfold Γ; infer_instance
  have := OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.HasseDimension.cuspFinite Γ 2
  have hp : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  let c : CuspForm Γ 2 →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun f n => (qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos hp f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos hp a f]
      simp }
  refine ⟨LinearMap.range c, inferInstance, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact CuspFormClass.qExpansion_coeff_zero f one_pos hp
  · intro a
    simp only [LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm


end
end HasseDimension
section Block2
/- The good-prime Hecke representatives are permuted under the right action of Γ₀(N). -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace GoodCosets

variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

section Slopes
variable [Fact p.Prime]

private def slope (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod p) (hd : a*d-b*c=1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)) := by
  have neq (i : Fin p) : slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) ≠ slope c d := by
    intro h
    have h' := cross h
    have : (1 : ZMod p) = 0 := by linear_combination h' - hd
    exact one_ne_zero this
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) = slope (a + (j.val : ZMod p)*c) (b + (j.val : ZMod p)*d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

theorem permute_good (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i) := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) a b c d detp), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none =>
      change slope (c : ZMod p) d = none at hi
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (slope_none hi)
      have tn : (N : ℤ) ∣ t := by
        have hcop : IsCoprime (N : ℤ) (p : ℤ) := by
          exact (hp.coprime_iff_not_dvd.mpr hpN).symm.isCoprime
        apply hcop.dvd_of_dvd_mul_left
        rw [← ht]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc
      let B : SL(2, ℤ) := ⟨!![a, p*b; t, d], by
        simp [Matrix.det_fin_two]
        linear_combination hd + b * ht⟩
      have hB : B ∈ Gamma0 N := by
        apply Gamma0_mem.mpr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mpr tn
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,d] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = none at hi
      have divis : (p : ℤ) ∣ a + x*c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x] using slope_none hi
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![t, b+x*d; c, p*d], by
        simp [Matrix.det_fin_two]
        linear_combination hd - d * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,a,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,b,c,d,x] <;> first | ring1 | linear_combination ht'
  | some j =>
    let y : ℤ := j.val
    cases i with
    | none =>
      change slope (c : ZMod p) d = some j at hi
      have divis : (p : ℤ) ∣ d-c*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![p*a, b-a*y; c, t], by
        simp [Matrix.det_fin_two]
        linear_combination hd - a * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [y,d,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,c,y] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = some j at hi
      have divis : (p : ℤ) ∣ b+x*d - (a+x*c)*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x,y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
        simp [Matrix.det_fin_two]
        linear_combination hd + c * ht⟩
      have hB : B ∈ Gamma0 N := by
        rw [Gamma0_mem]
        change (((p : ℤ) * c : ℤ) : ZMod N) = 0
        simp [hc]
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,y,a,b,c,d] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,c,d,x,y] <;> first | ring1 | linear_combination ht'

end GoodCosets
end
end Block2

section Block3
/-
# The good-prime Hecke operator on weight-two cusp forms

At a prime p not dividing N, the p translations and the diagonal matrix
(p,1) together permute modulo the left action of Γ₀(N). The sum of their
slashes is therefore invariant at N. We compute its expansion at the
auxiliary level pN, where the two summands are separately modular.
The level raising maps below are adapted from WeakModularity.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp GoodCosets
noncomputable section
namespace HasseHecke
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]


open WeakModularity
lemma E_eq_V (p : ℕ) [NeZero p] : E p = V p := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [matrixE, matrixV]

def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i

omit [NeZero N] in
lemma invariant (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (slashSum p f) ∣[(2 : ℤ)] γ = slashSum p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute_good A hA hp hpN
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def raised (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 :=
  shifted p f + up (old p f) (dvd_mul_right p N)

lemma action (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) :
    (raised p f : ℍ → ℂ) = slashSum p f := by
  unfold slashSum
  rw [Fintype.sum_option]
  simp only [Dext, E_eq_V]
  rfl

def hecke (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) : CuspForm (G N) 2 where
  toFun := raised p f
  slash_action_eq' := by
    intro γ hγ
    rw [action]
    exact invariant f hp hpN γ hγ
  holo' := CuspFormClass.holo (raised p f)
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps (raised p f)
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma coeff (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) :
    (qExpansion 1 (hecke f hp hpN)).coeff n = (qExpansion 1 f).coeff (p*n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0 := by
  have period : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  change (qExpansion 1 (raised p f)).coeff n = _
  rw [raised, FunLike.coe_add, ModularForm.qExpansion_add one_pos period, map_add,
    shifted_coeff, HasseWeilUp.coeff]
  rw [add_comm, mul_comm _ (p : ℂ)]
  rfl

theorem stability :
    ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ f : CuspForm (G N) 2, ∃ g : CuspForm (G N) 2,
    ∀ n : ℕ, (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p*n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0 := by
  intro N hN p hp hpN f
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero N := ⟨hN.ne'⟩
  exact ⟨hecke f hp hpN, coeff f hp hpN⟩

end HasseHecke
end
end Block3
section Block7
/-
# Extension of a partial eigensystem

A nonzero lower-level form with the prescribed Hecke eigenvalues outside
a finite exceptional set gives a normalised simultaneous eigenform.
The argument uses a minimal nonzero invariant subspace and does not
assume diagonalisation, including at the bad primes.
-/
namespace HasseExtraction
open HasseWeilUp UpperHalfPlane
open scoped Classical
noncomputable section

def TStable : Prop :=
  ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ f : CuspForm (G N) 2,
    ∃ g : CuspForm (G N) 2, ∀ n : ℕ,
      (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p*n) +
        if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0

def Extract : Prop :=
  ∀ B D : ℕ, 0 < B → 0 < D → D ∣ B →
    ∀ a : ℕ → ℂ, ∀ h : CuspForm (G D) 2, h ≠ 0 →
      (∀ q : ℕ, q.Prime → ¬ q ∣ B → ∀ n : ℕ, 0 < n →
        (qExpansion 1 h).coeff (q*n) +
          (if q ∣ n then (q:ℂ) * (qExpansion 1 h).coeff (n/q) else 0) =
          a q * (qExpansion 1 h).coeff n) →
      ∃ f : CuspForm (G D) 2,
        let c := fun n : ℕ => (qExpansion 1 f).coeff n
        (c 1 = 1 ∧ ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
          c (q*n) + (if q ∣ D then 0 else if q ∣ n then (q:ℂ) * c (n/q) else 0) =
          c q * c n) ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ B → c q = a q

private abbrev Seq := ℕ → ℂ

private def down (p : ℕ) : Module.End ℂ Seq where
  toFun a n := a (p*n)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def upshift (p : ℕ) : Module.End ℂ Seq where
  toFun a n := if p ∣ n then a (n/p) else 0
  map_add' := by intro a b; ext n; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intro r a; ext n; simp only [Pi.smul_apply, smul_eq_mul]; split <;> simp

private def T (D p : ℕ) : Module.End ℂ Seq :=
  down p + (if p ∣ D then (0 : ℂ) else p) • upshift p

private lemma T_apply (D p : ℕ) (a : Seq) (n : ℕ) :
    T D p a n = a (p*n) + (if p ∣ D then 0 else if p ∣ n then (p:ℂ) * a (n/p) else 0) := by
  simp only [T, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change a (p*n) + (if p ∣ D then (0:ℂ) else p) * (if p ∣ n then a (n/p) else 0) = _
  split_ifs <;> simp

private lemma cross (p q : ℕ) (hp : p.Prime) (hn : ¬ p ∣ q) (a : Seq) :
    down q (upshift p a) = upshift p (down q a) := by
  funext n
  change (if p ∣ q*n then a (q*n/p) else 0) = if p ∣ n then a (q*(n/p)) else 0
  by_cases h : p ∣ n
  · rw [if_pos (dvd_mul_of_dvd_right h q), if_pos h, Nat.mul_div_assoc q h]
  · rw [if_neg (mt hp.dvd_mul.mp (not_or.mpr ⟨hn,h⟩)), if_neg h]

private lemma shift_twice (p q : ℕ) (a : Seq) :
    upshift p (upshift q a) = upshift (p*q) a := by
  funext n
  change (if p ∣ n then (if q ∣ n / p then a (n/p/q) else 0) else 0) =
    if p*q ∣ n then a (n/(p*q)) else 0
  by_cases h : p ∣ n
  · rw [if_pos h, Nat.div_div_eq_div_mul]
    simp only [Nat.dvd_div_iff_mul_dvd h]
  · rw [if_neg h, if_neg (fun h' => h ((dvd_mul_right p q).trans h'))]

private lemma commute (D p q : ℕ) (hp : p.Prime) (hq : q.Prime) (a : Seq) :
    T D p (T D q a) = T D q (T D p a) := by
  by_cases h : p = q
  · rw [h]
  have deq : down p (down q a) = down q (down p a) := by
    funext n
    exact congrArg a (mul_left_comm q p n)
  have ueq : upshift p (upshift q a) = upshift q (upshift p a) := by
    rw [shift_twice, shift_twice q p, Nat.mul_comm q p]
  simp only [T, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, deq, ueq,
    cross p q hp (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp h),
    cross q p hq (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp (Ne.symm h))]
  simp only [smul_add]
  rw [smul_comm (if p ∣ D then (0 : ℂ) else p) (if q ∣ D then (0 : ℂ) else q)]
  abel

private lemma simultaneous (U : Submodule ℂ Seq) [FiniteDimensional ℂ U]
    (hne : U ≠ ⊥) (D : ℕ)
    (stable : ∀ p : ℕ, p.Prime → ∀ a ∈ U, T D p a ∈ U) :
    ∃ a ∈ U, a ≠ 0 ∧ ∀ p : ℕ, p.Prime → ∃ c : ℂ, T D p a = c • a := by
  let P := fun V : Submodule ℂ Seq =>
    V ≤ U ∧ V ≠ ⊥ ∧ ∀ p : ℕ, p.Prime → ∀ a ∈ V, T D p a ∈ V
  have ex : ∃ d, ∃ V : Submodule ℂ Seq, P V ∧ Module.finrank ℂ V = d :=
    ⟨_, U, ⟨le_rfl, hne, stable⟩, rfl⟩
  obtain ⟨V, ⟨hVU, hV, hst⟩, hd⟩ := Nat.find_spec ex
  have := Submodule.finiteDimensional_of_le hVU
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨a, ha, hne'⟩ := V.ne_bot_iff.mp hV
  refine ⟨a, hVU ha, hne', ?_⟩
  intro p hp
  let S : Module.End ℂ V := (T D p).restrict (fun {x} hx => hst p hp x hx)
  obtain ⟨c, hc⟩ := S.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let E : Submodule ℂ Seq := {
    carrier := {b | b ∈ V ∧ T D p b = c • b}
    zero_mem' := ⟨V.zero_mem, by simp⟩
    add_mem' := by
      rintro b d ⟨hb, eb⟩ ⟨hd', ed⟩
      exact ⟨V.add_mem hb hd', by rw [map_add, eb, ed, smul_add]⟩
    smul_mem' := by
      rintro r b ⟨hb, eb⟩
      exact ⟨V.smul_mem r hb, by rw [map_smul, eb, smul_comm]⟩ }
  have hEV : E ≤ V := fun _ h => h.1
  have hE : P E := by
    refine ⟨hEV.trans hVU, E.ne_bot_iff.mpr ⟨v.val, ⟨v.property, ?_⟩, ?_⟩, ?_⟩
    · exact congrArg (fun x : V => x.val) hv.apply_eq_smul
    · exact fun h => hv.2 (Subtype.ext h)
    · intro q hq b hb
      refine ⟨hst q hq b hb.1, ?_⟩
      rw [commute D p q hp hq, hb.2, map_smul]
  have hmin : Nat.find ex ≤ Module.finrank ℂ E := Nat.find_min' ex ⟨E, hE, rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_eq hEV
    (le_antisymm (Submodule.finrank_mono hEV) (hd.trans_le hmin))
  have haE : a ∈ E := eq.symm ▸ ha
  exact ⟨c, haE.2⟩

private lemma first (D : ℕ) (a : Seq) (hz : a 0 = 0) (hne : a ≠ 0)
    (eig : ∀ p : ℕ, p.Prime → ∃ c : ℂ, T D p a = c • a) :
    a 1 ≠ 0 := by
  intro h1
  apply hne
  funext n
  change a n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact hn.symm ▸ hz
    by_cases h : n = 1
    · exact h.symm ▸ h1
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    obtain ⟨c, hc⟩ := eig p hp
    have e := congrFun hc (n/p)
    rw [T_apply, Nat.mul_div_cancel' hd, Pi.smul_apply, ih _ hlt,
      ih _ (lt_of_le_of_lt (Nat.div_le_self _ p) hlt)] at e
    simpa using e

theorem extract (stable : TStable) : Extract := by
  intro B D _ hD hdb t h hne he
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨V, hfin, zero, image⟩ := HasseDimension.arbitraryFinite D hD
  have st : ∀ p : ℕ, p.Prime → ∀ a ∈ V, T D p a ∈ V := by
    intro p hp a ha
    obtain ⟨f, rfl⟩ := (image _).mp ha
    apply (image _).mpr
    by_cases hd : p ∣ D
    · let : NeZero p := ⟨hp.ne_zero⟩
      let g := HasseWeilUp.up f hd
      have hg := HasseWeilUp.coeff f hd
      refine ⟨g, ?_⟩
      funext n
      simp only [T_apply, if_pos hd, add_zero, g, hg n]
    · obtain ⟨g, hg⟩ := stable D hD p hp hd f
      refine ⟨g, ?_⟩
      funext n
      simp only [T_apply, if_neg hd, hg n]
  let U : Submodule ℂ Seq := {
    carrier := {a | a ∈ V ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ B → T D p a = t p • a}
    zero_mem' := ⟨V.zero_mem, by intros; simp⟩
    add_mem' := by
      rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
      refine ⟨V.add_mem ha hb, ?_⟩
      intro p hp hpb
      rw [map_add, ea p hp hpb, eb p hp hpb, smul_add]
    smul_mem' := by
      rintro c a ⟨ha, ea⟩
      refine ⟨V.smul_mem c ha, ?_⟩
      intro p hp hpb
      rw [map_smul, ea p hp hpb, smul_comm] }
  have sub : U ≤ V := fun _ h => h.1
  have hU : U ≠ ⊥ := by
    let a : Seq := fun n => (qExpansion 1 h).coeff n
    have ha := (image a).mpr ⟨h, rfl⟩
    refine U.ne_bot_iff.mpr ⟨a, ⟨ha, ?_⟩, ?_⟩
    · intro p hp hpb
      have hpd : ¬ p ∣ D := fun d => hpb (d.trans hdb)
      funext n
      rw [T_apply, if_neg hpd, Pi.smul_apply, smul_eq_mul]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [zero _ ha]
      · exact he p hp hpb n hn
    · intro e
      apply hne
      have per : (1:ℝ) ∈ (G D).strictPeriods := by simp [G]
      have z : (h : ModularForm (G D) 2) = 0 := by
        apply (ModularForm.qExpansion_eq_zero_iff one_pos per _).mp
        ext n
        rw [map_zero]
        exact congrFun e n
      exact CuspForm.ext (fun x => DFunLike.congr_fun z x)
  have := Submodule.finiteDimensional_of_le sub
  obtain ⟨a, ha, hne', eig⟩ := simultaneous U hU D (by
    intro p hp b hb
    refine ⟨st p hp b hb.1, ?_⟩
    intro q hq hqb
    rw [commute D q p hq hp, hb.2 q hq hqb, map_smul])
  have h1 := first D a (zero a (sub ha)) hne' eig
  let x := (a 1)⁻¹ • a
  have hx : x ∈ U := U.smul_mem _ ha
  have x1 : x 1 = 1 := by simp [x, h1]
  have xp : ∀ p : ℕ, p.Prime → ∀ c : ℂ, T D p x = c • x → x p = c := by
    intro p hp c hc
    have e := congrFun hc 1
    rw [T_apply, Pi.smul_apply, smul_eq_mul, x1] at e
    simpa [hp.not_dvd_one] using e
  obtain ⟨f, hf⟩ := (image x).mp (sub hx)
  refine ⟨f, ?_⟩
  rw [← hf]
  refine ⟨⟨x1, ?_⟩, fun p hp hpb => xp p hp _ (hx.2 p hp hpb)⟩
  intro p hp n _
  obtain ⟨c, hc⟩ := eig p hp
  have eq : T D p x = c • x := by unfold x; rw [map_smul, hc, smul_comm]
  rw [← T_apply, eq, xp p hp c eq]
  rfl


end
end HasseExtraction
end Block7

namespace Primitive

/-- A new system has no nonzero lower-level vector with the same
unramified eigenvalues, even if that vector is neither normalised nor
an eigenvector at any of the excluded primes. -/
theorem lower_vanish (N D : ℕ) (hD : 0 < D) (dvd : D ∣ N) (lt : D < N)
    (f : Form N) (hn : New f) (g : Form D)
    (eig : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ, 0 < n →
      coeff g (p*n) + (if p ∣ n then (p : ℂ) * coeff g (n/p) else 0) =
        coeff f p * coeff g n) : g = 0 := by
  by_contra h
  obtain ⟨k, hk, matchp⟩ := HasseExtraction.extract HasseHecke.stability
    N D (hD.trans lt) hD dvd (coeff f) g h eig
  exact hn D hD dvd lt k hk matchp


end Primitive


/-
# Atkin–Lehner signs at exactly dividing primes

The double-coset and trace calculations adapt Combined.lean. Here only
the prime at hand needs to divide the level exactly. The other factors
of the level may have arbitrary multiplicities.
-/
section Block4
/-
# Commutation of a good Hecke operator with a prime Atkin–Lehner matrix

For each representative Dᵢ, pick j using the row of Dᵢ W which is nonzero
modulo q. Then Dᵢ W = C Dⱼ, where C has determinant p, both diagonal entries
divisible by p, and lower left divisible by pN. Thus C W⁻¹ belongs to Γ₀(pN).
The projective lines j are distinct because det W is a unit modulo q.
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets HasseHecke
noncomputable section
namespace HasseWeilCommute

variable {p q N : ℕ} [NeZero q]

section Slopes
variable [Fact q.Prime]

private def slope (x y : ZMod q) : Option (Fin q) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod q} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod q} {j : Fin q} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod q} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod q) (hd : a*d-b*c ≠ 0) :
    Function.Injective (fun i : Option (Fin q) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod q)*c) (b + (k.val : ZMod q)*d)) := by
  have neq (i : Fin q) : slope (a + (i.val : ZMod q)*c) (b + (i.val : ZMod q)*d) ≠ slope c d := by
    intro h
    apply hd
    linear_combination cross h
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod q)*c) (b + (i.val : ZMod q)*d) =
      slope (a + (j.val : ZMod q)*c) (b + (j.val : ZMod q)*d) → _
    intro h
    have eq : (i.val : ZMod q) = j.val := by
      apply mul_left_cancel₀ hd
      linear_combination -cross h
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

private lemma leftFactor (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)])
    (u v w t : ℤ) (hdet : (p:ℤ)*u*t - N*v*w = 1) :
    ∃ B ∈ G (p*N), (B * W).val = !![(p:ℝ)*u,v; ((p*N:ℕ):ℝ)*w,(p:ℝ)*t] := by
  let C : SL(2, ℤ) := ⟨!![(p:ℤ)*u - v*N, -u*b + v*a; p*N*(w-t), -(N:ℤ)*w*b+p*t*a], by
    simp [Matrix.det_fin_two]
    linear_combination ((p:ℤ)*u*t-N*v*w) * hab + hdet⟩
  have hC : C ∈ Gamma0 (p*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change ((↑(p*N:ℕ) : ℤ) ∣ (p:ℤ)*N*(w-t))
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
  have cast (B : SL(2, ℤ)) (i j : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ B).val i j = (B i j : ℝ) := rfl
  have h := congrArg (fun z : ℤ => (z : ℝ)) hab
  push_cast at h
  ext i j
  simp only [GeneralLinearGroup.coe_mul, hW, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases i <;> fin_cases j <;> simp [C]
  · linear_combination (p:ℝ)*u*h
  · linear_combination (v:ℝ)*h
  · linear_combination (p:ℝ)*N*w*h
  · linear_combination (p:ℝ)*t*h

theorem permute (hq : q.Prime) (hqn : ¬ q ∣ p*N) (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)]) :
    ∃ e : Option (Fin q) → Option (Fin q), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G (p*N), Dext i * W = B * W * Dext (e i) := by
  let : Fact q.Prime := ⟨hq⟩
  have hpn : (p:ZMod q)*N ≠ 0 := by
    rw [← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
    exact hqn
  have hp : (p : ZMod q) ≠ 0 := left_ne_zero_of_mul hpn
  have det : (p:ZMod q)*a*p - b*((p:ZMod q)*N) ≠ 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod q)) hab
    push_cast at h
    intro he
    apply hp
    linear_combination he - (p:ZMod q)*h
  let e : Option (Fin q) → Option (Fin q) := fun i => match i with
    | none => slope ((p:ZMod q)*N) p
    | some k => slope ((p:ZMod q)*a + (k.val:ZMod q)*(p*N)) (b + (k.val:ZMod q)*p)
  refine ⟨e, Finite.injective_iff_bijective.mp (inj _ _ _ _ det), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none => exact (hpn (slope_none hi)).elim
    | some i =>
      change slope ((p:ZMod q)*(a:ZMod q) + (i.val:ZMod q)*((p:ZMod q)*(N:ZMod q))) ((b:ZMod q) + (i.val:ZMod q)*(p:ZMod q)) = none at hi
      have divis : (q:ℤ) ∣ a + i.val*(N:ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        apply mul_left_cancel₀ hp
        linear_combination slope_none hi
      obtain ⟨u, hu⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW u (b+i.val*(p:ℤ)) 1 q (by
        linear_combination hab - (p:ℤ)*hu)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) hu
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, matrixE, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination (p:ℝ)*h
  | some j =>
    cases i with
    | none =>
      change slope ((p:ZMod q)*(N:ZMod q)) (p:ZMod q) = some j at hi
      have divis : (q:ℤ) ∣ 1 - (N:ℤ)*j.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        apply mul_left_cancel₀ hp
        linear_combination slope_some hi
      obtain ⟨t, ht⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW (q*a) (b-(p:ℤ)*a*j.val) 1 t (by
        linear_combination hab - (p:ℤ)*a*ht)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) ht
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, matrixE, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination (p:ℝ)*h
    | some i =>
      change slope ((p:ZMod q)*(a:ZMod q) + (i.val:ZMod q)*((p:ZMod q)*(N:ZMod q))) ((b:ZMod q) + (i.val:ZMod q)*(p:ZMod q)) = some j at hi
      have divis : (q:ℤ) ∣ b+i.val*(p:ℤ)-((p:ℤ)*a+i.val*((p:ℤ)*N))*j.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr (slope_some hi)
      obtain ⟨v, hv⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW (a+i.val*(N:ℤ)) v q (1-(N:ℤ)*j.val) (by
        linear_combination hab + (N:ℤ)*hv)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) hv
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination h

theorem commute (_hp : 0 < p) (hq : q.Prime) (hqn : ¬ q ∣ p*N)
    (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)])
    (f : CuspForm (G (p*N)) 2) :
    slashSum q ((f : ℍ → ℂ) ∣[(2 : ℤ)] W) = (slashSum q f) ∣[(2 : ℤ)] W := by
  obtain ⟨e, he, h⟩ := permute hq hqn a b hab W hW
  symm
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hBW⟩ := h i
  rw [← SlashAction.slash_mul, hBW, SlashAction.slash_mul, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

end HasseWeilCommute
end
end Block4

section Block5
/-
# Trace to a level with one prime removed
Writing pA−NB=1, the p+1 representatives are the p translations used by U
and W with rows (pA,B), (pN,p). Right multiplication by Γ₀(N)
permutes this family modulo left multiplication by Γ₀(pN).
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace PrimeTrace

variable {p N : ℕ} [NeZero p]

section Slopes
variable [Fact p.Prime]

private def slope (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod p) (hd : a*d-b*c=1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)) := by
  have neq (i : Fin p) : slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) ≠ slope c d := by
    intro h
    have h' := cross h
    have : (1 : ZMod p) = 0 := by linear_combination h' - hd
    exact one_ne_zero this
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) = slope (a + (j.val : ZMod p)*c) (b + (j.val : ZMod p)*d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

variable {A B : ℤ}

def Wq (h : (p:ℤ)*A - N*B = 1) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p:ℚ)*A, B; (p:ℚ)*N, p] (by
    have h' : (p:ℚ)*A - N*B = 1 := by exact_mod_cast h
    have hp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [show Matrix.det !![(p:ℚ)*A, B; (p:ℚ)*N, p] = (p:ℚ) by
      simp [Matrix.det_fin_two]
      linear_combination (p:ℚ)*h']
    exact hp)

def W (h : (p:ℤ)*A - N*B = 1) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Wq h)

lemma matW (h : (p:ℤ)*A - N*B = 1) :
    (W h).val = !![(p:ℝ)*A, B; (p:ℝ)*N, p] := by
  ext a b
  rw [W, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p:ℚ)*A, B; (p:ℚ)*N, p] a b) = _
  fin_cases a <;> fin_cases b <;> simp

def rep (h : (p:ℤ)*A - N*B = 1) : Option (Fin p) → GL (Fin 2) ℝ
  | none => W h
  | some j => D j

private lemma cast (C : SL(2, ℤ)) (u v : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl

private lemma factor [Fact p.Prime] (h : (p:ℤ)*A - N*B = 1)
    (x y z w : ℤ) (hz : (z : ZMod N) = 0) (hd : x*w - y*z = 1)
    (X : GL (Fin 2) ℝ)
    (hX : X.val = !![(x:ℝ), y; (p:ℝ)*z, (p:ℝ)*w])
    (j : Option (Fin p)) (hj : slope (x:ZMod p) y = j) :
    ∃ C ∈ G (p*N), X = C * rep h j := by
  cases j with
  | none =>
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (slope_none hj)
    subst x
    let C : SL(2, ℤ) := ⟨!![(p:ℤ)*t-N*y, A*y-B*t; (p:ℤ)*(z-N*w), (p:ℤ)*A*w-B*z], by
      simp [Matrix.det_fin_two]
      linear_combination hd + ((p:ℤ)*t*w-y*z)*h⟩
    have hC : C ∈ Gamma0 (p*N) := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      change ((↑(p*N):ℤ) ∣ (p:ℤ)*(z-N*w))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_left _ (dvd_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hz)
        (dvd_mul_right _ _))
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    have h' : (p:ℝ)*A - N*B = 1 := by exact_mod_cast h
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, hX, rep, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [C]
    · linear_combination -(p:ℝ)*t*h'
    · linear_combination -(y:ℝ)*h'
    · linear_combination -(p:ℝ)*z*h'
    · linear_combination -(p:ℝ)*w*h'
  | some j =>
    have divis : (p:ℤ) ∣ y - x*j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using sub_eq_zero.mpr (slope_some hj)
    obtain ⟨t, ht⟩ := divis
    let C : SL(2, ℤ) := ⟨!![x,t; (p:ℤ)*z,w-z*j.val], by
      simp [Matrix.det_fin_two]
      linear_combination hd + z*ht⟩
    have hC : C ∈ Gamma0 (p*N) := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      change ((↑(p*N):ℤ) ∣ (p:ℤ)*z)
      rw [Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hz)
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    have ht' : (y:ℝ) - x*j.val = (p:ℝ)*t := by exact_mod_cast ht
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, hX, rep, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [C] <;> first | ring1 | linear_combination ht'


private lemma slope_mul [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) (x y : ZMod p) :
    slope (k*x) (k*y) = slope x y := by
  simp only [slope, mul_eq_zero, hk, false_or, mul_div_mul_left _ _ hk]

private lemma perm (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1)
    (T : SL(2, ℤ)) (hT : T ∈ Gamma0 N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ C ∈ G (p*N), rep h i * Matrix.SpecialLinearGroup.mapGL ℝ T = C * rep h (e i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : ℤ := T 0 0
  let b : ℤ := T 0 1
  let c : ℤ := T 1 0
  let d : ℤ := T 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using T.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hT
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) (a:ZMod p) (b:ZMod p) (c:ZMod p) (d:ZMod p) detp), ?_⟩
  intro i
  cases i with
  | none =>
    apply factor h ((p:ℤ)*A*a+B*c) ((p:ℤ)*A*b+B*d) (N*a+c) (N*b+d)
    · simp [hc]
    · linear_combination hd + (a*d-b*c)*h
    · ext r s
      simp only [GeneralLinearGroup.coe_mul, rep, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [a,b,c,d] <;> ring
    · have hB : (B:ZMod p) ≠ 0 := by
        intro hB
        have eq := congrArg (fun z : ℤ => (z : ZMod p)) h
        simp [hB] at eq
      simp [e,slope_mul hB]
  | some i =>
    apply factor h (a+i.val*c) (b+i.val*d) c d hc
    · linear_combination hd
    · ext r s
      simp only [GeneralLinearGroup.coe_mul, rep, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [a,b,c,d]
    · simp [e]

private lemma invariant (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1)
    (f : CuspForm (G (p*N)) 2) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f) ∣[(2:ℤ)] γ =
      ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f := by
  have total : ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f =
      ∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[(2:ℤ)] rep h i := by
    rw [Fintype.sum_option]
    rfl
  obtain ⟨T,hT,rfl⟩ := hγ
  obtain ⟨e,he,hc⟩ := perm hp h T hT
  rw [total,SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨C,hC,eq⟩ := hc i
  rw [← SlashAction.slash_mul, eq, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f C hC]

theorem trace (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1) [NeZero N]
    (f : CuspForm (G (p*N)) 2) :
    ∃ g : CuspForm (G N) 2, (g : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f := by
  let g : CuspForm (G N) 2 := {
    toFun := ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f
    slash_action_eq' := invariant hp h f
    holo' := ((CuspFormClass.holo f).slash 2 (W h)).add
      (CuspFormClass.holo (up f (dvd_mul_right p N)))
    zero_at_cusps' := by
      intro c hc
      have hc' : IsCusp c (G (p*N)) := by
        rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      refine OnePoint.IsZeroAt.add ?_ (HasseWeilUp.zero f hc')
      apply OnePoint.IsZeroAt.smul_iff.mp
      apply CuspFormClass.zero_at_cusps
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
      obtain ⟨x,rfl⟩ := hc
      exact ⟨Wq h • x, OnePoint.map_smul (Rat.castHom ℝ) (Wq h) x⟩ }
  exact ⟨g,rfl⟩

end PrimeTrace
end
end Block5

section Block6
/-
# Eigenvalues at unramified primes survive the prime trace

In weight two, the trace from pN to N is W + U. It is enough to use
the scalar U action on the given form and the slash commutation of
W and T. The W-translate need not be bundled separately.
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane HasseWeilUp HasseHecke GoodCosets
noncomputable section
namespace TraceHecke

variable {p q N M : ℕ} [NeZero p] [NeZero N] [NeZero M] [NeZero q]

abbrev a (f : CuspForm (G M) 2) (n : ℕ) := (qExpansion 1 f).coeff n

def eig (g : CuspForm (G M) 2) : Prop :=
  ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
    a g (q*n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a g (n/q) else 0) = a g q * a g n

lemma func_eq (f g : CuspForm (G M) 2) (c : ℂ)
    (h : ∀ n, 0 < n → a f n = c * a g n) :
    (f : ℍ → ℂ) = c • (g : ℍ → ℂ) := by
  have per : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have eq : qExpansion 1 f = qExpansion 1 (c • (g : ℍ → ℂ)) := by
    rw [ModularForm.qExpansion_smul one_pos per c g]
    ext n
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    rcases n with _ | n
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos per,
        CuspFormClass.qExpansion_coeff_zero g one_pos per, mul_zero]
    · exact h _ (Nat.succ_pos _)
  funext z
  have s := ModularForm.hasSum_qExpansion f one_pos per z
  rw [eq] at s
  exact s.unique (ModularForm.hasSum_qExpansion (c • g) one_pos per z)

lemma eigenU (hp : p.Prime) (g : CuspForm (G (p*N)) 2) (hg : eig g) :
    U p g = a g p • (g : ℍ → ℂ) := by
  change (up g (dvd_mul_right p N) : ℍ → ℂ) = _
  apply func_eq
  intro n hn
  unfold a
  rw [HasseWeilUp.coeff]
  simpa [a] using hg p hp n hn

lemma eigenT (hq : q.Prime) (hqM : ¬ q ∣ M) (g : CuspForm (G M) 2) (hg : eig g) :
    slashSum q g = a g q • (g : ℍ → ℂ) := by
  rw [← action]
  change (hecke g hq hqM : ℍ → ℂ) = _
  apply func_eq
  intro n hn
  unfold a
  rw [HasseHecke.coeff]
  simpa only [a, if_neg hqM] using hg q hq n hn

lemma coeffT (hq : q.Prime) (hqM : ¬ q ∣ M) (g : CuspForm (G M) 2) (c : ℂ)
    (hg : slashSum q g = c • (g : ℍ → ℂ)) (n : ℕ) :
    a g (q*n) + (if q ∣ n then (q:ℂ)*a g (n/q) else 0) = c * a g n := by
  have per : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have eq : (hecke g hq hqM : ℍ → ℂ) = c • (g : ℍ → ℂ) := (action q g).trans hg
  unfold a
  rw [← HasseHecke.coeff g hq hqM, eq, ModularForm.qExpansion_smul one_pos per c g,
    PowerSeries.coeff_smul, smul_eq_mul]

private lemma linear (q : ℕ) [NeZero q] (f g : ℍ → ℂ) (c : ℂ) :
    slashSum q (f + c • g) = slashSum q f + c • slashSum q g := by
  have pos (i : Option (Fin q)) : 0 < (Dext i).det.val := by
    cases i with
    | some j => rw [Dext, detD]; exact_mod_cast NeZero.pos q
    | none =>
      change 0 < (E q).val.det
      simp [matrixE, Matrix.det_fin_two, NeZero.pos q]
  unfold slashSum
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [SlashAction.add_slash, ModularForm.smul_slash]
  have hi : 0 < (Dext i).val.det := pos i
  simp [σ, hi]

theorem traceEigen (hp : p.Prime) (A B : ℤ) (hab : (p:ℤ)*A - N*B = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*A,B; (p:ℝ)*N, (p:ℝ)])
    (g : CuspForm (G (p*N)) 2) (hg : eig g) (h : CuspForm (G N) 2)
    (hh : (h : ℍ → ℂ) = ((g : ℍ → ℂ) ∣[(2:ℤ)] W) + U p g) :
    ∀ q : ℕ, q.Prime → ¬ q ∣ (p*N) → ∀ n : ℕ, 0 < n →
      a h (q*n) + (if q ∣ n then (q:ℂ)*a h (n/q) else 0) = a g q * a h n := by
  intro q hq hqn n _
  let : NeZero q := ⟨hq.ne_zero⟩
  have hqn' : ¬ q ∣ N := fun d => hqn (dvd_mul_of_dvd_right d p)
  have hw : 0 < W.val.det := by
    have e : (p:ℝ)*A - N*B = 1 := by exact_mod_cast hab
    have d : W.val.det = (p:ℝ) := by
      rw [hW]
      simp [Matrix.det_fin_two]
      linear_combination (p:ℝ)*e
    rw [d]
    exact_mod_cast hp.pos
  apply coeffT hq hqn' h
  rw [hh, eigenU hp g hg, linear, HasseWeilCommute.commute hp.pos hq hqn A B hab W
    (by simpa using hW) g, eigenT hq hqn g hg, ModularForm.smul_slash, smul_add,
    smul_comm (a g p) (a g q)]
  simp [σ, hw]

end TraceHecke
end
end Block6
section Block9
/- # Atkin–Lehner signs and global Fricke relation -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseAtkin

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

def Exact (M D : ℕ) (W : GL (Fin 2) ℝ) : Prop :=
  W.det.val = D ∧ ∃ a b c d : ℤ,
    W.val = !![(D : ℝ) * a, b; (M : ℝ) * c, (D : ℝ) * d]

lemma exactOne (M : ℕ) : Exact M 1 1 := by
  refine ⟨by simp,1,0,0,1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma exactMul {M D E : ℕ} {A B : GL (Fin 2) ℝ}
    (ha : Exact M D A) (hb : Exact M E B) (hd : D * E ∣ M) :
    Exact M (D * E) (A * B) := by
  obtain ⟨n, rfl⟩ := hd
  obtain ⟨hA,a,b,c,d,h⟩ := ha
  obtain ⟨hB,x,y,z,t,k⟩ := hb
  refine ⟨by simp [hA,hB], a*x + n*b*z, D*a*y + E*b*t, E*c*x + D*d*z, n*c*y + d*t, ?_⟩
  rw [GeneralLinearGroup.coe_mul, h, k]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma scalar_act (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ)
    (S : GL (Fin 2) ℝ) (hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)]) :
    f ∣[(2 : ℤ)] S = f := by
  have detS : S.det.val = (p : ℝ) * p := by
    change S.val.det = _
    rw [hS]
    simp [Matrix.det_fin_two]
  have pos : 0 < S.det.val := by rw [detS]; positivity
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  funext z
  have h : S • z = z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos pos]
    simp [num, denom, hS, pn]
  rw [ModularForm.slash_apply, h]
  simp [σ, hS, denom, detS, abs_of_pos, Nat.cast_pos, hp]
  field_simp

private lemma invSq {p N : ℕ} (hp : 0 < p) (g : CuspForm (G (p*N)) 2)
    (W : GL (Fin 2) ℝ) (a b : ℤ) (hab : (p : ℤ)*a - N*b = 1)
    (hw : W.val = !![(p : ℝ) * a,b; ((p*N : ℕ) : ℝ), (p : ℝ)]) :
    (g : ℍ → ℂ) ∣[(2 : ℤ)] (W * W) = g := by
  let A : SL(2, ℤ) :=
    ⟨!![(p : ℤ)*a^2 + N*b, b*(a+1); (p : ℤ)*N*(a+1), (N : ℤ)*b + p],
      by
        simp [Matrix.det_fin_two]
        have e := congrArg (fun x : ℤ => x^2) hab
        simp only [one_pow] at e
        linear_combination e⟩
  have ha : A ∈ Gamma0 (p*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨a+1,by simp [A]⟩
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (p : ℝ)]
    (by simp [Matrix.det_fin_two, hp.ne'])
  have hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)] := rfl
  have he : W * W = SpecialLinearGroup.mapGL ℝ A * S := by
    apply GeneralLinearGroup.ext
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, hw, hS]
    have cast (i j : Fin 2) : (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G (p*N) := ⟨A, ha, rfl⟩
  rw [he, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _ mem]
  exact scalar_act p hp _ S hS

lemma fricke {M : ℕ} (hM : 0 < M) (g : CuspForm (G M) 2)
    (W : GL (Fin 2) ℝ) (hw : Exact M M W) (c : ℂ)
    (hc : (g : ℍ → ℂ) ∣[(2 : ℤ)] W = c • (g : ℍ → ℂ)) :
    ∀ z : ℍ, g (ofComplex (-1 / ((M : ℂ) * (z : ℂ)))) = ((M : ℂ) * c) * (z : ℂ)^2 * g z := by
  obtain ⟨hdet,a,b,x,d,hw⟩ := hw
  have hn : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hn' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have idet : (M : ℤ)*a*d - b*x = 1 := by
    change W.val.det = _ at hdet
    rw [hw] at hdet
    simp [Matrix.det_fin_two] at hdet
    suffices (M : ℝ)*a*d - (b : ℝ)*x = 1 by exact_mod_cast this
    apply mul_left_cancel₀ hn
    linear_combination hdet
  let A : SL(2, ℤ) := ⟨!![-b, a; -((M : ℤ)*d), x], by
    simp [Matrix.det_fin_two]
    linear_combination idet⟩
  have ha : A ∈ Gamma0 M := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨-d,by simp [A]⟩
  let F : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; (M : ℝ), 0]
    (by simp [Matrix.det_fin_two, hn])
  have hF : F.val = !![(0 : ℝ), -1; (M : ℝ), 0] := rfl
  have hd : F.det.val = (M : ℝ) := by
    change F.val.det = _
    rw [hF]
    simp [Matrix.det_fin_two]
  have eq : W = SpecialLinearGroup.mapGL ℝ A * F := by
    apply GeneralLinearGroup.ext
    rw [GeneralLinearGroup.coe_mul, hw, hF]
    have cast (i j : Fin 2) : (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases i <;> fin_cases j <;> simp [A, mul_comm]
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G M := ⟨A, ha, rfl⟩
  rw [eq, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _ mem] at hc
  intro z
  have pos : 0 < F.det.val := by rw [hd]; positivity
  have h : ((F • z : ℍ) : ℂ) = -1 / ((M : ℂ) * (z : ℂ)) := by
    rw [coe_smul_of_det_pos pos]
    simp [num, denom, hF]
  rw [← h]
  have e := congrFun hc z
  rw [ModularForm.slash_apply] at e
  simp [σ, hF, denom, hd, hM, abs_of_pos] at e
  have hne := z.ne_zero
  field_simp at e
  simpa [mul_assoc,mul_comm,mul_left_comm] using e



lemma involution {p N : ℕ} (hp : 0 < p) (g : CuspForm (G (p*N)) 2)
    (hg : (qExpansion 1 g).coeff 1 = 1)
    (W : GL (Fin 2) ℝ) (a b : ℤ) (hab : (p : ℤ)*a - N*b = 1)
    (hw : W.val = !![(p : ℝ) * a,b; (p : ℝ)*N, (p : ℝ)])
    (ev : (g : ℍ → ℂ) ∣[(2 : ℤ)] W =
      (-(qExpansion 1 g).coeff p) • (g : ℍ → ℂ)) :
    Exact (p*N) p W ∧ (qExpansion 1 g).coeff p ^ 2 = 1 := by
  have det : W.det.val = p := by
    have e : (p : ℝ) * a - N*b = 1 := by exact_mod_cast hab
    change W.val.det = _
    rw [hw]
    simp [Matrix.det_fin_two]
    linear_combination (p : ℝ) * e
  have hs := invSq hp g W a b hab (by simpa using hw)
  have pos : 0 < W.det.val := by rw [det]; positivity
  refine ⟨⟨det,a,b,1,1,by simpa using hw⟩, ?_⟩
  rw [SlashAction.slash_mul, ev, ModularForm.smul_slash, ev, smul_smul] at hs
  change 0 < W.val.det at pos
  have sig (x : ℂ) : σ W x = x := by simp [σ, pos]
  rw [sig, neg_mul_neg, ← sq] at hs
  have hn : (g : ℍ → ℂ) ≠ 0 := by
    intro hz
    rw [hz] at hg
    have z : (qExpansion 1 (0 : ℍ → ℂ)).coeff 1 = 0 := by
      have h := ModularFormClass.qExpansion_coeff_unique (c := fun _ => (0 : ℂ))
        (f := (0 : CuspForm 𝒮ℒ 2)) (by norm_num : (0 : ℝ) < 1) (by simp)
        (by intro z; simp) 1
      simpa using h.symm
    exact zero_ne_one (z.symm.trans hg)
  exact smul_left_injective ℂ hn (hs.trans (one_smul ℂ (g : ℍ → ℂ)).symm)

end HasseAtkin
end
end Block9

namespace Primitive
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseAtkin

/-- At an exactly dividing prime, the W eigenvalue is the negative
of the U eigenvalue. In particular, the U eigenvalue is a sign. -/
theorem atkin (p N : ℕ) [NeZero p] [NeZero N] (hp : p.Prime)
    (A B : ℤ) (eq : (p:ℤ)*A - N*B = 1)
    (g : Form (p*N)) (hg : Eigen g) (minimal : New g) :
    (coeff g p)^2 = 1 ∧ (g : ℍ → ℂ) ∣[(2:ℤ)] PrimeTrace.W eq =
      (-coeff g p) • (g : ℍ → ℂ) := by
  let W := PrimeTrace.W eq
  obtain ⟨h, hh⟩ := PrimeTrace.trace hp eq g
  have hz : h = 0 := by
    apply lower_vanish (p*N) N (NeZero.pos N) (dvd_mul_left N p)
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos N)) g minimal
    exact TraceHecke.traceEigen hp _ _ eq W (PrimeTrace.matW eq) g hg.2 h hh
  rw [hz, TraceHecke.eigenU hp g hg.2] at hh
  have ev : (g : ℍ → ℂ) ∣[(2:ℤ)] W = (-coeff g p) • (g : ℍ → ℂ) := by
    rw [_root_.neg_smul]
    exact eq_neg_of_add_eq_zero_left (show _ + _ = 0 from hh.symm)
  exact ⟨(involution hp.pos g hg.1 W _ _ eq (PrimeTrace.matW eq) ev).2, ev⟩

/-- Exact bad-prime sign at arbitrary level. -/
theorem exact_sign {M : ℕ} (hM : 0 < M) (g : Form M) (hg : Eigen g) (minimal : New g)
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ M) (hpp : ¬ p^2 ∣ M) :
    (coeff g p)^2 = 1 := by
  obtain ⟨N,rfl⟩ := hpm
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero N := ⟨fun h => by simp [h] at hM⟩
  have cop := hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ N by
      intro h
      apply hpp
      rw [pow_two]
      exact Nat.mul_dvd_mul_left p h)
  have eq : (p : ℤ) * p.gcdA N - N * (-p.gcdB N) = 1 := by
    rw [mul_neg, sub_neg_eq_add, ← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    norm_num
  exact (atkin p N hp _ _ eq g hg minimal).1

end Primitive
end ExactPrimeSign

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro M hM f a eig minimal p hp hpm hpp
  exact ExactPrimeSign.Primitive.exact_sign hM f eig minimal p hp hpm hpp

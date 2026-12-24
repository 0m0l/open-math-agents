import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-!
# Integrality of primitive forms at arbitrary level

First prove strong multiplicity by finite depletion and reflection.
Rationality away from a finite set then descends to all primes via
Galois conjugacy. Integrality follows from the finite period lattice.

## Atkin–Lehner signs at exactly dividing primes

The good and bad Hecke operators preserve cusp forms at arbitrary
positive level. Any weak eigenvector at lower level would give a
normalised simultaneous eigenform there. Vanishing of the trace
then ties the Atkin–Lehner involution to the U eigenvalue. Only the
prime under consideration needs to divide the level exactly.
-/

namespace GeneralLevel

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

/-
# Vanishing at primes whose square divides the level

For p ∣ N the operator Uₚ from level pN lands in level N. The coset
calculation adapts HasseWeilUp.permute from Uniform.lean. Its lower left
entry p c is divisible by pN even though c need only be divisible by N.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace ESAtPrimes

variable {p N : ℕ} [NeZero p]

lemma permuteLower (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G (p * N), D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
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
    have hB : B ∈ Gamma0 (p * N) := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod (p * N)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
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

lemma invariantLower (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permuteLower A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

/-- Uₚ lowers level when p divides the lower level. -/
def lower [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) :
    CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariantLower f hpN
  holo' := (up f (dvd_mul_right p N)).holo'
  zero_at_cusps' := by
    intro c hc
    apply HasseWeilUp.zero f
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma lower_coeff [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (lower f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) :=
  HasseWeilUp.coeff f (dvd_mul_right p N) n

open Primitive

/-- A nonzero Uₚ eigenvalue at p² ∣ level would realise the same
normalised sequence at the proper divisor level/p. -/
theorem vanish_mul (N : ℕ) [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (f : CuspForm (G (p*N)) 2) (h : Eigen f)
    (hnew : New f) : Primitive.coeff f p = 0 := by
  by_contra hz
  let g : CuspForm (G N) 2 := (Primitive.coeff f p)⁻¹ • lower f hpN
  have eq (n : ℕ) (hn : 0 < n) : Primitive.coeff g n = Primitive.coeff f n := by
    have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
    change (qExpansion 1 ((Primitive.coeff f p)⁻¹ • lower f hpN : CuspForm (G N) 2)).coeff n = _
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos period, PowerSeries.coeff_smul,
      lower_coeff, smul_eq_mul]
    have e := h.2 p hp n hn
    rw [if_pos (dvd_mul_right p N), add_zero] at e
    change (Primitive.coeff f p)⁻¹ * Primitive.coeff f (p * n) = _
    rw [e, inv_mul_cancel_left₀ hz]
  apply hnew N (NeZero.pos N) (dvd_mul_left N p)
    (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos N)) g
  · refine ⟨(eq 1 one_pos).trans h.1, ?_⟩
    intro q hq n hn
    have iff : q ∣ p*N ↔ q ∣ N := by
      constructor
      · intro hd
        exact (hq.dvd_mul.mp hd).elim (fun hqp => dvd_trans hqp hpN) id
      · exact fun hd => dvd_mul_of_dvd_right hd p
    have e := h.2 q hq n hn
    simp only [iff] at e
    rw [eq _ (Nat.mul_pos hq.pos hn), eq _ hq.pos, eq _ hn]
    by_cases hd : q ∣ n
    · rw [eq _ (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos)]
      exact e
    · simpa only [if_neg hd] using e
  · exact fun q hq _ => eq q hq.pos

theorem vanish (N : ℕ) (hN : 0 < N) (f : CuspForm (G N) 2)
    (h : Eigen f) (hnew : New f)
    (q : ℕ) (hq : q.Prime) (hsq : q^2 ∣ N) : Primitive.coeff f q = 0 := by
  obtain ⟨M, hM⟩ := hsq
  rw [pow_two, mul_assoc] at hM
  subst N
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (q * M) := ⟨fun z => by simp [z] at hN⟩
  exact vanish_mul (q * M) hq (dvd_mul_right q M) f h hnew

end ESAtPrimes
end

/- A level drop for a vector which need only be an eigenvector away from N. -/

namespace ESAtPrimes
open Primitive UpperHalfPlane

theorem weak_vanish {N : ℕ} (hN : 0 < N) (f : Form N) (hn : New f)
    (g : Form N)
    (eig : ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ n : ℕ, 0 < n →
      coeff g (q*n) + (if q ∣ n then (q : ℂ) * coeff g (n/q) else 0) =
        coeff f q * coeff g n)
    (p : ℕ) (hp : p.Prime) (hpp : p^2 ∣ N) (n : ℕ) :
    coeff g (p*n) = 0 := by
  obtain ⟨M, hM⟩ := hpp
  rw [pow_two, mul_assoc] at hM
  subst N
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p * M) := ⟨fun z => by simp [z] at hN⟩
  let u := lower g (dvd_mul_right p M)
  have hu (i : ℕ) : coeff u i = coeff g (p * i) := lower_coeff g (dvd_mul_right p M) i
  have drop : u = 0 := by
    apply lower_vanish _ _ (NeZero.pos (p*M)) (dvd_mul_left (p*M) p)
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos (p*M))) f hn u
    intro q hq good i hi
    have hqp : ¬ q ∣ p := fun a => good (dvd_mul_of_dvd_left a _)
    have e := eig q hq good (p*i) (Nat.mul_pos hp.pos hi)
    rw [hu, hu, hu, mul_left_comm p q i]
    by_cases hd : q ∣ i
    · rw [if_pos (dvd_mul_of_dvd_right hd p), Nat.mul_div_assoc p hd] at e
      rwa [if_pos hd]
    · rw [if_neg (fun h => hd ((hq.dvd_mul.mp h).resolve_left hqp))] at e
      rwa [if_neg hd]
  rw [← hu, drop]
  change (UpperHalfPlane.qExpansion 1 (0 : Form (p*M))).coeff n = 0
  simp [UpperHalfPlane.qExpansion_zero]

end ESAtPrimes


/-
# Fricke symmetry at all positive levels

At the primes exactly dividing the level use the prime Atkin–Lehner
involution and a vanishing trace. At repeated primes use the fact that
the U image already has lower level. Neither argument assumes the full
level is squarefree.
-/

namespace Primitive
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
open HasseWeilUp HasseHecke
noncomputable section

variable {M p N : ℕ} [NeZero M]

def fq (M : ℕ) [NeZero M] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ), -1; M, 0]
    (by simp [Matrix.det_fin_two, NeZero.ne M])

def fm (M : ℕ) [NeZero M] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (fq M)

lemma matF (M : ℕ) [NeZero M] : (fm M).val = !![(0:ℝ), -1; M, 0] := by
  ext a b
  rw [fm, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(0 : ℚ), -1; M, 0] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detF (M : ℕ) [NeZero M] : (fm M).val.det = M := by
  rw [matF]
  simp [Matrix.det_fin_two]

private lemma mapCast (A : SL(2, ℤ)) (i j : Fin 2) :
    (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl

def flip (f : Form M) : Form M where
  toFun := (f : ℍ → ℂ) ∣[(2:ℤ)] fm M
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    let a := A 0 0
    let b := A 0 1
    let c := A 1 0
    let d := A 1 1
    have hdet : a*d-b*c = 1 := by simpa only [Matrix.det_fin_two] using A.det_coe
    obtain ⟨k,hk⟩ : (M:ℤ) ∣ c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c M).mp (Gamma0_mem.mp hA)
    let B : SL(2,ℤ) := ⟨!![d,-k; -(M:ℤ)*b,a], by
      simp [Matrix.det_fin_two]
      rw [hk] at hdet
      linear_combination hdet⟩
    have hB : SpecialLinearGroup.mapGL ℝ B ∈ G M := by
      refine ⟨B,Gamma0_mem.mpr ?_,rfl⟩
      simp [B]
    have eq : fm M * SpecialLinearGroup.mapGL ℝ A = SpecialLinearGroup.mapGL ℝ B * fm M := by
      have h := congrArg (fun z : ℤ => (z:ℝ)) hk
      unfold c at h
      push_cast at h
      apply GeneralLinearGroup.ext
      intro i j
      simp only [GeneralLinearGroup.coe_mul, matF, Matrix.mul_apply, Fin.sum_univ_two, mapCast]
      fin_cases i <;> fin_cases j <;> simp [B,a,b,d,h] <;> ring
    rw [← SlashAction.slash_mul, eq, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ hB]
  holo' := (CuspFormClass.holo f).slash 2 (fm M)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x,rfl⟩ := hc
    exact ⟨fq M • x, OnePoint.map_smul (Rat.castHom ℝ) (fq M) x⟩

private lemma sameW (f : Form M) (W : GL (Fin 2) ℝ)
    (hW : W.val = !![(0:ℝ),-1;M,M]) :
    (f : ℍ → ℂ) ∣[(2:ℤ)] W = flip f := by
  let A : SL(2,ℤ) := ⟨!![1,0; -(M:ℤ),1], by simp [Matrix.det_fin_two]⟩
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G M := by
    refine ⟨A,Gamma0_mem.mpr ?_,rfl⟩
    simp [A]
  have eq : W = SpecialLinearGroup.mapGL ℝ A * fm M := by
    apply GeneralLinearGroup.ext
    intro i j
    simp only [hW, GeneralLinearGroup.coe_mul, matF, Matrix.mul_apply, Fin.sum_univ_two, mapCast]
    fin_cases i <;> fin_cases j <;> simp [A]
  rw [eq, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _ mem]
  rfl

lemma flip_good (f : Form M) (he : Eigen f)
    (q : ℕ) (hq : q.Prime) (hn : ¬ q ∣ M) (n : ℕ) (_ : 0 < n) :
    coeff (flip f) (q*n) + (if q ∣ n then (q:ℂ)*coeff (flip f) (n/q) else 0) =
      coeff f q * coeff (flip f) n := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hab : (M:ℤ)*0 - (↑(1:ℕ):ℤ)*(-1) = 1 := by simp
  let W := PrimeTrace.W hab
  have hw : W.val = !![(0:ℝ),-1;M,M] := by simpa using PrimeTrace.matW hab
  have e := HasseWeilCommute.commute (p := M) (N := 1) (NeZero.pos M) hq
    (by simpa using hn) 0 (-1) hab W (by simpa using hw)
  rw [Nat.mul_one] at e
  have ew := e f
  have hdet : 0 < W.val.det := by rw [hw]; simp [Matrix.det_fin_two, NeZero.pos M]
  rw [sameW f W hw, TraceHecke.eigenT hq hn f he.2, ModularForm.smul_slash,
    sameW f W hw] at ew
  apply TraceHecke.coeffT hq hn (flip f)
  simpa [σ,hdet,TraceHecke.a,coeff] using ew


/-- Commutation with the prime involution. The explicit left factor has
determinant equal to the square of the Bézout identity. -/
private lemma swap [NeZero p] [NeZero N] (A B : ℤ)
    (eq : (p:ℤ)*A - N*B = 1) (f : Form (p*N)) :
    ((flip f : ℍ → ℂ) ∣[(2:ℤ)] PrimeTrace.W eq) =
      ((f : ℍ → ℂ) ∣[(2:ℤ)] PrimeTrace.W eq) ∣[(2:ℤ)] fm (p*N) := by
  let C : SL(2,ℤ) := ⟨!![(N:ℤ)+p,-A-B; -(p:ℤ)*N*(A+B),(p:ℤ)*A^2 + N*B^2], by
    simp [Matrix.det_fin_two]
    have he := congrArg (fun x : ℤ => x^2) eq
    simp only [one_pow] at he
    linear_combination he⟩
  have mem : SpecialLinearGroup.mapGL ℝ C ∈ G (p*N) := by
    refine ⟨C,Gamma0_mem.mpr ?_,rfl⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨-(A+B),by simp [C]; ring⟩
  have e : fm (p*N) * PrimeTrace.W eq =
      SpecialLinearGroup.mapGL ℝ C * (PrimeTrace.W eq * fm (p*N)) := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) eq
    push_cast at h
    apply GeneralLinearGroup.ext
    intro i j
    simp only [GeneralLinearGroup.coe_mul, PrimeTrace.matW, matF, Matrix.mul_apply,
      Fin.sum_univ_two, mapCast]
    fin_cases i <;> fin_cases j <;> simp [C]
    · linear_combination (p:ℝ)*N*h
    · linear_combination (p:ℝ)*h
    · linear_combination -(p:ℝ)^2*N*A*h
    · linear_combination -(p:ℝ)*N*B*h
  change ((f : ℍ → ℂ) ∣[(2:ℤ)] fm (p*N)) ∣[(2:ℤ)] _ = _
  rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ mem, SlashAction.slash_mul]

private lemma trace_coeff [NeZero p] [NeZero N] (u : Form (p*N)) (h : Form N) (c : ℂ)
    (HH : (h : ℍ → ℂ) = (-c) • (u : ℍ → ℂ) + U p u) (n : ℕ) :
    coeff h n = -c * coeff u n + coeff u (p*n) := by
  have per : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  unfold coeff
  rw [HH]
  change (qExpansion 1 (⇑((-c) • u : Form (p*N)) +
    ⇑(up u (dvd_mul_right p N)))).coeff n = _
  rw [ModularForm.qExpansion_add one_pos per ((-c) • u : Form (p*N))
    (up u (dvd_mul_right p N)), map_add, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos per, PowerSeries.coeff_smul, smul_eq_mul,
    HasseWeilUp.coeff]

lemma flip_exact [NeZero p] [NeZero N] (hp : p.Prime) (hpn : ¬ p ∣ N)
    (f : Form (p*N)) (he : Eigen f) (hn : New f) (n : ℕ) :
    coeff (flip f) (p*n) = coeff f p * coeff (flip f) n := by
  have cop := hp.coprime_iff_not_dvd.mpr hpn
  have eq : (p : ℤ) * p.gcdA N - N * (-p.gcdB N) = 1 := by
    rw [mul_neg, sub_neg_eq_add, ← Nat.gcd_eq_gcd_ab, cop.gcd_eq_one]
    norm_num
  obtain ⟨h,hh⟩ := PrimeTrace.trace hp eq (flip f)
  have pos : 0 < (fm (p*N)).val.det := by rw [detF]; exact_mod_cast NeZero.pos (p*N)
  have hs (x : ℂ) : σ (fm (p*N)) x = x := by simp [σ,pos]
  rw [swap _ _ eq, (atkin p N hp _ _ eq f he hn).2, ModularForm.smul_slash, hs] at hh
  have cc := trace_coeff (flip f) h (coeff f p) hh
  have hz : h = 0 := by
    apply lower_vanish _ _ (NeZero.pos N) (dvd_mul_left N p)
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos N)) f hn
    intro q hq good i hi
    have hqp : ¬ q ∣ p := fun a => good (dvd_mul_of_dvd_left a _)
    have e := flip_good f he q hq good i hi
    have ep := flip_good f he q hq good (p*i) (Nat.mul_pos hp.pos hi)
    rw [cc, cc, cc, mul_left_comm p q i]
    by_cases hd : q ∣ i
    · rw [if_pos (dvd_mul_of_dvd_right hd p), Nat.mul_div_assoc p hd] at ep
      rw [if_pos hd] at e ⊢
      linear_combination -(coeff f p)*e + ep
    · rw [if_neg (fun h => hd ((hq.dvd_mul.mp h).resolve_left hqp))] at ep
      rw [if_neg hd] at e ⊢
      linear_combination -(coeff f p)*e + ep
  have h0 : coeff h n = 0 := by simp [hz, coeff, UpperHalfPlane.qExpansion_zero]
  linear_combination h0 - cc n


lemma flip_eig (f : Form M) (he : Eigen f) (hn : New f)
    (p : ℕ) (hp : p.Prime) (n : ℕ) (h : 0 < n) :
    coeff (flip f) (p*n) +
      (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * coeff (flip f) (n/p) else 0) =
      coeff f p * coeff (flip f) n := by
  by_cases hd : p ∣ M
  · rw [if_pos hd,add_zero]
    by_cases hs : p^2 ∣ M
    · rw [ESAtPrimes.vanish M (NeZero.pos M) f he hn p hp hs, zero_mul]
      exact ESAtPrimes.weak_vanish (NeZero.pos M) f hn (flip f) (flip_good f he) p hp hs n
    obtain ⟨N,rfl⟩ := hd
    let : NeZero p := ⟨hp.ne_zero⟩
    have hM := NeZero.pos (p*N)
    let : NeZero N := ⟨fun e => by simp [e] at hM⟩
    have hpn : ¬ p ∣ N := fun e => hs (by rw [pow_two]; exact Nat.mul_dvd_mul_left p e)
    exact flip_exact hp hpn f he hn n
  · rw [if_neg hd]
    exact flip_good f he p hp hd n h

private lemma flip_coeff (f : Form M) (he : Eigen f) (hn : New f)
    (n : ℕ) (h : 0 < n) :
    coeff (flip f) n = coeff (flip f) 1 * coeff f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1, he.1, mul_one]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    let m := n / p
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd h hd) hp.pos
    have lt : m < n := Nat.div_lt_self h hp.one_lt
    have e := flip_eig f he hn p hp m hm
    have b := he.2 p hp m hm
    have eq : p*m = n := Nat.mul_div_cancel' hd
    rw [eq, ih m lt hm] at e
    rw [eq] at b
    by_cases d : p ∣ M
    · rw [if_pos d] at e b
      linear_combination e - coeff (flip f) 1 * b
    rw [if_neg d] at e b
    by_cases k : p ∣ m
    · rw [if_pos k, ih (m / p) (lt_trans (Nat.div_lt_self hm hp.one_lt) lt)
        (Nat.div_pos (Nat.le_of_dvd hm k) hp.pos)] at e
      rw [if_pos k] at b
      linear_combination e - coeff (flip f) 1 * b
    · rw [if_neg k] at e b
      linear_combination e - coeff (flip f) 1 * b

theorem fricke_eigen (f : Form M) (he : Eigen f) (hn : New f) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ, f (ofComplex (-1 / ((M : ℂ) * (z : ℂ)))) =
      c * (z : ℂ)^2 * f z := by
  let c := coeff (flip f) 1
  have eig : (f : ℍ → ℂ) ∣[(2:ℤ)] fm M = c • (f : ℍ → ℂ) :=
    TraceHecke.func_eq (flip f) f c (flip_coeff f he hn)
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at eig
    have hf : (f : ℍ → ℂ) = 0 := by
      have eq := congrArg (fun g : ℍ → ℂ => g ∣[(2:ℤ)] (fm M)⁻¹) eig
      simpa [← SlashAction.slash_mul] using eq
    have h1 := he.1
    unfold coeff at h1
    rw [hf, UpperHalfPlane.qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  have exactF : HasseAtkin.Exact M M (fm M) := by
    refine ⟨detF M, 0, -1, 1, 0, ?_⟩
    simp [matF]
  exact ⟨M*c, mul_ne_zero (by exact_mod_cast NeZero.ne M) hc,
    HasseAtkin.fricke (NeZero.pos M) f (fm M) exactF c eig⟩

end
end Primitive


/-
# Strong multiplicity one at general level for primitive forms

Omit the square-dividing primes from the exceptional set before applying
the reflection argument. The eigenvalues at these primes already vanish.
This adapts the finite depletion proof in Combined.lean.
-/
namespace Primitive
open scoped ModularForm MatrixGroups
open UpperHalfPlane Function.Periodic
open scoped Classical
noncomputable section

private def Rep (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => a n * qParam 1 z ^ n) (f z)

private def shift (d : ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun n => if d ∣ n then a (n/d) else 0

private lemma repShift {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Rep a f)
    (d : ℕ) (hd : 0 < d) : Rep (shift d a) (fun z => f (d*z)) := by
  intro z
  have hi : Function.Injective (fun m : ℕ => d*m) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  apply (hi.hasSum_iff (by
    intro m hm
    have hv : ¬ d ∣ m := fun ⟨k, hk⟩ => hm ⟨k,hk.symm⟩
    simp [shift, hv])).mp
  let w : ℍ := ⟨d * (z : ℂ), by simp [Complex.mul_im]; exact mul_pos (by positivity) z.im_pos⟩
  have hw : qParam 1 w = qParam 1 z ^ d := by
    change qParam 1 ((d : ℂ) * z) = _
    simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  have e := h w
  rw [hw] at e
  simpa only [Function.comp_def, shift, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hd,
    pow_mul] using e

private lemma repSub {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (k : Rep b g) :
    Rep (fun n => a n - b n) (fun z => f z - g z) := by
  intro z
  simpa only [sub_mul] using (h z).sub (k z)

private lemma repAdd {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (k : Rep b g) :
    Rep (fun n => a n + b n) (fun z => f z + g z) := by
  intro z
  simpa only [add_mul] using (h z).add (k z)

private lemma repScale (c : ℂ) {a : ℕ → ℂ} {f : ℂ → ℂ} (h : Rep a f) :
    Rep (fun n => c * a n) (fun z => c * f z) := by
  intro z
  simpa only [mul_assoc] using (h z).mul_left c

private lemma repUnique {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (k : Rep b g)
    (eq : ∀ z : ℍ, f z = g z) : a = b := by
  funext n
  apply sub_eq_zero.mp
  have j : ∀ z : ℍ, HasSum (fun m => (a m - b m) • qParam 1 z ^ m)
      ((0 : CuspForm 𝒮ℒ 2) z) := by
    intro z
    simpa [eq z, smul_eq_mul] using repSub h k z
  have e := ModularFormClass.qExpansion_coeff_unique (c := fun m => a m - b m)
    (f := (0 : CuspForm 𝒮ℒ 2)) (by norm_num : (0 : ℝ) < 1) (by simp) j n
  have d := ModularFormClass.qExpansion_coeff_unique (c := fun _ => (0 : ℂ))
    (f := (0 : CuspForm 𝒮ℒ 2)) (by norm_num : (0 : ℝ) < 1) (by simp)
    (by intro z; simp) n
  exact e.trans d.symm

private def cut (S : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :=
  if ∀ q ∈ S, ¬ q ∣ n then a n else 0

@[simp] private lemma cut_empty (a : ℕ → ℂ) : cut ∅ a = a := by
  funext n
  simp [cut]

private lemma cutmul (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hnot : p ∉ S) (n : ℕ) :
    (∀ q ∈ S, ¬ q ∣ p*n) ↔ (∀ q ∈ S, ¬ q ∣ n) := by
  constructor
  · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd _)
  · intro h q hq hd
    rcases (pr q hq).dvd_mul.mp hd with hd | hd
    · exact hnot ((Nat.prime_dvd_prime_iff_eq (pr q hq) hp).mp hd ▸ hq)
    · exact h q hq hd

private def eig (M : ℕ) (a : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
    a (p * n) + (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * a (n / p) else 0) =
      a p * a n

private lemma cutInsert {M : ℕ} {a : ℕ → ℂ} (ha : eig M a) (h0 : a 0 = 0)
    (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q)
    (p : ℕ) (hp : Nat.Prime p) (hnot : p ∉ S) :
    cut (insert p S) a = fun n =>
      cut S a n - a p * shift p (cut S a) n +
      (if p ∣ M then 0 else (p : ℂ) * shift (p*p) (cut S a) n) := by
  funext n
  by_cases hd : p ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have e := cutmul S pr p hp hnot
    have he : p*p ∣ p*k ↔ p ∣ k := Nat.mul_dvd_mul_iff_left hp.pos
    simp only [cut, Finset.forall_mem_insert, dvd_mul_right, not_true, false_and, if_false,
      shift, if_true, Nat.mul_div_cancel_left _ hp.pos, he, e k]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [h0]
    have r := ha p hp k hk
    by_cases h : p ∣ k
    · obtain ⟨l,rfl⟩ := h
      simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp.pos,
        ← Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos), e l] at r ⊢
      split_ifs at r ⊢ <;> first | ring1 | linear_combination -r
    · simp only [h, if_false] at r ⊢
      split_ifs at r ⊢ <;> first | ring1 | linear_combination -r
  · have hh : ¬ p * p ∣ n := fun h => hd (dvd_of_mul_right_dvd h)
    simp [cut, shift, hd, hh]

private lemma awayEq {M : ℕ} {a b : ℕ → ℂ} (ha : eig M a) (hb : eig M b)
    (zero : a 0 = b 0) (one : a 1 = b 1) (S : Finset ℕ)
    (eq : ∀ q : ℕ, q.Prime → q ∉ S → a q = b q) :
    cut S a = cut S b := by
  have same : ∀ n : ℕ, (∀ q ∈ S, ¬ q ∣ n) → a n = b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · exact h0.symm ▸ zero
      by_cases h1 : n = 1
      · exact h1.symm ▸ one
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      have hm := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) hp.pos
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp.one_lt
      have sub (m : ℕ) (h : m ∣ n) (hlt : m < n) := ih m hlt
        (fun q hq H => hn q hq (dvd_trans H h))
      have u := ha p hp _ hm
      have v := hb p hp _ hm
      rw [Nat.mul_div_cancel' hd, eq _ hp (fun h => hn p h hd),
        sub _ (Nat.div_dvd_of_dvd hd) hlt] at u
      rw [Nat.mul_div_cancel' hd] at v
      by_cases hk : p ∣ n / p
      · rw [sub _ (dvd_trans (Nat.div_dvd_of_dvd hk) (Nat.div_dvd_of_dvd hd))
          (lt_of_le_of_lt (Nat.div_le_self _ p) hlt)] at u
        exact add_right_cancel (u.trans v.symm)
      · simp [hk] at u v
        exact u.trans v.symm
  funext n
  unfold cut
  split
  · exact same _ ‹_›
  · rfl

private def len (M : ℕ) (S : Finset ℕ) := ∏ p ∈ S, if p ∣ M then p else p*p
private def rev (M d : ℕ) (z : ℂ) : ℂ := -1 / ((M : ℂ) * d * z)

private def code (M : ℕ) (S : Finset ℕ) (q : ℕ) : ℂ :=
  if q ∈ S then (if q ∣ M then 1 - (q : ℂ)^2 else 1 - q) else 1

private def good (M : ℕ) (S : Finset ℕ) (a r : ℕ → ℂ) :=
  r 1 ≠ 0 ∧ ∀ q : ℕ, q.Prime → r q = code M S q * a q * r 1

private lemma badStep {M : ℕ} {S : Finset ℕ} {a r : ℕ → ℂ} (g : good M S a r)
    (p : ℕ) (hp : p.Prime) (hM : p ∣ M) (hs : p ∉ S) (sign : a p ^ 2 = 1) :
    good M (insert p S) a (fun n => (p : ℂ)^2 * shift p r n - a p * r n) := by
  have hn : ¬ p ∣ 1 := hp.not_dvd_one
  have hne : a p ≠ 0 := fun hz => by simp [hz] at sign
  refine ⟨by simpa [shift, hn] using mul_ne_zero hne g.1, ?_⟩
  intro q hq
  by_cases e : q = p
  · subst q
    simp only [shift, dvd_refl, if_true, Nat.div_self hp.pos, hn, if_false, g.2 p hp, code,
      Finset.mem_insert_self, hs, hM]
    linear_combination -(p : ℂ)^2 * r 1 * sign
  · have h : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp (Ne.symm e)
    simp only [shift, hn, h, if_false, g.2 q hq, code, Finset.mem_insert, e, false_or]
    ring

private lemma goodStep {M : ℕ} {S : Finset ℕ} {a r : ℕ → ℂ} (g : good M S a r)
    (p : ℕ) (hp : p.Prime) (hM : ¬ p ∣ M) (hs : p ∉ S) :
    good M (insert p S) a (fun n =>
      ((p : ℂ)*p)^2 * shift (p*p) r n - (a p * (p : ℂ)^2) * shift p r n + p * r n) := by
  have hn : ¬ p ∣ 1 := hp.not_dvd_one
  have hn' : ¬ p*p ∣ 1 := fun h => hn (dvd_of_mul_right_dvd h)
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨by simpa [shift, hn, hn'] using mul_ne_zero hne g.1, ?_⟩
  intro q hq
  have hd : ¬ p*p ∣ q := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq hp hq).mp (dvd_of_mul_right_dvd h)
    subst q
    exact hn ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa using h : p*p ∣ p*1))
  by_cases e : q = p
  · subst q
    simp only [shift, hd, dvd_refl, if_true, Nat.div_self hp.pos, hn, hn', if_false,
      g.2 p hp, code, Finset.mem_insert_self, hs, hM]
    ring
  · have h : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp (Ne.symm e)
    simp only [shift, hn, hn', hd, h, if_false, g.2 q hq, code, Finset.mem_insert, e, false_or]
    ring


private def stretch (d : ℕ) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨d * (z : ℂ), by simp [Complex.mul_im]; exact mul_pos (by positivity) z.im_pos⟩

private lemma rev_eq (M d p : ℕ) (z : ℂ) :
    rev M (p*d) z = rev M d (p*z) := by
  simp only [rev, Nat.cast_mul]
  congr 1
  ring

private lemma rev_cancel (M d p : ℕ) (hp : 0 < p) (z : ℂ) :
    (p : ℂ) * rev M (p*d) z = rev M d z := by
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold rev
  rw [Nat.cast_mul, show (M : ℂ) * (p*d) * z = p * ((M : ℂ) * d * z) by ring,
    div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hne]

private lemma deplete {M : ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : Rep a f) (h0 : a 0 = 0) (h1 : a 1 = 1) (ha : eig M a)
    (c : ℂ) (hc : c ≠ 0) (fe : ∀ z : ℍ, f (rev M 1 z) = c * (z : ℂ)^2 * f z)
    (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (sign : ∀ p ∈ S, Nat.Prime p → p ∣ M → a p ^ 2 = 1) :
    ∃ (F G : ℂ → ℂ) (r : ℕ → ℂ), Rep (cut S a) F ∧ Rep r G ∧ good M S a r ∧
      ∀ z : ℍ, F (rev M (len M S) z) = (z : ℂ)^2 * G z := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨f, fun z => c * f z, fun n => c * a n, by simpa using hf, repScale c hf,
      ⟨by simpa [h1] using hc, ?_⟩, ?_⟩
    · intro q _
      simp [code, h1, mul_comm]
    · intro z
      simp only [len, Finset.prod_empty, fe]
      ring
  | @insert p S hs ih =>
    have hp := pr p (Finset.mem_insert_self p S)
    have t : ∀ q ∈ S, Nat.Prime q := fun q h => pr q (Finset.mem_insert_of_mem h)
    obtain ⟨F,G,r,hF,hG,gr,e⟩ := ih t (fun q h => sign q (Finset.mem_insert_of_mem h))
    rw [cutInsert ha h0 S t p hp hs]
    have e1 := fun (z : ℍ) => e (stretch p hp.pos z)
    by_cases hM : p ∣ M
    · simp only [hM, if_true, add_zero]
      refine ⟨_,_,_, repSub hF (repScale (a p) (repShift hF p hp.pos)),
        repSub (repScale ((p : ℂ)^2) (repShift hG p hp.pos)) (repScale (a p) hG),
        badStep gr p hp hM hs (sign p (Finset.mem_insert_self p S) hp hM), ?_⟩
      intro z
      have w := e1 z
      change F (rev M (len M S) (p*(z : ℂ))) = (p*(z : ℂ))^2 * G (p*(z : ℂ)) at w
      rw [← rev_eq] at w
      simp only [len, Finset.prod_insert hs, hM, if_true] at w ⊢
      rw [w, rev_cancel M _ p hp.pos, show F (rev M (∏ q ∈ S, if q ∣ M then q else q*q) z)
        = _ from e z]
      ring
    · simp only [hM, if_false]
      have hpp := Nat.mul_pos hp.pos hp.pos
      refine ⟨_,_,_, repAdd (repSub hF (repScale (a p) (repShift hF p hp.pos)))
          (repScale (p : ℂ) (repShift hF (p*p) hpp)),
        repAdd (repSub (repScale (((p : ℂ)*p)^2) (repShift hG (p*p) hpp))
          (repScale (a p * (p : ℂ)^2) (repShift hG p hp.pos))) (repScale (p : ℂ) hG),
        goodStep gr p hp hM hs, ?_⟩
      intro z
      have w := e1 z
      have v := e (stretch (p*p) hpp z)
      simp only [stretch, ← rev_eq] at w v
      rw [show len M (insert p S) = p*p * len M S from by simp [len, hs, hM]]
      have cancel : (p : ℂ) * rev M (p*p*len M S) z = rev M (p*len M S) z := by
        rw [Nat.mul_assoc, rev_cancel _ _ _ hp.pos]
      rw [v, cancel, w, rev_cancel _ _ _ hpp, e]
      push_cast
      ring

private lemma code_ne (M : ℕ) (S : Finset ℕ) (p : ℕ) (hp : p.Prime) : code M S p ≠ 0 := by
  unfold code
  split
  · split
    · apply sub_ne_zero.mpr
      exact_mod_cast (show (1 : ℕ) ≠ p ^ 2 by have := hp.one_lt; nlinarith)
    · apply sub_ne_zero.mpr
      exact_mod_cast hp.ne_one.symm
  · exact one_ne_zero

private lemma posLen (M : ℕ) (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q) :
    0 < len M S := by
  apply Finset.prod_pos
  intro q hq
  have := (pr q hq).pos
  split <;> positivity

private lemma rev_mem (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (z : ℍ) :
    0 < (rev M d z).im := by
  simp only [rev, Complex.div_im, Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.natCast_im, Complex.natCast_re]
  have hz := z.im_pos
  have hm' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hd'' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd' : 0 < Complex.normSq ((M : ℂ) * d * z) :=
    Complex.normSq_pos.mpr (mul_ne_zero (mul_ne_zero hm' hd'') z.ne_zero)
  simp only [neg_zero, zero_mul, mul_zero, sub_zero, add_zero, neg_one_mul,
    zero_sub, neg_div, neg_neg, zero_div]
  exact div_pos (mul_pos (mul_pos (show (0 : ℝ) < M by exact_mod_cast hM)
    (show (0 : ℝ) < d by exact_mod_cast hd)) hz) hd'

private lemma compare {M : ℕ} (hM : 0 < M) {a b : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf : Rep a f) (hg : Rep b g) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1) (ha : eig M a) (hb : eig M b)
    (fa : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ, f (rev M 1 z) = c * (z : ℂ)^2 * f z)
    (fb : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℍ, g (rev M 1 z) = c * (z : ℂ)^2 * g z)
    (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q) (eq : ∀ q : ℕ, q.Prime → q ∉ S → a q = b q)
    (sa : ∀ p ∈ S, Nat.Prime p → p ∣ M → a p ^ 2 = 1)
    (sb : ∀ p ∈ S, Nat.Prime p → p ∣ M → b p ^ 2 = 1) :
    ∀ z : ℍ, f z = g z := by
  obtain ⟨c,hc,fc⟩ := fa
  obtain ⟨d,hd,fd⟩ := fb
  obtain ⟨F,G,r,hF,hG,gr,e⟩ := deplete hf ha0 ha1 ha c hc fc S pr sa
  obtain ⟨U,V,s,hU,hV,gs,t⟩ := deplete hg hb0 hb1 hb d hd fd S pr sb
  rw [awayEq ha hb (ha0.trans hb0.symm) (ha1.trans hb1.symm) S eq] at hF
  have same : r = s := by
    apply repUnique hG hV
    intro z
    let y : ℍ := ⟨rev M (len M S) z, rev_mem _ _ hM (posLen _ _ pr) z⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 z.ne_zero)
    rw [← e, ← t]
    exact (hF y).unique (hU y)
  subst s
  have atp (q : ℕ) (hq : q.Prime) : a q = b q := by
    apply mul_left_cancel₀ (code_ne M S q hq)
    apply mul_right_cancel₀ gr.1
    exact (gr.2 q hq).symm.trans (gs.2 q hq)
  have all := awayEq ha hb (ha0.trans hb0.symm) (ha1.trans hb1.symm) ∅ (fun q hq _ => atp q hq)
  have ab : a = b := by simpa using all
  subst b
  exact fun z => (hf z).unique (hg z)

theorem multiplicity (M : ℕ) (hM : 0 < M) (f g : Form M)
    (hf : Eigen f) (nf : New f) (hg : Eigen g) (ng : New g)
    (B : ℕ) (hB : 0 < B) (eq : ∀ p : ℕ, p.Prime → ¬ p ∣ B → coeff f p = coeff g p) :
    f = g := by
  let : NeZero M := ⟨hM.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have per : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have rep (h : Form M) : Rep (coeff h) (fun z => h (ofComplex z)) := by
    intro z
    simpa [coeff] using ModularForm.hasSum_qExpansion h one_pos per z
  let S := B.primeFactors.filter (fun q : ℕ => ¬ q^2 ∣ M)
  have prime : ∀ q ∈ S, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have same (q : ℕ) (hq : q.Prime) (hn : q ∉ S) : coeff f q = coeff g q := by
    by_cases sq : q^2 ∣ M
    · rw [ESAtPrimes.vanish M hM f hf nf q hq sq, ESAtPrimes.vanish M hM g hg ng q hq sq]
    exact eq q hq (fun d => hn (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,d,hB.ne'⟩,sq⟩))
  have e := compare hM (rep f) (rep g)
    (CuspFormClass.qExpansion_coeff_zero f one_pos per)
    (CuspFormClass.qExpansion_coeff_zero g one_pos per)
    hf.1 hg.1 hf.2 hg.2
    (by simpa [rev] using fricke_eigen f hf nf)
    (by simpa [rev] using fricke_eigen g hg ng) S prime same
    (fun p h hp hd => exact_sign hM f hf nf p hp hd (Finset.mem_filter.mp h).2)
    (fun p h hp hd => exact_sign hM g hg ng p hp hd (Finset.mem_filter.mp h).2)
  ext z
  simpa using e z

end
end Primitive
end GeneralLevel

namespace IntegralTransport

/-
# Integrality of primitive eigenforms at arbitrary levels

The Galois conjugation, period lattice and Hecke operator arguments
adapt the earlier general constructions of this project. The Galois
orbit stays primitive by transporting any lower-level witness back.
-/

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

def AwayIntegral {N : ℕ} (f : Form N) : Prop :=
  ∃ S : ℕ, 0 < S ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ z : ℤ, coeff f p = (z : ℂ)

end Primitive

section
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

end HasseWeilUp
end
end

namespace AllLevels

/-- The additive group generated by positive coefficients is finitely generated.
No closure under multiplication or integrality is assumed. -/
def FiniteSpan : Prop :=
  ∀ M : ℕ, 0 < M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
    (a 1 = 1 ∧
      (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        a (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
          a q * a n)) →
    (Submodule.span ℤ (a '' Set.Ioi 0)).FG

/-- Prime eigenvalues of a normalised eigenform can be conjugated simultaneously. -/
def Transport : Prop :=
  ∀ M : ℕ, 0 < M →
    ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
    (a 1 = 1 ∧
      (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        a (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
          a q * a n)) →
    ∀ x : ℕ → algebraicClosure ℚ ℂ, (∀ q : ℕ, q.Prime → (x q : ℂ) = a q) →
    ∀ σ : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ),
      ∃ h : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 h).coeff n
        (b 1 = 1 ∧
          (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
            b (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * b (n / q) else 0) =
              b q * b n)) ∧
        ∀ q : ℕ, q.Prime → b q = (σ (x q) : ℂ)

lemma integral_of_span {M : ℕ} (a : ℕ → ℂ) (ha : a 1 = 1)
    (hr : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q * n) + (if q ∣ M then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
        a q * a n)
    (fg : (Submodule.span ℤ (a '' Set.Ioi 0)).FG) (q : ℕ) (hq : q.Prime) :
    IsIntegral ℤ (a q) := by
  let L := Submodule.span ℤ (a '' Set.Ioi 0)
  have inc (n : ℕ) (hn : 0 < n) : a n ∈ L :=
    Submodule.subset_span ⟨n, hn, rfl⟩
  have hL : L ≠ ⊥ := by
    intro hz
    have hm := inc 1 Nat.one_pos
    rw [hz, Submodule.mem_bot, ha] at hm
    exact one_ne_zero hm
  apply isIntegral_of_smul_mem_submodule L hL fg
  intro y hy
  change a q * y ∈ L
  change y ∈ Submodule.span ℤ (a '' Set.Ioi 0) at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, hn, rfl⟩ := hy
    change 0 < n at hn
    rw [← hr q hq n hn]
    apply L.add_mem (inc _ (Nat.mul_pos hq.pos hn))
    split
    · exact L.zero_mem
    split
    · next hdiv =>
        have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) hq.pos
        simpa only [zsmul_eq_mul, Int.cast_natCast] using
          L.smul_mem (q : ℤ) (inc _ hpos)
    · exact L.zero_mem
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact L.add_mem hx hy
  | smul z x _ hx => rw [mul_smul_comm]; exact L.smul_mem z hx

/-
# Galois conjugation for normalised weight-two eigenforms on Γ₀(N)

Level-one forms are stable under additive maps on the coefficients.
The translates of D(z) = Δ(Nz) distinguish cosets. Interpolation over
these translates produces a single nonzero W such that the Fourier
expansion of W times any modular form can be transported by an arbitrary
additive map. W itself need not have algebraic coefficients.

We choose a semilinear projection preserving one nonzero coefficient of W.
The Hecke equations propagate algebraicity from primes to all coefficients,
so the projected products give a common denominator for all powers of the
conjugate series. Local analytic orders rule out poles. Applying the same
argument after dividing a high power by Δ proves vanishing at every cusp.
-/

section
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ArithmeticFunction.sigma

namespace LevelRational

private def rational (P : PowerSeries ℂ) : Prop := ∀ n : ℕ, ∃ x : ℚ, P.coeff n = (x : ℂ)

private lemma mul {P Q : PowerSeries ℂ} (hp : rational P) (hq : rational Q) :
    rational (P * Q) := by
  intro n
  let S := (algebraMap ℚ ℂ).range
  have hh : (P * Q).coeff n ∈ S := by
    rw [PowerSeries.coeff_mul]
    refine S.sum_mem fun a _ => S.mul_mem ?_ ?_
    · obtain ⟨x,hx⟩ := hp a.1
      exact ⟨x, hx.symm⟩
    · obtain ⟨y,hy⟩ := hq a.2
      exact ⟨y, hy.symm⟩
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,hx.symm⟩

private lemma erat {k : ℕ} (hk : 3 ≤ k) (he : Even k) : rational (qExpansion 1 (E hk)) := by
  intro n
  refine ⟨if n = 0 then 1 else -(2 * k / bernoulli k : ℚ) * (σ (k - 1) n), ?_⟩
  rw [E_qExpansion_coeff hk he]
  split <;> push_cast <;> rfl

theorem discrat (n : ℕ) : ∃ x : ℚ, (qExpansion 1 ModularForm.discriminant).coeff n = (x : ℂ) := by
  let r : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have hp : qExpansion 1 r = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ -
      qExpansion 1 E₆ * qExpansion 1 E₆ := by
    simp only [r, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    ring
  have he : ModularForm.discriminant = (1/1728 : ℂ) • (r : ℍ → ℂ) := by
    ext z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    change _ = 1 / 1728 * (E₄ z ^ 3 - E₆ z ^ 2)
    ring
  have h4 : rational (qExpansion 1 E₄) := erat (k := 4) (by decide) ⟨2, rfl⟩
  have h6 : rational (qExpansion 1 E₆) := erat (k := 6) (by decide) ⟨3, rfl⟩
  obtain ⟨x,hx⟩ := mul (mul h4 h4) h4 n
  obtain ⟨y,hy⟩ := mul h6 h6 n
  refine ⟨(1/1728 : ℚ) * (x-y), ?_⟩
  rw [he, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hp,
    PowerSeries.coeff_smul, map_sub, smul_eq_mul, hx, hy]
  push_cast
  rfl

private lemma ratmul (u : ℂ →+ ℂ) {x : ℂ} (hx : ∃ y : ℚ, x = (y : ℂ)) (a : ℂ) :
    u (x * a) = x * u a := by
  obtain ⟨y,rfl⟩ := hx
  exact map_ratCast_smul u ℂ ℂ y a

private lemma mul_lift (u : ℂ →+ ℂ) {P Q S : PowerSeries ℂ} (hp : rational P)
    (hs : ∀ n, S.coeff n = u (Q.coeff n)) (n : ℕ) :
    (P * S).coeff n = u ((P * Q).coeff n) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs, ratmul u (hp a.1)]

private lemma many {k : ℕ} (hk : 3 ≤ k) (he : Even k) (f : ModularForm 𝒮ℒ k) (u : ℂ →+ ℂ)
    (ih : ∀ g : ModularForm 𝒮ℒ ((k:ℤ) - 12), ∃ h : ModularForm 𝒮ℒ ((k:ℤ) - 12),
      ∀ n, (qExpansion 1 h).coeff n = u ((qExpansion 1 g).coeff n)) :
    ∃ h : ModularForm 𝒮ℒ k, ∀ n, (qExpansion 1 h).coeff n = u ((qExpansion 1 f).coeff n) := by
  let c := (qExpansion 1 f).coeff 0
  let r := f - c • E hk
  have hc : (qExpansion 1 r).coeff 0 = 0 := by
    rw [show r = f - c • E hk from rfl, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos
      one_mem_strictPeriods_SL, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      one_mem_strictPeriods_SL, map_sub, PowerSeries.coeff_smul, E_qExpansion_coeff_zero hk he,
      smul_eq_mul, mul_one]
    exact sub_self _
  have ht := qExpansion_eq_qExpansion_discriminant_mul r hc
  obtain ⟨h, hh⟩ := ih (CuspForm.discriminantEquiv (toCuspForm r hc))
  let j : ModularForm 𝒮ℒ k := CuspForm.ofMulDiscriminant (k := k) h
  have hj : qExpansion 1 j = qExpansion 1 ModularForm.discriminant * qExpansion 1 h :=
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL CuspForm.discriminant h
  refine ⟨j + u c • E hk, fun n => ?_⟩
  have h1 := mul_lift u discrat hh n
  rw [← hj, ← ht] at h1
  rw [show r = f - c • E hk from rfl, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_sub,
    PowerSeries.coeff_smul, smul_eq_mul, map_sub, mul_comm c, ratmul u (erat hk he n)] at h1
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_add,
    PowerSeries.coeff_smul, smul_eq_mul, mul_comm (u c), h1, sub_add_cancel]

theorem lift (k : ℤ) (f : ModularForm 𝒮ℒ k) (u : ℂ →+ ℂ) :
    ∃ h : ModularForm 𝒮ℒ k, ∀ n : ℕ, (qExpansion 1 h).coeff n = u ((qExpansion 1 f).coeff n) := by
  by_cases hz : f = 0
  · subst f
    exact ⟨0, fun n => by simp [qExpansion_zero]⟩
  have hnn : 0 ≤ k := by
    by_contra! h
    exact hz (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero h) f)
  by_cases hk : k = 0
  · subst k
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero f
    have hcf : f = c • (1 : ModularForm 𝒮ℒ 0) := by
      ext z
      change f z = c * 1
      rw [hc, mul_one]
      rfl
    refine ⟨u c • (1 : ModularForm 𝒮ℒ 0), fun n => ?_⟩
    rw [hcf, FunLike.coe_smul, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      one_mem_strictPeriods_SL, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_one, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      PowerSeries.coeff_one]
    split <;> simp
  have h2 : k ≠ 2 := by
    rintro rfl
    exact hz (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f)
  have hev : Even k := by
    by_contra h
    exact hz (levelOne_odd_weight_eq_zero (Int.not_even_iff_odd.mp h) f)
  have hpos : 3 ≤ k := by obtain ⟨a, ha⟩ := hev; omega
  lift k to ℕ using hnn
  exact many (by omega) (by exact_mod_cast hev) f u (fun g => lift ((k : ℤ) - 12) g u)
termination_by k.toNat
decreasing_by omega

end LevelRational
end

section
/- A level-N form with exact stabiliser, using the first nonzero coefficient
at each cusp of the rescaled discriminant. -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
noncomputable section
namespace OrbitD

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

variable {N : ℕ} [NeZero N]

def Eq (N : ℕ) [NeZero N] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(N : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne N])

def E (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Eq N)

lemma matrixE (N : ℕ) [NeZero N] : (E N).val = !![(N : ℝ), 0; 0, 1] := by
  ext a b
  rw [E, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(N : ℚ), 0; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detE (N : ℕ) [NeZero N] : (E N).det.val = (N : ℝ) := by
  change (E N).val.det = _
  simp [matrixE, det_fin_two]

lemma actE (N : ℕ) [NeZero N] (z : ℍ) :
    ((E N • z : ℍ) : ℂ) = (N : ℂ) * (z : ℂ) := by
  rw [coe_smul_of_det_pos (by rw [detE]; exact_mod_cast NeZero.pos N)]
  simp [num, denom, matrixE]

lemma slashE (N : ℕ) [NeZero N] (z : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] E N) z = (N : ℂ)^11 * ModularForm.discriminant (E N • z) := by
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixE, Nat.cast_pos, NeZero.pos N, mul_comm]

lemma cast (C : SL(2, ℤ)) (u v : Fin 2) : ((Matrix.SpecialLinearGroup.mapGL ℝ) C).val u v = (C u v : ℝ) := rfl

lemma invariant (A : SL(2, ℤ)) : ModularForm.discriminant ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ) A = ModularForm.discriminant :=
  SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ (MonoidHom.mem_range.mpr ⟨A,rfl⟩)

lemma ga (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) :
    ∃ B : SL(2, ℤ), E N * (Matrix.SpecialLinearGroup.mapGL ℝ) A = (Matrix.SpecialLinearGroup.mapGL ℝ) B * E N := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hA)
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  let B : SL(2, ℤ) := ⟨!![A 0 0, (N : ℤ)*A 0 1; t, A 1 1], by
    simp [Matrix.det_fin_two]
    linear_combination hd + A 0 1 * ht⟩
  refine ⟨B, ?_⟩
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  push_cast at ht'
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases r <;> fin_cases s <;> simp [B] <;> first | ring1 | linear_combination ht'

def form (N : ℕ) [NeZero N] : CuspForm (G N) 12 where
  toFun := ModularForm.discriminant ∣[(12 : ℤ)] E N
  slash_action_eq' γ hγ := by
    obtain ⟨A, hA, rfl⟩ := hγ
    obtain ⟨B,hB⟩ := ga A hA
    rw [← SlashAction.slash_mul, hB, SlashAction.slash_mul, invariant]
  holo' := (CuspFormClass.holo CuspForm.discriminant).slash 12 (E N)
  zero_at_cusps' {c} hc := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps CuspForm.discriminant
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc
    rw [isCusp_SL2Z_iff]
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Eq N • x, OnePoint.map_smul (Rat.castHom ℝ) (Eq N) x⟩

lemma step {m : ℕ} (hm : 0 < m) (a : ℂ) (z' : ℍ → ℍ) (ξ : ℂ)
    (hq : ∀ z : ℍ, qParam 1 (z' z) = ξ * qParam 1 z ^ m)
    (hf : ∀ z, form N z = a * ModularForm.discriminant (z' z)) (n : ℕ) :
    (qExpansion 1 (form N)).coeff n =
      if m ∣ n then a * (qExpansion 1 ModularForm.discriminant).coeff (n/m) * ξ^(n/m) else 0 := by
  let c (k : ℕ) := if m ∣ k then a * (qExpansion 1 ModularForm.discriminant).coeff (k/m) * ξ^(k/m) else 0
  symm
  refine ModularFormClass.qExpansion_coeff_unique (c := c) (f := form N) one_pos
    (by simp [G]) ?_ n
  intro z
  have hi : Function.Injective (fun k : ℕ => m*k) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  apply (hi.hasSum_iff (f := fun k : ℕ => c k • qParam 1 z ^ k) ?_).mp
  · rw [hf]
    have S := (ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (z' z)).mul_left a
    simpa only [Function.comp_def, c, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hm,
      smul_eq_mul, pow_mul, CuspForm.coe_discriminant, hq, mul_pow, mul_assoc] using S
  · intro k hk
    have hn : ¬ m ∣ k := by
      rintro ⟨w, rfl⟩
      exact hk ⟨w,rfl⟩
    simp [c,hn]

lemma coeff (n : ℕ) : (qExpansion 1 (form N)).coeff n =
    if N ∣ n then (N : ℂ)^11 * (qExpansion 1 ModularForm.discriminant).coeff (n/N) else 0 := by
  have hq (z : ℍ) : qParam 1 ((E N • z : ℍ) : ℂ) = 1 * qParam 1 z ^ N := by
    simp only [qParam, Complex.ofReal_one, div_one, actE, one_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simpa only [one_pow, mul_one] using
    step (N := N) (NeZero.pos N) ((N : ℂ)^11) (fun z => E N • z) 1 hq (slashE N) n

lemma triangular (A : SL(2, ℤ)) (hA : A ∉ Gamma0 N) :
    ∃ (u v : ℕ) (x : ℤ) (B : SL(2, ℤ)), 0 < u ∧ 0 < v ∧ ¬ N ∣ u ∧
    ((Matrix.SpecialLinearGroup.mapGL ℝ) B * (E N * (Matrix.SpecialLinearGroup.mapGL ℝ) A)).val = !![(u : ℝ), (x : ℝ); 0, (v : ℝ)] := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hd : a*d-b*c=1 := by simpa only [det_fin_two] using A.det_coe
  have hcn : ¬ (N : ℤ) ∣ c :=
    fun h => hA (Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mpr h))
  have hc : c ≠ 0 := by intro h; exact hcn (by rw [h]; exact dvd_zero _)
  obtain ⟨u,m,n,hu,hmn,ha,hc'⟩ := Int.exists_gcd_one'
    (Int.gcd_pos_of_ne_zero_right ((N : ℤ)*a) hc)
  have hnu : ¬ N ∣ u := fun h => hcn (hc'.symm ▸ dvd_mul_of_dvd_right
      (show (N : ℤ) ∣ (u : ℤ) by exact_mod_cast h) n)
  let s := Int.gcdA m n
  let t := Int.gcdB m n
  have hbez : m*s+n*t=1 := by
    simpa [hmn, s, t] using (Int.gcd_eq_gcd_ab m n).symm
  let B : SL(2, ℤ) := ⟨!![s,t;-n,m], by
    simp [det_fin_two]
    linear_combination hbez⟩
  let k : ℤ := m*d-n*((N : ℤ)*b)
  have hk : (u : ℤ)*k = N := by
    dsimp [k]
    linear_combination (N : ℤ)* hd - d * ha + (N : ℤ)*b*hc'
  have hk' : 0 < k := pos_of_mul_pos_right (by rw [hk]; exact_mod_cast NeZero.pos N)
    (by positivity : (0 : ℤ) ≤ u)
  have hrow : s*((N : ℤ)*a)+t*c=u := by
    rw [ha,hc']
    linear_combination (u : ℤ)*hbez
  have hrow' : -n*((N : ℤ)*a)+m*c=0 := by rw [ha,hc']; ring
  refine ⟨u,k.toNat,s*((N : ℤ)*b)+t*d,B,hu,by omega,hnu,?_⟩
  have r1 := congrArg (fun z : ℤ => (z : ℝ)) hrow
  have r2 := congrArg (fun z : ℤ => (z : ℝ)) hrow'
  have r3 := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hk'.le)
  dsimp [a,b,c,d,k] at r1 r2 r3
  push_cast at r1 r2 r3
  ext i j
  simp only [GeneralLinearGroup.coe_mul, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases i <;> fin_cases j <;> simp [B,b,d,k] <;>
    first | ring1 | linear_combination r1 | linear_combination r2 | linear_combination -r3

lemma noninv (A : SL(2, ℤ)) (hA : A ∉ Gamma0 N)
    (h : (form N : ℍ → ℂ) ∣[(12 : ℤ)] A = (form N : ℍ → ℂ)) : False := by
  obtain ⟨u,v,x,B,hu,hv,hnu,ht⟩ := triangular A hA
  let : NeZero v := ⟨hv.ne'⟩
  let T := (Matrix.SpecialLinearGroup.mapGL ℝ) B * (E N * (Matrix.SpecialLinearGroup.mapGL ℝ) A)
  have det : T.det.val = (N : ℝ) := by simp [T, matrixE, det_fin_two]
  have hp : 0 < T.det.val := by rw [det]; exact_mod_cast NeZero.pos N
  have inv : ModularForm.discriminant ∣[(12 : ℤ)] T = ModularForm.discriminant ∣[(12 : ℤ)] E N := by
    dsimp only [T]
    rw [SlashAction.slash_mul, invariant, SlashAction.slash_mul]
    exact h
  let z' (z : ℍ) := T • E v • z
  have zval (z : ℍ) : (z' z : ℂ) = (u : ℂ) * z + (x : ℂ) / v := by
    rw [show z' z = T • E v • z from rfl, coe_smul_of_det_pos hp]
    change T.val = _ at ht
    simp [num, denom, ht, actE]
    have vn : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
  let ξ := Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ)/v))
  have hq (z : ℍ) : qParam 1 (z' z) = ξ * qParam 1 z ^ u := by
    simp only [qParam, Complex.ofReal_one, div_one, zval, ξ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  let a := (N : ℂ)^11 * (v : ℂ)^11 * ((v : ℂ)^12)⁻¹
  have hf (z : ℍ) : form (N*v) z = a * ModularForm.discriminant (z' z) := by
    have eh : E (N*v) • z = E N • E v • z := by
      apply UpperHalfPlane.ext
      simp [actE, mul_assoc]
    change (ModularForm.discriminant ∣[(12 : ℤ)] E (N*v)) z = _
    rw [slashE, eh]
    have h1 := congrFun inv (E v • z)
    rw [slashE, ModularForm.slash_apply] at h1
    change T.val = _ at ht
    simp [σ, denom, ht, det, Nat.cast_pos, NeZero.pos N] at h1
    dsimp [a,z']
    push_cast
    linear_combination -(v : ℂ)^11 * h1
  have hc := step hu a z' ξ hq hf u
  rw [coeff, if_neg (fun hh => hnu (dvd_trans (dvd_mul_right _ _) hh)), if_pos (dvd_refl u),
    Nat.div_self hu, ModularForm.discriminant_qExpansion_coeff_one, mul_one, pow_one] at hc
  exact (mul_ne_zero (show a ≠ 0 by simp [a, NeZero.ne N, hv.ne']) (Complex.exp_ne_zero _)) hc.symm

theorem distinguished (rational : ∀ n, ∃ x : ℚ, (qExpansion 1 ModularForm.discriminant).coeff n = (x : ℂ))
    (N : ℕ) [NeZero N] :
    ∃ D : ModularForm (G N) 12, (∀ n, ∃ x : ℚ, (qExpansion 1 D).coeff n = (x : ℂ)) ∧
      ∀ A : SL(2, ℤ), A ∉ Gamma0 N → (D : ℍ → ℂ) ∣[(12 : ℤ)] A ≠ D := by
  refine ⟨(form N : ModularForm (G N) 12), ?_, fun A hA h => noninv A hA h⟩
  intro n
  change ∃ x : ℚ, (qExpansion 1 (form N)).coeff n = (x : ℂ)
  rw [coeff]
  split
  · obtain ⟨x,hx⟩ := rational (n/N)
    exact ⟨(N : ℚ)^11 * x, by simp [hx]⟩
  · exact ⟨0,by simp⟩

end OrbitD
end
end

section
/-
# Lagrange interpolation of modular forms by full-level forms

At each orbit point use the polynomial vanishing at all the other points.
Weighted sums over the orbit are invariant under the full modular group.
Evaluating the polynomial at the distinguished form isolates the original
form at the cost of one denominator independent of both the form and weight.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm Classical
open Matrix UpperHalfPlane CongruenceSubgroup SlashInvariantForm
noncomputable section
namespace Lagrange

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

section Algebra
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

def mix (d f : ι → R) (j : ℕ) : R :=
  ∑ x : ι, ∑ s ∈ (Finset.univ.erase x).powersetCard j, (∏ y ∈ s, d y) * f x

lemma perm (d f : ι → R) (j : ℕ) (π : Equiv.Perm ι) :
    mix (d ∘ π) (f ∘ π) j = mix d f j := by
  unfold mix
  apply Finset.sum_bijective π π.bijective (by simp)
  intro x _
  have e : Finset.univ.erase (π x) = (Finset.univ.erase x).map π.toEmbedding := by
    simp [Finset.map_erase]
  rw [e,Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s _
  change _ = (∏ y ∈ s.map π.toEmbedding, d y) * f (π x)
  rw [Finset.prod_map]
  rfl

lemma expand (d : ι → R) (a : R) (x : ι) :
    (∑ j ∈ Finset.range (Fintype.card ι - 1 + 1), a ^ (Fintype.card ι - 1 - j) *
      ∑ s ∈ (Finset.univ.erase x).powersetCard j, ∏ y ∈ s, d y) =
      ∏ y ∈ Finset.univ.erase x, (d y + a) := by
  let S := Finset.univ.erase x
  have card : S.card = Fintype.card ι - 1 := by simp [S]
  have maps : ∀ s ∈ S.powerset, s.card ∈ Finset.range (Fintype.card ι - 1 + 1) := by
    intro s hs
    rw [Finset.mem_range, Nat.lt_succ_iff, ← card]
    exact Finset.card_le_card (Finset.mem_powerset.mp hs)
  rw [Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) maps]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.powersetCard_eq_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨h,hc⟩ := Finset.mem_powersetCard.mp hs
  rw [Finset.prod_const, Finset.card_sdiff_of_subset h, hc, card, mul_comm]

lemma interpolation (d f : ι → R) (b : ι) :
    (∑ j ∈ Finset.range (Fintype.card ι - 1 + 1),
      (-d b) ^ (Fintype.card ι - 1 - j) * mix d f j) =
      (∏ y ∈ Finset.univ.erase b, (d y + -d b)) * f b := by
  unfold mix
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (x : ι) : (∑ j ∈ Finset.range (Fintype.card ι - 1 + 1),
      ∑ s ∈ (Finset.univ.erase x).powersetCard j,
        (-d b) ^ (Fintype.card ι - 1 - j) * ((∏ y ∈ s, d y) * f x)) =
        (∏ y ∈ Finset.univ.erase x, (d y + -d b)) * f x := by
    rw [← expand]
    simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  simp_rw [h]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  intro x _ hxb
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxb.symm,Finset.mem_univ b⟩)
    (show d b + -d b = 0 by simp),zero_mul]

end Algebra

section Rational
variable {N : ℕ}

def Realises (N : ℕ) (w : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ F : ModularForm (G N) w, (F : ℍ → ℂ) = f ∧
    ∀ u : ℂ →+ ℂ, ∃ A : ModularForm (G N) w, ∀ n : ℕ,
      (qExpansion 1 A).coeff n = u ((qExpansion 1 f).coeff n)

lemma add {w : ℤ} {f g : ℍ → ℂ} (hf : Realises N w f) (hg : Realises N w g) :
    Realises N w (f+g) := by
  obtain ⟨F,rfl,hF⟩ := hf
  obtain ⟨B,rfl,hB⟩ := hg
  have hp : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  refine ⟨F+B,rfl,fun u => ?_⟩
  obtain ⟨A,hA⟩ := hF u
  obtain ⟨C,hC⟩ := hB u
  refine ⟨A+C,fun n => ?_⟩
  rw [show ⇑(A+C) = ⇑A + ⇑C by rfl,
    ModularForm.qExpansion_add one_pos hp A C, ModularForm.qExpansion_add one_pos hp F B]
  simp [hA,hC]

lemma sum {w : ℤ} {ι : Type} (s : Finset ι) (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, Realises N w (f i)) : Realises N w (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,rfl,fun u => ⟨0,fun n => by simp [qExpansion_zero]⟩⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

lemma mulD (D : ModularForm (G N) 12)
    (hD : ∀ n, ∃ x : ℚ, (qExpansion 1 D).coeff n = (x : ℂ))
    {w : ℤ} {f : ℍ → ℂ} (hf : Realises N w f) :
    Realises N (12+w) (D * f) := by
  obtain ⟨F,rfl,hF⟩ := hf
  have hp : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  refine ⟨D.mul F,rfl,fun u => ?_⟩
  obtain ⟨A,hA⟩ := hF u
  refine ⟨D.mul A,fun n => ?_⟩
  rw [ModularForm.coe_mul, ModularForm.qExpansion_mul_coe one_pos hp D A,
     ModularForm.qExpansion_mul_coe one_pos hp D F, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
     map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨x,hx⟩ := hD i.1
  rw [hx,hA]
  exact (map_ratCast_smul u ℂ ℂ x _).symm

lemma powD (D : ModularForm (G N) 12)
    (hD : ∀ n, ∃ x : ℚ, (qExpansion 1 D).coeff n = (x : ℂ))
    {w : ℤ} {f : ℍ → ℂ} (hf : Realises N w f) (b : ℕ) :
    Realises N (12 * b + w) ((D : ℍ → ℂ) ^ b * f) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    rw [pow_succ',mul_assoc, show (12 : ℤ) * ↑(b+1) + w = 12 + (12 * b + w) by push_cast; ring]
    exact mulD D hD ih

lemma sub : G N ≤ 𝒮ℒ := by
  rintro _ ⟨B,_,rfl⟩
  exact ⟨B,rfl⟩

def restrict {k : ℤ} (A : ModularForm 𝒮ℒ k) : ModularForm (G N) k where
  toFun := A
  slash_action_eq' _ h := A.slash_action_eq' _ (sub h)
  holo' := A.holo'
  bdd_at_cusps' h := A.bdd_at_cusps' (h.mono sub)

lemma fromOne
    (lift : ∀ (k : ℤ) (f : ModularForm 𝒮ℒ k) (u : ℂ →+ ℂ),
      ∃ h : ModularForm 𝒮ℒ k, ∀ n : ℕ,
        (qExpansion 1 h).coeff n = u ((qExpansion 1 f).coeff n))
    {k : ℤ} (f : ModularForm 𝒮ℒ k) : Realises N k f :=
  ⟨restrict f,rfl,fun u => by
    obtain ⟨h,hh⟩ := lift _ f u
    exact ⟨restrict h,hh⟩⟩

end Rational
end Lagrange
end




open scoped MatrixGroups UpperHalfPlane ModularForm Classical Manifold
open Matrix UpperHalfPlane CongruenceSubgroup SlashInvariantForm
noncomputable section
namespace Lagrange
variable {N : ℕ} [NeZero N]

abbrev Q (N : ℕ) := 𝒮ℒ ⧸ (G N).subgroupOf 𝒮ℒ
local instance : Fintype (Q N) := Fintype.ofFinite _

def tr {k : ℤ} (D : ModularForm (G N) k) (x : Q N) : ℍ → ℂ :=
  quotientFunc D x

omit [NeZero N] in
lemma hol {k : ℤ} (D : ModularForm (G N) k) (x : Q N) :
    MDiff (tr D x) := by
  induction x using Quotient.inductionOn with
  | h r => exact (ModularForm.translate D r.val⁻¹).holo'

def full {k : ℤ} (D : ModularForm (G N) 12) (F : ModularForm (G N) k)
    (j : ℕ) : ModularForm 𝒮ℒ (12*j+k) where
  toFun := mix (tr D) (tr F) j
  slash_action_eq' h hh := by
    let π : Equiv.Perm (Q N) := MulAction.toPerm (⟨h, hh⟩ : 𝒮ℒ)⁻¹
    refine Eq.trans ?_ (perm (tr D) (tr F) j π)
    unfold mix
    rw [SlashAction.sum_slash]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [SlashAction.sum_slash]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hc := (Finset.mem_powersetCard.mp hs).2
    rw [← hc, ModularForm.mul_slash, ModularForm.prod_slash]
    simp [tr, quotientFunc_smul D hh, quotientFunc_smul F hh,
      Subgroup.HasDetPlusMinusOne.abs_det hh, -Matrix.GeneralLinearGroup.val_det_apply, π]
  holo' := .sum fun x _ => .sum fun s _ => (MDifferentiable.prod fun y _ => hol D y).mul (hol F x)
  bdd_at_cusps' hc γ := by
    rintro rfl
    have aux {l : ℤ} (A : ModularForm (G N) l) (x : Q N) :
        IsBoundedAtImInfty ((tr A x) ∣[l] γ) := by
      induction x using Quotient.inductionOn with
      | h r =>
        refine (ModularForm.translate A r.val⁻¹).bdd_at_cusps' ?_ γ rfl
        simpa using hc.of_isFiniteRelIndex_conj r.property
    rw [mix, IsBoundedAtImInfty, Filter.BoundedAtFilter, SlashAction.sum_slash, Finset.sum_fn]
    refine .fun_sum (fun x _ => ?_)
    rw [SlashAction.sum_slash, Finset.sum_fn]
    refine .fun_sum (fun s hs => ?_)
    have hprod : IsBoundedAtImInfty ((∏ y ∈ s, tr D y) ∣[12 * (s.card : ℤ)] γ) := by
      rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, ModularForm.prod_slash]
      apply Asymptotics.IsBigO.const_smul_left
      rw [show (1 : ℍ → ℝ) = (fun x ↦ ∏ i ∈ s, 1) by ext; simp, Finset.prod_fn]
      exact .finsetProd fun i _ => aux D i
    rw [← (Finset.mem_powersetCard.mp hs).2, ModularForm.mul_slash]
    exact (hprod.mul (aux F x)).smul _

def base (N : ℕ) : Q N := ⟦(1 : 𝒮ℒ)⟧

omit [NeZero N] in
lemma atBase {k : ℤ} (A : ModularForm (G N) k) : tr A (base N) = A := by
  simp [tr,base]

omit [NeZero N] in
lemma separates (D : ModularForm (G N) 12)
    (sep : ∀ A : SL(2, ℤ), A ∉ Gamma0 N → (D : ℍ → ℂ) ∣[(12 : ℤ)] A ≠ D)
    (y : Q N) (hy : y ≠ base N) : tr (-D) y + (D : ℍ → ℂ) ≠ 0 := by
  induction y using Quotient.inductionOn with
  | h r =>
    obtain ⟨A,hA⟩ := (r⁻¹).property
    have h : A ∉ Gamma0 N := by
      intro hm
      apply hy
      apply QuotientGroup.eq.mpr
      rw [mul_one]
      exact ⟨A,hm,hA⟩
    intro hz
    apply sep A h
    rw [ModularForm.SL_slash]
    change ((D : ℍ → ℂ) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ A)) = D
    rw [hA]
    change ((-(D : ℍ → ℂ)) ∣[(12 : ℤ)] r.val⁻¹) + (D : ℍ → ℂ) = 0 at hz
    rw [SlashAction.neg_slash,neg_add_eq_zero] at hz
    exact hz

theorem familyOf (N : ℕ) [NeZero N]
    (lift : ∀ (k : ℤ) (f : ModularForm 𝒮ℒ k) (u : ℂ →+ ℂ),
      ∃ h : ModularForm 𝒮ℒ k, ∀ n : ℕ,
        (qExpansion 1 h).coeff n = u ((qExpansion 1 f).coeff n))
    (distinguished : ∃ D : ModularForm (G N) 12,
      (∀ n, ∃ x : ℚ, (qExpansion 1 D).coeff n = (x : ℂ)) ∧
      ∀ A : SL(2, ℤ), A ∉ Gamma0 N → (D : ℍ → ℂ) ∣[(12 : ℤ)] A ≠ D) :
    ∃ (w : ℤ) (W : ModularForm (G N) w), W ≠ 0 ∧
      ∀ (k : ℤ) (F : ModularForm (G N) k) (u : ℂ →+ ℂ),
        ∃ A : ModularForm (G N) (w+k), ∀ n : ℕ,
          (qExpansion 1 A).coeff n = u ((qExpansion 1 (W.mul F)).coeff n) := by
  obtain ⟨D,hD,sep⟩ := distinguished
  let m := Fintype.card (Q N) - 1
  let B : ℍ → ℂ := ∏ y ∈ Finset.univ.erase (base N), (tr (-D) y + (D : ℍ → ℂ))
  have nz : B ≠ 0 := by
    intro h
    unfold B at h
    obtain ⟨y,hy,he⟩ := (UpperHalfPlane.prod_eq_zero_iff
      (fun y _ => (hol (-D) y).add D.holo')).mp h
    exact separates D sep y (Finset.mem_erase.mp hy).1 he
  have aux (k : ℤ) (F : ModularForm (G N) k) :
      Realises N (12 * m + k) (B * ⇑F) := by
    have e := interpolation (tr (-D)) (tr F) (base N)
    rw [atBase, atBase, show -⇑(-D) = ⇑D by exact neg_neg _] at e
    rw [← show _ = B * ⇑F from e]
    apply sum
    intro j hj
    have le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have e' := powD D hD (fromOne (N := N) lift (full (-D) F j)) (m-j)
    rw [show 12 * (↑(m-j) : ℤ) + (12 * j + k) = 12 * m + k by omega] at e'
    exact e'
  have one := aux 0 1
  rw [add_zero, show ⇑(1 : ModularForm (G N) 0) = (1 : ℍ → ℂ) by rfl, mul_one] at one
  obtain ⟨W,hW,_⟩ := one
  refine ⟨_,W,fun h => nz ?_,fun k F u => ?_⟩
  · rw [← hW,h]
    rfl
  · rw [ModularForm.coe_mul, hW]
    exact (aux k F).choose_spec.2 u

theorem family (N : ℕ) [NeZero N] :
    ∃ (w : ℤ) (W : ModularForm (G N) w), W ≠ 0 ∧
      ∀ (k : ℤ) (F : ModularForm (G N) k) (u : ℂ →+ ℂ),
        ∃ A : ModularForm (G N) (w+k), ∀ n : ℕ,
          (qExpansion 1 A).coeff n = u ((qExpansion 1 (W.mul F)).coeff n) :=
  familyOf N LevelRational.lift (OrbitD.distinguished LevelRational.discrat N)
end Lagrange
end
end

section
/-
# Divisibility of powers of weight-two cusp forms by ModularForm.discriminant

Every SL₂(ℤ) translate of a cusp form on Γ₀(N) has period N, by normality
of Γ(N). Raising it to the Nth power gives at least the exponential decay
of the discriminant at every cusp. The quotient is therefore holomorphic
and bounded at every cusp.
-/

open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass ModularFormClass
  CuspFormClass MatrixGroups OnePoint Filter Asymptotics CongruenceSubgroup
open scoped ModularForm
noncomputable section
namespace HighPower

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
abbrev P (N : ℕ) := (Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private def shifted (f : CuspForm (G N) 2) (γ : SL(2, ℤ)) :
    SlashInvariantForm (P N) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2:ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ
  slash_action_eq' := by
    rintro _ ⟨δ,hδ,rfl⟩
    have hc := (Gamma_normal N).conj_mem δ hδ γ
    have hG : Matrix.SpecialLinearGroup.mapGL ℝ (γ * δ * γ⁻¹) ∈ G N :=
      ⟨_, Gamma0_mem.mpr (Gamma_mem.mp hc).2.2.1, rfl⟩
    have heq : Matrix.SpecialLinearGroup.mapGL ℝ γ * Matrix.SpecialLinearGroup.mapGL ℝ δ =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ * δ * γ⁻¹) * Matrix.SpecialLinearGroup.mapGL ℝ γ := by
      simp [mul_assoc]
    rw [← SlashAction.slash_mul, heq, SlashAction.slash_mul, slash_action_eqn _ _ hG]


private lemma estimate (f : CuspForm (G N) 2) (γ : SL(2, ℤ)) :
    (((f : ℍ → ℂ) ∣[(2:ℤ)] γ) ^ N) =O[atImInfty] ModularForm.discriminant := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hper : (N:ℝ) ∈ (P N).strictPeriods := by simp [P]
  have h := (CuspFormClass.zero_at_infty_slash f γ).exp_decay_atImInfty hN
    (periodic_comp_ofComplex (shifted f γ) hper)
    ((CuspFormClass.holo f).slash 2 (Matrix.SpecialLinearGroup.mapGL ℝ γ))
    (ModularFormClass.bdd_at_infty_slash f γ)
  have hpow := h.pow N
  have he : (fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im / N) ^ N) =
      (fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im)) := by
    funext τ
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [he] at hpow
  exact hpow.trans exp_isBigO_discriminant

private lemma pow_slash (f : ℍ → ℂ) (γ : SL(2, ℤ)) (m : ℕ) :
    (f ^ m) ∣[(m : ℤ) * 2] γ = (f ∣[(2:ℤ)] γ) ^ m := by
  funext z
  simp only [SL_slash_apply, Pi.pow_apply, mul_pow]
  rw [show -((m:ℤ)*2) = (-2:ℤ) * m by ring, zpow_mul, zpow_natCast]

private def quotient (f : CuspForm (G N) 2) : ModularForm (G N) ((N:ℤ)*2 - 12) where
  toFun := (f : ℍ → ℂ) ^ N / ModularForm.discriminant
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    have h1 : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ,rfl⟩
    have h2 : (γ : GL (Fin 2) ℝ) ∈ G N := ⟨γ,hγ,rfl⟩
    change (⇑f ^ N / ⇑CuspForm.discriminant) ∣[(N:ℤ)*2 - 12] γ = _
    rw [div_slash_SL2, pow_slash, SL_slash, SL_slash, slash_action_eqn CuspForm.discriminant _ h1,
        slash_action_eqn f _ h2]
    rfl
  holo' := by
    change MDifferentiable _ _ ((f : ℍ → ℂ) ^ N / ModularForm.discriminant)
    exact ((CuspFormClass.holo f).pow N).div CuspForm.discriminant.holo' discriminant_ne_zero
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have h1 : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ,rfl⟩
    change IsBoundedAtImInfty ((⇑f ^ N / ⇑CuspForm.discriminant) ∣[(N:ℤ)*2 - 12] γ)
    rw [div_slash_SL2, pow_slash, SL_slash CuspForm.discriminant, slash_action_eqn CuspForm.discriminant _ h1,
        IsBoundedAtImInfty, BoundedAtFilter]
    exact (div_isBoundedUnder_of_isBigO (estimate f γ)).isBigO_one ℝ

theorem divide (N : ℕ) [NeZero N] (f : CuspForm (G N) 2) :
    ∃ m : ℕ, 0 < m ∧ ∃ h : ModularForm (G N) ((m:ℤ) * 2 - 12),
      qExpansion 1 h * qExpansion 1 ModularForm.discriminant = qExpansion 1 f ^ m := by
  refine ⟨N, NeZero.pos N, quotient f, ?_⟩
  have h1 : (1:ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hq := ModularForm.qExpansion_pow one_pos h1 (ModularFormClass.modularForm f) N
  rw [ModularForm.coe_pow] at hq
  change qExpansion 1 (⇑f ^ N) = qExpansion 1 f ^ N at hq
  have ha := ModularFormClass.analyticAt_cuspFunction_zero (quotient f) one_pos h1
  have hb := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  change AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 at hb
  rw [← UpperHalfPlane.qExpansion_mul ha hb, ← hq]
  congr 1
  funext z
  exact div_mul_cancel₀ ((f z)^N) (discriminant_ne_zero z)

end HighPower
end
end

section
section

/-
# Vanishing at every cusp from identities for all powers

At each cusp, take the exponent one greater than the vanishing order of W.
The corresponding identity gives a factor of the local parameter even
after division by W. This argument does not require f to be holomorphic.
-/
open Filter Topology Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open UpperHalfPlane Function.Periodic ConjAct
open scoped MatrixGroups ModularForm Pointwise

noncomputable section
namespace QuotientCusps

abbrev G (N : ℕ) := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private lemma tendsto_of_power (u : ℍ → ℂ) (n : ℕ) (hn : 0 < n)
    (hu : Tendsto (fun z => u z ^ n) atImInfty (𝓝 0)) :
    Tendsto u atImInfty (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu (ε ^ n) (pow_pos hε n)] with z hz
  rw [dist_zero_right, norm_pow] at hz
  rw [dist_zero_right]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hn.ne').mp hz

private lemma infinity {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {w : ℤ}
    (W : ModularForm Γ w) (hw : W ≠ 0) (D : CuspForm Γ 12)
    (u : ℍ → ℂ) (m : ℕ) (hm : 0 < m)
    (vanish : ∀ n : ℕ, ∃ F : ModularForm Γ (w + (n:ℤ)*((m:ℤ)*2-12)),
      ∀ z : ℍ, u z ^ (m*n) * W z = F z * D z ^ n) :
    IsZeroAtImInfty u := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have per : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  let Q : ℍ → ℂ := fun z => qParam h z
  have hQ : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty hh
  have hW : ¬ ∀ᶠ q in 𝓝 (0 : ℂ), cuspFunction h W q = 0 := by
    intro e
    have h0 : cuspFunction h W =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := e
    apply hw
    apply (ModularForm.qExpansion_eq_zero_iff hh per W).mp
    ext n
    rw [qExpansion_coeff, h0.iteratedDeriv_eq n]
    simp
  obtain ⟨r, g, hg, hg0, eg⟩ :=
    (ModularFormClass.analyticAt_cuspFunction_zero W hh per).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hW
  obtain ⟨F, eF⟩ := vanish (r+1)
  let d := dslope (cuspFunction h D) 0
  have hd : ContinuousAt d 0 := continuousAt_dslope_same.mpr
    (ModularFormClass.analyticAt_cuspFunction_zero D hh per).differentiableAt
  have hdQ (z : ℍ) : D z = Q z * d (Q z) := by
    have e := sub_smul_dslope_of_zero (CuspFormClass.cuspFunction_apply_zero D hh per) (Q z)
    rw [sub_zero, smul_eq_mul] at e
    exact (SlashInvariantFormClass.eq_cuspFunction D z per hh.ne').symm.trans e.symm
  have ht : Tendsto (fun z => F z * Q z * (d (Q z)) ^ (r+1) / g (Q z)) atImInfty (𝓝 0) := by
    have hF : Tendsto (fun z => F z) atImInfty (𝓝 (cuspFunction h F 0)) :=
      ((ModularFormClass.analyticAt_cuspFunction_zero F hh per).continuousAt.tendsto.comp hQ).congr'
        (Eventually.of_forall fun z => SlashInvariantFormClass.eq_cuspFunction F z per hh.ne')
    simpa only [mul_zero, zero_mul, zero_div] using!
      (((hF.mul hQ).mul ((hd.tendsto.comp hQ).pow (r+1))).div (hg.continuousAt.tendsto.comp hQ) hg0)
  apply tendsto_of_power u (m*(r+1)) (Nat.mul_pos hm (Nat.succ_pos _))
  apply ht.congr'
  filter_upwards [hQ.eventually eg, hQ.eventually (hg.continuousAt.eventually_ne hg0)] with z ez hne
  rw [sub_zero, smul_eq_mul] at ez
  have he := eF z
  have wq : W z = Q z ^ r * g (Q z) :=
    (SlashInvariantFormClass.eq_cuspFunction W z per hh.ne').symm.trans ez
  rw [wq, hdQ, mul_pow, pow_succ (Q z)] at he
  apply (div_eq_iff hne).mpr
  apply mul_left_cancel₀ (pow_ne_zero r (show Q z ≠ 0 from qParam_ne_zero _))
  linear_combination -he

private lemma algebra (x y v d t : ℂ) (ht : t ≠ 0) (w : ℤ) (m n : ℕ)
    (h : x ^ (m*n) * y = v * d ^ n) :
    (x * t ^ (-(2:ℤ))) ^ (m*n) * (y * t ^ (-w)) =
      (v * t ^ (-(w + (n:ℤ)*((m:ℤ)*2-12)))) * (d * t ^ (-(12:ℤ))) ^ n := by
  have eq : (t ^ (-(2:ℤ))) ^ (m*n) * t ^ (-w) =
      t ^ (-(w + (n:ℤ)*((m:ℤ)*2-12))) * (t ^ (-(12:ℤ))) ^ n := by
    rw [← zpow_natCast (t ^ (-(2:ℤ))), ← zpow_natCast (t ^ (-(12:ℤ))),
      ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht, Nat.cast_mul]
    congr 1
    ring
  rw [mul_pow, mul_pow]
  calc
    _ = (x ^ (m*n) * y) * ((t ^ (-(2:ℤ))) ^ (m*n) * t ^ (-w)) := by ring
    _ = _ := by rw [h, eq]; ring

private def delta (N : ℕ) [NeZero N] : CuspForm (G N) 12 where
  toFun := ModularForm.discriminant
  slash_action_eq' A hA := by
    obtain ⟨B, _, rfl⟩ := hA
    exact SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ ⟨B, rfl⟩
  holo' := CuspFormClass.holo CuspForm.discriminant
  zero_at_cusps' hc := CuspFormClass.zero_at_cusps CuspForm.discriminant
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (G N)).mp hc)

theorem cusp (N : ℕ) [NeZero N] (w : ℤ) (W : ModularForm (G N) w) (hw : W ≠ 0)
    (f : ℍ → ℂ) (m : ℕ) (hm : 0 < m)
    (vanish : ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n:ℤ)*((m:ℤ)*2-12)),
      ∀ z : ℍ, f z ^ (m*n) * W z = F z * ModularForm.discriminant z ^ n) :
    ∀ {c : OnePoint ℝ}, IsCusp c (G N) → OnePoint.IsZeroAt c f 2 := by
  intro c hc
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  have : ((toConjAct (γ : GL (Fin 2) ℝ)⁻¹) • G N).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj (G N) (mapGL ℚ γ)⁻¹
  have hn : ModularForm.translate W (γ : GL (Fin 2) ℝ) ≠ 0 := by
    intro h
    have e : (W : ℍ → ℂ) ∣[w] (γ : GL (Fin 2) ℝ) = 0 := by
      rw [← ModularForm.coe_translate, h]
      rfl
    apply hw
    exact DFunLike.coe_injective ((SlashAction.slash_eq_zero_iff _ _ _).mp e)
  apply infinity _ hn (CuspForm.translate (delta N) γ) _ m hm
  intro n
  obtain ⟨F, hF⟩ := vanish n
  refine ⟨ModularForm.translate F γ, fun z => ?_⟩
  change ((f ∣[(2:ℤ)] γ) z) ^ (m*n) * (((W : ℍ → ℂ) ∣[w] γ) z) =
    (((F : ℍ → ℂ) ∣[w + (n:ℤ)*((m:ℤ)*2-12)] γ) z) *
      ((ModularForm.discriminant ∣[(12:ℤ)] γ) z) ^ n
  simp only [ModularForm.SL_slash_apply]
  exact algebra _ _ _ _ _ (denom_ne_zero γ z) w m n (hF (γ • z))


end QuotientCusps
end
end

section

/- Pointwise identities for powers of a formal modular quotient. -/
open UpperHalfPlane
open scoped UpperHalfPlane ModularForm MatrixGroups
noncomputable section
namespace QuotientIdentities

abbrev G (N : ℕ) := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private lemma period (N : ℕ) : (1 : ℝ) ∈ (G N).strictPeriods := by
  change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

private lemma values {N : ℕ} {a b : ℤ} (f : ModularForm (G N) a) (g : ModularForm (G N) b)
    (h : qExpansion 1 f = qExpansion 1 g) (z : ℍ) : f z = g z := by
  have : Fact (IsCusp OnePoint.infty (G N)) :=
    ⟨(G N).isCusp_of_mem_strictPeriods one_pos (period N)⟩
  have hf := ModularForm.hasSum_qExpansion (f := f) one_pos (period N) z
  have hg := ModularForm.hasSum_qExpansion (f := g) one_pos (period N) z
  rw [h] at hf
  exact hf.unique hg

private def delta (N : ℕ) : ModularForm (G N) 12 :=
  let h : G N ≤ 𝒮ℒ := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let d : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  { toFun := d
    slash_action_eq' := fun γ hγ => d.slash_action_eq' γ (h hγ)
    holo' := d.holo'
    bdd_at_cusps' := fun hc => d.bdd_at_cusps' (IsCusp.mono h hc) }

lemma powers (N : ℕ) [NeZero N] (w : ℤ) (W : ModularForm (G N) w) (A : PowerSeries ℂ)
    (P : ModularForm (G N) (w + 2)) (hP : qExpansion 1 P = qExpansion 1 W * A)
    (all : ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n : ℤ)*2),
      qExpansion 1 F = qExpansion 1 W * A^n) :
    ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n : ℤ)*2),
      ∀ z : ℍ, P z ^ n * W z = W z ^ n * F z := by
  intro n
  obtain ⟨F, hF⟩ := all n
  refine ⟨F, fun z => ?_⟩
  have h := values ((P.pow n).mul W) ((W.pow n).mul F) (by
    simp only [ModularForm.qExpansion_mul one_pos (period N),
      ModularForm.qExpansion_pow one_pos (period N), hP, hF, mul_pow]
    ring) z
  simpa only [ModularForm.coe_mul, ModularForm.coe_pow, Pi.mul_apply, Pi.pow_apply] using h

lemma deltaPowers (N : ℕ) [NeZero N] (w : ℤ) (W : ModularForm (G N) w) (A : PowerSeries ℂ)
    (P : ModularForm (G N) (w + 2)) (hP : qExpansion 1 P = qExpansion 1 W * A)
    (m : ℕ) (_hm : 0 < m)
    (vanish : ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n : ℤ)*((m : ℤ)*2-12)),
      qExpansion 1 F * qExpansion 1 ModularForm.discriminant ^ n = qExpansion 1 W * A ^ (m*n)) :
    ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n : ℤ)*((m : ℤ)*2-12)),
      ∀ z : ℍ, P z ^ (m*n) * W z = W z ^ (m*n) * F z * ModularForm.discriminant z ^ n := by
  intro n
  obtain ⟨F, hF⟩ := vanish n
  refine ⟨F, fun z => ?_⟩
  change qExpansion 1 F * qExpansion 1 (delta N) ^ n = _ at hF
  have h := values ((P.pow (m*n)).mul W) (((W.pow (m*n)).mul F).mul ((delta N).pow n)) (by
    simp only [ModularForm.qExpansion_mul one_pos (period N),
      ModularForm.qExpansion_pow one_pos (period N), hP, mul_pow]
    rw [mul_assoc ((qExpansion 1 W) ^ (m*n)) (qExpansion 1 F), hF]
    ring) z
  change _ = _ * _ * (delta N) z ^ n
  simpa only [ModularForm.coe_mul, ModularForm.coe_pow, Pi.mul_apply, Pi.pow_apply] using h


end QuotientIdentities
end
end


/-
# Holomorphic quotients of forms with bounded poles

If the n-th power of P/W has denominator W for every natural n, then
the analytic order of P dominates the analytic order of W everywhere.
This gives local factors, which glue by uniqueness across isolated zeros.
-/

open scoped UpperHalfPlane ModularForm MatrixGroups Topology Manifold
open Filter UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace QuotientForms

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private lemma divides {x : ℂ} {W P : ℂ → ℂ} (hw : AnalyticAt ℂ W x)
    (hn : analyticOrderAt W x ≠ ⊤) (hp : AnalyticAt ℂ P x)
    (powers : ∀ n : ℕ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ P^n * W = W^n * F) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, W y * g y = P y := by
  let k := analyticOrderNatAt W x
  have hk : analyticOrderAt W x = k := (Nat.cast_analyticOrderNatAt hn).symm
  have le : (k : ℕ∞) ≤ analyticOrderAt P x := by
    by_cases top : analyticOrderAt P x = ⊤
    · exact top.symm ▸ le_top
    let d := analyticOrderNatAt P x
    have hd : analyticOrderAt P x = d := (Nat.cast_analyticOrderNatAt top).symm
    obtain ⟨F, hf, he⟩ := powers (k+1)
    have e := congrArg (fun f : ℂ → ℂ => analyticOrderAt f x) he
    change analyticOrderAt (P^(k+1) * W) x = analyticOrderAt (W^(k+1) * F) x at e
    rw [analyticOrderAt_mul (hp.pow _) hw, analyticOrderAt_mul (hw.pow _) hf,
      analyticOrderAt_pow hp, analyticOrderAt_pow hw, hk, hd] at e
    have key : (k+1) • (k : ℕ∞) ≤ (k+1) • (d : ℕ∞) + k :=
      by rw [e]; exact le_self_add
    rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_le_natCast] at key
    rw [hd, ENat.natCast_le_natCast]
    by_contra! lt
    nlinarith [Nat.mul_le_mul_left (k+1) lt]
  obtain ⟨g, ag, gn, eg⟩ := hw.analyticOrderAt_eq_natCast.mp hk
  obtain ⟨f, af, ef⟩ := (natCast_le_analyticOrderAt hp).mp le
  refine ⟨fun y => f y / g y, af.div ag gn, ?_⟩
  filter_upwards [eg, ef, ag.continuousAt.eventually_ne gn] with y ey fy ny
  rw [ey, fy, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma unique {x : ℂ} {W P f g : ℂ → ℂ}
    (hn : analyticOrderAt W x ≠ ⊤) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (ef : ∀ᶠ y in 𝓝 x, W y * f y = P y) (eg : ∀ᶠ y in 𝓝 x, W y * g y = P y) :
    f x = g x := by
  by_contra ne
  apply hn
  rw [analyticOrderAt_eq_top]
  filter_upwards [ef, eg, (hf.sub hg).eventually_ne (sub_ne_zero.mpr ne)] with y ey gy ny
  apply (mul_eq_zero.mp (show W y * (f y - g y) = 0 by rw [mul_sub, ey, gy, sub_self])).resolve_right
  exact ny

private lemma finiteOrder {N : ℕ} {w : ℤ} (W : ModularForm (G N) w) (hw : W ≠ 0)
    (x : ℂ) (hx : 0 < x.im) : analyticOrderAt (W ∘ ofComplex) x ≠ ⊤ := by
  have ha := (UpperHalfPlane.mdifferentiable_iff.mp W.holo').analyticOnNhd isOpen_upperHalfPlaneSet
  intro h
  apply hw
  ext y
  have e := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (z₀ := x)
    (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected hx
    (((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds).frequently) y.im_pos
  simpa using e

private lemma quotient {N : ℕ} {w : ℤ} (W : ModularForm (G N) w) (hw : W ≠ 0)
    (P : ModularForm (G N) (w+2))
    (powers : ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n:ℤ)*2),
      ∀ z : ℍ, P z ^ n * W z = W z ^ n * F z) :
    ∃ f : ℍ → ℂ, MDiff f ∧ ∀ z : ℍ, W z * f z = P z := by
  have germs : ∀ x : ℂ, 0 < x.im → ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, W (ofComplex y) * g y = P (ofComplex y) := by
    intro x hx
    apply divides (W := W ∘ ofComplex) (P := P ∘ ofComplex)
      ((UpperHalfPlane.mdifferentiable_iff.mp W.holo').analyticOnNhd isOpen_upperHalfPlaneSet x hx)
      (finiteOrder W hw x hx)
      ((UpperHalfPlane.mdifferentiable_iff.mp P.holo').analyticOnNhd isOpen_upperHalfPlaneSet x hx)
    intro n
    obtain ⟨F,hF⟩ := powers n
    exact ⟨F ∘ ofComplex, (UpperHalfPlane.mdifferentiable_iff.mp F.holo').analyticOnNhd isOpen_upperHalfPlaneSet x hx,
      funext fun y => hF (ofComplex y)⟩
  choose! g ag eg using germs
  refine ⟨fun z => g z z, ?_, fun z => ?_⟩
  · intro z
    rw [UpperHalfPlane.mdifferentiableAt_iff]
    apply (ag z z.im_pos).differentiableAt.congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,
      (ag z z.im_pos).eventually_analyticAt, (eg z z.im_pos).eventually_nhds] with y hy ay ey
    change 0 < y.im at hy
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hy]
    exact unique (P := P ∘ ofComplex) (finiteOrder W hw y hy)
      (ag y hy).continuousAt ay.continuousAt (eg y hy) ey
  · simpa using (eg z z.im_pos).self_of_nhds

private lemma cancel {N : ℕ} {w : ℤ} (W : ModularForm (G N) w) (hw : W ≠ 0)
    (f g : ℍ → ℂ) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z : ℍ, W z * f z = W z * g z) : f = g := by
  funext z
  by_contra ne
  apply finiteOrder W hw z z.im_pos
  rw [analyticOrderAt_eq_top]
  have pos : ContinuousAt ofComplex (z : ℂ) := (mdifferentiableAt_ofComplex z.im_pos).continuousAt
  have nz : ∀ᶠ t in 𝓝 z, (f - g) t ≠ 0 :=
    (cf.sub cg).continuousAt.eventually_ne (sub_ne_zero.mpr ne)
  rw [← ofComplex_apply z] at nz
  filter_upwards [pos.eventually nz] with y hy
  apply (mul_eq_zero.mp (show W (ofComplex y) * (f (ofComplex y) - g (ofComplex y)) = 0
    by rw [mul_sub, e, sub_self])).resolve_right
  exact hy

private lemma invariant {N : ℕ} {w : ℤ} (W : ModularForm (G N) w) (hw : W ≠ 0)
    (P : ModularForm (G N) (w+2)) (f : ℍ → ℂ) (hf : MDiff f) (e : ∀ z, W z * f z = P z)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) : f ∣[(2 : ℤ)] γ = f := by
  obtain ⟨A,hA,rfl⟩ := hγ
  apply cancel W hw _ _ (hf.slash _ _).continuous hf.continuous
  have prod : ⇑W * f = ⇑P := funext e
  have h : (⇑W * f) ∣[w+2] A = (⇑W * f) := by
    rw [prod]
    exact P.slash_action_eq' _ ⟨A,hA,rfl⟩
  rw [ModularForm.mul_slash_SL2, show ⇑W ∣[w] A = ⇑W from W.slash_action_eq' _ ⟨A,hA,rfl⟩] at h
  exact fun z => congrFun h z

/-- Recover the cusp form from its formal Fourier series. Uniform denominators for
all powers test holomorphy on the upper half plane. Uniform denominators after
division by powers of the discriminant test vanishing at every cusp. -/
theorem recover (N : ℕ) [NeZero N] (w : ℤ) (W : ModularForm (G N) w) (hw : W ≠ 0)
    (A : PowerSeries ℂ) (all : ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n : ℤ)*2),
      qExpansion 1 F = qExpansion 1 W * A^n)
    (m : ℕ) (hm : 0 < m) (vanish : ∀ n : ℕ,
      ∃ F : ModularForm (G N) (w + (n : ℤ)*((m : ℤ)*2-12)),
      qExpansion 1 F * qExpansion 1 ModularForm.discriminant ^ n = qExpansion 1 W * A ^ (m*n)) :
    ∃ f : CuspForm (G N) 2, qExpansion 1 f = A := by
  have hex : ∃ P : ModularForm (G N) (w+2), qExpansion 1 P = qExpansion 1 W * A := by
    simpa using all 1
  obtain ⟨P,hP⟩ := hex
  obtain ⟨f,hf,ef⟩ := quotient W hw P (QuotientIdentities.powers N w W A P hP all)
  have vanishes : ∀ n : ℕ, ∃ F : ModularForm (G N) (w + (n : ℤ)*((m : ℤ)*2-12)),
      ∀ z : ℍ, f z ^ (m*n) * W z = F z * ModularForm.discriminant z ^ n := by
    intro n
    obtain ⟨F, hF⟩ := QuotientIdentities.deltaPowers N w W A P hP m hm vanish n
    refine ⟨F, ?_⟩
    have eq := cancel W hw (fun z => f z ^ (m*n) * W z)
      (fun z => F z * ModularForm.discriminant z ^ n)
      ((hf.continuous.pow _).mul W.holo'.continuous)
      (F.holo'.continuous.mul (CuspForm.discriminant.holo'.continuous.pow n)) (by
        intro z
        by_cases hz : W z = 0
        · simp [hz]
        have h := hF z
        rw [← ef, mul_pow, mul_assoc, mul_assoc (W z ^ (m*n)) (F z)] at h
        exact congrArg (W z * ·) (mul_left_cancel₀ (pow_ne_zero _ hz) h))
    exact congrFun eq
  let g : CuspForm (G N) 2 := {
    toFun := f
    slash_action_eq' := invariant W hw P f hf ef
    holo' := hf
    zero_at_cusps' := QuotientCusps.cusp N w W hw f m hm vanishes }
  have per : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have nz := mt (ModularForm.qExpansion_eq_zero_iff one_pos per W).mp hw
  refine ⟨g, mul_left_cancel₀ nz ?_⟩
  rw [← ModularForm.qExpansion_mul_coe one_pos per W g, show ⇑W * ⇑g = ⇑P from funext ef, hP]

end QuotientForms
end
end

section
/-
# Semilinear descent with a variable modular denominator

The auxiliary denominator can have arbitrary complex coefficients. A linear
retraction over the algebraic numbers after rescaling one nonzero coefficient
allows us to descend its whole family of products simultaneously.
-/
open UpperHalfPlane
open scoped ModularForm MatrixGroups
namespace HasseProjection
noncomputable section

abbrev K := algebraicClosure ℚ ℂ
abbrev G (N : ℕ) := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

def project (u : ℂ →+ ℂ) (a : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => u (a.coeff n))

@[simp] lemma coeff_project (u : ℂ →+ ℂ) (a : PowerSeries ℂ) (n : ℕ) :
    (project u a).coeff n = u (a.coeff n) := PowerSeries.coeff_mk _ _

lemma project_rat (u : ℂ →+ ℂ) {a : PowerSeries ℂ}
    (ha : ∀ n, ∃ x : ℚ, a.coeff n = (x : ℂ)) (b : PowerSeries ℂ) :
    project u (b * a) = project u b * a := by
  ext n
  rw [coeff_project, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨r,hr⟩ := ha x.2
  rw [hr, coeff_project, mul_comm _ (r : ℂ), mul_comm _ (r : ℂ)]
  simpa only [Rat.smul_def] using map_rat_smul u r (b.coeff x.1)

lemma project_mul {u v : ℂ →+ ℂ} {a : PowerSeries ℂ}
    (ha : ∀ n y, u (a.coeff n * y) = v (a.coeff n) * u y) (b : PowerSeries ℂ) :
    project u (b * a) = project u b * project v a := by
  ext n
  rw [coeff_project, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coeff_project, coeff_project, mul_comm, ha, mul_comm]

lemma project_mul_pow {u v : ℂ →+ ℂ} {a : PowerSeries ℂ}
    (ha : ∀ n y, u (a.coeff n * y) = v (a.coeff n) * u y) (b : PowerSeries ℂ) (m : ℕ) :
    project u (b * a ^ m) = project u b * project v a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, project_mul ha, ih, mul_assoc, pow_succ]

lemma choose_projection (σ : K ≃ₐ[ℚ] K) (b : PowerSeries ℂ) (hb : b ≠ 0) :
    ∃ u v : ℂ →+ ℂ, project u b ≠ 0 ∧ v 1 = 1 ∧
      (∀ x : K, ∀ y, v ((x : ℂ) * y) = (σ x : ℂ) * v y) ∧
      (∀ x : K, ∀ y, u ((x : ℂ) * y) = (σ x : ℂ) * u y) := by
  obtain ⟨n,hn⟩ : ∃ n, b.coeff n ≠ 0 := by
    by_contra! h
    exact hb (by ext m; simp [h])
  let e := Algebra.linearMap K ℂ
  have inj : Function.Injective e := (algebraMap K ℂ).injective
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have r1 : r 1 = 1 := by
    have h := LinearMap.congr_fun hr 1
    change r (algebraMap K ℂ 1) = 1 at h
    rwa [map_one] at h
  let v : ℂ →+ ℂ := AddMonoidHom.mk' (fun y => (σ (r y) : ℂ))
    (by intro a b; simp)
  have hv : v 1 = 1 := by
    change (σ (r 1) : ℂ) = 1
    simp [r1]
  have hv' (x : K) (y : ℂ) : v ((x : ℂ) * y) = (σ x : ℂ) * v y := by
    have eq : r ((x : ℂ) * y) = x * r y := r.map_smul x y
    change (σ (r ((x : ℂ) * y)) : ℂ) = (σ x : ℂ) * (σ (r y) : ℂ)
    rw [eq, map_mul]
    rfl
  let u := AddMonoidHom.mk' (fun y : ℂ => v (y / b.coeff n)) (by intro y z; rw [add_div, map_add])
  refine ⟨u,v,?_,hv,hv',?_⟩
  · intro h
    have h' : v (b.coeff n / b.coeff n) = 0 := by
      have eq := congrArg (PowerSeries.coeff n) h
      rw [coeff_project,map_zero] at eq
      exact eq
    rw [div_self hn,hv] at h'
    exact one_ne_zero h'
  · intro x y
    change v ((x : ℂ) * y / b.coeff n) = (σ x : ℂ) * v (y / b.coeff n)
    rw [mul_div_assoc,hv']

lemma semilinear_all {N : ℕ} {u v : ℂ →+ ℂ} {a : PowerSeries ℂ}
    (h0 : a.coeff 0 = 0) (h1 : a.coeff 1 = 1)
    (recurrence : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
        a.coeff (q * n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * a.coeff (n / q) else 0) =
          a.coeff q * a.coeff n)
    (v1 : v 1 = 1) (σ : K ≃ₐ[ℚ] K)
    (hv : ∀ x : K, ∀ y, v ((x : ℂ) * y) = (σ x : ℂ) * v y)
    (hu : ∀ x : K, ∀ y, u ((x : ℂ) * y) = (σ x : ℂ) * u y)
    (x : ℕ → K) (hx : ∀ p : ℕ, p.Prime → (x p : ℂ) = a.coeff p) :
    ∀ n y, u (a.coeff n * y) = v (a.coeff n) * u y := by
  have mem (n : ℕ) : a.coeff n ∈ K := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [h0]; exact K.zero_mem
      by_cases he : n = 1
      · rw [he,h1]; exact K.one_mem
      obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd he
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
      rw [eq_sub_of_add_eq (recurrence p hp m hm)]
      apply K.sub_mem
      · rw [← hx p hp]
        exact K.mul_mem (x p).property (ih m hlt)
      split_ifs
      · exact K.zero_mem
      · exact K.mul_mem (K.natCast_mem p) (ih _ (lt_of_le_of_lt (Nat.div_le_self m p) hlt))
      · exact K.zero_mem
  intro n y
  let z : K := ⟨_,mem n⟩
  have h : v (a.coeff n) = (σ z : ℂ) := by simpa [v1] using hv z 1
  rw [h]
  exact hu z y

def Family (N : ℕ) [NeZero N] : Prop :=
  ∃ (w : ℤ) (W : ModularForm (G N) w), W ≠ 0 ∧
    ∀ (k : ℤ) (F : ModularForm (G N) k) (u : ℂ →+ ℂ),
    ∃ A : ModularForm (G N) (w+k),
      ∀ n : ℕ, (qExpansion 1 A).coeff n = u ((qExpansion 1 (W.mul F)).coeff n)

def Divide (N : ℕ) [NeZero N] : Prop :=
  ∀ f : CuspForm (G N) 2, ∃ m : ℕ, 0 < m ∧ ∃ h : ModularForm (G N) ((m : ℤ) * 2 - 12),
    qExpansion 1 h * qExpansion 1 ModularForm.discriminant = qExpansion 1 f ^ m

def Recover (N : ℕ) [NeZero N] : Prop :=
  ∀ (w : ℤ) (W : ModularForm (G N) w), W ≠ 0 → ∀ A : PowerSeries ℂ,
  (∀ n : ℕ, ∃ F : ModularForm (G N) (w + n*2),
    qExpansion 1 F = qExpansion 1 W * A^n) →
  ∀ m : ℕ, 0 < m →
  (∀ n : ℕ, ∃ F : ModularForm (G N) (w + n*((m : ℤ)*2-12)),
    qExpansion 1 F * qExpansion 1 ModularForm.discriminant ^ n =
      qExpansion 1 W * A ^ (m*n)) →
  ∃ f : CuspForm (G N) 2, qExpansion 1 f = A

lemma project_rat_pow (u : ℂ →+ ℂ) {a : PowerSeries ℂ}
    (ha : ∀ n, ∃ x : ℚ, a.coeff n = (x : ℂ)) (b : PowerSeries ℂ) (n : ℕ) :
    project u (b * a ^ n) = project u b * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, project_rat u ha, ih, mul_assoc]

lemma descend (N : ℕ) [NeZero N]
    (family : Family N) (divide : Divide N) (recover : Recover N)
    (rat : ∀ n, ∃ x : ℚ, (qExpansion 1 ModularForm.discriminant).coeff n = (x : ℂ))
    (f : CuspForm (G N) 2)
    (v : ℂ →+ ℂ)
    (transfer : ∀ b : PowerSeries ℂ, b ≠ 0 → ∃ u : ℂ →+ ℂ, project u b ≠ 0 ∧
      ∀ n y, u ((qExpansion 1 f).coeff n * y) = v ((qExpansion 1 f).coeff n) * u y) :
    ∃ h : CuspForm (G N) 2, qExpansion 1 h = project v (qExpansion 1 f) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  obtain ⟨w,W,hw,prod⟩ := family
  obtain ⟨u,hu,hmul⟩ := transfer (qExpansion 1 W)
    (mt (ModularForm.qExpansion_eq_zero_iff one_pos period W).mp hw)
  have aux (k : ℤ) (H : ModularForm (G N) k) :
      ∃ A : ModularForm (G N) (w+k), qExpansion 1 A = project u (qExpansion 1 W * qExpansion 1 H) := by
    obtain ⟨A,hA⟩ := prod k H u
    refine ⟨A,?_⟩
    rw [← ModularForm.qExpansion_mul one_pos period]
    ext n
    rw [coeff_project]
    exact hA n
  obtain ⟨B,hB⟩ := aux 0 1
  rw [ModularForm.qExpansion_one, mul_one] at hB
  let W' : ModularForm (G N) w := B.mcast (add_zero w)
  have Wexp : qExpansion 1 W' = project u (qExpansion 1 W) := hB
  have Wne : W' ≠ 0 := mt (ModularForm.qExpansion_eq_zero_iff one_pos period W').mpr
    (by rw [Wexp]; exact hu)
  obtain ⟨m,hm,D,hD⟩ := divide f
  refine recover w W' Wne _ ?_ m hm ?_
  · intro n
    obtain ⟨A,hA⟩ := aux _ ((f : ModularForm (G N) 2).pow n)
    refine ⟨A,?_⟩
    rw [hA, ModularForm.qExpansion_pow one_pos period,Wexp]
    exact project_mul_pow hmul _ n
  · intro n
    obtain ⟨A,hA⟩ := aux _ (D.pow n)
    refine ⟨A,?_⟩
    rw [hA, ModularForm.qExpansion_pow one_pos period, Wexp,
      ← project_rat_pow u rat, mul_assoc, ← mul_pow, hD, ← pow_mul]
    exact project_mul_pow hmul _ _

theorem conjugacy
    (family : ∀ N : ℕ, [NeZero N] → Family N)
    (divide : ∀ N : ℕ, [NeZero N] → Divide N)
    (recover : ∀ N : ℕ, [NeZero N] → Recover N)
    (rat : ∀ n, ∃ x : ℚ, (qExpansion 1 ModularForm.discriminant).coeff n = (x : ℂ)) :
    AllLevels.Transport := by
  intro M hM g a eigen x hx σ
  let : NeZero M := ⟨hM.ne'⟩
  have period : (1 : ℝ) ∈ (G M).strictPeriods := by simp [G]
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero g one_pos period
  obtain ⟨_,v,_,v1,hv,_⟩ := choose_projection σ 1 one_ne_zero
  have transfer (b : PowerSeries ℂ) (hb : b ≠ 0) : ∃ u : ℂ →+ ℂ, project u b ≠ 0 ∧
      ∀ n y, u ((qExpansion 1 g).coeff n * y) = v ((qExpansion 1 g).coeff n) * u y := by
    obtain ⟨u,_,hu,_,_,hm⟩ := choose_projection σ b hb
    exact ⟨u,hu,semilinear_all (N := M) (a := qExpansion 1 g) a0 eigen.1 eigen.2 v1 σ hv hm x hx⟩
  obtain ⟨f,hf⟩ := descend M (family M) (divide M) (recover M) rat g v transfer
  have coeff (n : ℕ) : (UpperHalfPlane.qExpansion 1 f).coeff n = v (a n) := by
    rw [hf, coeff_project]
  have prime (p : ℕ) (hp : p.Prime) : v (a p) = (σ (x p) : ℂ) := by
    rw [← hx p hp]
    simpa only [mul_one, v1] using hv (x p) 1
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · simp only [coeff, eigen.1, v1]
  · intro q hq n hn
    have eq := congrArg v (eigen.2 q hq n hn)
    rw [map_add, ← hx q hq, hv] at eq
    simp only [coeff, prime q hq]
    split_ifs at eq ⊢ <;> simpa only [← nsmul_eq_mul, map_nsmul, map_zero] using eq
  · intro p hp
    simp only [coeff, prime p hp]


end
end HasseProjection
end

theorem HasseProjection.unconditional : AllLevels.Transport :=
  HasseProjection.conjugacy
    (fun N _ => Lagrange.family N)
    (fun N _ => HighPower.divide N)
    (fun N _ => QuotientForms.recover N)
    LevelRational.discrat


/-
# Integral coefficient lattices via periods

The additive group of periods on Γ₀(N) is finitely generated by Schreier's
lemma. The q-expansion Hecke equations become identities of primitives up to
an additive constant. Taking differences cancels that constant and the
permutation of cosets shows the lattice of periods is Hecke-stable.
Dividing by a nonzero period finishes the proof.
-/

section
open scoped MatrixGroups UpperHalfPlane ModularForm Topology Pointwise
open Matrix UpperHalfPlane CongruenceSubgroup Filter Function SpecialLinearGroup
open ConjAct Metric

namespace HassePrimitive

noncomputable abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private theorem discPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      IsZeroAtImInfty F := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have hp : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  let g := cuspFunction h f
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := fun _ hz =>
    (ModularFormClass.differentiableAt_cuspFunction f hh hp (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh.ne')
  have hdiff : DifferentiableOn ℂ (fun q => dslope g 0 q / c) (Metric.ball 0 1) :=
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).mpr hg).div_const _
  obtain ⟨P, hP, hP'⟩ := hdiff.isExactOn_ball.with_val_at 0 0
  let F := fun z : ℍ => P (Periodic.qParam h z)
  refine ⟨F, ?_, ?_⟩
  · intro z
    have hq : HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * c) z := by
      simpa [Periodic.qParam, c] using! (((hasDerivAt_id' (z : ℂ)).const_mul
        (2 * Real.pi * Complex.I)).div_const (h : ℂ)).cexp
    have hm : Periodic.qParam h z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one hh z.im_pos)
    have hd := (hP' _ hm).comp (z : ℂ) hq
    have ha : Periodic.qParam h z * dslope g 0 (Periodic.qParam h z) = f z := by
      have h0 : g 0 = 0 := CuspFormClass.cuspFunction_apply_zero f hh hp
      simpa only [sub_zero, smul_eq_mul, h0,
        show g (Periodic.qParam h z) = f z from SlashInvariantFormClass.eq_cuspFunction f z hp hh.ne']
        using sub_smul_dslope g 0 (Periodic.qParam h z)
    rw [show dslope g 0 (Periodic.qParam h z) / c * (Periodic.qParam h z * c) =
      f z by field_simp; rwa [mul_comm]] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
    exact congrArg (P ∘ Periodic.qParam h) hw
  · have hct := (hP' 0 (Metric.mem_ball_self one_pos)).continuousAt
    have ht := hct.tendsto.comp (qParam_tendsto_atImInfty hh)
    rw [hP] at ht
    exact ht

private theorem boundedOfPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) :
    IsBoundedAtImInfty F := by
  obtain ⟨P, dP, hP⟩ := discPrimitive f
  have hp := (UpperHalfPlane.mdifferentiable_iff (f := P)).mp (fun z => mdifferentiableAt_iff.mpr (dP z).differentiableAt)
  have hf := (UpperHalfPlane.mdifferentiable_iff (f := F)).mp (fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt)
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
    (convex_halfSpace_im_gt 0).isPreconnected hf hp
    (fun _ hz => (dF ⟨_, hz⟩).deriv.trans (dP ⟨_, hz⟩).deriv.symm)
  have heq : F = P + Function.const ℍ a := by
    funext z
    simpa using ha (show 0 < (z : ℂ).im from z.im_pos)
  rw [heq]
  exact BoundedAtFilter.add hP.isBoundedAtImInfty (const_boundedAtFilter _ _)

private theorem boundedSlash {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) (g : SL(2, ℤ)) :
    IsBoundedAtImInfty (F ∣[(0 : ℤ)] g) := by
  have : ((toConjAct (g : GL (Fin 2) ℝ)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  refine boundedOfPrimitive (CuspForm.translate f g) _ fun z => ?_
  let B : GL (Fin 2) ℝ := g
  have hdet : B.val.det = 1 := by exact (g.map (Int.castRingHom ℝ)).property
  have hd := (hasStrictDerivAt_smul (g := B) (by rw [hdet]; norm_num) z).hasDerivAt
  have aux : HasDerivAt (F ∘ ofComplex) (f (B • z)) (↑(B • ofComplex (z : ℂ)) : ℂ) := by
    simpa using dF (B • z)
  have hs := aux.comp (z : ℂ) hd
  simp only [CuspForm.coe_translate, ModularForm.SL_slash_def]
  rw [hdet] at hs
  simpa [Function.comp_def, B, div_eq_mul_inv] using! hs

theorem primitive {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) (hf : (f : ℍ → ℂ) ≠ 0) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      ¬ (∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z) := by
  obtain ⟨F, dF, _⟩ := discPrimitive f
  refine ⟨F, dF, fun hinv => hf ?_⟩
  let m : ModularForm (G N) 0 := {
    toFun := F
    holo' := fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt
    slash_action_eq' := by
      intro B hB
      obtain ⟨g, hg, rfl⟩ := hB
      change F ∣[(0 : ℤ)] g = F
      funext z
      simpa [ModularForm.SL_slash_apply] using! hinv (mapGL ℝ g) ⟨g, hg, rfl⟩ z
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun g _ => boundedSlash f F dF g }
  obtain ⟨a, ha⟩ := ModularForm.eq_const_of_weight_zero m
  change F = Function.const ℍ a at ha
  funext z
  have h := dF z
  rw [ha] at h
  exact h.unique (hasDerivAt_const (z : ℂ) a)

end HassePrimitive
end

section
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
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace PeriodLattice

variable {N p : ℕ}

def A (B : Gamma0 N) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ B.val

lemma A_mem (B : Gamma0 N) : A B ∈ G N := ⟨B, B.property, rfl⟩

lemma diff_eq (u : ℍ → ℂ) (hu : ∀ z : ℍ, HasDerivAt (u ∘ ofComplex) 0 (z : ℂ))
    (z w : ℍ) : u z = u w := by
  have h := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (f := u ∘ ofComplex)
    (fun x hx => (hu ⟨x,hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => (hu ⟨x,hx⟩).deriv) z.im_pos w.im_pos
  simpa using h

lemma translate_deriv {f F : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (B : GL (Fin 2) ℝ) (hB : 0 < B.det.val) (z : ℍ) :
    HasDerivAt (fun x : ℂ => F (B • ofComplex x)) ((f ∣[(2 : ℤ)] B) z) (z : ℂ) := by
  have h : HasDerivAt (F ∘ ofComplex) (f (B • z))
      ((B • ofComplex z : ℍ) : ℂ) := by simpa using hF (B • z)
  have ht := h.comp (z : ℂ) (hasStrictDerivAt_smul (g := B) hB z).hasDerivAt
  have eq : (f ∣[(2 : ℤ)] B) z = f (B • z) * (B.val.det / denom B z ^ 2) := by
    have de : B.val.det = B.det.val := rfl
    rw [ModularForm.slash_def, de, abs_of_pos hB]; simp [UpperHalfPlane.σ, show 0 < B.val.det from hB, div_eq_mul_inv, mul_assoc]
  rw [eq]
  simpa only [Function.comp_def, ofComplex_apply] using ht

def v {N : ℕ} (F : ℍ → ℂ) (z₀ : ℍ) (B : Gamma0 N) : ℂ :=
  F (A B • z₀) - F z₀

lemma v_eq {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) (B : Gamma0 N) (z : ℍ) :
    F (A B • z) - F z = v F z₀ B := by
  apply diff_eq (fun w => F (A B • w) - F w) _ z z₀
  intro w
  have hd : 0 < (A B).det.val := by
    change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ B.val).det.val
    simp
  have h := (translate_deriv (f := ⇑f) hF (A B) hd w).sub (hF w)
  rw [SlashInvariantFormClass.slash_action_eq f _ (A_mem B), sub_self] at h
  exact h

def periods (N : ℕ) (F : ℍ → ℂ) (z₀ : ℍ) : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range (v (N := N) F z₀))

lemma fg_periods [NeZero N] {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) : (periods N F z₀).FG := by
  classical
  let : Group.FG SL(2, ℤ) :=
    ⟨⟨{ModularGroup.S, ModularGroup.T}, by
      simpa using _root_.SpecialLinearGroup.SL2Z_generators⟩⟩
  obtain ⟨S, hS⟩ := (inferInstance : Group.FG (Gamma0 N)).1
  have mul (B C : Gamma0 N) : v F z₀ (B*C) = v F z₀ B + v F z₀ C := by
    rw [← v_eq hF z₀ B (A C • z₀)]
    have h : A (B*C) = A B * A C := by simp [A]
    unfold v
    rw [h, mul_smul]
    abel
  have one : v F z₀ (1 : Gamma0 N) = 0 := by simp [v,A]
  let U := Submodule.span ℤ (v (N := N) F z₀ '' (S : Set (Gamma0 N)))
  refine (Submodule.fg_span (R := ℤ)
    (S.finite_toSet.image (v (N := N) F z₀))).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨B, rfl⟩
  have hb : B ∈ Subgroup.closure (S : Set (Gamma0 N)) := by rw [hS]; exact Subgroup.mem_top _
  change v F z₀ B ∈ U
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | one => rw [one]; exact U.zero_mem
  | mul x y _ _ hx hy => rw [mul]; exact U.add_mem hx hy
  | inv x _ hx =>
    have h := mul x⁻¹ x
    rw [inv_mul_cancel, one] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact U.neg_mem hx

lemma stable {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) {ι : Type} [Fintype ι] (d : ι → GL (Fin 2) ℝ)
    (hd : ∀ i, 0 < (d i).det.val)
    (hp : ∀ B : Gamma0 N, ∃ e : ι → ι, Function.Bijective e ∧ ∀ i,
      ∃ C ∈ G N, d i * A B = C * d (e i))
    (a : ℂ) (he : ∀ z : ℍ, (∑ i, ((f : ℍ → ℂ) ∣[(2 : ℤ)] d i) z) = a * f z) :
    ∀ y ∈ periods N F z₀, a * y ∈ periods N F z₀ := by
  have diff (z : ℍ) :
      (∑ i, F (d i • z)) - a * F z = (∑ i, F (d i • z₀)) - a * F z₀ := by
    apply diff_eq (fun w => (∑ i, F (d i • w)) - a * F w) _ z z₀
    intro w
    have h := (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i x => F (d i • ofComplex x))
      (A' := fun i => ((f : ℍ → ℂ) ∣[(2 : ℤ)] d i) w)
      (fun i _ => translate_deriv (f := ⇑f) hF _ (hd i) w)).sub ((hF w).const_mul a)
    rw [he,sub_self] at h
    exact h
  let P := periods N F z₀
  intro y hy
  change y ∈ Submodule.span ℤ _ at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B,rfl⟩ := hy
    obtain ⟨e, bij, rel⟩ := hp B
    have h := diff (A B • z₀)
    have re : (∑ i, F (d (e i) • z₀)) = ∑ i, F (d i • z₀) :=
      Equiv.sum_comp (Equiv.ofBijective e bij) (fun j => F (d j • z₀))
    have eq : a * v F z₀ B = ∑ i, (F (d i • A B • z₀) - F (d (e i) • z₀)) := by
      rw [Finset.sum_sub_distrib, re, v, mul_sub]
      linear_combination -h
    rw [eq]
    apply P.sum_mem
    intro i _
    obtain ⟨_,⟨C,hC,rfl⟩,r⟩ := rel i
    rw [← mul_smul, r, mul_smul]
    change F (A (⟨C,hC⟩ : Gamma0 N) • d (e i) • z₀) - _ ∈ _
    rw [v_eq hF z₀]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => rw [mul_zero]; exact P.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact P.add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact P.smul_mem r hx

lemma finish (a : ℕ → ℂ) (ha : a 1 = 1)
    (hr : ∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      a (q * n) + (if q ∣ N then 0 else if q ∣ n then (q : ℂ) * a (n / q) else 0) =
      a q * a n)
    (P : Submodule ℤ ℂ) (fg : P.FG) (v₀ : ℂ) (hne : v₀ ≠ 0) (hv : v₀ ∈ P)
    (hs : ∀ q : ℕ, q.Prime → ∀ x ∈ P, a q * x ∈ P) :
    (Submodule.span ℤ (a '' Set.Ioi 0)).FG := by
  have h (n : ℕ) (hn : 0 < n) : a n * v₀ ∈ P := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 1
      · rw [he, ha, one_mul]; exact hv
      let q := n.minFac
      have hq := Nat.minFac_prime he
      have hd : q ∣ n := Nat.minFac_dvd n
      let k := n / q
      have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
      have hlt : k < n := Nat.div_lt_self hn hq.one_lt
      have hqk : q*k = n := Nat.mul_div_cancel' hd
      have r := hr q hq k hk
      rw [hqk] at r
      rw [eq_sub_of_add_eq r, sub_mul, mul_assoc]
      apply P.sub_mem (hs q hq _ (ih k hlt hk))
      split
      · rw [zero_mul]; exact P.zero_mem
      split
      · next hdiv =>
        have hpos := Nat.div_pos (Nat.le_of_dvd hk hdiv) hq.pos
        rw [mul_assoc]
        simpa only [zsmul_eq_mul, Int.cast_natCast] using
          P.smul_mem (q : ℤ) (ih _ ((Nat.div_le_self k q).trans_lt hlt) hpos)
      · rw [zero_mul]; exact P.zero_mem
  let l := LinearMap.mulRight ℤ v₀⁻¹
  apply (fg.map l).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨_,h n hn,show a n * v₀ * v₀⁻¹ = a n by field_simp⟩
end PeriodLattice
end
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets Function.Periodic
noncomputable section
namespace PeriodLattice
variable {p N : ℕ} [NeZero N] [NeZero p]

lemma detE : 0 < (E p).det.val := by
  change 0 < (E p).val.det
  simp [matrixE, Matrix.det_fin_two, NeZero.pos p]

lemma actE (z : ℍ) : ((E p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  rw [coe_smul_of_det_pos (detE (p:=p))]
  simp [num, denom, matrixE]

lemma slashE (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] E p) z = p * f (E p • z) := by
  have det : (E p).det.val = p := by
    change (E p).val.det = _
    simp [matrixE, Matrix.det_fin_two]
  rw [ModularForm.slash_def]
  simp [UpperHalfPlane.σ, denom, matrixE, det, NeZero.pos p, mul_comm]

lemma q_pow_E (z : ℍ) : qParam 1 ((E p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
  simp only [qParam, actE, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma hasSumD (f : CuspForm (G N) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff (p*n) * qParam 1 z ^ n)
      (∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) z) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  simp only [slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow] using S'

lemma hasSumE (f : CuspForm (G N) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p)
      else 0) * qParam 1 z ^ n) (((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  rw [slashE]
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
      pow_mul, q_pow_E, mul_assoc] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (E p • z)).mul_left (p : ℂ)
  · intro m hm
    have h : ¬ p ∣ m := fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)
    simp [h]

lemma prime_action (f : CuspForm (G N) 2) (r : ∀ n : ℕ, 0 < n →
      (qExpansion 1 f).coeff (p*n) +
        (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) =
        (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) (z : ℍ) :
    (∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) z) +
        (if p ∣ N then 0 else ((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) =
      (qExpansion 1 f).coeff p * f z := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have S := (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period z).mul_left
    ((qExpansion 1 f).coeff p)
  have S' : HasSum (fun n : ℕ =>
      (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0)
          * qParam 1 z ^ n) (if p ∣ N then 0 else ((f : ℍ → ℂ) ∣[(2 : ℤ)] E p) z) := by
    by_cases h : p ∣ N
    · simp only [if_pos h,zero_mul]; exact hasSum_zero
    · simp only [if_neg h]; exact hasSumE f z
  refine ((hasSumD f z).add S').unique ?_
  apply S.congr_fun
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f (by norm_num : (0 : ℝ) < 1) period]
  · rw [← add_mul, r n hn, mul_assoc]
end PeriodLattice
end


open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets Function.Periodic
noncomputable section
namespace PeriodLattice

theorem lattice
    (primitive : ∀ {N : ℕ} [NeZero N] (f : CuspForm (G N) 2), (f : ℍ → ℂ) ≠ 0 →
      ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
        ¬ (∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z))
    (good : ∀ {p N : ℕ} [NeZero p] (A : SL(2, ℤ)), A ∈ Gamma0 N → p.Prime → ¬ p ∣ N →
      ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
        ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i)) :
    AllLevels.FiniteSpan := by
  intro N hN f a hf
  let : NeZero N := ⟨hN.ne'⟩
  have hnz : (f : ℍ → ℂ) ≠ 0 := by
    intro h
    have h1 := hf.1
    change (qExpansion 1 f).coeff 1 = 1 at h1
    simp [h, qExpansion_zero] at h1
  obtain ⟨F,hF,hne⟩ := primitive f hnz
  push Not at hne
  obtain ⟨_,⟨B,hB,rfl⟩,z₀,hz₀⟩ := hne
  let B₀ : Gamma0 N := ⟨B,hB⟩
  refine finish a hf.1 hf.2 (periods N F z₀) (fg_periods (f:=f) hF z₀)
    (v F z₀ B₀) (sub_ne_zero.mpr hz₀) (Submodule.subset_span ⟨B₀,rfl⟩) ?_
  intro p hp
  let : NeZero p := ⟨hp.ne_zero⟩
  have hd (i : Fin p) : 0 < (D i).det.val := by rw [detD]; exact_mod_cast hp.pos
  by_cases h : p ∣ N
  · apply stable (f:=f) hF z₀ D hd (fun C => permute C.val C.property h)
    intro z
    simpa only [if_pos h, add_zero] using prime_action f (hf.2 p hp) z
  · have hd' : ∀ i : Option (Fin p), 0 < (Dext i).det.val := by
      rintro (_|i)
      · exact detE
      · exact hd i
    apply stable (f:=f) hF z₀ Dext hd' (fun C => good C.val C.property hp h)
    intro z
    rw [Fintype.sum_option,add_comm]
    simpa only [Dext, if_neg h] using prime_action f (hf.2 p hp) z

end PeriodLattice
end
end

theorem PeriodLattice.finiteSpan : AllLevels.FiniteSpan :=
  PeriodLattice.lattice (@HassePrimitive.primitive) (@GoodCosets.permute_good)


end AllLevels

namespace AllLevels
open Primitive

def Strong : Prop :=
  ∀ M : ℕ, 0 < M → ∀ f g : Form M, Eigen f → New f → Eigen g → New g →
    ∀ B : ℕ, 0 < B →
      (∀ p : ℕ, p.Prime → ¬ p ∣ B → coeff f p = coeff g p) → f = g

lemma all_integral (lattice : FiniteSpan) {M : ℕ} (hM : 0 < M)
    {f : Form M} (hf : Eigen f) (q : ℕ) (hq : q.Prime) : IsIntegral ℤ (coeff f q) :=
  integral_of_span (M := M) (coeff f) hf.1 hf.2 (lattice M hM f hf) q hq

lemma lift_system (lattice : FiniteSpan) {M : ℕ} (hM : 0 < M) {f : Form M} (hf : Eigen f) :
    ∃ x : ℕ → algebraicClosure ℚ ℂ, ∀ q : ℕ, q.Prime → (x q : ℂ) = coeff f q := by
  refine ⟨fun q => if h : q.Prime then
    ⟨coeff f q, mem_algebraicClosure_iff'.mpr (all_integral lattice hM hf q h).tower_top⟩
    else 0, ?_⟩
  intro q hq
  simp only [dif_pos hq]

/-- Primitivity survives conjugation. -/
lemma new_conjugate (lattice : FiniteSpan) (conjugate : Transport)
    {M : ℕ} {f g : Form M} (nf : New f)
    (x : ℕ → algebraicClosure ℚ ℂ) (hx : ∀ p : ℕ, p.Prime → (x p : ℂ) = coeff f p)
    (σ : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ))
    (he : ∀ p : ℕ, p.Prime → coeff g p = (σ (x p) : ℂ)) : New g := by
  intro D hD hd lt k hk agree
  obtain ⟨y,hy⟩ := lift_system lattice hD hk
  obtain ⟨j,hj,cj⟩ := conjugate D hD k hk y hy σ.symm
  apply nf D hD hd lt j hj
  intro p hp hn
  have eq : y p = σ (x p) := by
    apply Subtype.ext
    exact (hy p hp).trans ((agree p hp hn).trans (he p hp))
  change (UpperHalfPlane.qExpansion 1 j).coeff p = coeff f p
  refine (cj p hp).trans ?_
  rw [eq, σ.symm_apply_apply, hx p hp]

/-- Strong multiplicity on primitive forms over the same level suffices. -/
lemma prime_integral (lattice : FiniteSpan) (conjugate : Transport) (rigid : Strong)
    {M : ℕ} (hM : 0 < M) {f : Form M} (hf : Eigen f) (nf : New f) (away : AwayIntegral f)
    (p : ℕ) (hp : p.Prime) : ∃ z : ℤ, coeff f p = (z : ℂ) := by
  obtain ⟨B,hB,ha⟩ := away
  obtain ⟨x,hx⟩ := lift_system lattice hM hf
  let K := algebraicClosure ℚ ℂ
  let : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)
  let : IsGalois ℚ K :=
    { to_isSeparable := (IsAlgClosure.isAlgebraic (R := ℚ) (K := K)).isSeparable_of_perfectField
      to_normal := IsAlgClosure.normal ℚ K }
  apply (all_integral lattice hM hf p hp).exists_int_iff_exists_rat.mp
  have hfix : x p ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g, hg, hb⟩ := conjugate M hM f hf x hx σ
    have ng : New g := new_conjugate lattice conjugate nf x hx σ hb
    have eq : g = f := by
      apply rigid M hM g f hg ng hf nf B hB
      intro q hq hqB
      obtain ⟨z, hz⟩ := ha q hq hqB
      have hz' : x q = (z : K) := by
        apply Subtype.ext
        change (x q : ℂ) = K.val (z : K)
        rw [map_intCast, hx q hq]
        exact hz
      change (UpperHalfPlane.qExpansion 1 g).coeff q = coeff f q
      refine (hb q hq).trans ?_
      rw [hz', map_intCast]
      change K.val (z : K) = _
      rw [map_intCast]
      exact hz.symm
    subst g
    apply Subtype.ext
    exact (hb p hp).symm.trans (hx p hp).symm
  obtain ⟨r, hr⟩ := hfix
  refine ⟨r, ?_⟩
  change coeff f p = (r : ℂ)
  rw [← hx p hp, ← hr]
  exact K.val.commutes r |>.trans (by simp)

lemma integral_from_primes {M : ℕ} {f : Form M} (hf : Eigen f)
    (h : ∀ p : ℕ, p.Prime → ∃ z : ℤ, coeff f p = (z : ℂ)) (n : ℕ) :
    ∃ z : ℤ, coeff f n = (z : ℂ) := by
  let R := (Int.castRingHom ℂ).range
  suffices h : coeff f n ∈ R by
    obtain ⟨z,hz⟩ := h
    exact ⟨z,hz.symm⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have per : (1 : ℝ) ∈ (HasseWeilUp.G M).strictPeriods := by simp [HasseWeilUp.G]
      have h₀ : coeff f 0 = 0 := CuspFormClass.qExpansion_coeff_zero f one_pos per
      rw [h₀]
      exact R.zero_mem
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    by_cases h1 : n = 1
    · rw [h1,hf.1]
      exact R.one_mem
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd h1
    let m := n / q
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hp d) hq.pos
    have lt : m < n := Nat.div_lt_self hp hq.one_lt
    have e := eq_sub_of_add_eq (hf.2 q hq m hm)
    rw [show q*m = n from Nat.mul_div_cancel' d] at e
    rw [e]
    apply R.sub_mem
    · obtain ⟨z,hz⟩ := h q hq
      exact R.mul_mem ⟨z,hz.symm⟩ (ih m lt)
    split_ifs
    · exact R.zero_mem
    · exact R.mul_mem ⟨q, by simp⟩ (ih _ ((Nat.div_lt_self hm hq.one_lt).trans lt))
    · exact R.zero_mem

theorem integral_of_multiplicity (rigid : Strong) (M : ℕ) (hM : 0 < M)
    (f : Form M) (hf : Eigen f) (nf : New f) (away : AwayIntegral f) :
    ∀ n : ℕ, ∃ z : ℤ, coeff f n = (z : ℂ) :=
  integral_from_primes hf (prime_integral PeriodLattice.finiteSpan
    HasseProjection.unconditional rigid hM hf nf away)

end AllLevels

theorem AllLevels.finish (rigid : AllLevels.Strong) : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro M hM f a hf nf away
  exact AllLevels.integral_of_multiplicity rigid M hM f hf nf away

end IntegralTransport

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1.H1 :=
  IntegralTransport.AllLevels.finish GeneralLevel.Primitive.multiplicity

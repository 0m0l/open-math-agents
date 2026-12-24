import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Recovering conductor support from the local Hecke relation

Parts of the finite field and modular arguments are adapted from the
Hasse–Weil development by @drdedge. The local tangent calculations
also credit @mnewlin, @kaleidoKurt and @paulogeyer.
-/

namespace CheckIntegral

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
namespace AllHasseWeilUp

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

end AllHasseWeilUp
end
end PartUp

section LiftPrime

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open AllHasseWeilUp
noncomputable section
namespace AllWeakModularity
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

end AllWeakModularity
end
end LiftPrime
namespace AllPrimitive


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


end AllPrimitive


/-
# Vanishing at lower levels

The good Hecke construction and simultaneous eigenvector extraction adapt
the local multiplicity-one work (Combined.lean), generalised here to all
positive levels. No diagonalisation assumption is needed at bad primes.
-/

namespace AllHasseDimension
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
end AllHasseDimension
section Block2
/- The good-prime Hecke representatives are permuted under the right action of Γ₀(N). -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup AllHasseWeilUp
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
The level raising maps below are adapted from AllWeakModularity.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open AllHasseWeilUp GoodCosets
noncomputable section
namespace HasseHecke
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]


open AllWeakModularity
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
    shifted_coeff, AllHasseWeilUp.coeff]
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
open AllHasseWeilUp UpperHalfPlane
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
  obtain ⟨V, hfin, zero, image⟩ := AllHasseDimension.arbitraryFinite D hD
  have st : ∀ p : ℕ, p.Prime → ∀ a ∈ V, T D p a ∈ V := by
    intro p hp a ha
    obtain ⟨f, rfl⟩ := (image _).mp ha
    apply (image _).mpr
    by_cases hd : p ∣ D
    · let : NeZero p := ⟨hp.ne_zero⟩
      let g := AllHasseWeilUp.up f hd
      have hg := AllHasseWeilUp.coeff f hd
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

namespace AllPrimitive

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


end AllPrimitive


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
open Matrix UpperHalfPlane CongruenceSubgroup AllHasseWeilUp GoodCosets HasseHecke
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
open Matrix UpperHalfPlane CongruenceSubgroup AllHasseWeilUp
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
      refine OnePoint.IsZeroAt.add ?_ (AllHasseWeilUp.zero f hc')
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
open Matrix UpperHalfPlane AllHasseWeilUp HasseHecke GoodCosets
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
  rw [AllHasseWeilUp.coeff]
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

namespace AllPrimitive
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

end AllPrimitive

/-
# Vanishing at primes whose square divides the level

For p ∣ N the operator Uₚ from level pN lands in level N. The coset
calculation adapts AllHasseWeilUp.permute from Uniform.lean. Its lower left
entry p c is divisible by pN even though c need only be divisible by N.
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup AllHasseWeilUp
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
    apply AllHasseWeilUp.zero f
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma lower_coeff [NeZero N] (f : CuspForm (G (p * N)) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (lower f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) :=
  AllHasseWeilUp.coeff f (dvd_mul_right p N) n

open AllPrimitive

/-- A nonzero Uₚ eigenvalue at p² ∣ level would realise the same
normalised sequence at the proper divisor level/p. -/
theorem vanish_mul (N : ℕ) [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (f : CuspForm (G (p*N)) 2) (h : Eigen f)
    (hnew : New f) : AllPrimitive.coeff f p = 0 := by
  by_contra hz
  let g : CuspForm (G N) 2 := (AllPrimitive.coeff f p)⁻¹ • lower f hpN
  have eq (n : ℕ) (hn : 0 < n) : AllPrimitive.coeff g n = AllPrimitive.coeff f n := by
    have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
    change (qExpansion 1 ((AllPrimitive.coeff f p)⁻¹ • lower f hpN : CuspForm (G N) 2)).coeff n = _
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos period, PowerSeries.coeff_smul,
      lower_coeff, smul_eq_mul]
    have e := h.2 p hp n hn
    rw [if_pos (dvd_mul_right p N), add_zero] at e
    change (AllPrimitive.coeff f p)⁻¹ * AllPrimitive.coeff f (p * n) = _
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
    (q : ℕ) (hq : q.Prime) (hsq : q^2 ∣ N) : AllPrimitive.coeff f q = 0 := by
  obtain ⟨M, hM⟩ := hsq
  rw [pow_two, mul_assoc] at hM
  subst N
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (q * M) := ⟨fun z => by simp [z] at hN⟩
  exact vanish_mul (q * M) hq (dvd_mul_right q M) f h hnew

end ESAtPrimes
end

end GeneralLevel
end CheckIntegral

namespace CheckH2Local

-- Credit: @drdedge

/-
The finite-field argument is adapted from the local torsion comparison
proof by @drdedge. Here its conclusion identifies a projected Hecke
eigenvalue rather than a residual representation.
-/

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace ESGood



/-
# The Frobenius equation via translated fibers

Compare x(F(P)) and x(P+A) for A not equal to its inverse. The two
translated fibers of F−1 and F+1 have 2q+2 distinct points between them.
A polynomial graph through them meets the curve additionally at A twice.
The ideal class of this intersection gives a sum identity, including when
A itself occurs in one of the fibers. Applying it to A = F²(T)−T yields
the trace formula by surjectivity of doubling, also in characteristic two.
-/
noncomputable section
namespace TraceEq
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
open scoped Classical nonZeroDivisors
section
variable {K : Type} [Field K] (W : Affine K)

open Ideal
lemma pairMul {R : Type} [CommRing R] (a b y r : R)
    (hc : IsCoprime a r) (h : r*y ∈ Ideal.span {a,y} * Ideal.span {b,y}) :
    Ideal.span {a,y} * Ideal.span {b,y} = Ideal.span {a*b,y} := by
  have ay : a*y ∈ Ideal.span {a,y} * Ideal.span {b,y} :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨s,t,st⟩ := hc
  have hy : y ∈ Ideal.span {a,y} * Ideal.span {b,y} := by
    have e : y = s*(a*y)+t*(r*y) := by rw [← mul_assoc,← mul_assoc,← add_mul,st,one_mul]
    have m := Ideal.add_mem _ (Ideal.mul_mem_left _ s ay) (Ideal.mul_mem_left _ t h)
    rwa [← e] at m
  refine le_antisymm ?_ ?_
  · rw [span_pair_mul_span_pair]
    have hy' : y ∈ Ideal.span {a*b,y} := Ideal.subset_span (by simp)
    rw [span_le]
    rintro x (rfl|rfl|rfl|h)
    · exact subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ hy'
    · exact Ideal.mul_mem_right _ _ hy'
    · have : x = y*y := h
      rw [this]; exact Ideal.mul_mem_left _ _ hy'
  · rw [span_insert, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
    exact ⟨Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),hy⟩

def ev : K[X] →+* W.CoordinateRing := (CoordinateRing.mk W).comp Polynomial.C

def sectionIdeal (f p : K[X]) := Ideal.span {ev W p, YClass W f}

lemma eqJoint (f : K[X]) (a : K) :
    XYIdeal W a (C (f.eval a)) = sectionIdeal W f (X-C a) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a)
  have e : YClass W (C (f.eval a)) = YClass W f + ev W (X-C a) * ev W q := by
    rw [← map_mul,← hq]
    simp only [YClass,ev,RingHom.comp_apply,map_sub]
    ring
  rw [XYIdeal,e]
  exact Ideal.span_pair_add_left_mul _ _ _

def inter (f : K[X]) := f^2 + (C W.a₁ * X+C W.a₃)*f -
  (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)

def tangent (f : K[X]) := 2*f+(C W.a₁ * X+C W.a₃)

lemma curveEq (f : K[X]) :
    ev W (inter W f) = -(YClass W f + ev W (tangent W f))*YClass W f := by
  have e : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  simp only [Affine.polynomial,ev,inter,YClass,tangent,RingHom.comp_apply,map_sub,map_add,map_mul,map_pow,map_ofNat] at *
  linear_combination e

lemma copEv (p : K[X]) (a : K) (ha : p.eval a ≠ 0) :
    IsCoprime (ev W (X-C a)) (ev W p) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  apply IsCoprime.map _ (ev W)
  refine ⟨-q*C (p.eval a)⁻¹,C (p.eval a)⁻¹,?_⟩
  calc
    _ = C (p.eval a)⁻¹ * (p-(X-C a)*q) := by ring
    _ = 1 := by rw [← hq,sub_sub_cancel,← map_mul,inv_mul_cancel₀ ha,map_one]

lemma prodJoint (f p : K[X]) (a : K)
    (dv : (X-C a)*p ∣ inter W f)
    (n : p.eval a ≠ 0 ∨ (tangent W f).eval a ≠ 0) :
    sectionIdeal W f (X-C a) * sectionIdeal W f p = sectionIdeal W f ((X-C a)*p) := by
  unfold sectionIdeal
  rw [map_mul]
  rcases n with n|n
  · apply pairMul _ _ _ _ (copEv W p a n)
    rw [mul_comm]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  apply pairMul _ _ _ _ (copEv W _ _ n)
  obtain ⟨c,hc⟩ := dv
  have e := curveEq W f
  rw [hc,map_mul,map_mul] at e
  rw [show ev W (tangent W f) * YClass W f =
      -((ev W (X-C a)*ev W p)*ev W c) - YClass W f*YClass W f by linear_combination e]
  exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_right _ _
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))))
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

lemma principal (f p : K[X]) (c : K) (hc : c ≠ 0) (h : inter W f = C c * p) :
    sectionIdeal W f p = YIdeal W f := by
  have e := curveEq W f
  rw [h,map_mul] at e
  have u : IsUnit (ev W (C c)) := (isUnit_iff_ne_zero.mpr hc).map ((ev W).comp C)
  have d : YClass W f ∣ ev W (C c) * ev W p := ⟨_, e.trans (mul_comm ..)⟩
  rw [u.dvd_mul_left] at d
  rw [sectionIdeal,YIdeal,span_insert,sup_eq_right,span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  exact d

variable {ι : Type} [Fintype ι]
def fac (x : ι → K) (s : Finset ι) := ∏ i ∈ s, (X - C (x i))

lemma facDvd (x : ι → K) (hx : Function.Injective x) (p : K[X]) (h : ∀ i, p.eval (x i) = 0) :
    fac x Finset.univ ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hij)))
  · intro i _
    exact dvd_iff_isRoot.mpr (h i)

lemma facEq (x : ι → K) (hx : Function.Injective x) (p : K[X])
    (h : ∀ i, p.eval (x i) = 0) (d : p.natDegree = Fintype.card ι) (hp : p ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ p = C c * fac x Finset.univ := by
  obtain ⟨r,e⟩ := facDvd x hx p h
  have a := (mul_ne_zero_iff.mp (e ▸ hp : fac x Finset.univ*r ≠ 0))
  rw [e,natDegree_mul a.1 a.2] at d
  have df : (fac x Finset.univ).natDegree = Fintype.card ι := by
    unfold fac
    rw [natDegree_prod _ _ (by intros; exact X_sub_C_ne_zero _)]
    simp
  have dr := eq_C_of_natDegree_eq_zero (p := r) (by omega)
  refine ⟨r.coeff 0,fun h => a.2 (by rw [dr,h,map_zero]),?_⟩
  rw [← dr,mul_comm,e]

lemma jointAll (x : ι → K) (hx : Function.Injective x) (f : K[X]) (a : K)
    (ha : (tangent W f).eval a ≠ 0)
    (dvd : fac x Finset.univ * (X-C a)^2 ∣ inter W f)
    (s : Finset ι) :
    (∏ i ∈ s, XYIdeal W (x i) (C (f.eval (x i)))) * (XYIdeal W a (C (f.eval a)))^2 =
      sectionIdeal W f (fac x s * (X-C a)^2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,fac,one_mul,eqJoint,pow_two]
    apply prodJoint W f (X-C a) a _ (Or.inr ha)
    rw [← pow_two]
    exact dvd_trans (dvd_mul_left _ _) dvd
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc,ih,eqJoint,show fac x (insert i s) =
      (X-C (x i))*fac x s by simp [fac,hi],mul_assoc]
    apply prodJoint
    · rw [← mul_assoc]
      have dh : fac x (insert i s) ∣ fac x Finset.univ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
      rw [show fac x (insert i s) = (X-C (x i))*fac x s by simp [fac,hi]] at dh
      exact dvd_trans (mul_dvd_mul dh (dvd_refl _)) dvd
    by_cases e : x i = a
    · right; rwa [e]
    left
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    apply mul_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr e))
    rw [fac,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
      rw [eval_sub,eval_X,eval_C]; exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction)))

open FractionalIdeal
lemma idealSum (P : ι → W.Point) (A : W.Point)
    (I : ι → Ideal W.CoordinateRing) (J : Ideal W.CoordinateRing)
    (U : ι → (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (V : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (u : ∀ i, (U i).val = I i) (v : V.val = J)
    (p : ∀ i, (Point.toClass (P i)).toMul = ClassGroup.mk W.FunctionField (U i))
    (a : (Point.toClass A).toMul = ClassGroup.mk W.FunctionField V)
    (y : W.CoordinateRing) (hy : y ≠ 0) (e : (∏ i, I i) * J^2 = Ideal.span {y}) :
    (∑ i, P i) + (A+A) = 0 := by
  have coe : ((∏ i, U i)*V^2).val = ((∏ i, I i)*J^2 : Ideal W.CoordinateRing) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,v,coeIdeal_mul,← coeIdeal_pow]
    congr 1
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Units.val_mul,ih,u,coeIdeal_mul]
  apply (Point.toClass_eq_zero _).mp
  rw [map_add,map_add,map_sum]
  apply Additive.toMul.injective
  rw [toMul_add,toMul_add,toMul_sum,toMul_zero]
  simp only [p,a,← map_prod,← map_pow,← map_mul,← pow_two]
  exact (ClassGroup.mk_eq_one_of_coe_ideal coe).mpr ⟨y,hy,e⟩

lemma abel (P : ι → W.Point) (A : W.Point)
    (f : K[X]) (a : K) (x : ι → K) (hx : Function.Injective x)
    (ha : (tangent W f).eval a ≠ 0)
    (aP : ∃ h, A = .some a (f.eval a) h)
    (pt : ∀ i, ∃ h, P i = .some (x i) (f.eval (x i)) h)
    (c : K) (hc : c ≠ 0) (e : inter W f = C c * (fac x Finset.univ * (X-C a)^2)) :
    (∑ i, P i) + (A+A) = 0 := by
  obtain ⟨g,rfl⟩ := aP
  choose h ph using pt
  have dv : fac x Finset.univ * (X-C a)^2 ∣ inter W f := by rw [e]; exact dvd_mul_left _ _
  refine idealSum W P _ _ _ (fun i => XYIdeal' (W := W) (h i)) (XYIdeal' (W := W) g)
    (fun i => XYIdeal'_eq (h i)) (XYIdeal'_eq g) ?_ rfl _ (YClass_ne_zero (W' := W) f) ?_
  · intro i
    rw [ph i]
    rfl
  · exact (jointAll W x hx f a ha dv Finset.univ).trans (principal W f _ c hc e)
end
section
variable {K : Type} [Field K] (W : Affine K)

def c (a b : K) := b - W.negY a b
def L (a b : K) := 3*a^2 + 2*W.a₂*a + W.a₄ - W.a₁*b
def M (a b : K) (q : ℕ) : K[X] :=
  C (c W a b)⁻¹ * (C (L W a b) - (X^q - C a)*(X-C a))
def Fline (a b : K) (q : ℕ) := C b + (X-C a)*M W a b q
def fiber (a b : K) (q : ℕ) := M W a b q ^ 2 + C W.a₁ * M W a b q -
  C W.a₂ - X - C a - X^q

lemma fiberDegree (a b : K) (hc : c W a b ≠ 0) (q : ℕ) (hq : 1 < q) :
    (fiber W a b q).natDegree = 2*q+2 := by
  have dm : (M W a b q).natDegree = q+1 := by
    rw [M,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)),
      ← natDegree_neg,neg_sub]
    have nx : (X^q - C a) ≠ 0 := by
      intro e
      have v := natDegree_X_pow_sub_C (n := q) (r := a)
      rw [e,natDegree_zero] at v
      omega
    have deg := natDegree_mul nx (X_sub_C_ne_zero a)
    rw [natDegree_X_pow_sub_C,natDegree_X_sub_C] at deg
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [deg,natDegree_C]; omega),deg]
  have d₁ := natDegree_C_mul_le W.a₁ (M W a b q)
  have d₂ := natDegree_pow (M W a b q) 2
  have d₃ := natDegree_add_eq_left_of_natDegree_lt (show
    (C W.a₁*M W a b q).natDegree < (M W a b q^2).natDegree by omega)
  rw [fiber,natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,
    natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,d₃,d₂,dm]
  all_goals repeat' rw [natDegree_sub_eq_left_of_natDegree_lt]
  all_goals first | omega | simp only [natDegree_X_pow,natDegree_X,natDegree_C,d₃,d₂,dm]; omega

lemma fiberInter (a b : K) (hab : W.Equation a b) (hc : c W a b ≠ 0) (q : ℕ) :
    inter W (Fline W a b q) = fiber W a b q * (X-C a)^2 := by
  have cm : C (c W a b) * M W a b q = C (L W a b) - (X^q-C a)*(X-C a) := by
    rw [M,← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have eb := congrArg C ((equation_iff ..).mp hab)
  simp only [c,L,negY,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at cm eb
  rw [inter,Fline,fiber]
  linear_combination eb + (X-C a)*cm

lemma lineSlope {a b x y : K} (hab : W.Equation a b) (hc : c W a b ≠ 0)
    (hxy : W.Equation x y) (ne : ¬ (x=a ∧ y = W.negY a b)) (q : ℕ)
    (e : W.addX x a (W.slope x a y b) = x^q) :
    (M W a b q).eval x = W.slope x a y b ∧ (Fline W a b q).eval x = y ∧
      (fiber W a b q).eval x = 0 := by
  have es : y = b+(x-a)*W.slope x a y b := by
    by_cases h : x = a
    · simpa [h] using Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
    · rw [slope_of_X_ne h,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]; ring
  have em : (M W a b q).eval x = W.slope x a y b := by
    simp only [M,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
    by_cases h : x = a
    · have t := Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
      subst x y
      rw [slope_of_Y_ne rfl (fun g => ne ⟨rfl,g⟩),sub_self,mul_zero,sub_zero]
      exact (div_eq_inv_mul ..).symm
    apply (inv_mul_eq_iff_eq_mul₀ hc).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [equation_iff] at hab hxy
    rw [es] at hxy
    rw [addX] at e
    unfold c negY L
    linear_combination hab - hxy + (x-a)^2*e
  refine ⟨em,?_,?_⟩
  · simpa only [Fline,eval_add,eval_mul,eval_sub,eval_C,eval_X,em] using es.symm
  · simp only [fiber,eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow,em]
    exact sub_eq_zero.mpr e
end
section
variable {K : Type} [Field K] (W : Affine K)

variable {W} {q : ℕ} {F : W.Point →+ W.Point}

def PowX (W : Affine K) (q : ℕ) (F : W.Point →+ W.Point) :=
  ∀ x y (h : W.Nonsingular x y), ∃ y' h', F (.some x y h) = .some (x^q) y' h'

lemma onFiber (powX : PowX W q F) {a b : K} (g : W.Nonsingular a b)
    (hc : c W a b ≠ 0) (P : W.Point)
    (hp : P + .some a b g = F P ∨ P + .some a b g = -F P) :
    ∃ x, (fiber W a b q).eval x = 0 ∧ ∃ h, P = .some x ((Fline W a b q).eval x) h := by
  cases P with
  | zero =>
    change (0:W.Point) + _ = F 0 ∨ (0:W.Point) + _ = -F 0 at hp
    simp [Point.some_ne_zero] at hp
  | some x y h =>
    obtain ⟨z,hz,ez⟩ := powX x y h
    rw [ez,Point.neg_some] at hp
    have ne : ¬(x=a ∧ y=W.negY a b) := by
      rintro ⟨e,t⟩
      rw [Point.add_of_Y_eq e t] at hp
      rcases hp with k|k <;> cases k
    rw [Point.add_some ne] at hp
    have e : W.addX x a (W.slope x a y b) = x^q := by
      rcases hp with k|k <;> exact (Point.some.inj k).1
    obtain ⟨_,ey,hf⟩ := lineSlope W g.1 hc h.1 ne q e
    refine ⟨x,hf,?_⟩
    rw [ey]
    exact ⟨h,rfl⟩

/-- Compare the x-coordinates of F(P) and P+A. Clearing the pole
contributes A twice. The computation allows A to be in a fiber too. -/
lemma intersection {ι : Type} [Fintype ι] (powX : PowX W q F)
    (hq : 1 < q) (P : ι → W.Point) (inj : Function.Injective P) (A : W.Point)
    (na : A ≠ -A) (count : Fintype.card ι = 2*q+2)
    (hp : ∀ i, P i + A = F (P i) ∨ P i + A = -F (P i)) :
    (∑ i, P i) + (A+A) = 0 := by
  cases A with
  | zero => exact (na (neg_zero.symm)).elim
  | some a b g =>
    have hc : c W a b ≠ 0 := by
      intro h
      have ne := sub_eq_zero.mp h
      apply na
      rw [Point.neg_some]
      congr 1
    choose x hx pt using fun i => onFiber powX g hc (P i) (hp i)
    have ix : Function.Injective x := by
      intro i j e
      apply inj
      obtain ⟨hi,pi⟩ := pt i
      obtain ⟨hj,pj⟩ := pt j
      rw [pi,pj]
      congr 1
      · rw [e]
    have deg := fiberDegree W a b hc q hq
    have hn : fiber W a b q ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at deg
      omega
    obtain ⟨u,hu,he⟩ := facEq x ix _ hx (deg.trans count.symm) hn
    have ea : (Fline W a b q).eval a = b := by simp [Fline]
    refine abel W P _ (Fline W a b q) a x ix ?_ ?_ pt u hu ?_
    · rw [tangent,eval_add,eval_mul,eval_ofNat,ea,eval_add,eval_mul,eval_C,eval_X,eval_C]
      convert hc using 1
      unfold c negY
      ring
    · rw [ea]
      exact ⟨g,rfl⟩
    · rw [fiberInter W a b g.1 hc,he,mul_assoc]
end
section
variable {K : Type} [Field K] (W : Affine K)

variable [W.IsElliptic] [IsAlgClosed K]

lemma existsOrdinate (x : K) : ∃ y, W.Nonsingular x y := by
  let p : K[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have dp : p.degree = 2 := by unfold p; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
  refine ⟨y,(equation_iff_nonsingular ..).mp ?_⟩
  simp [p,IsRoot.def] at hy
  rw [equation_iff']
  linear_combination hy

omit [IsAlgClosed K] [W.IsElliptic] in
lemma doubleEq {x y : K} (h : W.Equation x y) (a : K) :
    (L W x y)^2 + W.a₁*(L W x y)*c W x y - (W.a₂+2*x+a)*(c W x y)^2 =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ - a*(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) := by
  rw [equation_iff] at h
  simp only [L,c,negY,b₂,b₄,b₆,b₈]
  linear_combination -(W.a₁^2+4*W.a₂+8*x+4*a)*h

lemma doublePreimage (P : W.Point) : ∃ Q, Q+Q = P := by
  cases P with
  | zero => exact ⟨0,zero_add _⟩
  | some a b g =>
    let p : K[X] := X^4-C W.b₄*X^2-2*C W.b₆*X-C W.b₈-
      C a*(4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆)
    have dp : p.degree = 4 := by unfold p; compute_degree!
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
    obtain ⟨y,h⟩ := existsOrdinate W x
    have e := doubleEq W h.1 a
    simp only [p,IsRoot.def,eval_sub,eval_mul,eval_X,eval_C,eval_pow,eval_add,eval_ofNat] at hx
    rw [hx] at e
    have hn : c W x y ≠ 0 := by
      intro he
      rw [he] at e
      have nz : L W x y = 0 := by simpa using e
      rcases ((nonsingular_iff ..).mp h).2 with bad|bad
      · apply bad
        unfold L at nz
        linear_combination -nz
      · exact bad (sub_eq_zero.mp he)
    have ne : y ≠ W.negY x y := sub_ne_zero.mp hn
    have ex : W.addX x x (W.slope x x y y) = a := by
      rw [slope_of_Y_ne rfl ne,addX]
      change (L W x y/c W x y)^2 + W.a₁*(L W x y/c W x y)-W.a₂-x-x = a
      field_simp
      linear_combination e
    let Q : W.Point := .some x y h
    have ht : Q+Q = .some a b g ∨ Q+Q = -(.some a b g : W.Point) := by
      unfold Q
      rw [Point.add_some (fun t => ne t.2)]
      exact Point.X_eq_iff.mp ex
    rcases ht with t|t
    · exact ⟨Q,t⟩
    · exact ⟨-Q,by rw [← neg_add,t,neg_neg]⟩

lemma nonPeriodic {q : ℕ} {F : W.Point →+ W.Point} (powX : PowX W q F) (hq : 1 < q) :
    ∃ P, F (F P) ≠ P := by
  have nq : 1 < q*q := by nlinarith
  have inf : Infinite K := inferInstance
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset
    (X^(q*q)-X : K[X]).roots.toFinset
  obtain ⟨y,h⟩ := existsOrdinate W x
  refine ⟨.some x y h,?_⟩
  obtain ⟨z,g,e⟩ := powX x y h
  obtain ⟨w,t,d⟩ := powX _ _ g
  rw [e,d]
  intro he
  apply hx
  rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K nq)]
  simp only [IsRoot.def,eval_sub,eval_X,eval_pow,sub_eq_zero,pow_mul]
  exact (Point.some.inj he).1
end
section
variable {K : Type} [Field K] (W : Affine K)

section Groups
variable {G : Type} [AddCommGroup G]

/-- On a 2-divisible group it suffices to compare doubled values away from
the kernel of a nonzero homomorphism. -/
lemma extend (A E : G →+ G) (half : ∀ x : G, ∃ y, y+y=x) (hn : ∃ x, A x ≠ 0)
    (B : G) (h : ∀ x, A x ≠ -A x → B + (E x+E x) = 0) : ∀ x, E x = 0 := by
  let D := A+A
  have test (x) (hx : D x ≠ 0) : B + (E x + E x) = 0 := by
    apply h
    intro eq
    apply hx
    change A x + A x = 0
    exact eq_neg_iff_add_eq_zero.mp eq
  have find (x) : ∃ t, D t ≠ 0 ∧ D (t+x) ≠ 0 := by
    by_cases hx : D x = 0
    · obtain ⟨z,hz⟩ := hn
      obtain ⟨u,rfl⟩ := half z
      rw [map_add] at hz
      refine ⟨u,hz,?_⟩
      rw [map_add,hx,add_zero]
      exact hz
    by_cases hh : D (x+x) = 0
    · obtain ⟨u,hu⟩ := half x
      refine ⟨u,?_,?_⟩
      · intro e
        exact hx (by rw [← hu,map_add,e,zero_add])
      · intro e
        have h' : D ((u+x)+(u+x)) = 0 := by rw [map_add,e,zero_add]
        rw [show (u+x)+(u+x) = (u+u)+(x+x) by abel,hu,map_add,hh,add_zero] at h'
        exact hx h'
    exact ⟨x,hx,hh⟩
  intro x
  obtain ⟨u,rfl⟩ := half x
  obtain ⟨t,ht,htu⟩ := find u
  have e := add_left_cancel ((test _ htu).trans (test _ ht).symm)
  rw [map_add,add_add_add_comm] at e
  rw [map_add]
  exact add_left_cancel (e.trans (add_zero _).symm)

abbrev Plus (F : G →+ G) := {P // F P = P}
abbrev Minus (F : G →+ G) := {P // F P = -P}

def shifted (F : G →+ G) (P : G) : Plus F ⊕ Minus F → G
  | .inl x => x.val + (F P + P)
  | .inr x => x.val + (P - F P)

lemma leftShift (F : G →+ G) (P : G) (x : Plus F) :
    shifted F P (.inl x) + (F (F P) - P) = F (shifted F P (.inl x)) := by
  simp only [shifted,map_add,x.property]
  abel

lemma rightShift (F : G →+ G) (P : G) (x : Minus F) :
    shifted F P (.inr x) + (F (F P) - P) = -F (shifted F P (.inr x)) := by
  simp only [shifted,map_add,map_sub,x.property]
  abel

lemma injShift (F : G →+ G) (inj : Function.Injective F) (P : G)
    (h : F (F P)-P ≠ -(F (F P)-P)) : Function.Injective (shifted F P) := by
  have cross (x : Plus F) (y : Minus F) : shifted F P (.inl x) ≠ shifted F P (.inr y) := by
    intro e
    have a := leftShift F P x
    rw [e] at a
    have b := a.symm.trans (rightShift F P y)
    have d := inj (b.trans (map_neg F _).symm)
    apply h
    apply add_left_cancel (a := shifted F P (.inr y))
    nth_rw 2 [d]
    rw [← neg_add,a,b.symm]
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (add_right_cancel e))
  · exact (cross _ _ e).elim
  · exact (cross _ _ e.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (add_right_cancel e))

lemma traceCalc (x y z B : G) (q n m : ℕ) (ct : n+m = 2*q+2)
    (h : B + (n • (y+x) + m • (x-y)) + ((z-x)+(z-x)) = 0) :
    B + ((z+(q:ℤ) • x - ((q:ℤ)+1-n) • y) + (z+(q:ℤ) • x - ((q:ℤ)+1-n) • y)) = 0 := by
  have em : (m:ℤ) = 2*(q:ℤ)+2-n := by omega
  rw [← Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℤ m,em] at h
  rw [← h]
  simp only [add_smul,sub_smul,mul_smul,one_smul,two_smul,smul_add,smul_sub]
  abel

end Groups

lemma relation [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point) (q : ℕ)
    (hq : 1 < q) (powX : PowX W q F) (inj : Function.Injective F)
    [Fintype (Plus F)] [Fintype (Minus F)]
    (ct : Fintype.card (Plus F)+Fintype.card (Minus F) = 2*q+2) (P : W.Point) :
    F (F P) + (q:ℤ) • P = ((q:ℤ)+1-Fintype.card (Plus F)) • F P := by
  let A := F.comp F - AddMonoidHom.id _
  let E := F.comp F + (q:ℤ) • AddMonoidHom.id _ - ((q:ℤ)+1-Fintype.card (Plus F)) • F
  let B := (∑ i : Plus F, i.val) + ∑ i : Minus F, i.val
  have hn : ∃ x, A x ≠ 0 := by
    obtain ⟨x,hx⟩ := nonPeriodic W powX hq
    exact ⟨x,sub_ne_zero.mpr hx⟩
  apply sub_eq_zero.mp
  refine extend A E (doublePreimage W) hn B ?_ P
  intro x hx
  have t := intersection powX hq (shifted F x) (injShift F inj x hx)
    (F (F x)-x) hx (by rwa [Fintype.card_sum])
    (by rintro (i|i); exact Or.inl (leftShift _ _ _); exact Or.inr (rightShift _ _ _))
  rw [Fintype.sum_sum_type] at t
  simp only [shifted] at t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Finset.card_univ] at t
  conv at t => lhs; lhs; rw [add_add_add_comm]
  exact traceCalc x (F x) (F (F x)) B _ _ _ ct t
end
section
variable {K : Type} [Field K] (W : Affine K)

section Counts
variable {G β : Type} [AddCommGroup G] (F : G →+ G)

def unpack : Plus F ⊕ Minus F → G
  | .inl p => p.val
  | .inr p => p.val

lemma countTwo (π : Plus F ⊕ Minus F → β) (b : β) (P : G)
    (hp : F P = P ∨ F P = -P)
    (hπ : ∀ i, π i = b ↔ unpack F i = P ∨ unpack F i = -P) :
    Nat.card {i // π i = b} = 2 := by
  have pair (x y : Plus F ⊕ Minus F) (ne : x ≠ y) (hx : unpack F x = P)
      (hy : unpack F y = -P)
      (cover : ∀ i, π i = b → i = x ∨ i = y) : Nat.card {i // π i = b} = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨⟨x,(hπ x).mpr (Or.inl hx)⟩,⟨y,(hπ y).mpr (Or.inr hy)⟩,
      fun e => ne (congrArg Subtype.val e),?_⟩
    ext i
    simpa [Subtype.ext_iff] using cover i.val i.property
  by_cases t : P = -P
  · have a : F P = P := hp.elim id (fun e => e.trans t.symm)
    apply pair (.inl ⟨P,a⟩) (.inr ⟨P,a.trans t⟩) (by simp) rfl t
    intro i h
    have e := ((hπ i).mp h).elim id (fun u => u.trans t.symm)
    cases i with
    | inl j => exact Or.inl (congrArg Sum.inl (Subtype.ext e))
    | inr j => exact Or.inr (congrArg Sum.inr (Subtype.ext e))
  rcases hp with a|a
  · apply pair (.inl ⟨P,a⟩) (.inl ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inl.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inl j => exact e.imp (fun w => congrArg Sum.inl (Subtype.ext w)) (fun w => congrArg Sum.inl (Subtype.ext w))
    | inr j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; contradiction
      · rw [u,map_neg,a,neg_neg] at d; exact (t d.symm).elim
  · apply pair (.inr ⟨P,a⟩) (.inr ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inr.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inr j => exact e.imp (fun w => congrArg Sum.inr (Subtype.ext w)) (fun w => congrArg Sum.inr (Subtype.ext w))
    | inl j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; exact (t d.symm).elim
      · rw [u,map_neg,a,neg_neg] at d; contradiction

lemma countAll [Fintype β] (π : Plus F ⊕ Minus F → β)
    (h : ∀ b, Nat.card {i // π i = b} = 2) :
    Nat.card (Plus F ⊕ Minus F) = 2*Fintype.card β := by
  have fin (b : β) : Finite {i // π i = b} := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π),Nat.card_sigma]
  simp [h,mul_comm]

end Counts

variable {W}
def abscissa : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

lemma projEq (P Q : W.Point) : abscissa P = abscissa Q ↔ P = Q ∨ P = -Q := by
  cases P <;> cases Q
  · simp [abscissa]
  · simp [abscissa,Point.neg_some]
  · change _ ↔ _ = (0:W.Point) ∨ _ = -(0:W.Point)
    simp [abscissa,Point.some_ne_zero]
  · exact Option.some.injEq .. |>.to_iff.trans Point.X_eq_iff

variable {k : Type} [Field k] [Fintype k] [Algebra k K]

lemma ratPow (x : K) (h : x^Fintype.card k = x) : ∃ z : k, algebraMap k K z = x := by
  let p : k[X] := X ^ Fintype.card k - X
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have sp : p.Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hq,← Finset.card_def,Finset.card_univ]
  have mem : x ∈ (p.map (algebraMap k K)).roots := by
    rw [show p.map (algebraMap k K) = X^Fintype.card k-X by simp [p],
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hq)]
    simp [IsRoot.def,h]
  rw [sp.roots_map,Multiset.mem_map] at mem
  obtain ⟨z,_,e⟩ := mem
  exact ⟨z,e⟩
end
variable {K : Type} [Field K] (W : Affine K)

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
variable {W}

lemma signedCount [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point)
    (h : PowX W (Fintype.card k) F) :
    Nat.card (Plus F ⊕ Minus F) = 2 * (Fintype.card k+1) := by
  let i := algebraMap k K
  have hi : Function.Injective (Option.map i) := by
    rintro (_|x) (_|y) e <;> simp [i] at *
    exact e
  have aux (j : Plus F ⊕ Minus F) :
      ∃ z : Option k, Option.map i z = abscissa (unpack F j) := by
    have hj : F (unpack F j) = unpack F j ∨ F (unpack F j) = -unpack F j := by
      cases j with
      | inl p => exact Or.inl p.property
      | inr p => exact Or.inr p.property
    generalize unpack F j = p at *
    cases p with
    | zero => exact ⟨none,rfl⟩
    | some x y g =>
      obtain ⟨b,g',e⟩ := h x y g
      rw [e,Point.neg_some] at hj
      have t : x^Fintype.card k = x := by rcases hj with u|u <;> exact (Point.some.inj u).1
      obtain ⟨z,hz⟩ := ratPow x t
      exact ⟨some z,congrArg some hz⟩
  choose π hp using aux
  rw [← Fintype.card_option]
  apply countAll F π
  intro z
  have mk : ∃ P : W.Point, abscissa P = Option.map i z ∧ abscissa (F P) = abscissa P := by
    cases z with
    | none => exact ⟨0,rfl,by rw [map_zero]⟩
    | some a =>
      obtain ⟨b,g⟩ := existsOrdinate W (i a)
      obtain ⟨b',g',e⟩ := h (i a) b g
      refine ⟨.some (i a) b g,rfl,?_⟩
      rw [e]
      exact congrArg some (by rw [← map_pow,FiniteField.pow_card])
  obtain ⟨P,hP,e⟩ := mk
  apply countTwo F π z P ((projEq ..).mp e)
  intro j
  rw [← projEq,hP,← hp,hi.eq_iff]

def inc (D : Affine k) : D.Point → (D.baseChange K).Point
  | .zero => .zero
  | .some x y g => .some _ _ ((D.map_nonsingular (algebraMap k K).injective x y).mpr g)

lemma fixedCard (D : Affine k) :
    let F := Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)
    Nat.card (Plus F) = Nat.card D.Point := by
  intro F
  have hf (P : D.Point) : F (inc (K := K) D P) = inc D P := by
    cases P with
    | zero => rfl
    | some x y g =>
      erw [inc,Point.map_some]
      congr 1 <;> exact AlgHom.commutes _ _
  let j : D.Point → Plus F := fun P => ⟨_,hf P⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective j ?_)
  constructor
  · intro P Q h
    have e : inc (K := K) D P = inc D Q := congrArg Subtype.val h
    cases P <;> cases Q <;> simp [inc] at e ⊢
    simpa using Point.some.inj e
  · rintro ⟨P,h⟩
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y g =>
      have e := Point.some.inj (show Point.some _ _ _ = Point.some x y g from h)
      obtain ⟨a,rfl⟩ := ratPow (k := k) x e.1
      obtain ⟨b,rfl⟩ := ratPow (k := k) y e.2
      exact ⟨.some a b ((D.map_nonsingular (algebraMap k K).injective a b).mp g),rfl⟩

end TraceEq

end
end ESGood
end CheckH2Local

namespace CheckH3Local

-- Credit: @drdedge

/-
The finite-field argument is adapted from the local torsion comparison
proof by @drdedge. Here its conclusion identifies a projected Hecke
eigenvalue rather than a residual representation.
-/

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace ESBad



/-
# Singular fibers in all characteristics

The local valuation and tangent polynomial lemmas follow
`proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H1.lean`,
which credits @mnewlin, @kaleidoKurt and @paulogeyer.

Translate the singularity to the origin and use the pencil of lines through
it. For a line of slope t and tangent roots r,s the coordinate z = 1/(t-r)
has addition law z + w + (r-s)zw. The point at infinity maps to zero.
-/
noncomputable section
namespace SingularFiber
open WeierstrassCurve
open scoped Classical
variable {K : Type} [Field K]

structure Chart (W : WeierstrassCurve K) where
  u : K
  v : K
  r : K
  s : K
  h1 : W.a₁ = -(r+s)
  h2 : W.a₂ = -r*s - 3*u
  h3 : W.a₃ = -2*v - W.a₁*u
  h4 : W.a₄ = W.a₁*v - 3*u^2 - 2*W.a₂*u
  h6 : W.a₆ = v^2 + W.a₁*u*v + W.a₃*v - u^3 - W.a₂*u^2 - W.a₄*u

namespace Chart
variable {W : WeierstrassCurve K} (C : Chart W)

def f (t : K) := (t-C.r)*(t-C.s)

lemma equation (x y : K) :
    W.toAffine.Equation (C.u+x) (C.v+y) ↔
      y^2 - (C.r+C.s)*x*y = x^3 - C.r*C.s*x^2 := by
  rw [Affine.equation_iff, ← sub_eq_zero, ← sub_eq_zero (a := y^2 - _)]
  rw [C.h6, C.h4, C.h3, C.h2, C.h1]
  ring_nf

lemma smooth (x y : K) :
    W.toAffine.Nonsingular (C.u+x) (C.v+y) ↔
      (y^2 - (C.r+C.s)*x*y = x^3 - C.r*C.s*x^2) ∧ x ≠ 0 := by
  rw [Affine.nonsingular_iff', C.equation]
  refine and_congr_right fun he => ⟨?_, ?_⟩
  · rintro h rfl
    have hy : y = 0 := by simpa using he
    subst y
    rw [C.h4, C.h3] at h
    rcases h with h|h <;> exact h (by ring)
  · intro hx
    by_contra! bad
    rw [C.h4, C.h3, C.h2, C.h1] at bad
    apply pow_ne_zero 3 hx
    linear_combination 2 * he - x * bad.1 - y * bad.2

lemma ok (t : K) (h : C.f t ≠ 0) :
    W.toAffine.Nonsingular (C.u+C.f t) (C.v+t*C.f t) := by
  rw [C.smooth]
  exact ⟨by unfold f; ring, h⟩

def pt (t : K) (h : C.f t ≠ 0) : W.toAffine.Point :=
  .some _ _ (C.ok t h)

lemma cover (P : W.toAffine.Point) :
    P = 0 ∨ ∃ (t : K) (h : C.f t ≠ 0), P = C.pt t h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    obtain ⟨X, rfl⟩ : ∃ X, x = C.u + X := ⟨x-C.u, by ring⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, y = C.v + Y := ⟨y-C.v, by ring⟩
    obtain ⟨he, hx⟩ := (C.smooth X Y).mp h
    have hf : C.f (Y/X) = X := by
      unfold f
      field_simp
      linear_combination he
    refine ⟨Y/X, hf.symm ▸ hx, ?_⟩
    unfold pt
    congr 1 <;> simp [hf, div_mul_cancel₀ _ hx]

def z : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => (x-C.u)/(y-C.v-C.r*(x-C.u))

lemma zpt (t : K) (h : C.f t ≠ 0) : C.z (C.pt t h) = 1/(t-C.r) := by
  have hn := (mul_ne_zero_iff.mp h).1
  simp only [pt, z, add_sub_cancel_left, ← sub_mul]
  exact (div_eq_div_iff (mul_ne_zero hn h) hn).mpr (by ring)

lemma z_inj : Function.Injective C.z := by
  intro P Q
  rcases C.cover P with rfl|⟨t,h,rfl⟩ <;> rcases C.cover Q with rfl|⟨u,g,rfl⟩
  · exact fun _ => rfl
  · rw [C.zpt]; exact fun e => ((one_div_ne_zero (mul_ne_zero_iff.mp g).1) e.symm).elim
  · rw [C.zpt]; exact fun e => ((one_div_ne_zero (mul_ne_zero_iff.mp h).1) e).elim
  · rw [C.zpt, C.zpt, one_div, one_div, inv_inj, sub_left_inj]
    rintro rfl
    rfl

lemma z_range (a : K) : (∃ P, C.z P = a) ↔ 1 + (C.r-C.s)*a ≠ 0 := by
  constructor
  · rintro ⟨P, rfl⟩
    rcases C.cover P with rfl|⟨t,h,rfl⟩
    · change 1 + _ * (0 : K) ≠ 0
      simp
    · rw [C.zpt]
      obtain ⟨hr,hs⟩ := mul_ne_zero_iff.mp h
      intro he
      field_simp at he
      exact hs (by linear_combination he)
  · intro h
    by_cases ha : a = 0
    · exact ⟨0, ha.symm⟩
    have hf : C.f (1/a+C.r) ≠ 0 := by
      unfold f
      apply mul_ne_zero
      · rw [add_sub_cancel_right]; exact one_div_ne_zero ha
      · intro he
        field_simp at he
        exact h (by linear_combination he)
    exact ⟨C.pt _ hf, by rw [C.zpt, add_sub_cancel_right, one_div_one_div]⟩

lemma vertical (t w : K) (ht : C.f t ≠ 0) (hw : C.f w ≠ 0)
    (hd : t+w-(C.r+C.s) = 0) : C.pt t ht + C.pt w hw = 0 := by
  apply Affine.Point.add_of_Y_eq
  · unfold f
    linear_combination (t-w) * hd
  · rw [Affine.negY, C.h3, C.h1]
    have e : C.f t = C.f w := by unfold f; linear_combination (t-w) * hd
    rw [e]
    linear_combination C.f w * hd

lemma nonvert (t w : K) (ht : C.f t ≠ 0) (hd : t+w-(C.r+C.s) ≠ 0) :
    ¬ (C.u+C.f t = C.u+C.f w ∧
      C.v+t*C.f t = W.toAffine.negY (C.u+C.f w) (C.v+w*C.f w)) := by
  rintro ⟨hx, hy⟩
  rw [Affine.negY, C.h3, C.h1, ← add_left_cancel hx] at hy
  exact mul_ne_zero hd ht (by linear_combination hy)

lemma chord (t w z : K) (ht : C.f t ≠ 0) (hd : t+w-(C.r+C.s) ≠ 0)
    (hz : z * (t+w-(C.r+C.s)) = t*w-C.r*C.s) :
    W.toAffine.slope (C.u+C.f t) (C.u+C.f w) (C.v+t*C.f t) (C.v+w*C.f w) = t+w-z := by
  by_cases hx : C.u+C.f t = C.u+C.f w
  · have he : t = w := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-w)*(t+w-(C.r+C.s)) = 0 by unfold f at hx; linear_combination hx)).resolve_right hd)
    subst w
    have hny := fun h => C.nonvert t t ht hd ⟨hx,h⟩
    rw [Affine.slope_of_Y_ne hx hny, div_eq_iff (sub_ne_zero.mpr hny),
      Affine.negY, C.h4, C.h3, C.h2, C.h1]
    unfold f
    linear_combination (t-C.r)*(t-C.s) * hz
  · rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    unfold f
    linear_combination (t-w)*hz

lemma sumCoords (t w z : K) (ht : C.f t ≠ 0) (hw : C.f w ≠ 0)
    (hd : t+w-(C.r+C.s) ≠ 0) (hz : z * (t+w-(C.r+C.s)) = t*w-C.r*C.s)
    (hz' : C.f z ≠ 0) : C.pt t ht + C.pt w hw = C.pt z hz' := by
  unfold pt
  rw [Affine.Point.add_some (C.nonvert t w ht hd), Affine.Point.some.injEq]
  rw [C.chord t w z ht hd hz]
  have hx : W.toAffine.addX (C.u+C.f t) (C.u+C.f w) (t+w-z) = C.u+C.f z := by
    rw [Affine.addX, C.h2, C.h1]
    unfold f
    linear_combination -2*hz
  refine ⟨hx, ?_⟩
  rw [Affine.addY, Affine.negAddY, Affine.negY, hx, C.h3, C.h1]
  unfold f
  linear_combination -(t+z-(C.r+C.s))*hz

lemma law (P Q : W.toAffine.Point) :
    C.z (P+Q) = C.z P + C.z Q + (C.r-C.s)*C.z P*C.z Q := by
  rcases C.cover P with rfl|⟨t,ht,rfl⟩
  · simp [z]
  rcases C.cover Q with rfl|⟨w,hw,rfl⟩
  · simp [z]
  obtain ⟨tr, ts⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨wr, ws⟩ := mul_ne_zero_iff.mp hw
  by_cases hd : t+w-(C.r+C.s) = 0
  · rw [C.vertical t w ht hw hd, C.zpt, C.zpt]
    change (0 : K) = _
    field_simp
    linear_combination -hd
  let l := (t*w-C.r*C.s)/(t+w-(C.r+C.s))
  have hz : l * (t+w-(C.r+C.s)) = t*w-C.r*C.s := div_mul_cancel₀ _ hd
  have hz' : C.f l ≠ 0 := by
    apply mul_ne_zero
    · intro h
      exact mul_ne_zero tr wr (by linear_combination (t+w-(C.r+C.s))*h - hz)
    · intro h
      exact mul_ne_zero ts ws (by linear_combination (t+w-(C.r+C.s))*h - hz)
  have hl := (mul_ne_zero_iff.mp hz').1
  rw [C.sumCoords t w l ht hw hd hz hz', C.zpt, C.zpt, C.zpt]
  field_simp
  linear_combination -hz

def cusp (h : C.r = C.s) : W.toAffine.Point ≃+ K where
  toEquiv := Equiv.ofBijective C.z ⟨C.z_inj, fun a => (C.z_range a).mpr (by simp [h])⟩
  map_add' P Q := by change C.z _ = C.z P + C.z Q; simp [law,h]

def tor (P : W.toAffine.Point) := 1+(C.r-C.s)*C.z P

def param (P : W.toAffine.Point) : Additive Kˣ :=
  Additive.ofMul (Units.mk0 (C.tor P) ((C.z_range _).mp ⟨P,rfl⟩))

def node (h : C.r ≠ C.s) : W.toAffine.Point ≃+ Additive Kˣ where
  toEquiv := Equiv.ofBijective C.param (by
    have d := sub_ne_zero.mpr h
    constructor
    · intro P Q e
      have a : C.tor P = C.tor Q := congrArg (fun y : Additive Kˣ => (y.toMul : K)) e
      exact C.z_inj (mul_left_cancel₀ d (add_left_cancel a))
    · intro y
      have a : 1+(C.r-C.s)*(((y.toMul:K)-1)/(C.r-C.s)) = y.toMul := by field_simp; ring
      obtain ⟨P,hP⟩ := (C.z_range _).mpr (a.symm ▸ y.toMul.ne_zero : 1+(C.r-C.s)*(((y.toMul:K)-1)/(C.r-C.s)) ≠ 0)
      refine ⟨P, Additive.toMul.injective (Units.ext ?_)⟩
      change C.tor P = y.toMul
      rwa [tor,hP])
  map_add' P Q := by
    apply Additive.toMul.injective
    apply Units.ext
    change C.tor (P+Q) = C.tor P * C.tor Q
    unfold tor
    rw [law]
    ring

include C in
lemma c4 : W.c₄ = (C.r-C.s)^4 := by
  unfold c₄ b₂ b₄
  rw [C.h4,C.h3,C.h2,C.h1]
  ring

lemma center : 18*W.b₆-W.b₂*W.b₄ = C.u*W.c₄ := by
  unfold c₄ b₆ b₂ b₄
  rw [C.h6,C.h4,C.h3,C.h2,C.h1]
  ring

end Chart

lemma doubleRoot [IsAlgClosed K] (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x z : K, P.b = P.a * -(x+x+z) ∧ P.c = P.a * (x*x+x*z+x*z) ∧
      P.d = P.a * -(x*x*z) := by
  obtain ⟨x,y,z,h⟩ := Multiset.card_eq_three.mp
    ((Cubic.splits_iff_card_roots (φ := RingHom.id K) ha).mp (IsAlgClosed.splits _))
  have bad := mt (Cubic.discr_ne_zero_iff_roots_ne ha h).mpr (not_not.mpr hd)
  obtain ⟨u,w,e⟩ : ∃ u w, (P.map (RingHom.id K)).roots = {u,u,w} := by
    by_cases a : x = y
    · subst y; exact ⟨x,z,h⟩
    by_cases b : x = z
    · subst z; exact ⟨x,y,by rw [h]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; omega⟩
    have : y = z := by by_contra c; exact bad ⟨a,b,c⟩
    subst z
    exact ⟨y,x,by rw [h]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; omega⟩
  exact ⟨u,w,Cubic.b_eq_three_roots ha e,Cubic.c_eq_three_roots ha e,Cubic.d_eq_three_roots ha e⟩

/-- In characteristic two translate the equation directly. Otherwise the
2-torsion cubic has a repeated root, even in characteristic three. -/
lemma singular [IsAlgClosed K] (W : WeierstrassCurve K) (hd : W.Δ = 0) :
    ∃ x y : K, W.a₃ = -2*y-W.a₁*x ∧ W.a₄ = W.a₁*y-3*x^2-2*W.a₂*x ∧
      W.a₆ = y^2+W.a₁*x*y+W.a₃*y-x^3-W.a₂*x^2-W.a₄*x := by
  by_cases h : (2:K) = 0
  · have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    by_cases a : W.a₁ = 0
    · rw [Δ_of_char_two,a] at hd
      have b : W.a₃ = 0 := by simpa using hd
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (n := 2) (by decide)
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
        (x^3+W.a₂*x^2+W.a₄*x+W.a₆) (n := 2) (by decide)
      refine ⟨x,y,by simp [a,b,h],?_,?_⟩
      · rw [a]; linear_combination -hx + (2*x^2+W.a₂*x)*h
      · rw [a,b,hy]; ring
    let x := -W.a₃/W.a₁
    let y := (3*x^2+2*W.a₂*x+W.a₄)/W.a₁
    have b : W.a₃ = -2*y-W.a₁*x := by rw [h]; unfold x; field_simp; ring
    have c : W.a₄ = W.a₁*y-3*x^2-2*W.a₂*x := by unfold y; field_simp; ring
    refine ⟨x,y,b,c,?_⟩
    let T : VariableChange K := ⟨1,x,0,y⟩
    have d : (T • W).Δ = 0 := by rw [variableChange_Δ,hd,mul_zero]
    have b' : (T • W).a₃ = 0 := by simp [variableChange_a₃,T,b]; ring
    have c' : (T • W).a₄ = 0 := by simp [variableChange_a₄,T,c]; ring
    have a' : (T • W).a₁ = W.a₁ := by simp [variableChange_a₁,T]
    have four : (4:K) = 0 := by linear_combination 2*h
    rw [Δ_of_char_two,b₈,b',c',a'] at d
    have e : (T • W).a₆ = 0 := by simpa [four,a] using d
    simp [variableChange_a₆,T] at e
    linear_combination e
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    change (4:K) ≠ 0
    rw [show (4:K) = 2^2 by ring]
    exact pow_ne_zero _ h
  obtain ⟨x,z,b,c,d⟩ := doubleRoot _ ha (by rw [twoTorsionPolynomial_discr,hd,mul_zero])
  simp only [twoTorsionPolynomial,b₂,b₄,b₆] at b c d
  refine ⟨x,-(W.a₁*x+W.a₃)/2,?_,?_,?_⟩
  · field_simp; ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linear_combination 2*x*b + c - 2*W.a₁ * (div_mul_cancel₀ (-(W.a₁*x+W.a₃)) h)
  · field_simp
    linear_combination x^2*b + x*c + d

open Polynomial
lemma chart [IsAlgClosed K] (W : WeierstrassCurve K) (hd : W.Δ = 0) : Nonempty (Chart W) := by
  obtain ⟨x,y,b,c,d⟩ := singular W hd
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (X^2+C W.a₁*X-C (W.a₂+3*x))
    (by apply ne_of_eq_of_ne (b := (2 : WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  simp [IsRoot.def] at hr
  refine ⟨⟨x,y,r,-W.a₁-r,by ring,?_,b,c,d⟩⟩
  linear_combination -hr
variable {R : Type*} [CommRing R]

/-- The polynomial used in the test for split multiplicative reduction. -/
private noncomputable def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (tangentPolynomial W).map φ = tangentPolynomial (W.map φ) := by
  simp [tangentPolynomial, map_ofNat]

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
omit [Fintype k] in
lemma descend {p : k[X]} (hp : p.Splits) {r : K}
    (hr : r ∈ (p.map (algebraMap k K)).roots) : ∃ x : k, algebraMap k K x = r := by
  rw [hp.roots_map,Multiset.mem_map] at hr
  obtain ⟨x,_,e⟩ := hr
  exact ⟨x,e⟩

lemma fixed {r : K} (hr : FiniteField.frobeniusAlgHom k K r = r) :
    ∃ x : k, algebraMap k K x = r := by
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  apply descend (p := X^Fintype.card k-X)
  · rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k h,← Finset.card_def,Finset.card_univ]
  · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h)]
    simpa [IsRoot.def,sub_eq_zero] using (show r^Fintype.card k = r from hr)

namespace Chart
lemma factor {W : WeierstrassCurve K} (A : Chart W) :
    tangentPolynomial W = C W.c₄ * (X-C A.r) * (X-C A.s) := by
  have e : 54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄ = -(A.r*A.s*W.c₄) := by
    linear_combination 3*A.center + W.c₄*A.h2
  unfold tangentPolynomial
  rw [e,A.h1]
  simp only [map_neg,map_mul,map_add]
  ring

variable {D : WeierstrassCurve k} (A : Chart (D.baseChange K))
lemma branches (h : D.c₄ ≠ 0) :
    let σ := FiniteField.frobeniusAlgHom k K
    if (tangentPolynomial D).Splits then σ A.r = A.r ∧ σ A.s = A.s
    else σ A.r = A.s ∧ σ A.s = A.r := by
  intro σ
  let i := algebraMap k K
  have fac : (tangentPolynomial D).map i = C (i D.c₄)*(X-C A.r)*(X-C A.s) := by
    rw [tangentPolynomial_map]; simpa only [baseChange,map_c₄] using A.factor
  have hr : A.r ∈ ((tangentPolynomial D).map i).roots := by
    rw [fac,mem_roots (by simp [h,i,X_sub_C_ne_zero])]
    simp [IsRoot.def]
  have sum : σ A.r + σ A.s = A.r + A.s := by
    have e : i D.a₁ = -(A.r+A.s) := A.h1
    have t := σ.commutes D.a₁
    change σ (i D.a₁) = i D.a₁ at t
    simpa only [e,map_neg,map_add,neg_inj] using t
  split
  next hs =>
    obtain ⟨x,hx⟩ := descend hs hr
    have a : σ A.r = A.r := hx ▸ σ.commutes x
    exact ⟨a,by rw [a] at sum; exact add_left_cancel sum⟩
  next hs =>
    have ne : σ A.r ≠ A.r := by
      intro e
      obtain ⟨x,hx⟩ := fixed e
      obtain ⟨y,hy⟩ := fixed (k := k) (r := A.s) (add_left_cancel (by rw [e] at sum; exact sum : A.r + σ A.s = A.r + A.s))
      apply hs
      have eq : tangentPolynomial D = C D.c₄*(X-C x)*(X-C y) := by
        apply Polynomial.map_injective i i.injective
        simp [fac,i,hx,hy]
      rw [eq]
      exact ((Splits.C _).mul (.X_sub_C _)).mul (.X_sub_C _)
    have root := isRoot_of_mem_roots hr
    have t := congrArg (Polynomial.map σ.toRingHom) fac
    rw [Polynomial.map_map,show σ.toRingHom.comp i = i from AlgHom.comp_algebraMap σ] at t
    rw [t] at root
    have a : σ A.r = A.s := by
      have z : A.r = σ A.s := by
        apply Or.resolve_left _ (Ne.symm ne)
        simpa [IsRoot.def,i,h,sub_eq_zero,σ] using root
      rw [← z,add_comm A.r A.s] at sum
      exact add_right_cancel sum
    exact ⟨a,by rw [a,add_comm A.r] at sum; exact add_left_cancel sum⟩

omit [Fintype k] in
-- The center identity recovers u without dividing by 2 or 3. Subtracting
-- the two curve equations then forces the square of the y difference to vanish.
lemma coords (σ : K →ₐ[k] K) (h : D.c₄ ≠ 0) : σ A.u = A.u ∧ σ A.v = A.v := by
  have u := congrArg σ A.center
  simp only [baseChange,map_b₆,map_b₂,map_b₄,map_c₄,map_mul,map_sub,map_ofNat,AlgHom.commutes] at u
  have hu : σ A.u = A.u := by
    apply mul_right_cancel₀ (show algebraMap k K D.c₄ ≠ 0 by simp [h])
    rw [← u]
    simpa only [baseChange,map_b₆,map_b₂,map_b₄,map_c₄] using A.center
  refine ⟨hu,?_⟩
  have d := congrArg σ A.h6
  simp only [baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_add,map_mul,map_sub,
    map_pow,AlgHom.commutes,hu] at d
  have B := A.h3
  have E := A.h6
  simp only [baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] at B E
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination E - d - (σ A.v - A.v)*B

omit [Fintype k] in
lemma torMap (σ : K →ₐ[k] K) (h : D.c₄ ≠ 0) (t : K) (ht : A.f t ≠ 0)
    (hr : σ t ≠ A.r) :
    A.tor (Affine.Point.map (W' := D.toAffine) σ (A.pt t ht)) =
      (σ t - A.s)/(σ t - A.r) := by
  obtain ⟨u,v⟩ := A.coords σ h
  have hf := (map_ne_zero_iff σ σ.injective).mpr ht
  change 1+(A.r-A.s)*((σ (A.u+A.f t)-A.u)/
    (σ (A.v+t*A.f t)-A.v-A.r*(σ (A.u+A.f t)-A.u))) = _
  rw [map_add,map_add,map_mul,u,v,add_sub_cancel_left,add_sub_cancel_left,← sub_mul]
  have ne := sub_ne_zero.mpr hr
  field_simp
  ring

/-- Exchanging the two tangents inverts the slope ratio, giving the negative sign. -/
lemma action (h : D.c₄ ≠ 0) (hne : A.r ≠ A.s) (P : (D.baseChange K).toAffine.Point) :
    A.node hne (Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k K) P) =
      (if (tangentPolynomial D).Splits then (Nat.card k : ℤ) else -(Nat.card k : ℤ)) • A.node hne P := by
  rcases A.cover P with rfl|⟨t,ht,rfl⟩
  · simp
  let σ := FiniteField.frobeniusAlgHom k K
  have tr : t ≠ A.r := by intro e; exact ht (by simp [f,e])
  have ts : t ≠ A.s := by intro e; exact ht (by simp [f,e])
  have tp : A.tor (A.pt t ht) = (t-A.s)/(t-A.r) := by
    rw [tor,zpt]
    have := sub_ne_zero.mpr tr
    field_simp
    ring
  have b := A.branches h
  apply Additive.toMul.injective
  rw [toMul_zsmul,Nat.card_eq_fintype_card]
  split
  next hs =>
    rw [if_pos hs] at b
    rw [zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change A.tor _ = σ (A.tor (A.pt t ht))
    have hr : σ t ≠ A.r := fun e => tr (σ.injective (e.trans b.1.symm))
    rw [A.torMap σ h t ht hr,tp,map_div₀,map_sub,map_sub,b.1,b.2]
  next hs =>
    rw [if_neg hs] at b
    rw [zpow_neg,zpow_natCast]
    apply Units.ext
    rw [Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]
    change A.tor _ = (σ (A.tor (A.pt t ht)))⁻¹
    have hr : σ t ≠ A.r := fun e => ts (σ.injective (e.trans b.2.symm))
    rw [A.torMap σ h t ht hr,tp,map_div₀,map_sub,map_sub,b.1,b.2,inv_div]

end Chart
section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

end Local
end SingularFiber

open SingularFiber WeierstrassCurve IsLocalRing
open scoped Classical



end
end ESBad
end CheckH3Local

namespace CuspArc
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical
noncomputable section
open CheckH2Local.ESGood.TraceEq
theorem smoothRelation :
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k K)
    |(Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point| ≤ (Nat.card k : ℤ) ∧
    ∀ P, F (F P) + (Nat.card k : ℤ) • P =
      ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F P := by
  intro k inst fin D hD K field algc alg F
  let W := D.toAffine.baseChange K
  have hW : W.IsElliptic := by
    change (D.map (algebraMap k K)).IsElliptic
    infer_instance
  have hx : PowX W (Fintype.card k) F := fun _ _ _ => ⟨_,_,rfl⟩
  have ct := signedCount (k := k) F hx
  have hs : Finite (Plus (G := W.Point) F ⊕ Minus (G := W.Point) F) := Nat.finite_of_card_ne_zero (by rw [ct]; omega)
  have fp : Finite (Plus (G := W.Point) F) := Finite.of_injective
    (Sum.inl : Plus (G := W.Point) F → _ ⊕ Minus (G := W.Point) F) Sum.inl_injective
  have fm : Finite (Minus (G := W.Point) F) := Finite.of_injective
    (Sum.inr : Minus (G := W.Point) F → Plus (G := W.Point) F ⊕ _) Sum.inr_injective
  let plusType : Fintype (Plus (G := W.Point) F) := Fintype.ofFinite _
  let minusType : Fintype (Minus (G := W.Point) F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at ct
  have hp : Fintype.card (Plus (G := W.Point) F) = Nat.card D.toAffine.Point := by
    rw [← Nat.card_eq_fintype_card]
    exact fixedCard (K := K) D.toAffine
  rw [Nat.card_eq_fintype_card,← hp]
  constructor
  · have neP : Nonempty (Plus F) := ⟨⟨0, map_zero _⟩⟩
    have neM : Nonempty (Minus F) := ⟨⟨0, by rw [map_zero, neg_zero]⟩⟩
    have ppos : 0 < Fintype.card (Plus F) := Fintype.card_pos
    have mpos : 0 < Fintype.card (Minus F) := Fintype.card_pos
    rw [abs_le]
    omega
  intro P
  exact relation W F _ Fintype.one_lt_card hx (Affine.Point.map_injective _) (by omega) P

section
open Polynomial
variable {R : Type*} [CommRing R]

/-- The polynomial used in the test for split multiplicative reduction. -/
private noncomputable def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (tangentPolynomial W).map φ = tangentPolynomial (W.map φ) := by
  simp [tangentPolynomial, map_ofNat]

end
section
open IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

end
open CheckH3Local.ESBad.SingularFiber IsLocalRing
theorem singularRelation :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    ¬ M.HasGoodReduction R →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K],
    let Y := (D.toAffine.baseChange K).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k K)
    if M.HasMultiplicativeReduction R then
      ∃ e : Y ≃+ Additive Kˣ, ∀ P : Y,
        e (F P) = (if M.HasSplitMultiplicativeReduction R then (Nat.card k : ℤ)
          else -(Nat.card k : ℤ)) • e P
    else Nonempty (Y ≃+ K) := by
  intro v inst U hU R k D hg K field algc alg Y F
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 :=
    (hasGoodReduction_iff_isElliptic_reduction R).trans
      (D.isElliptic_iff.trans isUnit_iff_ne_zero)
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ (tangentPolynomial D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    change (∃ _ : U.HasMultiplicativeReduction R,
      ((tangentPolynomial (U.integralModel R)).map (residue R)).Splits) ↔ _
    rw [tangentPolynomial_map, exists_prop, mult]
    rfl
  have hd : D.Δ = 0 := Classical.byContradiction fun e => hg (good.mpr e)
  obtain ⟨A⟩ := chart (D.baseChange K) (by simp [baseChange,hd])
  have test : D.c₄ ≠ 0 ↔ A.r ≠ A.s := by
    have a : algebraMap k K D.c₄ = (A.r-A.s)^4 := by
      simpa only [WeierstrassCurve.baseChange,map_c₄] using A.c4
    rw [← (map_ne_zero_iff (algebraMap k K)
      (algebraMap k K).injective),a]
    simp [sub_eq_zero]
  split
  next hm =>
    have hc := (mult.mp hm).2
    refine ⟨A.node (test.mp hc), fun P => ?_⟩
    have hs := split.trans (and_iff_right (mult.mp hm))
    simp only [hs]
    exact A.action hc (test.mp hc) P
  next hm => exact ⟨A.cusp (Classical.byContradiction fun e => hm (mult.mpr ⟨hd,test.mpr e⟩))⟩

end
end CuspArc


namespace LocalPart6



/-
# Cardinality of prime-to-characteristic torsion

The symmetric addition formula gives coprime polynomials representing
x(nP), of degrees n² and at most n²-1. Away from the characteristic the
Wronskian is nonzero, so the generic finite fiber has n² distinct roots.
Pick the target away from the two-torsion and translate back to the kernel.
-/
noncomputable section
namespace TorsionDegree
open WeierstrassCurve
open scoped Classical

section Duplication
variable {F : Type} [Field F] (W : WeierstrassCurve F)

lemma twiceDen {x y : F} (h : W.toAffine.Equation x y) :
    (y - W.toAffine.negY x y)^2 =
      4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ := by
  rw [Affine.equation_iff] at h
  simp only [Affine.negY,toAffine,b₂,b₄,b₆] at *
  linear_combination 4 * h

lemma twiceX [DecidableEq F] {x y : F} (h : W.toAffine.Equation x y) (hy : y ≠ W.toAffine.negY x y) :
    (y - W.toAffine.negY x y)^2 * W.toAffine.addX x x (W.toAffine.slope x x y y) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  rw [Affine.equation_iff] at h
  rw [Affine.slope_of_Y_ne rfl hy, Affine.addX]
  have nz := sub_ne_zero.mpr hy
  field_simp
  simp only [Affine.negY,toAffine,b₄,b₆,b₈] at *
  linear_combination -(W.a₁^2+4*W.a₂+8*x)*h

end Duplication

section Distinct
variable {F : Type} [Field F] (W : WeierstrassCurve F)

def k (x : F) := W.a₁*x+W.a₃
def cubic (x : F) := x^3+W.a₂*x^2+W.a₄*x+W.a₆
def cross (x z : F) := cubic W x+cubic W z-(W.a₂+x+z)*(x-z)^2

lemma chord [DecidableEq F] {x z y w : F} (h : W.toAffine.Equation x y) (g : W.toAffine.Equation z w)
    (hx : x ≠ z) :
    (x-z)^2 * W.toAffine.addX x z (W.toAffine.slope x z y w) =
      cross W x z - y*k W z - (k W x+2*y)*w := by
  rw [Affine.equation_iff] at h g
  rw [Affine.slope_of_X_ne hx,Affine.addX]
  have nz := sub_ne_zero.mpr hx
  field_simp
  simp only [toAffine,cross,cubic,k] at *
  linear_combination h+g

lemma distinct [DecidableEq F] {x z y w : F} (h : W.toAffine.Equation x y) (g : W.toAffine.Equation z w)
    (hx : x ≠ z) :
    let a := W.toAffine.addX x z (W.toAffine.slope x z y w)
    let b := W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))
    (x-z)^2 * (a*b) = (x*z)^2 - W.b₄*(x*z) - W.b₆*(x+z) - W.b₈ ∧
    (x-z)^2 * (a+b) = 2*(x+z)*(x*z)+W.b₂*(x*z)+W.b₄*(x+z)+W.b₆ := by
  intro a b
  have ha : (x-z)^2*a = _ := chord W h g hx
  have hb : (x-z)^2*b = _ := chord W h ((Affine.equation_neg _ _).mpr g) hx
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
    rw [show (x-z)^2*((x-z)^2*(a*b)) = ((x-z)^2*a)*((x-z)^2*b) by ring,ha,hb]
    have h' : y^2+k W x*y=cubic W x := by
      rw [Affine.equation_iff] at h
      simp only [k,cubic,toAffine] at *
      linear_combination h
    have g' : w^2+k W z*w=cubic W z := by
      rw [Affine.equation_iff] at g
      simp only [k,cubic,toAffine] at *
      linear_combination g
    rw [show W.toAffine.negY z w = -(w+k W z) by simp [Affine.negY,k,toAffine]; ring]
    calc
      _ = cross W x z ^ 2 + cross W x z*k W x*k W z - cubic W x*k W z ^ 2 -
          (k W x ^ 2 + 4*cubic W x)*cubic W z := by
        linear_combination -(k W z ^ 2+4*cubic W z)*h' - (k W x + 2*y)^2*g'
      _ = _ := by unfold cross cubic k b₄ b₆ b₈; ring
  · rw [mul_add,ha,hb]
    simp only [cross,cubic,k,Affine.negY,toAffine,b₂,b₄,b₆]
    ring

end Distinct

section Coordinates
variable {F : Type} [Field F] {W : WeierstrassCurve F}

/-- The canonical representatives of the x-coordinate, with [1:0] at infinity. -/
def num : W.toAffine.Point → F
  | .zero => 1
  | .some x _ _ => x

def den : W.toAffine.Point → F
  | .zero => 0
  | .some _ _ _ => 1

lemma num_neg (P : W.toAffine.Point) : num (-P) = num P := by cases P <;> rfl
lemma den_neg (P : W.toAffine.Point) : den (-P) = den P := by cases P <;> rfl

def Rep (P : W.toAffine.Point) (a b : F) := ∃ t : F, t ≠ 0 ∧ a = t*num P ∧ b = t*den P

def Sym (P Q : W.toAffine.Point) (a b c : F) :=
  ∃ t : F, t ≠ 0 ∧ a = t*(num P*num Q) ∧
    b = t*(num P*den Q+den P*num Q) ∧ c = t*(den P*den Q)

lemma Sym.swapNeg {P Q : W.toAffine.Point} {a b c : F} (h : Sym P Q a b c) :
    Sym (-Q) (-P) a b c := by
  obtain ⟨t,ht,ha,hb,hc⟩ := h
  refine ⟨t,ht,?_,?_,?_⟩ <;> simp only [ha,hb,hc,num_neg,den_neg] <;> ring

lemma doubleRoot {x y : F} (h : W.toAffine.Nonsingular x y) (hy : y = W.toAffine.negY x y) :
    x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ ≠ 0 := by
  have e := h.1
  rw [Affine.equation_iff] at e
  have a : W.a₁*y ≠ 3*x^2+2*W.a₂*x+W.a₄ :=
    ((Affine.nonsingular_iff ..).mp h).2.resolve_right (not_not.mpr hy)
  let m := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
  let n := y-W.toAffine.negY x y
  have f : m^2+W.a₁*m*n-(W.a₂+2*x)*n^2 =
      x^4-W.b₄*x^2-2*W.b₆*x-W.b₈ := by
    simp only [m,n,Affine.negY,toAffine,b₄,b₆,b₈] at *
    linear_combination -(W.a₁^2+4*W.a₂+8*x)*e
  have hn : n = 0 := sub_eq_zero.mpr hy
  rw [← f,hn,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero]
  exact pow_ne_zero _ (sub_ne_zero.mpr a.symm)

variable [DecidableEq F]

lemma diagonal {x y : F} (h : W.toAffine.Nonsingular x y) :
    let P : W.toAffine.Point := .some x y h
    Sym (P+P) (P-P) (x^4-W.b₄*x^2-2*W.b₆*x-W.b₈)
      (4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) 0 := by
  intro P
  rw [sub_self,← twiceDen W h.1]
  unfold P
  by_cases e : y = W.toAffine.negY x y
  · rw [Affine.Point.add_self_of_Y_eq e,sub_eq_zero.mpr e]
    refine ⟨_,doubleRoot h e,?_,?_,?_⟩ <;>
      simp [num,den]
  rw [Affine.Point.add_self_of_Y_ne e]
  refine ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr e),?_,?_,?_⟩
  · simpa [num] using (twiceX W h.1 e).symm
  · simp [num,den]
  · simp [den]

lemma step0 (P : W.toAffine.Point) {x y : F} (h : W.toAffine.Nonsingular x y) :
    let Q : W.toAffine.Point := .some x y h
    let a := num P
    let b := den P
    Sym (P+Q) (P-Q)
      ((a*x)^2 - W.b₄*(a*x)*b - W.b₆*(a+x*b)*b - W.b₈*b^2)
      (2*(a*x)*(a+x*b)+W.b₂*(a*x)*b+W.b₄*(a+x*b)*b+W.b₆*b^2)
      ((a-x*b)^2) := by
  intro Q
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def,zero_add,zero_sub]
    exact ⟨1,one_ne_zero,by simp [Q,num,den,pow_two],
      by simp [Q,num,den]; ring,by simp [Q,num,den]⟩
  | some z w g =>
    dsimp only [num,den]
    by_cases e : z = x
    · subst z
      have t : Sym (Q+Q) (Q-Q)
          ((x*x)^2 - W.b₄*(x*x)*1 - W.b₆*(x+x*1)*1 - W.b₈*1^2)
          (2*(x*x)*(x+x*1)+W.b₂*(x*x)*1+W.b₄*(x+x*1)*1+W.b₆*1^2)
          ((x-x*1)^2) := by
        convert diagonal h using 1 <;> ring
      rcases Affine.Y_eq_of_X_eq g.1 h.1 rfl with rfl|rfl
      · exact t
      have r := t.swapNeg
      rw [show -(Q-Q) = -Q+Q by abel,show -(Q+Q) = -Q-Q by abel] at r
      exact r
    unfold Q
    rw [Affine.Point.add_of_X_ne e,sub_eq_add_neg,Affine.Point.neg_some,
      Affine.Point.add_of_X_ne e]
    obtain ⟨u,v⟩ := distinct W g.1 h.1 e
    refine ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr e),?_,?_,?_⟩ <;> simp only [num,den]
    · linear_combination -u
    · linear_combination -v
    · ring

lemma step {P : W.toAffine.Point} {x y a b : F} (h : W.toAffine.Nonsingular x y)
    (r : Rep P a b) :
    let Q : W.toAffine.Point := .some x y h
    Sym (P+Q) (P-Q)
      ((a*x)^2 - W.b₄*(a*x)*b - W.b₆*(a+x*b)*b - W.b₈*b^2)
      (2*(a*x)*(a+x*b)+W.b₂*(a*x)*b+W.b₄*(a+x*b)*b+W.b₆*b^2)
      ((a-x*b)^2) := by
  intro Q
  obtain ⟨k,hk,rfl,rfl⟩ := r
  obtain ⟨t,ht,u,v,w⟩ := step0 P h
  refine ⟨k^2*t,mul_ne_zero (pow_ne_zero _ hk) ht,?_,?_,?_⟩ <;> unfold Q
  · linear_combination k^2*u
  · linear_combination k^2*v
  · linear_combination k^2*w

end Coordinates

section Extraction
variable {F : Type} [Field F] {W : WeierstrassCurve F}

def left (a b c u v r s : F) := r*(1+s*v)*a + s^2*(b*v-c*u)
def right (a b c u v r s : F) := s*(1+r*u)*c + r^2*(b*u-a*v)

/-- Given a symmetric pair of projective points and a primitive representative
[u:v] of the second, extract a representative of the first without division. -/
lemma extract {P Q : W.toAffine.Point} {a b c u v r s : F}
    (h : Sym P Q a b c) (g : Rep Q u v) (e : r*u+s*v = 1) :
    Rep P (left a b c u v r s) (right a b c u v r s) ∧
      left a b c u v r s * u = a ∧
      left a b c u v r s * v + right a b c u v r s * u = b := by
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := h
  obtain ⟨k,hk,rfl,rfl⟩ := g
  have X : left (t*(num P*num Q)) (t*(num P*den Q+den P*num Q)) (t*(den P*den Q))
      (k*num Q) (k*den Q) r s = t/k * num P := by
    apply mul_right_cancel₀ hk
    rw [mul_right_comm (t/k),div_mul_cancel₀ _ hk]
    unfold left
    linear_combination t*num P*(1+s*(k*den Q))*e
  have Y : right (t*(num P*num Q)) (t*(num P*den Q+den P*num Q)) (t*(den P*den Q))
      (k*num Q) (k*den Q) r s = t/k * den P := by
    apply mul_right_cancel₀ hk
    rw [mul_right_comm (t/k),div_mul_cancel₀ _ hk]
    unfold right
    linear_combination t*den P*(1+r*(k*num Q))*e
  rw [X,Y]
  exact ⟨⟨_,div_ne_zero ht hk,rfl,rfl⟩,by field_simp,by field_simp⟩

end Extraction

open Polynomial
variable {F : Type} [Field F] {W : WeierstrassCurve F}

lemma ordinate [IsAlgClosed F] [W.IsElliptic] (x : F) :
    ∃ y, W.toAffine.Nonsingular x y := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root
    (X^2 + C (W.a₁*x+W.a₃)*X - C (x^3+W.a₂*x^2+W.a₄*x+W.a₆))
    (by apply ne_of_eq_of_ne (b := (2:WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  refine ⟨y,?_⟩
  rw [← Affine.equation_iff_nonsingular,Affine.equation_iff]
  simp [Polynomial.IsRoot.def] at hy
  simp only [toAffine]
  linear_combination hy

def prod (W : WeierstrassCurve F) (N D : F[X]) :=
  (N*X)^2 - C W.b₄*(N*X)*D - C W.b₆*(N+X*D)*D - C W.b₈*D^2

def sum (W : WeierstrassCurve F) (N D : F[X]) :=
  2*(N*X)*(N+X*D)+C W.b₂*N*(X*D)+C W.b₄*(N+X*D)*D+C W.b₆*D^2

def discr (N D : F[X]) := (N-X*D)^2

section Polynomials
variable [DecidableEq F] {N D U V : F[X]} {n : ℕ}

def HasX (W : WeierstrassCurve F) (n : ℕ) (N D : F[X]) : Prop :=
  ∀ x y (h : W.toAffine.Nonsingular x y),
    Rep (n • (Affine.Point.some x y h)) (N.eval x) (D.eval x)

lemma HasX.coprime [W.IsElliptic] [IsAlgClosed F]
    (h : HasX W n N D) : IsCoprime N D := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F N D).mpr
  intro x
  obtain ⟨y,g⟩ := ordinate (W := W) x
  obtain ⟨t,ht,e,f⟩ := h x y g
  simp only [coe_aeval_eq_eval,e,f]
  cases n • Affine.Point.some x y g <;> simp [num,den,ht]

lemma HasX.next [W.IsElliptic] [IsAlgClosed F]
    (h : HasX W n U V) (g : HasX W (n+1) N D) :
    ∃ A B : F[X], HasX W (n+2) A B ∧
      A*U = prod W N D ∧ A*V+B*U = sum W N D := by
  obtain ⟨r,s,e⟩ := h.coprime
  let a := prod W N D
  let b := sum W N D
  let c := discr N D
  let A := r*(1+s*V)*a + s^2*(b*V-c*U)
  let B := s*(1+r*U)*c + r^2*(b*U-a*V)
  have point (x y : F) (p : W.toAffine.Nonsingular x y) :
      Rep ((n+2) • Affine.Point.some x y p) (A.eval x) (B.eval x) ∧
        (A*U).eval x = a.eval x ∧ (A*V+B*U).eval x = b.eval x := by
    let P := Affine.Point.some x y p
    have symm : Sym ((n+2) • P) (n • P) (a.eval x) (b.eval x) (c.eval x) := by
      have t := step p (g x y p)
      change Sym ((n+1) • P + P) ((n+1) • P - P) _ _ _ at t
      rw [← succ_nsmul,show (n+1) • P - P = n • P by rw [succ_nsmul,add_sub_cancel_right]] at t
      simpa [a,b,c,prod,sum,discr,mul_assoc] using t
    have ee := congrArg (eval x) e
    simp only [eval_add,eval_mul,eval_one] at ee
    simpa only [A,B,eval_mul,eval_add,eval_one,eval_pow,eval_sub,left,right,P] using
      extract symm (h x y p) ee
  refine ⟨A,B,fun x y p => (point x y p).1,Polynomial.funext ?_,Polynomial.funext ?_⟩
  · intro x
    obtain ⟨y,p⟩ := ordinate (W := W) x
    exact (point x y p).2.1
  · intro x
    obtain ⟨y,p⟩ := ordinate (W := W) x
    exact (point x y p).2.2

end Polynomials

section Degrees

/-- The coefficient at the indicated bound may vanish when the characteristic
divides a multiplication index. -/
def Top (f : F[X]) (d : ℕ) (c : F) := f.natDegree ≤ d ∧ f.coeff d = c

namespace Top

variable {f g : F[X]} {m n : ℕ} {a b : F}

lemma loose (h : f.natDegree < n) : Top f n 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

lemma raise (h : Top f n a) (hn : n < m) : Top f m 0 :=
  loose (h.1.trans_lt hn)

lemma degree (h : Top f n a) (ha : a ≠ 0) : f.natDegree = n :=
  le_antisymm h.1 (le_natDegree_of_ne_zero (h.2 ▸ ha : f.coeff n ≠ 0))

lemma ne (h : Top f n a) (ha : a ≠ 0) : f ≠ 0 := by
  intro e; exact ha (by rw [← h.2,e,coeff_zero])

lemma cst (a : F) : Top (C a) 0 a := by simp [Top]
lemma var : Top (X : F[X]) 1 1 := by simp [Top]

lemma mul (h : Top f n a) (j : Top g m b) : Top (f*g) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 j.1),
    by rw [coeff_mul_add_eq_of_natDegree_le h.1 j.1,h.2,j.2]⟩

lemma add (h : Top f n a) (j : Top g n b) : Top (f+g) n (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 j.1),by rw [coeff_add,h.2,j.2]⟩

lemma sub (h : Top f n a) (j : Top g n b) : Top (f-g) n (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 j.1),by rw [coeff_sub,h.2,j.2]⟩

lemma scale (h : Top f n a) (b : F) : Top (C b*f) n (b*a) := by
  simpa only [zero_add] using (cst b).mul h

lemma square (h : Top f n a) : Top (f^2) (n+n) (a^2) := by
  simpa only [pow_two] using h.mul h

lemma cancel (h : Top (f*g) (n+m) a) (j : Top g m 1) : Top f n a := by
  have u : f.natDegree ≤ n := by
    by_cases e : f = 0
    · simp [e]
    have v := h.1
    rw [natDegree_mul e (j.ne one_ne_zero),j.degree one_ne_zero] at v
    exact Nat.le_of_add_le_add_right v
  have v := h.2
  rw [coeff_mul_add_eq_of_natDegree_le u j.1,j.2,mul_one] at v
  exact ⟨u,v⟩

lemma strip (h : Top (X*f) n a) (hn : 0 < n) : Top f n 0 := by
  apply loose
  by_cases e : f = 0
  · simpa [e] using hn
  have v := h.1
  rw [natDegree_mul X_ne_zero e,natDegree_X] at v
  omega

lemma derivativeX (h : Top f n a) : Top (X*derivative f) n (a*n) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_|k) hk
    · omega
    rw [coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hk),zero_mul]
  · cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,h.2,Nat.cast_succ]

end Top

variable {N D U V A B : F[X]} {d n : ℕ} {t : F}

lemma prodTop (W : WeierstrassCurve F) (hn : Top N d 1) (hd : Top (X*D) d t) (p : 0 < d) :
    Top (prod W N D) (d+1+(d+1)) 1 := by
  have u := hd.strip p
  have hx := hn.mul Top.var
  have y := hn.add hd
  have a := (hx.scale W.b₄).mul u
  have b := (y.scale W.b₆).mul u
  have c := u.square.scale W.b₈
  have e := ((hx.square.sub (a.raise (by omega : d+1+d < d+1+(d+1)))).sub
    (b.raise (by omega))).sub (c.raise (by omega))
  simpa only [prod,mul_one,one_pow,sub_zero] using e

lemma sumTop (W : WeierstrassCurve F) (hn : Top N d 1) (hd : Top (X*D) d t) (p : 0 < d) :
    Top (X*sum W N D) (d+1+(d+1)) (2*(1+t)) := by
  have u := hd.strip p
  have hx := hn.mul Top.var
  have y := hn.add hd
  have a := (hn.scale W.b₂).mul hd
  have b := (y.scale W.b₄).mul u
  have c := u.square.scale W.b₆
  have e := ((((hx.scale 2).mul y).add (a.raise (by omega))).add (b.raise (by omega))).add
    (c.raise (by omega))
  have z := Top.var.mul e
  rw [show 1+(d+1+d) = d+1+(d+1) by omega] at z
  simpa only [sum,map_ofNat,mul_one,one_mul,add_zero] using z

end Degrees

section Multiplication

lemma degreeStep {U V N D A B : F[X]} {n : ℕ}
    (hu : Top U (n^2) 1) (hv : Top (X*V) (n^2) ((n:F)^2))
    (hn : Top N ((n+1)^2) 1) (hd : Top (X*D) ((n+1)^2) (((n+1:ℕ):F)^2))
    (a : A*U = prod W N D) (b : A*V+B*U = sum W N D) :
    Top A ((n+2)^2) 1 ∧ Top (X*B) ((n+2)^2) (((n+2:ℕ):F)^2) := by
  have h1 := prodTop W hn hd (by positivity)
  have h2 := sumTop W hn hd (by positivity)
  have idx : (n+1)^2+1+((n+1)^2+1) = (n+2)^2+n^2 := by ring
  rw [← a,idx] at h1
  rw [← b,idx] at h2
  have ha : Top A ((n+2)^2) 1 := h1.cancel hu
  have hb := h2.sub (ha.mul hv)
  rw [show X*(A*V+B*U)-A*(X*V) = X*B*U by ring,
      show (2:F)*(1+((n+1:ℕ):F)^2)-1*(n:F)^2 = ((n+2:ℕ):F)^2 by push_cast; ring] at hb
  exact ⟨ha,hb.cancel hu⟩

lemma multiply [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) : ∃ N D : F[X], HasX W n N D ∧ Top N (n^2) 1 ∧ Top (X*D) (n^2) ((n:F)^2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1,0,?_,by simp [Top],by simp [Top]⟩
    intro x y h
    rw [zero_smul]
    exact ⟨1,one_ne_zero,by simp [num],by simp [den]⟩
  | one =>
    refine ⟨X,1,?_,by simp [Top],by simp [Top]⟩
    intro x y h
    rw [one_smul]
    exact ⟨1,one_ne_zero,by simp [num],by simp [den]⟩
  | more n p q =>
    obtain ⟨U,V,h,hu,hv⟩ := p
    obtain ⟨N,D,g,hn,hd⟩ := q
    obtain ⟨A,B,f,a,b⟩ := h.next g
    exact ⟨A,B,f,degreeStep hu hv hn hd a b⟩

end Multiplication

section GenericFiber
variable {N D : F[X]} {d : ℕ}

def wr (N D : F[X]) : F[X] := derivative N * D - N * derivative D

lemma wr_ne (hn : Top N d 1) (hd : Top (X*D) d (d:F)) (p : (d:F) ≠ 0) :
    wr N D ≠ 0 := by
  have e := (hn.derivativeX.mul hd).sub (hn.mul (hd.derivativeX.sub hd))
  rw [show X*derivative N*(X*D)-N*(X*derivative (X*D)-X*D) = X^2*wr N D by
    rw [derivative_mul,derivative_X]; unfold wr; ring,
    show (1:F)*d*d - 1*(d*d-(d:F)) = d by ring] at e
  exact (mul_ne_zero_iff.mp (e.ne p)).2

lemma twoPoly [W.IsElliptic] : W.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro e
  have a := W.twoTorsionPolynomial.coeff_eq_a
  have b := W.twoTorsionPolynomial.coeff_eq_b
  have c := W.twoTorsionPolynomial.coeff_eq_d
  rw [e,coeff_zero] at a b c
  change (0:F) = 4 at a
  change (0:F) = W.b₂ at b
  change (0:F) = W.b₆ at c
  have h : (2:F) = 0 := eq_zero_of_pow_eq_zero
    (show (2:F)^2 = 0 by rw [show (2:F)^2 = 4 by ring,a.symm])
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
  have h1 : W.a₁ = 0 := by simpa [b₂,← a] using b.symm
  have h3 : W.a₃ = 0 := by simpa [b₆,← a] using c.symm
  exact W.isUnit_Δ.ne_zero (by simp [Δ_of_char_two,h1,h3])

lemma fiberSep [IsAlgClosed F] (h : IsCoprime N D) (a : F)
    (avoid : ∀ x, (wr N D).eval x = 0 → N.eval x / D.eval x ≠ a) :
    (N-C a*D).Separable := by
  rw [separable_def,Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
  intro x
  simp only [coe_aeval_eq_eval,eval_sub,eval_mul,eval_C,derivative_sub,
    derivative_mul,derivative_C,zero_mul,zero_add]
  by_cases u : N.eval x - a*D.eval x = 0
  · right
    intro v
    have m : D.eval x ≠ 0 := by
      have t := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F N D).mp h x
      simp only [coe_aeval_eq_eval] at t
      intro f
      rw [f,mul_zero,sub_zero] at u
      exact t.elim (fun i => i u) (fun i => i f)
    have j : (wr N D).eval x = 0 := by
      rw [wr,eval_sub,eval_mul,eval_mul]
      linear_combination D.eval x*v - (derivative D).eval x*u
    exact avoid x j ((div_eq_iff m).mpr (sub_eq_zero.mp u))
  exact Or.inl u

lemma generic [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsCoprime N D) (e : wr N D ≠ 0) :
    ∃ (a b : F) (g : W.toAffine.Nonsingular a b),
      (Affine.Point.some a b g) ≠ -(Affine.Point.some a b g) ∧ (N-C a*D).Separable := by
  let bad := (wr N D).roots.toFinset.image (fun x => N.eval x/D.eval x)
  obtain ⟨a,ha⟩ := Finset.exists_notMem (bad ∪ W.twoTorsionPolynomial.toPoly.roots.toFinset)
  obtain ⟨b,hb⟩ := ordinate (W := W) a
  refine ⟨a,b,hb,?_,fiberSep h a ?_⟩
  · intro eq
    rw [Affine.Point.neg_some] at eq
    have f := (Affine.Point.some.inj eq).2
    apply ha
    apply Finset.mem_union_right
    rw [Multiset.mem_toFinset,mem_roots twoPoly]
    have t := twiceDen W hb.1
    rw [sub_eq_zero.mpr f,zero_pow (by decide : 2 ≠ 0)] at t
    simpa [IsRoot.def,twoTorsionPolynomial,Cubic.toPoly,mul_assoc] using t.symm
  · intro x hx eq
    apply ha
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨x,Multiset.mem_toFinset.mpr ((mem_roots e).mpr hx),eq⟩)

lemma countRoots [IsAlgClosed F] {p : F[X]} (hp : p.Separable) (h : p ≠ 0) :
    Nat.card {x : F // p.eval x = 0} = p.natDegree := by
  let s := p.roots.toFinset
  have eq : ∀ x : F, p.eval x = 0 ↔ x ∈ s := by
    intro x
    unfold s
    rw [Multiset.mem_toFinset,mem_roots h]
    rfl
  let e : {x : F // p.eval x = 0} ≃ ↥s :=
    Equiv.subtypeEquiv (Equiv.refl F) eq
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots hp),(IsAlgClosed.splits p).natDegree_eq_card_roots]

end GenericFiber

section Counting
variable [DecidableEq F] {N D : F[X]} {n : ℕ}

lemma criterion (h : HasX W n N D) {a b x y : F}
    (g : W.toAffine.Nonsingular a b) (p : W.toAffine.Nonsingular x y) :
    (N-C a*D).eval x = 0 ↔
      n • Affine.Point.some x y p = Affine.Point.some a b g ∨
      n • Affine.Point.some x y p = -Affine.Point.some a b g := by
  obtain ⟨t,ht,u,v⟩ := h x y p
  rw [eval_sub,eval_mul,eval_C,u,v]
  cases n • Affine.Point.some x y p with
  | zero => simp [num,den,ht]
  | some z w e =>
    rw [← Affine.Point.X_eq_iff]
    change t*z - a*(t*1) = 0 ↔ z = a
    rw [mul_one,mul_comm a,← mul_sub,mul_eq_zero,or_iff_right ht,sub_eq_zero]

lemma fiberCount [IsAlgClosed F] [W.IsElliptic] (h : HasX W n N D) {a b : F}
    (g : W.toAffine.Nonsingular a b)
    (ng : Affine.Point.some a b g ≠ -Affine.Point.some a b g) :
    Nat.card {P : W.toAffine.Point // n • P = Affine.Point.some a b g} =
      Nat.card {x : F // (N-C a*D).eval x = 0} := by
  let R := Affine.Point.some a b g
  let T := {P : W.toAffine.Point // n • P = R}
  have nz (P : T) : P.val ≠ 0 := by
    intro e
    exact Affine.Point.some_ne_zero g (P.property.symm.trans (by rw [e,smul_zero]))
  have ok (P : T) : (N-C a*D).eval (num P.val) = 0 := by
    rcases P with ⟨_|⟨x,y,p⟩,e⟩
    · exact (nz ⟨_,e⟩ rfl).elim
    · exact (criterion h g p).mpr (Or.inl e)
  let f : T → {x : F // (N-C a*D).eval x = 0} := fun P => ⟨_,ok P⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro P Q eq
    have rel : P.val = Q.val ∨ P.val = -Q.val := by
      have z : num P.val = num Q.val := congrArg Subtype.val eq
      have p := nz P
      have q := nz Q
      cases ep : P.val with
      | zero => exact (p ep).elim
      | some x y hx =>
        cases eq' : Q.val with
        | zero => exact (q eq').elim
        | some u v hu =>
          rw [ep,eq'] at z
          exact Affine.Point.X_eq_iff.mp z
    refine Subtype.ext (rel.resolve_right fun e => ng ?_)
    exact P.property.symm.trans (by rw [e,smul_neg,Q.property])
  · rintro ⟨x,e⟩
    obtain ⟨y,p⟩ := ordinate (W := W) x
    rcases (criterion h g p).mp e with u|u
    · exact ⟨⟨_,u⟩,rfl⟩
    · exact ⟨⟨-Affine.Point.some x y p,by rw [smul_neg,u,neg_neg]⟩,rfl⟩

end Counting

lemma kernelCount {A : Type} [AddCommGroup A] (n : ℕ) (R : A)
    (h : Nat.card {P : A // n • P = R} = n^2) (hn : 0 < n) :
    Nat.card (AddSubgroup.torsionBy A (n:ℤ)) = n^2 := by
  obtain ⟨⟨P,p⟩⟩ := (Nat.card_pos_iff.mp
    (show 0 < Nat.card {P : A // n • P = R} by rw [h]; positivity)).1
  let e : AddSubgroup.torsionBy A (n:ℤ) ≃ {P : A // n • P = R} := {
    toFun Q := ⟨Q.val+P,by
      rw [smul_add,AddSubgroup.torsionBy.nsmul_iff.mp Q.property,p,zero_add]⟩
    invFun Q := ⟨Q.val-P,AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [smul_sub,Q.property,p,sub_self])⟩
    left_inv Q := Subtype.ext (add_sub_cancel_right _ _)
    right_inv Q := Subtype.ext (sub_add_cancel _ _) }
  exact (Nat.card_congr e).trans h

lemma primeToChar [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (e : (n:F) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n:ℤ)) = n^2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
  obtain ⟨N,D,h,u,v⟩ := multiply W n
  have d : 0 < n^2 := by positivity
  have w := wr_ne u (by simpa only [Nat.cast_pow] using v : Top (X*D) (n^2) ((n^2:ℕ):F))
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ e)
  obtain ⟨a,b,g,ng,s⟩ := generic W h.coprime w
  have t : Top (N-C a*D) (n^2) 1 := by
    simpa only [mul_zero,sub_zero] using u.sub ((v.strip d).scale a)
  apply kernelCount n (Affine.Point.some a b g) _ hn
  rw [fiberCount h g ng,countRoots s (t.ne one_ne_zero),t.degree one_ne_zero]

end TorsionDegree

open TorsionDegree WeierstrassCurve

open scoped Classical
theorem OMA.leaf6 : ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ Nat.card k →
    Nat.card (AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)) = ℓ ^ 2 := by
  classical
  intro k inst ft D hD ℓ hl hn
  have he : (ℓ : AlgebraicClosure k) ≠ 0 := by
    intro z
    have ch : CharP k ℓ := (Algebra.charP_iff k (AlgebraicClosure k) ℓ).mpr
      ((CharP.charP_iff_prime_eq_zero hl).mpr z)
    apply hn
    rw [Nat.card_eq_fintype_card,← CharP.cast_eq_zero_iff k ℓ]
    exact FiniteField.cast_card_eq_zero k
  let W := D.toAffine.baseChange (AlgebraicClosure k)
  have h : W.IsElliptic := by
    rw [isElliptic_iff,show W = D.map (algebraMap k (AlgebraicClosure k)) from rfl,map_Δ]
    exact D.isUnit_Δ.map _
  exact primeToChar W ℓ he

end
end LocalPart6

namespace ESControl
open scoped Classical
open WeierstrassCurve

lemma frobBij (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k) :
    Function.Bijective (Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))) := by
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  refine ⟨Affine.Point.map_injective _, fun P => ⟨Affine.Point.map f.symm.toAlgHom P, ?_⟩⟩
  rw [Affine.Point.map_map]
  have he : (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).comp f.symm.toAlgHom =
      AlgHom.id k (AlgebraicClosure k) := by
    ext x
    exact f.apply_symm_apply x
  rw [he]
  cases P <;> rfl



lemma detect {T : Type} [AddCommGroup T] {ℓ : ℕ} (hp : ℓ.Prime)
    (ht : ∀ P : T, ℓ • P = 0) (hn : Nat.card T ≠ 1)
    {a b : ℤ} (h : ∀ P : T, a • P = b • P) : (ℓ : ℤ) ∣ a - b := by
  have hnt : Nontrivial T := not_subsingleton_iff_nontrivial.mp
    (fun hs => hn (Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩))
  obtain ⟨P, hP⟩ := exists_ne (0 : T)
  let fact : Fact ℓ.Prime := ⟨hp⟩
  rw [← addOrderOf_eq_prime (ht P) hP, addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, h, sub_self]

lemma torusCount {Y K : Type} [AddCommGroup Y] [Field K] [IsAlgClosed K]
    (e : Y ≃+ Additive Kˣ) (ℓ : ℕ) [NeZero (ℓ : K)] :
    Nat.card (AddSubgroup.torsionBy Y (ℓ : ℤ)) = ℓ := by
  let nz : NeZero ℓ := .of_neZero_natCast K
  let f : Y ≃ Kˣ := e.toEquiv.trans Additive.toMul
  have equiv : ∀ x, x ∈ AddSubgroup.torsionBy Y (ℓ : ℤ) ↔ f x ∈ rootsOfUnity ℓ K := by
    intro x
    rw [AddSubgroup.torsionBy.nsmul_iff, mem_rootsOfUnity]
    change ℓ • x = 0 ↔ (e x).toMul ^ ℓ = 1
    change ℓ • x = 0 ↔ ℓ • e x = 0
    rw [← map_nsmul]
    exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (h.trans (map_zero e).symm)⟩
  exact (Nat.card_congr (f.subtypeEquiv equiv)).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity K ℓ)

end ESControl



/-
# Strict elementary Hecke bound in weight two

The maximum of the Petersson norm is attained. Equality at the trivial
bound for Tₚ would propagate that maximum at every height pⁿ im z,
contradicting decay at infinity.
-/

namespace ESControl
noncomputable section
open Filter Topology Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open UpperHalfPlane hiding I
open Matrix hiding mul_smul
open scoped Modular MatrixGroups ComplexConjugate ModularForm
open CheckIntegral.GeneralLevel
open AllHasseWeilUp AllWeakModularity HasseHecke GoodCosets
open ModularGroup

section Maximum
variable {f : ℍ → ℝ}

lemma onDomain (cont : Continuous f) (lim : Tendsto f atImInfty (𝓝 0))
    (x : ℍ) (hx : 0 < f x) : ∃ z, ∀ τ ∈ 𝒟, f τ ≤ f z := by
  have h := lim.eventually_lt_const hx
  rw [atImInfty, eventually_comap, eventually_atTop] at h
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, _, hz⟩ := ((isCompact_truncatedFundamentalDomain y).insert x).exists_isMaxOn
    (Set.insert_nonempty _ _) cont.continuousOn
  refine ⟨z, fun τ hτ => ?_⟩
  rcases le_total y τ.im with h|h
  · exact le_trans (hy _ h τ rfl).le (hz (Set.mem_insert _ _))
  · exact hz (Set.mem_insert_of_mem _ ⟨hτ,h⟩)

lemma maximum {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (cont : Continuous f) (lim : ∀ g : SL(2, ℤ), Tendsto (fun τ => f (g • τ)) atImInfty (𝓝 0))
    (inv : ∀ g ∈ Γ, ∀ τ, f (g • τ) = f τ) (x : ℍ) (hx : 0 < f x) :
    ∃ z, 0 < f z ∧ ∀ τ, f τ ≤ f z := by
  classical
  let : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  have h (q : SL(2, ℤ) ⧸ Γ) : ∃ z, ∀ τ ∈ 𝒟, f (q.out⁻¹ • τ) ≤ f z := by
    obtain ⟨z, hz⟩ := onDomain (f := fun τ => f (q.out⁻¹ • τ)) (by simp only [sl_moeb]; fun_prop)
      (lim _) (q.out • x) (by simpa [-sl_moeb])
    exact ⟨_,hz⟩
  choose z hz using h
  obtain ⟨q,_,hq⟩ := Finset.univ.exists_max_image (fun q => f (z q)) Finset.univ_nonempty
  have major (τ : ℍ) : f τ ≤ f (z q) := by
    obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
    let q' : SL(2, ℤ) ⧸ Γ := ⟦g⟧
    have hh : q'.out⁻¹ * g ∈ Γ := by
      rw [← QuotientGroup.leftRel_apply, ← Quotient.eq]
      exact Quotient.out_eq q'
    rw [← inv _ hh τ, mul_smul]
    exact le_trans (hz _ _ hg) (hq q' (Finset.mem_univ _))
  exact ⟨_,lt_of_lt_of_le hx (major x),major⟩
end Maximum

section Petersson
variable {N : ℕ} [NeZero N] (f : CuspForm (G N) 2)

def height (z : ℍ) : ℝ := ‖f z‖ * z.im

omit [NeZero N] in
lemma height_sq (z : ℍ) : height f z ^ 2 = ‖petersson 2 f f z‖ := by
  simp [height, petersson, abs_of_pos z.im_pos, sq, mul_assoc, mul_left_comm, mul_comm]

open ConjAct Pointwise in
lemma petersson_decay (g : SL(2, ℤ)) :
    Tendsto (fun z : ℍ => ‖petersson 2 f f (g • z)‖) atImInfty (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [← UpperHalfPlane.petersson_slash_SL]
  have : ((toConjAct (g : GL (Fin 2) ℝ)⁻¹) • G N).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj (G N) (mapGL ℚ g)⁻¹
  exact (CuspFormClass.zero_at_infty <| CuspForm.translate f g).petersson_isZeroAtImInfty_left 2 _
    (ModularForm.translate f g)

lemma height_max (hf : AllPrimitive.Eigen f) :
    ∃ z, 0 < height f z ∧ ∀ τ, height f τ ≤ height f z := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    have zero : (f : ℍ → ℂ) = 0 := funext h
    have h1 := hf.1
    unfold AllPrimitive.coeff at h1
    rw [zero, UpperHalfPlane.qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  have pos : 0 < ‖petersson 2 f f x‖ := by
    rw [← height_sq, height]
    positivity
  obtain ⟨z, hp, hz⟩ := maximum (f := fun z => ‖petersson 2 f f z‖) (Γ := (G N).comap (mapGL ℝ)) (by fun_prop)
    (petersson_decay f) (fun _ h _ => SlashInvariantFormClass.norm_petersson_smul h) x pos
  simp_rw [← height_sq] at hp hz
  have nn (w : ℍ) : 0 ≤ height f w := by unfold height; positivity
  exact ⟨z, lt_of_le_of_ne (nn z) (fun h => by rw [← h] at hp; simp at hp),
    fun τ => (sq_le_sq₀ (nn τ) (nn z)).mp (hz τ)⟩

end Petersson
section Bound
variable {N p : ℕ} [NeZero N] [NeZero p] (f : CuspForm (G N) 2)

lemma imV (p : ℕ) [NeZero p] (z : ℍ) : (V p • z).im = p * z.im := by
  have h := congrArg Complex.im (actV p z)
  simpa [Complex.mul_im] using h

lemma imD (i : Fin p) (z : ℍ) : (D i • z).im = z.im / p := by
  have h := congrArg Complex.im (actD i z)
  simpa using h

lemma heckeEstimate (hp : p.Prime) (away : ¬ p ∣ N) (hf : AllPrimitive.Eigen f) (z : ℍ) :
    ‖AllPrimitive.coeff f p‖ * height f z ≤
      height f (V p • z) + ∑ i : Fin p, height f (D i • z) := by
  have eq := congrFun (TraceHecke.eigenT hp away f hf.2) z
  rw [slashSum, Fintype.sum_option] at eq
  simp only [Dext, E_eq_V, Pi.add_apply, Finset.sum_apply, slashD, slashV,
    Pi.smul_apply, smul_eq_mul] at eq
  have hs := norm_add_le (f (V p • z) * p) (∑ i : Fin p, f (D i • z) / p)
  have b := le_trans hs (add_le_add_right (norm_sum_le _ _) _)
  rw [eq, norm_mul] at b
  change ‖TraceHecke.a f p‖ * height f z ≤ _
  unfold height
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right b z.im_pos.le)
  simp only [norm_mul, norm_div, Complex.norm_natCast, add_mul, Finset.sum_mul, imV, imD]
  apply le_of_eq
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

lemma propagates (hp : p.Prime) (away : ¬ p ∣ N) (hf : AllPrimitive.Eigen f)
    (large : (p : ℝ) + 1 ≤ ‖AllPrimitive.coeff f p‖) (z : ℍ)
    (major : ∀ τ, height f τ ≤ height f z) : height f (V p • z) = height f z := by
  apply le_antisymm (major _)
  have b := heckeEstimate f hp away hf z
  have s : (∑ i : Fin p, height f (D i • z)) ≤ p * height f z := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => major (D i • z)))
  have hz : 0 ≤ height f z := by unfold height; positivity
  linarith [mul_le_mul_of_nonneg_right large hz]

theorem strictBound (hp : p.Prime) (away : ¬ p ∣ N) (hf : AllPrimitive.Eigen f) :
    ‖AllPrimitive.coeff f p‖ < (p : ℝ) + 1 := by
  by_contra! large
  obtain ⟨z, pos, major⟩ := height_max f hf
  let Z : ℕ → ℍ := Nat.rec z (fun _ τ => V p • τ)
  have same (n : ℕ) : height f (Z n) = height f z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (propagates f hp away hf large (Z n) (fun τ => (major τ).trans_eq ih.symm)).trans ih
  have hZ (n : ℕ) : (Z n).im = (p : ℝ)^n * z.im := by
    induction n with
    | zero => simp [Z]
    | succ n ih =>
      change (V p • Z n).im = _
      rw [imV, ih, pow_succ', mul_assoc]
  have lim : Tendsto Z atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    simpa only [Function.comp_def, hZ] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)).atTop_mul_const z.im_pos
  have decay := (petersson_decay f 1).comp lim
  simp only [Function.comp_def, one_smul, ← height_sq, same] at decay
  have h := tendsto_nhds_unique decay tendsto_const_nhds
  exact (pow_pos pos 2).ne h


end Bound
end
end ESControl



namespace ESControl
noncomputable section
open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum


section Rank
variable {Y : Type} [AddCommGroup Y]
variable {k : Type} [Field k] [Fintype k]

abbrev GroupOf (D : WeierstrassCurve k) :=
  (D.toAffine.baseChange (AlgebraicClosure k)).Point

def Frob (D : WeierstrassCurve k) : GroupOf D →+ GroupOf D :=
  Affine.Point.map (W' := D.toAffine)
    (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))

def Relation (p N : ℕ) (z : ℤ) (D : WeierstrassCurve k) : Prop :=
  ∀ P : GroupOf D, z • Frob D P = (p : ℤ) • P + (if p ∣ N then 0 else Frob D (Frob D P))

def Faithful (Y : Type) [AddCommGroup Y] : Prop :=
  ∀ m : ℤ, (∀ y : Y, m • y = 0) → m = 0

lemma of_torsion (q : ℕ) (t : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ q →
    Nat.card (AddSubgroup.torsionBy Y (ℓ : ℤ)) ≠ 1) (hq : 0 < q) : Faithful Y := by
  intro m h
  obtain ⟨ℓ, bound, hl⟩ := Nat.exists_infinite_primes (max q m.natAbs + 1)
  have hn : ¬ ℓ ∣ q := fun dv => by have := Nat.le_of_dvd hq dv; omega
  let T := AddSubgroup.torsionBy Y (ℓ : ℤ)
  have d := detect (T := T) hl (fun x => AddSubgroup.torsionBy.nsmul x) (t ℓ hl hn)
    (a := m) (b := 0) (fun x => by
      rw [zero_smul]
      exact Subtype.ext (h x.val))
  rw [sub_zero] at d
  by_contra ne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr d)
  omega

lemma smooth_rank (D : WeierstrassCurve k) (hD : D.IsElliptic) : Faithful (GroupOf D) := by
  apply of_torsion (Nat.card k) _ Nat.card_pos
  intro ℓ hl hn
  rw [LocalPart6.OMA.leaf6 k D hD ℓ hl hn]
  nlinarith [hl.one_lt]

lemma nodal_rank (hp : (Nat.card k).Prime) (e : Y ≃+ Additive (AlgebraicClosure k)ˣ) :
    Faithful Y := by
  apply of_torsion (Nat.card k) _ Nat.card_pos
  intro ℓ hl hn
  have cp : CharP k (Nat.card k) :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero])
  have nz : NeZero (ℓ : k) := ⟨fun h => hn (by
    have he := (Nat.prime_dvd_prime_iff_eq hp hl).mp ((CharP.cast_eq_zero_iff k _ ℓ).mp h)
    exact he.symm.dvd)⟩
  have nz' : NeZero (ℓ : AlgebraicClosure k) :=
    nz.of_injective (algebraMap k (AlgebraicClosure k)).injective
  rw [torusCount e ℓ]
  exact hl.ne_one
end Rank

section Additive
open Polynomial
variable {k : Type} [Field k] [Fintype k]
variable (D : WeierstrassCurve k)

def coord (b : Bool) : GroupOf D → AlgebraicClosure k
  | .zero => 0
  | .some x y _ => if b then x else y

lemma coord_Frob (b : Bool) (P : GroupOf D) :
    coord D b (Frob D P) = coord D b P ^ Fintype.card k := by
  cases P with
  | zero => exact (zero_pow (show Fintype.card k ≠ 0 from Fintype.card_pos.ne')).symm
  | some x y h => cases b <;> rfl

lemma coord_iterate (b : Bool) (P : GroupOf D) (n : ℕ) :
    coord D b ((Frob D)^[n] P) = coord D b P ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', coord_Frob, ih, pow_succ, pow_mul]

lemma finite_if_periodic (h : ∀ P : GroupOf D, (Frob D)^[Fintype.card k] P = Frob D P) :
    Finite (GroupOf D) := by
  classical
  let q := Fintype.card k
  let g : (AlgebraicClosure k)[X] := X ^ (q ^ q) - X ^ q
  have hq : 1 < q := Fintype.one_lt_card
  have ne : g ≠ 0 := by
    intro eq
    have d := congrArg (fun P : (AlgebraicClosure k)[X] => P.natDegree) (sub_eq_zero.mp eq)
    rw [natDegree_X_pow, natDegree_X_pow] at d
    exact (show q < q ^ q from by
      calc
        q = q ^ 1 := (pow_one q).symm
        _ < q ^ q := pow_lt_pow_right₀ hq hq).ne d.symm
  let S := g.roots.toFinset
  have good (b) (P : GroupOf D) : coord D b P ∈ S := by
    rw [Multiset.mem_toFinset, mem_roots ne, IsRoot, show g = X ^ (q ^ q) - X ^ q from rfl,
      eval_sub, eval_pow, eval_pow, eval_X, sub_eq_zero]
    exact (coord_iterate D b P q).symm.trans
      ((congrArg (coord D b) (h P)).trans (coord_Frob D b P))
  let toPair : GroupOf D → Option (↥S × ↥S) := fun P => match P with
    | .zero => none
    | .some x y h => some (⟨x,good true (.some x y h)⟩, ⟨y,good false (.some x y h)⟩)
  apply Finite.of_injective toPair
  intro P Q eq
  cases P <;> cases Q <;> simp [toPair] at eq ⊢
  exact ⟨congrArg Subtype.val eq.1, congrArg Subtype.val eq.2⟩

lemma no_additive_scalar (e : GroupOf D ≃+ AlgebraicClosure k)
    (z : ℤ) (scalar : ∀ P, Frob D P = z • P) : False := by
  have act (n : ℕ) (P : GroupOf D) :
      e ((Frob D)^[n] P) = (z : AlgebraicClosure k) ^ n * e P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', scalar, map_zsmul, zsmul_eq_mul, ih, pow_succ', mul_assoc]
  have hz : (z : AlgebraicClosure k) ^ Fintype.card k = z := by
    have hh := congrArg (algebraMap k (AlgebraicClosure k)) (FiniteField.pow_card (z : k))
    simpa using hh
  have finite := finite_if_periodic D fun P => e.injective (by
    rw [act, hz, scalar, map_zsmul, zsmul_eq_mul])
  exact Infinite.not_finite (Finite.of_injective e.symm e.symm.injective)

end Additive
end
end ESControl


/-
# Local conductor support from the Hecke polynomial alone

Use the same equation on geometric points at every prime.
For p dividing the level its quadratic term disappears and at repeated
primes its linear term also vanishes. The latter degenerates exactly to
the characteristic-p torsion identity satisfied by the additive fibre.
-/

namespace ESControl
noncomputable section
open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

open CheckIntegral.GeneralLevel.AllPrimitive

section Operators
variable {Y : Type} [AddCommGroup Y] {F : Y →+ Y} {z t : ℤ} {p : ℕ}

lemma unique_trace (faith : Faithful Y) (inj : Function.Injective F)
    (hz : ∀ P, F (F P) + (p : ℤ) • P = z • F P)
    (ht : ∀ P, F (F P) + (p : ℤ) • P = t • F P) : z = t := by
  apply sub_eq_zero.mp
  apply faith
  intro P
  apply inj
  rw [map_zsmul, map_zero, sub_smul, sub_eq_zero]
  exact (hz P).symm.trans (ht P)

lemma torus_polynomial (hs : z ^ 2 = 1) (ht : ∀ P, F P = ((p : ℤ) * z) • P) (P : Y) :
    F (F P) + (p : ℤ) • P = ((p+1 : ℤ)*z) • F P := by
  rw [ht, ht, ← mul_smul, ← mul_smul, ← add_smul]
  congr 1
  linear_combination -(p : ℤ) * hs

lemma no_endpoint (h : |t| ≤ (p : ℤ)) (hs : z ^ 2 = 1) : t ≠ ((p+1 : ℤ)*z) := by
  rintro rfl
  rw [abs_le] at h
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp at h

end Operators

section Fields
variable {k : Type} [Field k] [Fintype k]
variable (D : WeierstrassCurve k) {z : ℤ} {p N : ℕ}

lemma from_simple (rel : Relation p N z D) (hd : p ∣ N) (hs : z^2 = 1)
    (P : GroupOf D) : Frob D P = (p * z : ℤ) • P := by
  have h := rel P
  rw [if_pos hd, add_zero] at h
  rw [mul_comm, mul_smul, ← h, ← mul_smul, ← sq, hs, one_smul]

lemma from_away (rel : Relation p N z D) (h : ¬ p ∣ N)
    (P : GroupOf D) : Frob D (Frob D P) + (p : ℤ) • P = z • Frob D P := by
  rw [rel P, if_neg h, add_comm]

lemma no_good_at_simple (size : Nat.card k = p) (rel : Relation p N z D)
    (hd : p ∣ N) (hs : z^2 = 1) (he : D.IsElliptic) : False := by
  obtain ⟨bound, trace⟩ := CuspArc.smoothRelation k D he (AlgebraicClosure k)
  rw [size] at bound trace
  exact no_endpoint bound hs (unique_trace (smooth_rank D he) (frobBij k D).1
    trace (torus_polynomial hs (from_simple D rel hd hs)))

lemma additive_killed (size : Nat.card k = p) (e : GroupOf D ≃+ AlgebraicClosure k)
    (P : GroupOf D) : (p : ℤ) • P = 0 := by
  have h : (p : k) = 0 := by rw [← size, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  have h' : (p : AlgebraicClosure k) = 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k)), h, map_zero]
  apply e.injective
  rw [map_zsmul, map_zero, zsmul_eq_mul, Int.cast_natCast, h', zero_mul]

lemma repeated_additive (size : Nat.card k = p) (h : p ∣ N)
    (e : GroupOf D ≃+ AlgebraicClosure k) : Relation p N 0 D := by
  intro P
  rw [if_pos h, zero_zsmul, additive_killed D size e, add_zero]

lemma repeated_excludes (hp : p.Prime) (h : p ∣ N) (rel : Relation p N 0 D)
    (faith : Faithful (GroupOf D)) : False := by
  apply (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  apply faith
  intro P
  have e := rel P
  rw [if_pos h, zero_zsmul, add_zero] at e
  exact e.symm

lemma additive_excludes_away (size : Nat.card k = p) (rel : Relation p N z D)
    (h : ¬ p ∣ N) (e : GroupOf D ≃+ AlgebraicClosure k) : False := by
  apply no_additive_scalar D e z
  intro P
  apply (frobBij k D).1
  change Frob D (Frob D P) = Frob D (z • P)
  rw [map_zsmul, ← from_away D rel h, additive_killed D size e, add_zero]

end Fields

section Control
variable {N : ℕ} (hN : 0 < N) (f : Form N) (eig : Eigen f) (new : New f)

include hN eig new in
theorem support (v : HeightOneSpectrum (𝓞 ℚ))
    [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)] :
    let p := (primesEquiv v).val
    let R := v.adicCompletionIntegers ℚ
    let D := M.reduction R
    ∀ z : ℤ, coeff f p = (z : ℂ) → Relation p N z D →
      (M.HasGoodReduction R ↔ ¬ p ∣ N) ∧
      (p^2 ∣ N → ¬ M.HasMultiplicativeReduction R) ∧
      (¬ p^2 ∣ N → Faithful (GroupOf D)) := by
  intro p R D z hz rel
  let k := IsLocalRing.ResidueField R
  have size : Nat.card k = p := OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.residueSize v
  have hp : p.Prime := (primesEquiv v).property
  have pk : (Nat.card k).Prime := by rw [size]; exact hp
  have away (h : ¬ p ∣ N) : M.HasGoodReduction R := by
    by_contra bad
    have s := CuspArc.singularRelation v M bad (AlgebraicClosure k)
    by_cases hm : M.HasMultiplicativeReduction R
    · rw [if_pos hm] at s
      obtain ⟨e,he⟩ := s
      let u : ℤ := if M.HasSplitMultiplicativeReduction R then 1 else -1
      have hu : u^2 = 1 := by unfold u; split <;> norm_num
      have op (x : GroupOf D) : Frob D x = (p * u : ℤ) • x := by
        apply e.injective
        change e (Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) x) = _
        rw [he, map_zsmul, size]
        by_cases hsplit : M.HasSplitMultiplicativeReduction R <;> simp [u, R] at hsplit ⊢
      have eq := unique_trace (nodal_rank pk e) (frobBij k D).1
        (from_away D rel h) (torus_polynomial hu op)
      let : NeZero N := ⟨hN.ne'⟩
      let : NeZero p := ⟨hp.ne_zero⟩
      have small := strictBound f hp h eig
      rw [hz, eq, Complex.norm_intCast] at small
      push_cast at small
      rcases sq_eq_one_iff.mp hu with pos|neg
      · rw [pos] at small
        norm_num [abs_of_pos (show (0 : ℝ) < p + 1 by positivity)] at small
      · rw [neg] at small
        have hh := neg_lt_of_abs_lt small
        push_cast at hh
        linarith
    · rw [if_neg hm] at s
      exact additive_excludes_away D size rel h s.some
  have no_rank (hr : p^2 ∣ N) : ¬ Faithful (GroupOf D) := by
    have vanish : coeff f p = 0 := CheckIntegral.GeneralLevel.ESAtPrimes.vanish N hN f eig new p hp hr
    have he : z = 0 := by exact_mod_cast hz.symm.trans vanish
    rw [he] at rel
    exact repeated_excludes D hp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hr) rel
  have good (hg : M.HasGoodReduction R) : ¬ p ∣ N := by
    intro h
    have hd : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    by_cases hr : p^2 ∣ N
    · exact no_rank hr (smooth_rank D hd)
    · have sign := exact_sign hN f eig new p hp h hr
      rw [hz] at sign
      exact no_good_at_simple D size rel h (by exact_mod_cast sign) hd
  refine ⟨⟨good, away⟩, ?_, ?_⟩
  · intro hr hm
    have s := CuspArc.singularRelation v M (hm.not_hasGoodReduction R) (AlgebraicClosure k)
    rw [if_pos hm] at s
    obtain ⟨e,_⟩ := s
    exact no_rank hr (nodal_rank pk e)
  · intro hs
    by_cases hg : M.HasGoodReduction R
    · exact smooth_rank D ((hasGoodReduction_iff_isElliptic_reduction R).mp hg)
    have s := CuspArc.singularRelation v M hg (AlgebraicClosure k)
    by_cases hm : M.HasMultiplicativeReduction R
    · rw [if_pos hm] at s
      obtain ⟨e,_⟩ := s
      exact nodal_rank pk e
    · rw [if_neg hm] at s
      have hd : p ∣ N := Classical.byContradiction (fun h => hg (away h))
      have sign := exact_sign hN f eig new p hp hd hs
      rw [hz] at sign
      exfalso
      apply no_additive_scalar D s.some 0
      intro P
      rw [from_simple D rel hd (by exact_mod_cast sign), mul_comm, mul_smul,
        additive_killed D size s.some, zsmul_zero, zero_zsmul]

end Control


end
end ESControl

open scoped Classical
open ESControl WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open CheckIntegral.GeneralLevel.AllPrimitive

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro N hN f hf hn a ha v inst M hm p R k D F relation
  have hp : p.Prime := (primesEquiv v).property
  have haP : coeff f p = (a p : ℂ) := ha p
  have sign (h : p ∣ N) (sq : ¬ p^2 ∣ N) : a p ^ 2 = 1 := by
    have hs : coeff f p ^ 2 = 1 := exact_sign hN f hf hn p hp h sq
    rw [haP] at hs
    exact_mod_cast hs
  have zero (sq : p^2 ∣ N) : a p = 0 := by
    have hv : coeff f p = 0 := CheckIntegral.GeneralLevel.ESAtPrimes.vanish N hN f hf hn p hp sq
    rw [haP] at hv
    exact_mod_cast hv
  have op := relation sign zero
  obtain ⟨good,rep,rank⟩ := ESControl.support hN f hf hn v M (a p) (ha p) op
  refine ⟨good,rep,fun sq => ⟨rank sq,?_⟩⟩
  by_cases h : p ∣ N
  · rw [if_pos h]
    intro x
    rw [← mul_smul]
    exact from_simple (M.reduction R) op h (sign h sq) x
  · rw [if_neg h]
    intro x
    simpa only [if_neg h] using op x

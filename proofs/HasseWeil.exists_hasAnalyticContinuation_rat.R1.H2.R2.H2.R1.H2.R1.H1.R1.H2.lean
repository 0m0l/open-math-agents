import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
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
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro M hM _ g a eigen x hx σ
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

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 :=
  HasseProjection.conjugacy
    (fun N _ => Lagrange.family N)
    (fun N _ => HighPower.divide N)
    (fun N _ => QuotientForms.recover N)
    LevelRational.discrat

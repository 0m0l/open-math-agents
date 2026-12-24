import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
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

end HasseWeilUp
end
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

/-- Kill precisely the coefficients at multiples of one prime, raising level by p. -/
theorem deplete (f : CuspForm (G N) 2) (hpN : p ∣ N) :
    ∃ g : CuspForm (G (p*N)) 2, ∀ n : ℕ, (qExpansion 1 g).coeff n =
      if p ∣ n then 0 else (qExpansion 1 f).coeff n := by
  let u := up f hpN
  refine ⟨old p f - (p : ℂ)⁻¹ • shifted p u, ?_⟩
  intro n
  have period : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos period, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos period, map_sub, PowerSeries.coeff_smul, shifted_coeff]
  have ho : (qExpansion 1 (old p f)).coeff n = (qExpansion 1 f).coeff n := rfl
  rw [ho, smul_eq_mul]
  split_ifs with h
  · unfold u
    rw [coeff f hpN, Nat.mul_div_cancel' h]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    field_simp
    ring
  · simp

/-- Every finite set of level primes can be depleted simultaneously without introducing new primes. -/
theorem depleteSet (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ N)
    (f : CuspForm (G N) 2) :
    ∃ M : ℕ, 0 < M ∧ (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∣ N)) ∧
      ∃ g : CuspForm (G M) 2,
        (∀ n : ℕ, (∃ p ∈ s, p ∣ n) → (qExpansion 1 g).coeff n = 0) ∧
        ∀ n : ℕ, (∀ p ∈ s, ¬ p ∣ n) → (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N, NeZero.pos N, fun _ _ => Iff.rfl, f, by simp, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨hp, hpn⟩ := hs p (Finset.mem_insert_self _ _)
    obtain ⟨M,hM,hlev,g,hz,hk⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    let : NeZero M := ⟨hM.ne'⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨r,hr⟩ := deplete g ((hlev _ hp).mpr hpn)
    refine ⟨p*M,Nat.mul_pos hp.pos hM,?_,r,?_,?_⟩
    · intro q hq
      rw [hq.dvd_mul, hlev q hq]
      exact or_iff_right_of_imp (fun h => h.trans hpn)
    · rintro n ⟨q,hq,hn⟩
      rw [hr]
      rcases Finset.mem_insert.mp hq with rfl|h
      · rw [if_pos hn]
      · rw [hz n ⟨q,h,hn⟩, ite_self]
    · intro n hn
      rw [hr, if_neg (hn p (Finset.mem_insert_self _ _))]
      exact hk n (fun q hq => hn q (Finset.mem_insert_of_mem hq))

end WeakModularity
end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.H4 := by
  intro N hN f
  let : NeZero N := ⟨hN.ne'⟩
  exact WeakModularity.depleteSet N.primeFactors (fun _ h =>
    ⟨Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩) f

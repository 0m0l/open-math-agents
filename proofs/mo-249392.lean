import OMAStatements.S_mo_249392

open OMA.S_mo_249392
open Matrix UpperHalfPlane Filter Function CongruenceSubgroup
open scoped MatrixGroups ModularForm Topology Pointwise

namespace OMA.P_mo_249392

abbrev G := GL (Fin 2) ℝ
abbrev S := SL(2, ℤ)
abbrev Form (N : ℕ) := ModularForm (Gamma1 N : Subgroup G) 1
noncomputable abbrev slash (f : ℍ → ℂ) (g : G) := f ∣[(1 : ℤ)] g
abbrev real (γ : S) : G := SpecialLinearGroup.mapGL ℝ γ

private def sl (a b c d : ℤ) (h : a * d - b * c = 1) : S :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two_of] using h⟩

private theorem real_sl (a b c d : ℤ) (h : a * d - b * c = 1) :
    (real (sl a b c d h) : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), (b : ℝ); (c : ℝ), (d : ℝ)] := by
  rw [SpecialLinearGroup.mapGL_coe_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem eta_sl (γ : S) :
    ∃ h, sl (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) h = γ := by
  have h := γ.2
  rw [Matrix.det_fin_two] at h
  refine ⟨h, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] private theorem real_entry (γ : S) (i j : Fin 2) :
    real γ i j = (γ i j : ℝ) := by
  rw [SpecialLinearGroup.mapGL_coe_matrix]
  rfl

private noncomputable def upper (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) : G :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, d] (by
    simpa [Matrix.det_fin_two_of] using (mul_pos ha hd).ne')

@[simp] private theorem upper_entry (a b d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (i j : Fin 2) : upper a b d ha hd i j = (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  rfl

private theorem upper_det (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    (upper a b d ha hd).det.val = a * d := by
  change (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℝ).det = _
  simp [Matrix.det_fin_two_of]

private theorem upper_smul (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    ((upper a b d ha hd • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + b) / d := by
  rw [coe_smul_of_det_pos (by rw [upper_det]; positivity)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private theorem slash_upper (f : ℍ → ℂ) (a b d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (z : ℍ) : slash f (upper a b d ha hd) z =
      f (upper a b d ha hd • z) * (d : ℂ)⁻¹ := by
  unfold slash
  rw [ModularForm.slash_apply]
  have h : 0 < (upper a b d ha hd).det.val := by rw [upper_det]; positivity
  rw [UpperHalfPlane.σ, if_pos h]
  simp [UpperHalfPlane.denom]

private theorem slash_upper_limit {f : ℍ → ℂ} {v : ℂ} (hf : Tendsto f atImInfty (𝓝 v))
    (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (slash f (upper a b d ha hd)) atImInfty (𝓝 (v * (d : ℂ)⁻¹)) := by
  refine ((hf.comp (tendsto_smul_atImInfty (g := upper a b d ha hd) (by simp))).mul_const _).congr ?_
  intro z
  exact (slash_upper f a b d ha hd z).symm

private noncomputable def D (p : ℕ) (hp : 0 < p) : G :=
  upper p 0 1 (by exact_mod_cast hp) zero_lt_one

private noncomputable def B (p : ℕ) (hp : 0 < p) (j : ℤ) : G :=
  upper 1 j p zero_lt_one (by exact_mod_cast hp)

private def T (j : ℤ) : S := sl 1 j 0 1 (by ring)

private theorem real_T (j : ℤ) : real (T j) = B 1 Nat.one_pos j := by
  apply Units.ext
  ext i k
  rw [real_entry]
  fin_cases i <;> fin_cases k <;> simp [T, sl, B]

private theorem stabilization_eq (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ) :
    stabilization p f = f - slash f (D p hp) := by
  funext z
  have hpt : 0 < (p : ℝ) := by exact_mod_cast hp
  have h : D p hp • z = ofComplex ((p : ℂ) * (z : ℂ)) := by
    apply UpperHalfPlane.coe_injective
    rw [ofComplex_apply_of_im_pos (by simpa [Complex.mul_im] using mul_pos hpt z.im_pos)]
    simpa [D] using upper_smul (p : ℝ) 0 1 hpt zero_lt_one z
  change f z - f (ofComplex _) = f z - slash f (D p hp) z
  rw [← h, D, slash_upper]
  simp

/- Cusp limits and their dependence on the first column modulo the level. -/

private noncomputable def C {N : ℕ} (f : Form N) (γ : S) : ℂ :=
  valueAtInfty (slash f (real γ))

private theorem cusp_limit {N : ℕ} [NeZero N] (f : Form N) (γ : S) :
    Tendsto (slash f (real γ)) atImInfty (𝓝 (C f γ)) := by
  let K := (ConjAct.toConjAct (real γ)⁻¹) • (Gamma1 N : Subgroup G)
  let E : ModularForm K 1 := ModularForm.translate f (real γ)
  have hSL : T N ∈ conjGL (Gamma1 N) (γ : G) := by
    rw [conjGL_coe]
    have hmono : Gamma N ≤ Gamma1 N := by
      intro m hm
      rw [Gamma_mem] at hm
      exact (Gamma1_mem _ _).mpr ⟨hm.1, hm.2.2.2, hm.2.2.1⟩
    have h : ConjAct.toConjAct γ⁻¹ • Gamma N ≤ ConjAct.toConjAct γ⁻¹ • Gamma1 N :=
      Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hmono
    rw [Gamma_cong_eq_self] at h
    apply h
    rw [Gamma_mem]
    simp [T, sl]
  have hper : (N : ℝ) ∈ K.strictPeriods := by
    change real (T N) ∈ K at hSL
    rw [Subgroup.mem_strictPeriods_iff]
    convert hSL using 1
    apply Units.ext
    ext i j
    change GeneralLinearGroup.upperRightHom (N : ℝ) i j = real (T N) i j
    rw [real_entry]
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.upperRightHom, T, sl]
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hperiod := SlashInvariantFormClass.periodic_comp_ofComplex E hper
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero E hn hper
  have hc : cuspFunction N E 0 = C f γ := cuspFunction_apply_zero hn hanal hperiod
  rw [← hc]
  exact (hanal.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hn)).congr
    (fun z => eq_cuspFunction z hn.ne' hperiod)

private theorem slash_sub (f g : ℍ → ℂ) (A : G) :
    slash (f - g) A = slash f A - slash g A := by
  have h : (slash (f - g) A) + slash g A = slash f A := by
    unfold slash
    rw [← SlashAction.add_slash, sub_add_cancel]
  exact eq_sub_of_add_eq h

private theorem cusp_T {N : ℕ} [NeZero N] (f : Form N) (γ : S) (t : ℤ) :
    C f (γ * T t) = C f γ := by
  refine tendsto_nhds_unique (cusp_limit f _) ?_
  rw [show real (γ * T t) = real γ * real (T t) from map_mul _ _ _]
  unfold slash
  rw [SlashAction.slash_mul, real_T]
  simpa [B] using slash_upper_limit (cusp_limit f γ) 1 (t : ℝ) 1 zero_lt_one zero_lt_one

private theorem gamma_eq {N : ℕ} (f : Form N) (γ δ : S)
    (h : SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ =
      SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ) :
    slash f (real γ) = slash f (real δ) := by
  have hm : γ * δ⁻¹ ∈ Gamma N := by
    rw [Gamma_mem', map_mul, map_inv, h, mul_inv_cancel]
  calc
    slash f (real γ) = slash f (real (γ * δ⁻¹) * real δ) := by
      exact congrArg (fun x => slash f x) (by
        change (SpecialLinearGroup.mapGL ℝ) γ =
          (SpecialLinearGroup.mapGL ℝ) (γ * δ⁻¹) * (SpecialLinearGroup.mapGL ℝ) δ
        rw [← map_mul, inv_mul_cancel_right])
    _ = slash (slash f (real (γ * δ⁻¹))) (real δ) := SlashAction.slash_mul _ _ _ _
    _ = slash f (real δ) := ?_
  have hm' := (Gamma_mem.mp hm)
  exact congrArg (fun g => slash g (real δ))
    (SlashInvariantForm.slash_action_eqn f _ (show real (γ * δ⁻¹) ∈ (Gamma1 N : Subgroup G) from
      ⟨γ * δ⁻¹, (Gamma1_mem _ _).mpr ⟨hm'.1, hm'.2.2.2, hm'.2.2.1⟩, rfl⟩))

private theorem cusp_col {N : ℕ} [NeZero N] (f : Form N) (γ δ : S)
    (ha : (γ 0 0 : ZMod N) = (δ 0 0 : ZMod N))
    (hc : (γ 1 0 : ZMod N) = (δ 1 0 : ZMod N)) : C f γ = C f δ := by
  let ρ : S →* SL(2, ZMod N) := SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  let Δ := ρ δ
  let A := ρ γ
  have hcol : ∀ i, A i 0 = Δ i 0 := by
    intro i
    fin_cases i <;> assumption
  have hprod : ∀ i, (Δ⁻¹ * A) i 0 = (1 : SL(2, ZMod N)) i 0 := by
    intro i
    calc
      (Δ⁻¹ * A) i 0 = (Δ⁻¹ * Δ) i 0 := by
        change (((Δ⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          (A : Matrix (Fin 2) (Fin 2) (ZMod N))) i 0 =
          (((Δ⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
          (Δ : Matrix (Fin 2) (Fin 2) (ZMod N))) i 0
        simp only [Matrix.mul_apply, hcol]
      _ = _ := by rw [inv_mul_cancel]
  let t := ((Δ⁻¹ * A) 0 1).val
  have ht : ρ (T (t : ℤ)) = Δ⁻¹ * A := by
    have hd := (Δ⁻¹ * A).2
    rw [Matrix.det_fin_two] at hd
    have h0 := hprod 0
    have h1 := hprod 1
    change (Δ⁻¹ * A) 0 0 = 1 at h0
    change (Δ⁻¹ * A) 1 0 = 0 at h1
    rw [h0, h1, mul_zero, sub_zero, one_mul] at hd
    apply Subtype.ext
    ext i j
    change ((SpecialLinearGroup.map (Int.castRingHom (ZMod N))) (T (t : ℤ))) i j =
      (Δ⁻¹ * A) i j
    rw [SL_reduction_mod_hom_val]
    fin_cases i <;> fin_cases j
    · simpa [T, sl] using h0.symm
    · simpa [T, sl, t] using ZMod.natCast_zmod_val ((Δ⁻¹ * A) 0 1)
    · simpa [T, sl] using h1.symm
    · simpa [T, sl] using hd.symm
  have he : ρ γ = ρ (δ * T (t : ℤ)) := by
    rw [map_mul, ht]
    change A = Δ * (Δ⁻¹ * A)
    group
  rw [← cusp_T f δ (t : ℤ)]
  exact congrArg valueAtInfty (gamma_eq f _ _ he)

/- The Fourier coefficients give the Hecke relation at p. -/

private theorem coeff_prime_power {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p.Prime) (hψ : ψ (p : ZMod N) = 1) (k : ℕ) :
    ψ.zetaMul (p ^ k) = (k : ℂ) + 1 := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp]
  simp [toArithmeticFunction, ArithmeticFunction.coe_mk, hp.ne_zero, hψ, Nat.cast_succ]

private theorem coeff_rec {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p.Prime) (hψ : ψ (p : ZMod N) = 1) (n : ℕ) :
    coefficient ψ (p * n) + (if p ∣ n then coefficient ψ (n / p) else 0) =
      2 * coefficient ψ n := by
  by_cases hn : n = 0
  · simp [hn, two_mul]
  let m := ordCompl[p] n
  let k := n.factorization p
  have hm : m ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn
  have hnm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpow (i : ℕ) :
      coefficient ψ (p ^ i * m) = ((i : ℂ) + 1) * ψ.zetaMul m := by
    unfold coefficient
    rw [if_neg (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm),
      ψ.isMultiplicative_zetaMul.map_mul_of_coprime (hcop.pow_left _),
      coeff_prime_power ψ hp hψ]
  rw [← hnm, ← mul_assoc, ← pow_succ', hpow, hpow]
  cases k with
  | zero =>
      have hnd : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      simp [hnd, two_mul, add_mul]
  | succ k =>
      rw [pow_succ', mul_assoc, if_pos (dvd_mul_right p _),
        Nat.mul_div_cancel_left _ hp.pos, hpow]
      push_cast
      ring

private noncomputable def root (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)

private theorem qB (p : ℕ) (hp : 0 < p) (j : ℕ) (z : ℍ) :
    qParameter (B p hp (j : ℤ) • z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / p) * root p ^ j := by
  unfold qParameter B root
  rw [upper_smul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem qD (p : ℕ) (hp : 0 < p) (z : ℍ) :
    qParameter (D p hp • z) = qParameter z ^ p := by
  unfold qParameter D
  rw [upper_smul, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem root_sum (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (∑ j ∈ Finset.range p, (root p ^ n) ^ j) = if p ∣ n then (p : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (root p) p := Complex.isPrimitiveRoot_exp p hp.ne'
  by_cases hn : p ∣ n
  · simp [hn, (hprim.pow_eq_one_iff_dvd n).mpr hn]
  · rw [if_neg hn]
    apply (mul_eq_zero.mp _).resolve_right
    · exact sub_ne_zero.mpr (fun h => hn ((hprim.pow_eq_one_iff_dvd n).mp h))
    · rw [geom_sum_mul, ← pow_mul, Nat.mul_comm n p, pow_mul, hprim.pow_eq_one, one_pow, sub_self]

private theorem sum_on_multiples (p : ℕ) (hp : 0 < p) {u v : ℕ → ℂ} {a : ℂ}
    (hu : ∀ k, u (p * k) = v k) (hz : ∀ n, ¬ p ∣ n → u n = 0) :
    HasSum u a ↔ HasSum v a := by
  have hinj : Injective (fun k : ℕ => p * k) := fun a b h => Nat.eq_of_mul_eq_mul_left hp h
  have himage : ∀ n ∉ Set.range (fun k : ℕ => p * k), u n = 0 := by
    intro n hn
    apply hz n
    rintro ⟨k, hk⟩
    exact hn ⟨k, hk.symm⟩
  have he : u ∘ (fun k : ℕ => p * k) = v := funext hu
  rw [← he]
  exact (hinj.hasSum_iff himage).symm

private theorem hecke {N p : ℕ} [NeZero N] (hp : p.Prime)
    (ψ : DirichletCharacter ℂ N) (hψ : ψ (p : ZMod N) = 1) (f : ℍ → ℂ)
    (hf : ∀ z : ℍ, HasSum (fun n : ℕ => coefficient ψ n * qParameter z ^ n) (f z)) :
    slash f (D p hp.pos) + (∑ j ∈ Finset.range p, slash f (B p hp.pos (j : ℤ))) =
      (2 : ℂ) • f := by
  funext z
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let x := qParameter z
  let y := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / p)
  have hy : y ^ p = x := by
    dsimp [x, y, qParameter]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp
  have hb (j : ℕ) : HasSum (fun n : ℕ => (coefficient ψ n * (y * root p ^ j) ^ n) * (p : ℂ)⁻¹)
      (slash f (B p hp.pos (j : ℤ)) z) := by
    have h := (hf (B p hp.pos (j : ℤ) • z)).mul_right (p : ℂ)⁻¹
    rw [qB] at h
    simpa only [B, slash_upper, Complex.ofReal_natCast] using h
  have hbs := hasSum_sum (s := Finset.range p) (fun j _ => hb j)
  have hbterm (n : ℕ) :
      (∑ j ∈ Finset.range p, (coefficient ψ n * (y * root p ^ j) ^ n) * (p : ℂ)⁻¹) =
        if p ∣ n then coefficient ψ n * y ^ n else 0 := by
    simp only [mul_pow, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hswap : ∀ j : ℕ, (root p ^ j) ^ n = (root p ^ n) ^ j := fun j => by
      rw [← pow_mul, Nat.mul_comm j n, pow_mul]
    simp_rw [hswap]
    rw [root_sum p hp.pos n]
    split_ifs with hn <;> simp [hpC, mul_assoc]
  simp_rw [hbterm] at hbs
  have hU : HasSum (fun k => coefficient ψ (p * k) * x ^ k)
      (∑ j ∈ Finset.range p, slash f (B p hp.pos (j : ℤ)) z) :=
    (sum_on_multiples p hp.pos
      (fun k => by simp [pow_mul, hy])
      (fun n hn => if_neg hn)).mp hbs
  have hD : HasSum (fun n => if p ∣ n then coefficient ψ (n / p) * x ^ n else 0)
      (slash f (D p hp.pos) z) := by
    apply (sum_on_multiples p hp.pos (v := fun k => coefficient ψ k * (x ^ p) ^ k)
      (fun k => by simp [Nat.mul_div_cancel_left _ hp.pos, pow_mul])
      (fun n hn => if_neg hn)).mpr
    have h := hf (D p hp.pos • z)
    rw [qD] at h
    simpa only [D, slash_upper, Complex.ofReal_one, inv_one, mul_one] using h
  apply ((hD.add hU).congr_fun ?_).unique ((hf z).mul_left 2)
  intro n
  rw [← mul_assoc, ← coeff_rec ψ hp hψ n, add_mul]
  split_ifs <;> ring

/- The Hecke relation gives a second-difference equation for cusp limits. -/

private theorem D_commute {p : ℕ} (hp : 0 < p) {a b c d : ℤ}
    (h : a * d - b * ((p : ℤ) * c) = 1)
    (h' : a * d - ((p : ℤ) * b) * c = 1) :
    D p hp * real (sl a b ((p : ℤ) * c) d h) =
      real (sl a ((p : ℤ) * b) c d h') * D p hp := by
  apply Units.ext
  change (!![(p : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (real (sl _ _ _ _ h) : Matrix _ _ _) =
    (real (sl _ _ _ _ h') : Matrix _ _ _) * !![(p : ℝ), 0; 0, 1]
  rw [real_sl, real_sl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem D_limit {N p : ℕ} [NeZero N] (f : Form N) (hp : 0 < p) {a b c d : ℤ}
    (h : a * d - b * ((p : ℤ) * c) = 1)
    (h' : a * d - ((p : ℤ) * b) * c = 1) :
    Tendsto (slash (slash f (D p hp)) (real (sl a b ((p : ℤ) * c) d h))) atImInfty
      (𝓝 (C f (sl a ((p : ℤ) * b) c d h'))) := by
  unfold slash
  rw [← SlashAction.slash_mul, D_commute hp h h', SlashAction.slash_mul]
  simpa [D] using slash_upper_limit (cusp_limit f (sl a ((p : ℤ) * b) c d h'))
    (p : ℝ) 0 1 (by exact_mod_cast hp) zero_lt_one

private theorem B_factor {p : ℕ} (hp : 0 < p) {a b c d j : ℤ}
    (h : a * d - ((p : ℤ) * b) * ((p : ℤ) * c) = 1) :
    ∃ δ : S, ∃ k : ℤ, δ 0 0 = a + j * ((p : ℤ) * c) ∧
      δ 1 0 = (p : ℤ) * ((p : ℤ) * c) ∧
      B p hp j * real (sl a ((p : ℤ) * b) ((p : ℤ) * c) d h) =
        real δ * B p hp k := by
  let k := j * d * d
  let v := b - j * d * (p : ℤ) * b * c - j * j * c * d * d
  have he : (p : ℤ) * b + j * d = (a + j * ((p : ℤ) * c)) * k + (p : ℤ) * v := by
    dsimp [k, v]
    linear_combination -j * d * h
  have hh : (a + j * ((p : ℤ) * c)) * (d - (p : ℤ) * c * k) -
      v * ((p : ℤ) * ((p : ℤ) * c)) = 1 := by
    linear_combination h + (p : ℤ) * c * he
  refine ⟨sl _ _ _ _ hh, k, rfl, rfl, ?_⟩
  have heR := congrArg (Int.cast : ℤ → ℝ) he
  push_cast at heR
  apply Units.ext
  change (!![1, (j : ℝ); 0, (p : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) *
      (real (sl _ _ _ _ h) : Matrix _ _ _) =
    (real (sl _ _ _ _ hh) : Matrix _ _ _) * !![1, (k : ℝ); 0, (p : ℝ)]
  rw [real_sl, real_sl]
  ext i l
  fin_cases i <;> fin_cases l <;> simp <;>
    first | (ring; done) | linear_combination heR

private theorem B_limit {N p : ℕ} [NeZero N] (f : Form N) (hp : 0 < p)
    (r : ℤ) (hr : (p : ZMod N) * (r : ZMod N) = 1) {a b c d : ℤ}
    (h : a * d - ((p : ℤ) * b) * ((p : ℤ) * c) = 1)
    (hprev : a * d - b * ((p : ℤ) * ((p : ℤ) * c)) = 1) (j : ℤ) :
    Tendsto (slash (slash f (B p hp j)) (real (sl a ((p : ℤ) * b) ((p : ℤ) * c) d h)))
      atImInfty (𝓝 (C f (sl a b ((p : ℤ) * ((p : ℤ) * c)) d hprev) * (p : ℂ)⁻¹)) := by
  obtain ⟨δ, k, ha, hc, he⟩ := B_factor hp (j := j) h
  let γ := sl a b ((p : ℤ) * ((p : ℤ) * c)) d hprev
  have hcusp : C f δ = C f γ := by
    have htrans : C f (T (j * r) * γ) = C f γ := by
      have ht : T (j * r) ∈ Gamma1 N := by
        rw [Gamma1_mem]
        simp [T, sl]
      have hmul : real (T (j*r) * γ) = real (T (j*r)) * real γ := map_mul _ _ _
      unfold C slash
      have hm : real (T (j*r)) ∈ (Gamma1 N : Subgroup G) := ⟨_, ht, rfl⟩
      rw [hmul, SlashAction.slash_mul, SlashInvariantForm.slash_action_eqn f _ hm]
    rw [← htrans]
    apply cusp_col
    · rw [ha]
      change _ = (((!![1, j*r; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![a, b; (p : ℤ) * ((p : ℤ) * c), d]) 0 0 : ZMod N)
      simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        one_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have hm : (j : ZMod N) * ((p : ZMod N) * c) =
          (j : ZMod N) * (r : ZMod N) * ((p : ZMod N) * ((p : ZMod N) * c)) := by
        calc
          _ = ((p : ZMod N) * (r : ZMod N)) * ((j : ZMod N) * ((p : ZMod N) * c)) := by
            rw [hr, one_mul]
          _ = _ := by ring
      rw [hm]
    · rw [hc]
      change _ = (((!![1, j*r; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![a, b; (p : ℤ) * ((p : ℤ) * c), d]) 1 0 : ZMod N)
      simp
  unfold slash
  rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, ← hcusp]
  simpa [B] using slash_upper_limit (cusp_limit f δ) 1 (k : ℝ) (p : ℝ)
    zero_lt_one (by exact_mod_cast hp)

private theorem cell_recurrence {N p : ℕ} [NeZero N] (f : Form N) (hp : 0 < p)
    (r : ℤ) (hr : (p : ZMod N) * (r : ZMod N) = 1)
    (hE : slash f (D p hp) + (∑ j ∈ Finset.range p, slash f (B p hp (j : ℤ))) =
      (2 : ℂ) • (f : ℍ → ℂ)) {a b c d : ℤ}
    (h : a * d - ((p : ℤ) * b) * ((p : ℤ) * c) = 1)
    (hprev : a * d - b * ((p : ℤ) * ((p : ℤ) * c)) = 1)
    (hnext : a * d - ((p : ℤ) * ((p : ℤ) * b)) * c = 1) :
    C f (sl a b ((p : ℤ) * ((p : ℤ) * c)) d hprev) +
      C f (sl a ((p : ℤ) * ((p : ℤ) * b)) c d hnext) =
        C f (sl a ((p : ℤ) * b) ((p : ℤ) * c) d h) +
        C f (sl a ((p : ℤ) * b) ((p : ℤ) * c) d h) := by
  let γ := sl a ((p : ℤ) * b) ((p : ℤ) * c) d h
  let prev := sl a b ((p : ℤ) * ((p : ℤ) * c)) d hprev
  let next := sl a ((p : ℤ) * ((p : ℤ) * b)) c d hnext
  have hident := congrArg (fun g => slash g (real γ)) hE
  have hident' :
      slash (slash f (D p hp)) (real γ) +
        (∑ j ∈ Finset.range p, slash (slash f (B p hp (j : ℤ))) (real γ)) =
        slash f (real γ) + slash f (real γ) := by
    simpa [slash, two_smul] using hident
  have hsum := tendsto_finsetSum (Finset.range p)
    (fun j _ => B_limit f hp r hr h hprev (j : ℤ))
  have hlim := (D_limit f hp h hnext).add hsum
  have hlim' :
      Tendsto (slash f (real γ) + slash f (real γ)) atImInfty
        (𝓝 (C f next + C f prev)) := by
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hs : (∑ j ∈ Finset.range p, C f prev * (p : ℂ)⁻¹) = C f prev := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_left_comm, mul_inv_cancel₀ hpC, mul_one]
    rw [← hident']
    change Tendsto (fun z => (slash (slash f (D p hp)) (real γ) +
      ∑ j ∈ Finset.range p, slash (slash f (B p hp (j : ℤ))) (real γ)) z)
      atImInfty (𝓝 (C f next + C f prev))
    simp only [Pi.add_apply, Finset.sum_apply]
    change Tendsto _ atImInfty (𝓝 (C f next + ∑ j ∈ Finset.range p, C f prev * (p : ℂ)⁻¹)) at hlim
    rwa [hs] at hlim
  exact (add_comm _ _).trans (tendsto_nhds_unique hlim' ((cusp_limit f γ).add (cusp_limit f γ)))

/- A finite chain of cusp representatives closes modulo the level. -/

private theorem periodic_step {F : ℕ → ℂ} {k : ℕ} (hk : 0 < k) (hperiod : F k = F 0)
    (hrec : ∀ i, i + 2 ≤ k → F i + F (i + 2) = F (i + 1) + F (i + 1)) :
    F 0 = F 1 := by
  have hline (i : ℕ) (hi : i ≤ k) : F i = F 0 + (i : ℂ) * (F 1 - F 0) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases i with _ | _ | i
      · simp
      · simp
      have h₀ := ih i (by omega) (by omega)
      have h₁ := ih (i + 1) (by omega) (by omega)
      have h₂ := hrec i hi
      push_cast at h₀ h₁ ⊢
      linear_combination h₂ - h₀ + 2 * h₁
  have he := hline k le_rfl
  rw [hperiod] at he
  have hz : (k : ℂ) * (F 1 - F 0) = 0 := by linear_combination -he
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hkC)).symm

private theorem chain_step {N p : ℕ} [NeZero N] (f : Form N) (hp : 0 < p)
    (r : ℤ) (hr : (p : ZMod N) * (r : ZMod N) = 1)
    (hE : slash f (D p hp) + (∑ j ∈ Finset.range p, slash f (B p hp (j : ℤ))) =
      (2 : ℂ) • (f : ℍ → ℂ))
    (k : ℕ) (hk : 0 < k) (hkN : (p : ZMod N) ^ k = 1)
    (a b c d : ℤ) (h : a * d - b * ((p : ℤ) ^ k * c) = 1)
    (h' : a * d - ((p : ℤ) * b) * ((p : ℤ) ^ (k - 1) * c) = 1) :
    C f (sl a b ((p : ℤ) ^ k * c) d h) =
      C f (sl a ((p : ℤ) * b) ((p : ℤ) ^ (k - 1) * c) d h') := by
  let q : ℤ := p
  let γ (i : ℕ) (hi : i ≤ k) : S := sl a (q ^ i * b) (q ^ (k - i) * c) d (by
    calc
      a * d - (q ^ i * b) * (q ^ (k-i) * c) = a * d - b * (q ^ (i+(k-i)) * c) := by
        rw [pow_add]
        ring
      _ = 1 := by rw [Nat.add_sub_of_le hi]; exact h)
  let F (i : ℕ) : ℂ := if hi : i ≤ k then C f (γ i hi) else 0
  have hF (i : ℕ) (hi : i ≤ k) : F i = C f (γ i hi) := dif_pos hi
  have Hend : F k = F 0 := by
    rw [hF k le_rfl, hF 0 (Nat.zero_le _)]
    apply cusp_col
    · rfl
    · change (↑(q ^ (k-k) * c) : ZMod N) = ↑(q ^ (k-0) * c)
      simp [q, hkN]
  have Hrec (i : ℕ) (hi : i + 2 ≤ k) :
      F i + F (i + 2) = F (i + 1) + F (i + 1) := by
    rw [hF i (by omega), hF (i+1) (by omega), hF (i+2) hi]
    let B₀ := q ^ i * b
    let C₀ := q ^ (k - (i + 2)) * c
    have hb₁ : q ^ (i+1) * b = q * B₀ := by rw [pow_succ', mul_assoc]
    have hb₂ : q ^ (i+2) * b = q * (q * B₀) := by
      rw [show i+2 = (i+1)+1 by omega, pow_succ', mul_assoc, hb₁]
    have hc₁ : q ^ (k-(i+1)) * c = q * C₀ := by
      rw [show k-(i+1) = (k-(i+2))+1 by omega, pow_succ', mul_assoc]
    have hc₀ : q ^ (k-i) * c = q * (q * C₀) := by
      rw [show k-i = (k-(i+1))+1 by omega, pow_succ', mul_assoc, hc₁]
    have e₀ : a * d - B₀ * (q * (q * C₀)) = 1 := by
      have hh := (γ i (by omega)).2
      change (!![a, q ^ i * b; q ^ (k-i) * c, d] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 at hh
      rwa [Matrix.det_fin_two_of, hc₀] at hh
    have e₁ : a * d - (q * B₀) * (q * C₀) = 1 := by linear_combination e₀
    have e₂ : a * d - (q * (q * B₀)) * C₀ = 1 := by linear_combination e₀
    have hn₀ : γ i (by omega) = sl a B₀ (q * (q * C₀)) d e₀ := by
      apply Subtype.ext
      change !![a, B₀; q ^ (k-i) * c, d] = !![a, B₀; q * (q * C₀), d]
      rw [hc₀]
    have hn₁ : γ (i+1) (by omega) = sl a (q * B₀) (q * C₀) d e₁ := by
      apply Subtype.ext
      change !![a, q ^ (i+1) * b; q ^ (k-(i+1)) * c, d] = !![a, q * B₀; q * C₀, d]
      rw [hb₁, hc₁]
    have hn₂ : γ (i+2) hi = sl a (q * (q * B₀)) C₀ d e₂ := by
      apply Subtype.ext
      change !![a, q ^ (i+2) * b; C₀, d] = !![a, q * (q * B₀); C₀, d]
      rw [hb₂]
    rw [hn₀, hn₁, hn₂]
    exact cell_recurrence f hp r hr hE e₁ e₀ e₂
  have hstep := periodic_step hk Hend Hrec
  rw [hF 0 (Nat.zero_le _), hF 1 hk] at hstep
  have hzero : γ 0 (Nat.zero_le _) = sl a b (q ^ k * c) d h := by
    apply Subtype.ext
    change !![a, q ^ 0 * b; q ^ (k-0) * c, d] = !![a, b; q ^ k * c, d]
    simp
  have hone : γ 1 hk = sl a (q * b) (q ^ (k-1) * c) d h' := by
    apply Subtype.ext
    change !![a, q ^ 1 * b; q ^ (k-1) * c, d] = !![a, q * b; q ^ (k-1) * c, d]
    rw [pow_one]
  rwa [hzero, hone] at hstep

set_option maxHeartbeats 800000 in
private theorem original_step {N p : ℕ} [NeZero N] (f : Form N) (hp : p.Prime)
    (hpN : ¬ p ∣ N)
    (hE : slash f (D p hp.pos) + (∑ j ∈ Finset.range p, slash f (B p hp.pos (j : ℤ))) =
      (2 : ℂ) • (f : ℍ → ℂ)) (a b c d : ℤ)
    (h : a * d - b * ((p : ℤ) * c) = 1)
    (h' : a * d - ((p : ℤ) * b) * c = 1) :
    C f (sl a b ((p : ℤ) * c) d h) = C f (sl a ((p : ℤ) * b) c d h') := by
  let q : ℤ := p
  let u := (ZMod.isUnit_prime_of_not_dvd hp hpN).unit
  have hu : (u : ZMod N) = p := IsUnit.unit_spec _
  obtain ⟨k, hk, hkU⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  have hkN : (p : ZMod N) ^ k = 1 := by
    simpa [hu] using congrArg Units.val hkU
  let r : ℤ := ((↑(u⁻¹) : ZMod N).val : ℕ)
  have hr : (p : ZMod N) * (r : ZMod N) = 1 := by
    simp [r, ← hu]
  have ha : IsCoprime a q := ⟨d, -(b * c), by linear_combination h⟩
  have hN : IsCoprime (N : ℤ) q := ((hp.coprime_iff_not_dvd.mpr hpN).symm).isCoprime
  obtain ⟨x, y, hxy⟩ := (hN.mul_left ha).pow_right (n := k)
  let c₀ := (q * c) * y
  let t := -(q * c) * x
  let d₀ := d + (N : ℤ) * t * b
  have hc : q ^ k * c₀ = q * c + (N : ℤ) * t * a := by
    dsimp [c₀, t]
    linear_combination q * c * hxy
  have hdet : a * d₀ - b * (q ^ k * c₀) = 1 := by
    rw [hc]
    dsimp [d₀]
    linear_combination h
  have hq : q ^ k = q * q ^ (k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ']
  have hdet' : a * d₀ - (q * b) * (q ^ (k-1) * c₀) = 1 := by
    rw [hq] at hdet
    linear_combination hdet
  have hcN : (↑(q ^ k * c₀) : ZMod N) = (↑(q * c) : ZMod N) := by
    rw [hc]
    push_cast
    simp
  have hcN' : (↑(q ^ (k-1) * c₀) : ZMod N) = (c : ZMod N) := by
    have hqr : (q : ZMod N) * (r : ZMod N) = 1 := by simpa [q] using hr
    rw [hq, mul_assoc] at hcN
    push_cast at hcN ⊢
    calc
      (q : ZMod N) ^ (k-1) * (c₀ : ZMod N) =
          (r : ZMod N) * ((q : ZMod N) * ((q : ZMod N) ^ (k-1) * (c₀ : ZMod N))) := by
        rw [← mul_assoc, mul_comm (r : ZMod N), hqr, one_mul]
      _ = (c : ZMod N) := by
        rw [hcN, ← mul_assoc, mul_comm (r : ZMod N), hqr, one_mul]
  refine (cusp_col f (sl a b (q*c) d h) (sl a b (q^k*c₀) d₀ hdet) rfl hcN.symm).trans ?_
  refine (chain_step f hp.pos r hr hE k hk hkN a b c₀ d₀ hdet hdet').trans ?_
  exact cusp_col f (sl a (q*b) (q^(k-1)*c₀) d₀ hdet') (sl a (q*b) c d h') rfl hcN'

end OMA.P_mo_249392

open OMA.P_mo_249392

theorem OMA.solution : type_of% @OMA.S_mo_249392.main := by
  intro N p inst hp hpN ψ hodd hprim hψ f hf γ hγ
  have hE := hecke hp ψ hψ (f : ℍ → ℂ) hf
  obtain ⟨hγdet, hγeq⟩ := eta_sl γ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨c, hc⟩ := hγ
  let a := γ 0 0
  let b := γ 0 1
  let d := γ 1 1
  have h : a * d - b * ((p : ℤ) * c) = 1 := by
    simpa [a, b, d, hc] using hγdet
  have h' : a * d - ((p : ℤ) * b) * c = 1 := by linear_combination h
  have heq : sl a b ((p : ℤ) * c) d h = γ := by
    refine Eq.trans ?_ hγeq
    apply Subtype.ext
    change !![a, b; (p : ℤ) * c, d] = !![a, b; γ 1 0, d]
    rw [hc]
  have hv := original_step f hp hpN hE a b c d h h'
  have hD := D_limit f hp.pos h h'
  have hlim := (cusp_limit f (sl a b ((p : ℤ) * c) d h)).sub hD
  rw [← hv, sub_self] at hlim
  change Tendsto (slash (stabilization p f) (real γ)) atImInfty (𝓝 0)
  rw [stabilization_eq p hp.pos, slash_sub, ← heq]
  exact hlim

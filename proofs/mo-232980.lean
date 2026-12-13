import OMAStatements.S_mo_232980
import Mathlib

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open scoped ArithmeticFunction.sigma

namespace OMA.Aux232980

/-- elements of `ℤ[1/p]` inside `ℂ` -/
def Zp (p : ℕ) : Subring ℂ where
  carrier := {x | ∃ a : ℤ, ∃ e : ℕ, x * (p : ℂ) ^ e = a}
  mul_mem' := by
    rintro x y ⟨a, e, ha⟩ ⟨b, f, hb⟩
    exact ⟨a * b, e + f, by push_cast; rw [← ha, ← hb]; ring⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, e, ha⟩ ⟨b, f, hb⟩
    refine ⟨a * p ^ f + b * p ^ e, e + f, ?_⟩
    push_cast; rw [← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, e, ha⟩
    exact ⟨-a, e, by push_cast; rw [← ha]; ring⟩

lemma mem_Zp {p : ℕ} {x : ℂ} : x ∈ Zp p ↔ ∃ a : ℤ, ∃ e : ℕ, x * (p : ℂ) ^ e = a := Iff.rfl

lemma int_mem (p : ℕ) (a : ℤ) : (a : ℂ) ∈ Zp p := ⟨a, 0, by simp⟩

lemma nat_mem (p : ℕ) (a : ℕ) : (a : ℂ) ∈ Zp p := by
  simpa using int_mem p a

lemma inv_mem {p : ℕ} (hp : p ≠ 0) : (p : ℂ)⁻¹ ∈ Zp p :=
  ⟨1, 1, by field_simp; simp⟩

lemma of_mul_pow_mem {p : ℕ} {x : ℂ} (e : ℕ) (h : x * (p : ℂ) ^ e ∈ Zp p) : x ∈ Zp p := by
  obtain ⟨a, f, ha⟩ := h
  exact ⟨a, e + f, by rw [← ha]; ring⟩

lemma zpow_mem {p : ℕ} (hp : p ≠ 0) (e : ℤ) : (p : ℂ) ^ e ∈ Zp p := by
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · simpa using (Zp p).pow_mem (nat_mem p p) n
  · simpa [zpow_neg] using (Zp p).pow_mem (inv_mem hp) n

/-- all coefficients in `ℤ[1/p]` -/
def PI (p : ℕ) (P : PowerSeries ℂ) : Prop := ∀ n, P.coeff n ∈ Zp p

lemma PI.mul {p : ℕ} {P Q : PowerSeries ℂ} (hP : PI p P) (hQ : PI p Q) : PI p (P * Q) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Subring.sum_mem _ fun x _ ↦ Subring.mul_mem _ (hP _) (hQ _)

lemma PI.add {p : ℕ} {P Q : PowerSeries ℂ} (hP : PI p P) (hQ : PI p Q) : PI p (P + Q) :=
  fun n ↦ by simpa using Subring.add_mem _ (hP n) (hQ n)

lemma PI.sub {p : ℕ} {P Q : PowerSeries ℂ} (hP : PI p P) (hQ : PI p Q) : PI p (P - Q) :=
  fun n ↦ by simpa using Subring.sub_mem _ (hP n) (hQ n)

lemma PI.smul {p : ℕ} {P : PowerSeries ℂ} (hP : PI p P) {c : ℂ} (hc : c ∈ Zp p) :
    PI p (c • P) :=
  fun n ↦ by simpa using Subring.mul_mem _ hc (hP n)

lemma PI.one (p : ℕ) : PI p 1 := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp [Subring.one_mem, Subring.zero_mem]

lemma PI.pow {p : ℕ} {P : PowerSeries ℂ} (hP : PI p P) (n : ℕ) : PI p (P ^ n) := by
  induction n with
  | zero => simpa using PI.one p
  | succ n ih => rw [pow_succ]; exact ih.mul hP

lemma PI.X_pow (p : ℕ) (s : ℕ) : PI p (PowerSeries.X ^ s) := by
  intro n
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> simp [Subring.one_mem, Subring.zero_mem]

lemma PI.map_int (p : ℕ) (P : PowerSeries ℤ) : PI p (PowerSeries.map (Int.castRingHom ℂ) P) := by
  intro n
  simpa using int_mem p (P.coeff n)

/-- truncated division by a power series with constant coefficient one -/
lemma trunc_div {p : ℕ} {U B : PowerSeries ℂ} (hU0 : U.coeff 0 = 1) (hU : PI p U) (N : ℕ)
    (hA : ∀ n ≤ N, (U * B).coeff n ∈ Zp p) : ∀ n ≤ N, B.coeff n ∈ Zp p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h := hA n hn
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
    simp only [Nat.sub_zero, hU0, one_mul] at h
    have hrest : (∑ i ∈ Finset.range n, U.coeff (i + 1) * B.coeff (n - (i + 1))) ∈ Zp p :=
      Subring.sum_mem _ fun i hi ↦ Subring.mul_mem _ (hU _)
        (ih _ (by simp at hi; omega) (by omega))
    simpa using Subring.sub_mem _ h hrest

lemma trunc_div_X_pow {p : ℕ} {U B : PowerSeries ℂ} (s : ℕ) (hU0 : U.coeff 0 = 1) (hU : PI p U)
    (N : ℕ) (hA : ∀ n ≤ N, (PowerSeries.X ^ s * U * B).coeff (n + s) ∈ Zp p) :
    ∀ n ≤ N, B.coeff n ∈ Zp p := by
  refine trunc_div hU0 hU N fun n hn ↦ ?_
  have := hA n hn
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul'] at this
  simpa using this

end OMA.Aux232980


namespace OMA.Aux232980

lemma E4_coeff (m : ℕ) :
    (qExpansion 1 E₄).coeff m = if m = 0 then 1 else 240 * (σ 3 m : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  split_ifs
  · rfl
  · norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

lemma E6_coeff (m : ℕ) :
    (qExpansion 1 E₆).coeff m = if m = 0 then 1 else -504 * (σ 5 m : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  split_ifs
  · rfl
  · norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

/-- the sigma series -/
noncomputable def sig (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (σ k n : ℤ)

lemma qE4_eq : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * sig 3) := by
  have h240 : (240 : PowerSeries ℂ) = PowerSeries.C 240 := (map_ofNat PowerSeries.C 240).symm
  simp only [map_add, map_mul, map_one, map_ofNat]
  rw [h240]
  ext m
  rw [E4_coeff]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_map, sig,
    PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

lemma qE6_eq : qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * sig 5) := by
  have h504 : (504 : PowerSeries ℂ) = PowerSeries.C 504 := (map_ofNat PowerSeries.C 504).symm
  simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [h504]
  ext m
  rw [E6_coeff]
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_map, sig,
    PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

lemma twelve_dvd (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  have key : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  have : ((5 * σ 3 n + 7 * σ 5 n : ℕ) : ZMod 12) = 0 := by
    simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    push_cast
    exact Finset.sum_eq_zero fun d _ ↦ key d
  rw [ZMod.natCast_eq_zero_iff] at this
  exact_mod_cast this

noncomputable def cc : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12

lemma cc_spec : (12 : PowerSeries ℤ) * cc = 5 * sig 3 + 7 * sig 5 := by
  ext n
  simp only [cc, sig, show (12 : PowerSeries ℤ) = PowerSeries.C (12 : ℤ) from rfl,
    show (5 : PowerSeries ℤ) = PowerSeries.C (5 : ℤ) from rfl,
    show (7 : PowerSeries ℤ) = PowerSeries.C (7 : ℤ) from rfl, PowerSeries.coeff_C_mul,
    map_add, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · exact Int.mul_ediv_cancel' (twelve_dvd n)

noncomputable def DD : PowerSeries ℤ :=
  cc + 100 * sig 3 ^ 2 + 8000 * sig 3 ^ 3 - 147 * sig 5 ^ 2

lemma qDelta_eq : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) DD := by
  have hf : (ModularForm.discriminant : ℍ → ℂ) =
      ⇑((1 / 1728 : ℂ) • ((ModularForm.mcast (by decide) (E₄.pow 3) : ModularForm 𝒮ℒ 12) -
        (ModularForm.mcast (by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12))) := by
    ext z
    simp only [FunLike.coe_smul, FunLike.coe_sub, coe_mcast, coe_pow, Pi.smul_apply,
      Pi.sub_apply, Pi.pow_apply, smul_eq_mul, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have h1728 : (1728 : PowerSeries ℤ) * DD = (1 + 240 * sig 3) ^ 3 - (1 - 504 * sig 5) ^ 2 := by
    unfold DD; linear_combination (144 : PowerSeries ℤ) * cc_spec
  rw [hf, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, coe_mcast,
    coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qE4_eq, qE6_eq, ← map_pow,
    ← map_pow, ← map_sub, ← h1728, map_mul]
  have h1728C : (1728 : PowerSeries ℂ) = PowerSeries.C 1728 := (map_ofNat PowerSeries.C 1728).symm
  rw [map_ofNat, h1728C, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  norm_num

lemma qDelta_PI (p : ℕ) : PI p (qExpansion 1 ModularForm.discriminant) := by
  rw [qDelta_eq]; exact PI.map_int p DD

/-- shift of a power series -/
noncomputable def shift1 (P : PowerSeries ℂ) : PowerSeries ℂ := PowerSeries.mk fun n ↦ P.coeff (n + 1)

lemma eq_X_mul_shift1 {P : PowerSeries ℂ} (h : P.coeff 0 = 0) : P = PowerSeries.X * shift1 P := by
  ext n
  rcases n with _ | n
  · simp [h]
  · rw [PowerSeries.coeff_succ_X_mul]; simp [shift1]

lemma qDelta_coeff_zero : (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 := by
  simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

lemma qDelta_X_mul : qExpansion 1 ModularForm.discriminant =
    PowerSeries.X * shift1 (qExpansion 1 ModularForm.discriminant) :=
  eq_X_mul_shift1 qDelta_coeff_zero

lemma shift_qDelta_coeff_zero : (shift1 (qExpansion 1 ModularForm.discriminant)).coeff 0 = 1 := by
  simp [shift1, discriminant_qExpansion_coeff_one]

lemma shift_qDelta_PI (p : ℕ) : PI p (shift1 (qExpansion 1 ModularForm.discriminant)) :=
  fun n ↦ by simpa [shift1] using qDelta_PI p (n + 1)

end OMA.Aux232980


namespace OMA.Aux232980

lemma Eint (p : ℕ) : ∀ K : ℕ, Even K → K ≠ 2 →
    ∃ E : ModularForm 𝒮ℒ (K : ℤ), PI p (qExpansion 1 E) ∧ (qExpansion 1 E).coeff 0 = 1 := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK hK2
    by_cases h0 : K = 0
    · subst h0
      refine ⟨ModularForm.mcast (by simp) (1 : ModularForm 𝒮ℒ 0) rfl, ?_, ?_⟩
      · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_one]; exact PI.one p
      · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_one]; simp
    by_cases h4 : K = 4
    · subst h4
      refine ⟨E₄, ?_, E_qExpansion_coeff_zero _ ⟨2, rfl⟩⟩
      rw [qE4_eq]; exact PI.map_int p _
    by_cases h6 : K = 6
    · subst h6
      refine ⟨E₆, ?_, E_qExpansion_coeff_zero _ ⟨3, rfl⟩⟩
      rw [qE6_eq]; exact PI.map_int p _
    have hK8 : 8 ≤ K := by
      obtain ⟨r, hr⟩ := hK; omega
    obtain ⟨E', hE', hE0⟩ := ih (K - 4) (by omega) (by
      obtain ⟨r, hr⟩ := hK; exact ⟨r - 2, by omega⟩) (by omega)
    refine ⟨ModularForm.mcast (by push_cast [Nat.cast_sub (by omega : 4 ≤ K)]; ring)
      (E₄.mul E') rfl, ?_, ?_⟩
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
      refine PI.mul ?_ hE'
      rw [qE4_eq]; exact PI.map_int p _
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_mul]
      simp [hE0, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

lemma zero_qexp {K : ℤ} (Φ : ModularForm 𝒮ℒ K) (h : Φ = 0) (p : ℕ) : PI p (qExpansion 1 Φ) := by
  subst h
  intro n
  simp [qExpansion_zero, Subring.zero_mem]

theorem lvl1 (p : ℕ) : ∀ (N : ℕ) (K : ℤ), K.toNat = N → ∀ (Φ : ModularForm 𝒮ℒ K),
    (∀ n ≤ K.toNat / 12, (qExpansion 1 Φ).coeff n ∈ Zp p) → PI p (qExpansion 1 Φ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro K hKN Φ hΦ
  rcases lt_or_ge K 0 with hneg | hnn
  · exact zero_qexp Φ (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hneg) Φ) p
  rcases Int.even_or_odd K with hev | hodd
  swap
  · exact zero_qexp Φ (ModularForm.levelOne_odd_weight_eq_zero hodd Φ) p
  by_cases h2 : K = 2
  · subst h2
    exact zero_qexp Φ (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero Φ) p
  lift K to ℕ using hnn
  obtain ⟨E, hE, hE0⟩ := Eint p K (by exact_mod_cast hev) (by exact_mod_cast h2)
  set c := (qExpansion 1 Φ).coeff 0 with hc
  have hcZ : c ∈ Zp p := hΦ 0 (Nat.zero_le _)
  set Ψ : ModularForm 𝒮ℒ K := Φ - c • E with hΨ
  have hqΨ : qExpansion 1 Ψ = qExpansion 1 Φ - c • qExpansion 1 E := by
    rw [hΨ, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  have hΨ0 : (qExpansion 1 Ψ).coeff 0 = 0 := by
    rw [hqΨ, map_sub, PowerSeries.coeff_smul, hE0, smul_eq_mul, mul_one, ← hc, sub_self]
  set Θ := CuspForm.discriminantEquiv (toCuspForm Ψ hΨ0) with hΘ
  have hfac := ModularForm.qExpansion_eq_qExpansion_discriminant_mul Ψ hΨ0
  rw [← hΘ] at hfac
  have hΘI : PI p (qExpansion 1 Θ) := by
    rcases lt_or_ge (K : ℤ) 12 with h12 | h12
    · exact zero_qexp Θ (rank_zero_iff_forall_zero.mp
        (levelOne_neg_weight_rank_zero (by omega)) Θ) p
    · refine ih ((K : ℤ) - 12).toNat (by omega) ((K : ℤ) - 12) rfl Θ ?_
      have := trunc_div_X_pow (p := p) (B := qExpansion 1 Θ) 1 shift_qDelta_coeff_zero
        (shift_qDelta_PI p) (((K : ℤ) - 12).toNat / 12) ?_
      · exact this
      intro n hn
      rw [pow_one, ← qDelta_X_mul, ← hfac, hqΨ]
      have hn' : n + 1 ≤ (K : ℤ).toNat / 12 := by omega
      simpa using Subring.sub_mem _ (hΦ _ hn') (Subring.mul_mem _ hcZ (hE (n + 1)))
  have hΨI : PI p (qExpansion 1 Ψ) := by
    rw [hfac]; exact (qDelta_PI p).mul hΘI
  have : qExpansion 1 Φ = qExpansion 1 Ψ + c • qExpansion 1 E := by rw [hqΨ]; abel
  rw [this]
  exact hΨI.add (hE.smul hcZ)

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics

section setup
variable (p : ℕ) [hp : Fact p.Prime]

lemma p_posR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
lemma pC_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

noncomputable def Dm : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, hp.out.ne_zero])

lemma Dm_val : ((Dm p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl

lemma Dm_det : (Dm p).det.val = p := by
  simp [Matrix.GeneralLinearGroup.val_det_apply, Dm_val, Matrix.det_fin_two]

lemma coe_Dm_smul (τ : ℍ) : ((Dm p • τ : ℍ) : ℂ) = p * τ := by
  rw [coe_smul_of_det_pos (by rw [Dm_det]; exact p_posR p)]
  simp [num, denom, Dm_val]

lemma Dm_smul_im (τ : ℍ) : (Dm p • τ).im = p * τ.im := by
  rw [UpperHalfPlane.im, coe_Dm_smul]; simp

lemma slash_Dm (φ : ℍ → ℂ) (w : ℤ) (τ : ℍ) :
    (φ ∣[w] Dm p) τ = (p : ℂ) ^ (w - 1) * φ (Dm p • τ) := by
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (Dm p) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, if_pos (by rw [Dm_det]; exact p_posR p)]
  have hd : denom (Dm p) τ = 1 := by simp [denom, Dm_val]
  rw [hσ, hd, Dm_det]
  simp only [ContinuousAlgEquiv.refl_apply, one_zpow, mul_one]
  rw [abs_of_pos (p_posR p)]
  push_cast
  ring

/-- `τ ↦ -1/(pτ)` -/
noncomputable def Wp (τ : ℍ) : ℍ := ModularGroup.S • (Dm p • τ)

lemma coe_Wp (τ : ℍ) : ((Wp p τ : ℍ) : ℂ) = -1 / (p * τ) := by
  rw [Wp, modular_S_smul]
  change (-((Dm p • τ : ℍ) : ℂ))⁻¹ = _
  rw [coe_Dm_smul]; field_simp

lemma ofComplex_Wp (τ : ℍ) : ofComplex (-1 / ((p : ℂ) * (τ : ℂ))) = Wp p τ := by
  rw [← coe_Wp, ofComplex_apply]

end setup

section disc

lemma disc_SL (γ : SL(2, ℤ)) (τ : ℍ) : ModularForm.discriminant (γ • τ) = (denom γ τ) ^ (12 : ℤ) * ModularForm.discriminant τ := by
  have := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant
    (γ := (Matrix.SpecialLinearGroup.mapGL ℝ γ)) (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have h2 : ModularForm.discriminant ((Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ) = _ := this
  rw [show (γ • τ) = (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ from rfl, h2]
  simp [denom]

lemma disc_S (τ : ℍ) : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ (12 : ℤ) * ModularForm.discriminant τ := by
  rw [disc_SL]; simp

lemma disc_ne (τ : ℍ) : ModularForm.discriminant τ ≠ 0 := discriminant_ne_zero τ

end disc

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup

section trace
variable (p : ℕ) [hp : Fact p.Prime]

/-- lower triangular unipotent -/
def Lm (m : ℤ) : SL(2, ℤ) := ⟨!![1, 0; -m, 1], by simp [Matrix.det_fin_two]⟩

lemma S_T_eq (m : ℤ) : S * T ^ m = Lm m * S := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lm, coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

lemma Lm_mem (j : ℤ) : Lm ((p : ℤ) * j) ∈ CongruenceSubgroup.Gamma0 p := by
  rw [CongruenceSubgroup.Gamma0_mem]; simp [Lm]

/-- the matrix relating `S T^n S` and `S T^n'` -/
def Mm (n n' : ℤ) : SL(2, ℤ) := ⟨!![-n', -1; n * n' + 1, n], by simp [Matrix.det_fin_two]; ring⟩

lemma S_T_S_eq (n n' : ℤ) : S * T ^ n * S = Mm n n' * (S * T ^ n') := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mm, Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

lemma Mm_mem (n n' : ℤ) (h : ((n * n' + 1 : ℤ) : ZMod p) = 0) :
    Mm n n' ∈ CongruenceSubgroup.Gamma0 p := by
  rw [CongruenceSubgroup.Gamma0_mem]; simpa [Mm] using h

lemma S_sq_eq : S * S = (-1 : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]

lemma neg_one_mem : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 p := by
  rw [CongruenceSubgroup.Gamma0_mem]; simp

lemma T_mem : T ∈ CongruenceSubgroup.Gamma0 p := by
  rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]

variable {p}
variable (K : ℤ) (F : ℍ → ℂ)

/-- a translate -/
noncomputable def term (n : ℤ) : ℍ → ℂ := F ∣[K] (S * T ^ n)

variable {K F}

lemma term_add (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 p, F ∣[K] γ = F) (n j : ℤ) :
    term K F (n + p * j) = term K F n := by
  unfold term
  rw [add_comm, zpow_add, ← mul_assoc, S_T_eq, mul_assoc, SlashAction.slash_mul,
    hF _ (Lm_mem p j)]

lemma term_eq_mod (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 p, F ∣[K] γ = F) (n : ℤ) :
    term K F n = term K F (((n : ZMod p)).val : ℤ) := by
  rw [ZMod.val_intCast]
  conv_lhs => rw [← Int.emod_add_ediv_mul n p, mul_comm (n / p)]
  exact term_add hF _ _

variable (p K F)
/-- trace to level one -/
noncomputable def trace : ℍ → ℂ := F + ∑ b : ZMod p, term K F ((b.val : ℕ) : ℤ)

variable {p K F}

lemma trace_T (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 p, F ∣[K] γ = F) :
    trace p K F ∣[K] T = trace p K F := by
  unfold trace
  rw [SlashAction.add_slash, hF _ (T_mem p), SlashAction.sum_slash]
  congr 1
  have h1 : ∀ b : ZMod p, term K F ((b.val : ℕ) : ℤ) ∣[K] T = term K F (((b + 1).val : ℕ) : ℤ) := by
    intro b
    rw [term, ← SlashAction.slash_mul, mul_assoc, ← zpow_add_one, ← term, term_eq_mod hF]
    congr 4
    push_cast
    simp
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun b ↦ rfl)

lemma trace_S (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 p, F ∣[K] γ = F) :
    trace p K F ∣[K] S = trace p K F := by
  unfold trace
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  have hFS : F ∣[K] S = term K F ((((0 : ZMod p)).val : ℕ) : ℤ) := by
    simp [term]
  set φ : ZMod p → ZMod p := fun b ↦ -b⁻¹ with hφ
  have hinv : Function.Involutive φ := by
    intro b; simp [hφ, inv_neg, inv_inv]
  have hA : ∀ b : ZMod p, term K F ((b.val : ℕ) : ℤ) ∣[K] S =
      term K F (((φ b).val : ℕ) : ℤ) + (if b = 0 then F - term K F ((((0 : ZMod p)).val : ℕ) : ℤ)
        else 0) := by
    intro b
    by_cases hb : b = 0
    · subst hb
      simp only [if_true, φ, inv_zero, neg_zero]
      rw [term, ← SlashAction.slash_mul]
      simp only [ZMod.val_zero, Nat.cast_zero, zpow_zero, mul_one, S_sq_eq]
      rw [hF _ (neg_one_mem p)]
      abel
    · rw [if_neg hb, add_zero, term, ← SlashAction.slash_mul,
        S_T_S_eq _ (((φ b).val : ℕ) : ℤ), SlashAction.slash_mul, hF _ (Mm_mem p _ _ ?_), ← term]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id, φ]
      field_simp
      ring
  simp_rw [hA, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_equiv hinv.toPerm (fun b ↦ term K F (((φ b).val : ℕ) : ℤ))
    (fun b ↦ term K F ((b.val : ℕ) : ℤ)) (fun b ↦ rfl), hFS]
  abel

lemma trace_invariant (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 p, F ∣[K] γ = F) (γ : SL(2, ℤ)) :
    trace p K F ∣[K] γ = trace p K F :=
  SlashInvariantForm.slash_action_generators_SL2Z (trace_S hF) (trace_T hF) γ

end trace

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup


section level
variable (p : ℕ) [hp : Fact p.Prime]

instance : NeZero p := ⟨hp.out.ne_zero⟩

lemma dV_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 p) (τ : ℍ) :
    ModularForm.discriminant (Dm p • (γ • τ)) = denom γ τ ^ (12 : ℤ) * ModularForm.discriminant (Dm p • τ) := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, p * γ 0 1; c, γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc] at hdet; linarith⟩
  have h1 := denom_ne_zero γ τ
  have h2 := denom_ne_zero γ' (Dm p • τ)
  rw [ModularGroup.denom_apply] at h1 h2
  have hpt : Dm p • (γ • τ) = γ' • (Dm p • τ) := by
    apply UpperHalfPlane.ext
    rw [coe_Dm_smul, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_Dm_smul]
    rw [coe_Dm_smul] at h2
    simp only [γ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h2 ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at h1 h2 ⊢
    rw [hc] at h1 ⊢
    push_cast at h1 h2 ⊢
    field_simp
  rw [hpt, disc_SL]
  congr 2
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_Dm_smul]
  simp only [γ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hc]; push_cast; ring

variable {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
  (Matrix.SpecialLinearGroup.mapGL ℝ)) k)

/-- the auxiliary level `p` function -/
noncomputable def Hf (a : ℕ) (τ : ℍ) : ℂ := ModularForm.discriminant τ ^ (p * a) / ModularForm.discriminant (Dm p • τ) ^ a

noncomputable def Ff (a : ℕ) : ℍ → ℂ := fun τ ↦ f τ * Hf p a τ

def Kw (k : ℤ) (a : ℕ) : ℤ := k + 12 * ((p : ℤ) - 1) * a

lemma Ff_Gamma0 (a : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 p) (τ : ℍ) :
    Ff p f a (γ • τ) = denom γ τ ^ (Kw p k a) * Ff p f a τ := by
  unfold Ff Hf
  rw [SlashInvariantForm.slash_action_eqn_SL'' f hγ τ, disc_SL, dV_Gamma0 p hγ]
  have hd := denom_ne_zero γ τ
  set d := denom γ τ
  have hModularForm.discriminant := disc_ne τ
  have hModularForm.discriminantV := disc_ne (Dm p • τ)
  have key : (d ^ (12 : ℤ)) ^ (p * a) = d ^ (12 * ((p : ℤ) - 1) * a) * (d ^ (12 : ℤ)) ^ a := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hd]
    congr 1; push_cast; ring
  rw [mul_pow, mul_pow, key, Kw, zpow_add₀ hd]
  field_simp

lemma Ff_slash (a : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 p) :
    Ff p f a ∣[Kw p k a] γ = Ff p f a := by
  ext τ
  rw [ModularForm.SL_slash_apply, Ff_Gamma0 p f a hγ]
  rw [mul_comm, ← mul_assoc, ← zpow_add₀ (denom_ne_zero _ _)]
  simp

end level

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup


lemma disc_upper : ∃ C A : ℝ, ∀ τ : ℍ, A ≤ τ.im → ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  obtain ⟨C, hC⟩ := (CuspFormClass.exp_decay_atImInfty CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hC
  refine ⟨C, A, fun τ hτ ↦ ?_⟩
  have := hA τ hτ
  simp only [Set.mem_setOf_eq, div_one, Real.norm_eq_abs, Real.abs_exp] at this
  exact this

lemma disc_lower : ∃ c A : ℝ, 0 < c ∧ ∀ τ : ℍ, A ≤ τ.im → c * Real.exp (-2 * Real.pi * τ.im) ≤ ‖ModularForm.discriminant τ‖ := by
  obtain ⟨C, hC0, hC⟩ := ModularForm.exp_isBigO_discriminant.exists_pos
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hC.bound
  refine ⟨C⁻¹, A, inv_pos.mpr hC0, fun τ hτ ↦ ?_⟩
  have := hA τ hτ
  simp only [Set.mem_setOf_eq, Real.norm_eq_abs, Real.abs_exp] at this
  rw [inv_mul_le_iff₀ hC0]
  exact this

section bounds
variable (p : ℕ) [hp : Fact p.Prime]

lemma coe_Dinv_smul (τ : ℍ) : (((Dm p)⁻¹ • τ : ℍ) : ℂ) = τ / p := by
  have h := coe_Dm_smul p ((Dm p)⁻¹ • τ)
  rw [smul_inv_smul] at h
  rw [h]; field_simp [pC_ne p]

lemma Dinv_smul_im (τ : ℍ) : ((Dm p)⁻¹ • τ).im = τ.im / p := by
  rw [UpperHalfPlane.im, coe_Dinv_smul]
  simp [Complex.div_ofNat_im]

lemma Dm_S_smul (τ : ℍ) : Dm p • (S • τ) = S • ((Dm p)⁻¹ • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_Dm_smul, modular_S_smul, modular_S_smul]
  change (p : ℂ) * (-(τ : ℂ))⁻¹ = (-(((Dm p)⁻¹ • τ : ℍ) : ℂ))⁻¹
  rw [coe_Dinv_smul]
  have := pC_ne p
  have := ne_zero τ
  field_simp

lemma exp_le_one {y : ℝ} (hy : 0 ≤ y) {c : ℝ} (hc : 0 ≤ c) : Real.exp (-c * y) ≤ 1 := by
  rw [Real.exp_le_one_iff]; nlinarith

lemma Hf_bdd (a : ℕ) : IsBoundedAtImInfty (Hf p a) := by
  obtain ⟨C, A1, hC⟩ := disc_upper
  obtain ⟨c, A2, hc0, hc⟩ := disc_lower
  rw [isBoundedAtImInfty_iff]
  refine ⟨|C| ^ (p * a) / c ^ a, max (max A1 A2) 0, fun τ hτ ↦ ?_⟩
  have hy0 : 0 ≤ τ.im := le_trans (le_max_right _ _) hτ
  have h1 := hC τ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ)
  have hpy : A2 ≤ (Dm p • τ).im := by
    rw [Dm_smul_im]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    nlinarith [le_trans (le_max_right A1 A2) (le_trans (le_max_left _ _) hτ)]
  have h2 := hc (Dm p • τ) hpy
  rw [Dm_smul_im] at h2
  unfold Hf
  rw [norm_div, norm_pow, norm_pow]
  set E := Real.exp (-2 * Real.pi * τ.im)
  have hE : 0 < E := Real.exp_pos _
  have hEp : Real.exp (-2 * Real.pi * (p * τ.im)) = E ^ p := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hEp] at h2
  have hModularForm.discriminantV : 0 < ‖ModularForm.discriminant (Dm p • τ)‖ := norm_pos_iff.mpr (disc_ne _)
  rw [div_le_div_iff₀ (pow_pos hModularForm.discriminantV a) (pow_pos hc0 a)]
  have h1' : ‖ModularForm.discriminant τ‖ ≤ |C| * E := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hE.le)
  have s1 : ‖ModularForm.discriminant τ‖ ^ (p * a) * c ^ a ≤ (|C| * E) ^ (p * a) * c ^ a :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1' _) (pow_nonneg hc0.le _)
  have s2 : (|C| * E) ^ (p * a) * c ^ a = |C| ^ (p * a) * (c * E ^ p) ^ a := by
    rw [mul_pow, mul_pow, pow_mul]; ring
  have s3 : |C| ^ (p * a) * (c * E ^ p) ^ a ≤ |C| ^ (p * a) * ‖ModularForm.discriminant (Dm p • τ)‖ ^ a :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
  exact s1.trans (s2.le.trans s3)

end bounds

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup


section bounds2
variable (p : ℕ) [hp : Fact p.Prime]

lemma ratio_bound (a : ℕ) : ∃ M A : ℝ, 0 ≤ A ∧ ∀ τ1 τ2 : ℍ, A ≤ τ1.im → A ≤ τ2.im →
    τ2.im ≤ p * τ1.im → ‖ModularForm.discriminant τ1‖ ^ (p * a) ≤ M * ‖ModularForm.discriminant τ2‖ ^ a := by
  obtain ⟨C, A1, hC⟩ := disc_upper
  obtain ⟨c, A2, hc0, hc⟩ := disc_lower
  refine ⟨|C| ^ (p * a) / c ^ a, max (max A1 A2) 0, le_max_right _ _,
    fun τ1 τ2 h1 h2 h12 ↦ ?_⟩
  have e1 := hC τ1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1)
  have e2 := hc τ2 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h2)
  set E := Real.exp (-2 * Real.pi * τ1.im)
  have hE : 0 < E := Real.exp_pos _
  have hEp : E ^ p ≤ Real.exp (-2 * Real.pi * τ2.im) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have h1' : ‖ModularForm.discriminant τ1‖ ≤ |C| * E := e1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hE.le)
  have s1 : ‖ModularForm.discriminant τ1‖ ^ (p * a) ≤ (|C| * E) ^ (p * a) := pow_le_pow_left₀ (norm_nonneg _) h1' _
  have s2 : (|C| * E) ^ (p * a) = |C| ^ (p * a) / c ^ a * (c * E ^ p) ^ a := by
    rw [mul_pow, mul_pow, ← pow_mul]; field_simp
  have s3 : c * E ^ p ≤ ‖ModularForm.discriminant τ2‖ := (mul_le_mul_of_nonneg_left hEp hc0.le).trans e2
  rw [s2] at s1
  exact s1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s3 _) (by positivity))

/-- the companion function at the other cusp -/
noncomputable def Ht (a : ℕ) (τ : ℍ) : ℂ := ModularForm.discriminant (Dm p • τ) ^ (p * a) / ModularForm.discriminant τ ^ a

lemma Ht_bdd (a : ℕ) : IsBoundedAtImInfty (Ht p a) := by
  obtain ⟨M, A, hA, hM⟩ := ratio_bound p a
  rw [isBoundedAtImInfty_iff]
  refine ⟨M, A, fun τ hτ ↦ ?_⟩
  have h1p : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hpp : (1 : ℝ) ≤ p * p := by nlinarith
  have hy : A ≤ (Dm p • τ).im := by rw [Dm_smul_im]; nlinarith [τ.im_pos]
  have := hM (Dm p • τ) τ hy hτ (by rw [Dm_smul_im]; nlinarith [τ.im_pos])
  unfold Ht
  rw [norm_div, norm_pow, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (disc_ne _)) _)]
  exact this

end bounds2

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup


section mf
variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
  (Matrix.SpecialLinearGroup.mapGL ℝ)) k)

lemma f_slash_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (⇑f ∣[k] γ) := by
  have hc : IsCusp (Matrix.SpecialLinearGroup.mapGL ℝ γ • OnePoint.infty)
      ((CongruenceSubgroup.Gamma0 p).map (Matrix.SpecialLinearGroup.mapGL ℝ)) :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩)
  have := f.bdd_at_cusps' hc
  rw [OnePoint.isBoundedAt_iff rfl] at this
  rw [ModularForm.SL_slash]
  exact this

lemma f_bdd : IsBoundedAtImInfty ⇑f := by
  simpa using f_slash_bdd p f 1

lemma rpow_eq (m : ℕ) (hk : k = 2 * m) :
    (((Real.rpow (p : ℝ) (-(k : ℝ) / 2) : ℝ)) : ℂ) = ((p : ℂ) ^ m)⁻¹ := by
  subst hk
  rw [show -((((2 * m : ℤ)) : ℝ)) / 2 = -(m : ℝ) by push_cast; ring, Real.rpow_eq_pow,
    Real.rpow_neg (p_posR p).le, Real.rpow_natCast]
  push_cast; ring

lemma S_denom (τ : ℍ) : denom (S : GL (Fin 2) ℝ) τ = τ := by simp [denom]

lemma fricke_eq (m : ℕ) (hk : k = 2 * m) (u : ℍ) :
    OMA.S_mo_232980.fricke p k f u = (p : ℂ) ^ m * (⇑f ∣[k] S) (Dm p • u) := by
  unfold OMA.S_mo_232980.fricke
  rw [rpow_eq p m hk, ofComplex_Wp, Wp, ModularForm.SL_slash_apply]
  erw [S_denom]
  rw [coe_Dm_smul]
  have hu := ne_zero u
  have := pC_ne p
  have e1 : (u : ℂ) ^ (-k) = ((u : ℂ) ^ (2 * m))⁻¹ := by
    rw [hk, zpow_neg, show (2 : ℤ) * m = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have e2 : ((p : ℂ) * u) ^ (-k) = (((p : ℂ) * u) ^ (2 * m))⁻¹ := by
    rw [hk, zpow_neg, show (2 : ℤ) * m = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e1, e2]
  field_simp
  ring

lemma g_bdd (m : ℕ) (hk : k = 2 * m) : IsBoundedAtImInfty (OMA.S_mo_232980.fricke p k f) := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp (f_slash_bdd p f S)
  rw [isBoundedAtImInfty_iff]
  refine ⟨‖(p : ℂ) ^ m‖ * M, max A 0, fun u hu ↦ ?_⟩
  rw [fricke_eq p f m hk, norm_mul]
  refine mul_le_mul_of_nonneg_left (hM _ ?_) (norm_nonneg _)
  rw [Dm_smul_im]
  have h1p : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  nlinarith [le_max_left A 0, le_max_right A 0, u.im_pos]

lemma FfS_apply (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (σ0 : ℍ) :
    (Ff p f a ∣[Kw p k a] S) σ0 = (p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ *
      (OMA.S_mo_232980.fricke p k f ((Dm p)⁻¹ • σ0) * Ht p a ((Dm p)⁻¹ • σ0)) := by
  set u := (Dm p)⁻¹ • σ0 with hu_def
  have hσ : Dm p • u = σ0 := smul_inv_smul _ _
  rw [ModularForm.SL_slash_apply]
  erw [S_denom]
  unfold Ff Hf Ht OMA.S_mo_232980.fricke
  rw [rpow_eq p m hk, ofComplex_Wp, Wp, hσ, Dm_S_smul, disc_S, disc_S, ← hu_def]
  have hc : (σ0 : ℂ) = p * u := by rw [← hσ, coe_Dm_smul]
  have hK : Kw p k a = ((2 * m + 12 * q * a : ℕ) : ℤ) := by
    rw [Kw, hk, hq]; push_cast; ring
  rw [hK, hc]
  have hu := ne_zero u
  have hp0 := pC_ne p
  have h1 := disc_ne u
  have e1 : (u : ℂ) ^ (-k) = ((u : ℂ) ^ (2 * m))⁻¹ := by
    rw [hk, zpow_neg, show (2 : ℤ) * m = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e1]
  simp only [zpow_neg, zpow_natCast, zpow_ofNat]
  rw [show p * a = (q + 1) * a by rw [hq]]
  generalize f (S • σ0) = X
  field_simp
  ring

lemma slash_T_bdd {φ : ℍ → ℂ} (hφ : IsBoundedAtImInfty φ) (K : ℤ) (n : ℤ) :
    IsBoundedAtImInfty (φ ∣[K] (T ^ n)) := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hφ
  rw [isBoundedAtImInfty_iff]
  refine ⟨M, A, fun τ hτ ↦ ?_⟩
  rw [ModularForm.SL_slash_apply]
  have hd : denom (T ^ n : SL(2, ℤ)) τ = 1 := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.coe_T_zpow]
  erw [hd]
  rw [one_zpow, mul_one, modular_T_zpow_smul]
  exact hM _ (by rw [vadd_im]; exact hτ)

lemma Dinv_comp_bdd {φ : ℍ → ℂ} (hφ : IsBoundedAtImInfty φ) :
    IsBoundedAtImInfty (fun τ ↦ φ ((Dm p)⁻¹ • τ)) := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hφ
  rw [isBoundedAtImInfty_iff]
  refine ⟨M, A * p, fun τ hτ ↦ hM _ ?_⟩
  rw [Dinv_smul_im, le_div_iff₀ (p_posR p)]; exact hτ

lemma Ff_bdd (a : ℕ) : IsBoundedAtImInfty (Ff p f a) :=
  BoundedAtFilter.mul (f_bdd p f) (Hf_bdd p a)

lemma FfS_bdd (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) :
    IsBoundedAtImInfty (Ff p f a ∣[Kw p k a] S) := by
  have h1 : (Ff p f a ∣[Kw p k a] S) = fun σ0 ↦ (p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ *
      (OMA.S_mo_232980.fricke p k f ((Dm p)⁻¹ • σ0) * Ht p a ((Dm p)⁻¹ • σ0)) :=
    funext (FfS_apply p f m a q hk hq)
  rw [h1]
  refine BoundedAtFilter.mul (const_boundedAtFilter _ _) ?_
  exact BoundedAtFilter.mul (Dinv_comp_bdd p (g_bdd p f m hk)) (Dinv_comp_bdd p (Ht_bdd p a))

end mf

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup
open scoped Manifold


section mf2
variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
  (Matrix.SpecialLinearGroup.mapGL ℝ)) k)

lemma disc_mdiff : MDiff ModularForm.discriminant := ModularFormClass.holo CuspForm.discriminant

lemma dV_mdiff : MDiff (fun τ ↦ ModularForm.discriminant (Dm p • τ)) := by
  have h := (disc_mdiff).slash 12 (Dm p)
  have e : (fun τ ↦ ModularForm.discriminant (Dm p • τ)) =
      fun τ ↦ ((p : ℂ) ^ (11 : ℤ))⁻¹ * ((ModularForm.discriminant ∣[(12 : ℤ)] Dm p) τ) := by
    funext τ
    rw [slash_Dm, ← mul_assoc, show ((12 : ℤ) - 1) = 11 by norm_num,
      inv_mul_cancel₀ (zpow_ne_zero _ (pC_ne p)), one_mul]
  rw [e]
  exact mdifferentiable_const.mul h

lemma Hf_mdiff (a : ℕ) : MDiff (Hf p a) := by
  have := MDifferentiable.div (disc_mdiff.pow (p * a)) ((dV_mdiff p).pow a)
    (fun τ ↦ pow_ne_zero _ (disc_ne _))
  exact this

lemma Ff_mdiff (a : ℕ) : MDiff (Ff p f a) := (ModularFormClass.holo f).mul (Hf_mdiff p a)

lemma trace_mdiff {K : ℤ} {F : ℍ → ℂ} (hF : MDiff F) : MDiff (trace p K F) := by
  unfold trace
  refine hF.add (MDifferentiable.sum fun b _ ↦ ?_)
  unfold term
  rw [ModularForm.SL_slash]
  exact hF.slash _ _

lemma trace_bdd (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) :
    IsBoundedAtImInfty (trace p (Kw p k a) (Ff p f a)) := by
  unfold trace
  refine BoundedAtFilter.add (Ff_bdd p f a) ?_
  rw [Filter.BoundedAtFilter]
  refine IsBigO.sum fun b _ ↦ ?_
  unfold term
  rw [SlashAction.slash_mul]
  exact slash_T_bdd (FfS_bdd p f m a q hk hq) _ _

/-- the level one form -/
noncomputable def PhiMF (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) :
    ModularForm 𝒮ℒ (Kw p k a) where
  toFun := trace p (Kw p k a) (Ff p f a)
  slash_action_eq' γ hγ := by
    obtain ⟨γ', rfl⟩ := hγ
    have := trace_invariant (fun γ hγ ↦ Ff_slash p f a hγ) γ'
    rw [ModularForm.SL_slash] at this
    exact this
  holo' := trace_mdiff p (Ff_mdiff p f a)
  bdd_at_cusps' {c} hc := by
    obtain ⟨γ, hγ⟩ := isCusp_SL2Z_iff'.mp hc
    subst hγ
    rw [OnePoint.isBoundedAt_iff rfl]
    have := trace_invariant (fun γ hγ ↦ Ff_slash p f a hγ) γ
    rw [ModularForm.SL_slash] at this
    erw [this]
    exact trace_bdd p f m a q hk hq

lemma PhiMF_apply (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (τ : ℍ) :
    PhiMF p f m a q hk hq τ = trace p (Kw p k a) (Ff p f a) τ := rfl

end mf2

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup Function
open Function.Periodic
open scoped Manifold


/-- periodic, holomorphic and bounded at infinity -/
def Nice (φ : ℍ → ℂ) : Prop :=
  Periodic (φ ∘ ofComplex) 1 ∧ MDiff φ ∧ IsBoundedAtImInfty φ

lemma per_of {φ : ℍ → ℂ} (h : ∀ τ : ℍ, φ ((1 : ℝ) +ᵥ τ) = φ τ) : Periodic (φ ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have h1 : 0 < (w + 1).im := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos hw]
    convert h ⟨w, hw⟩ using 2
    ext
    simp [add_comm]
  · push_neg at hw
    have h1 : (w + 1).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos h1, ofComplex_apply_of_im_nonpos hw]

lemma Nice.mul {φ ψ : ℍ → ℂ} (h1 : Nice φ) (h2 : Nice ψ) : Nice (φ * ψ) :=
  ⟨h1.1.mul h2.1, h1.2.1.mul h2.2.1, BoundedAtFilter.mul h1.2.2 h2.2.2⟩

lemma Nice.pow {φ : ℍ → ℂ} (h : Nice φ) (n : ℕ) : Nice (φ ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ by simp, ?_, ?_⟩
    · exact (mdifferentiable_const : MDiff (fun _ : ℍ ↦ (1 : ℂ)))
    · exact (const_boundedAtFilter atImInfty (1 : ℂ))
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Nice.analytic {φ : ℍ → ℂ} (h : Nice φ) : AnalyticAt ℂ (cuspFunction 1 φ) 0 :=
  analyticAt_cuspFunction_zero one_pos h.1 h.2.1 h.2.2

lemma Nice.hasSum {φ : ℍ → ℂ} (h : Nice φ) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 φ).coeff m • Function.Periodic.qParam 1 τ ^ m) (φ τ) :=
  hasSum_qExpansion one_pos h.1 h.2.1 h.2.2 τ

lemma qExp_mul {φ ψ : ℍ → ℂ} (h1 : Nice φ) (h2 : Nice ψ) :
    qExpansion 1 (φ * ψ) = qExpansion 1 φ * qExpansion 1 ψ :=
  qExpansion_mul h1.analytic h2.analytic

lemma qExp_pow {φ : ℍ → ℂ} (h : Nice φ) (n : ℕ) :
    qExpansion 1 (φ ^ n) = qExpansion 1 φ ^ n := by
  induction n with
  | zero => simpa using qExpansion_one 1
  | succ n ih => rw [pow_succ, qExp_mul (h.pow n) h, ih, pow_succ]

lemma disc_vadd (n : ℤ) (τ : ℍ) : ModularForm.discriminant ((n : ℝ) +ᵥ τ) = ModularForm.discriminant τ := by
  rw [← modular_T_zpow_smul, disc_SL]
  have hd : denom (T ^ n : SL(2, ℤ)) τ = 1 := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.coe_T_zpow]
  rw [hd]; simp

lemma disc_nice : Nice ModularForm.discriminant :=
  ⟨per_of fun τ ↦ by simpa using disc_vadd 1 τ, disc_mdiff,
    ModularForm.discriminant_isZeroAtImInfty.boundedAtFilter⟩

section nice
variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
  (Matrix.SpecialLinearGroup.mapGL ℝ)) k)

lemma Dm_vadd (n : ℝ) (τ : ℍ) : Dm p • (n +ᵥ τ) = ((p : ℝ) * n) +ᵥ (Dm p • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_Dm_smul, coe_vadd, coe_vadd, coe_Dm_smul]; push_cast; ring

lemma dV_vadd1 (τ : ℍ) : ModularForm.discriminant (Dm p • ((1 : ℝ) +ᵥ τ)) = ModularForm.discriminant (Dm p • τ) := by
  rw [Dm_vadd, mul_one]
  simpa using disc_vadd (p : ℤ) (Dm p • τ)

lemma bdd_comp_Dm {φ : ℍ → ℂ} (hφ : IsBoundedAtImInfty φ) :
    IsBoundedAtImInfty (fun τ ↦ φ (Dm p • τ)) := by
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hφ
  rw [isBoundedAtImInfty_iff]
  refine ⟨M, max A 0, fun τ hτ ↦ hM _ ?_⟩
  rw [Dm_smul_im]
  have h1p : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  nlinarith [le_max_left A 0, le_max_right A 0, τ.im_pos]

lemma dV_nice : Nice (fun τ ↦ ModularForm.discriminant (Dm p • τ)) :=
  ⟨per_of (dV_vadd1 p), dV_mdiff p, bdd_comp_Dm p disc_nice.2.2⟩

lemma Hf_eq (a : ℕ) : Hf p a = ModularForm.discriminant ^ (p * a) / (fun τ ↦ ModularForm.discriminant (Dm p • τ)) ^ a := rfl

lemma Ht_eq (a : ℕ) : Ht p a = (fun τ ↦ ModularForm.discriminant (Dm p • τ)) ^ (p * a) / ModularForm.discriminant ^ a := rfl

lemma Hf_nice (a : ℕ) : Nice (Hf p a) := by
  refine ⟨per_of fun τ ↦ ?_, Hf_mdiff p a, Hf_bdd p a⟩
  simp only [Hf, dV_vadd1]
  rw [show ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ by simpa using disc_vadd 1 τ]

lemma Ht_nice (a : ℕ) : Nice (Ht p a) := by
  refine ⟨per_of fun τ ↦ ?_, ?_, Ht_bdd p a⟩
  · simp only [Ht, dV_vadd1]
    rw [show ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ by simpa using disc_vadd 1 τ]
  · exact MDifferentiable.div ((dV_mdiff p).pow (p * a)) (disc_mdiff.pow a)
      (fun τ ↦ pow_ne_zero _ (disc_ne _))

lemma f_slash_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 p) : ⇑f ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eq' f.toSlashInvariantForm _ (Subgroup.mem_map_of_mem _ hγ)

lemma fS_vadd (τ : ℍ) : (⇑f ∣[k] S) ((p : ℝ) +ᵥ τ) = (⇑f ∣[k] S) τ := by
  have h := congrFun (congrArg (fun φ ↦ φ ∣[k] (T ^ (p : ℤ))) (rfl : ⇑f ∣[k] S = ⇑f ∣[k] S)) τ
  have e : (⇑f ∣[k] S) ∣[k] (T ^ (p : ℤ)) = ⇑f ∣[k] S := by
    rw [← SlashAction.slash_mul, show (p : ℤ) = (p : ℤ) * 1 by ring, S_T_eq, SlashAction.slash_mul,
      f_slash_Gamma0 p f (Lm_mem p 1)]
  have h2 := congrFun e τ
  rw [ModularForm.SL_slash_apply, modular_T_zpow_smul] at h2
  have hd : denom (T ^ (p : ℤ) : SL(2, ℤ)) τ = 1 := by
    rw [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]; simp
  erw [hd] at h2
  simpa using h2

lemma g_nice (m : ℕ) (hk : k = 2 * m) : Nice (OMA.S_mo_232980.fricke p k f) := by
  refine ⟨per_of fun u ↦ ?_, ?_, g_bdd p f m hk⟩
  · rw [fricke_eq p f m hk, fricke_eq p f m hk, Dm_vadd, mul_one, fS_vadd]
  · have e : OMA.S_mo_232980.fricke p k f =
        fun u ↦ (p : ℂ) ^ m * ((p : ℂ) ^ (k - 1))⁻¹ * ((⇑f ∣[k] S) ∣[k] Dm p) u := by
      funext u
      rw [fricke_eq p f m hk, slash_Dm]
      have := zpow_ne_zero (k - 1) (pC_ne p)
      field_simp
    rw [e]
    refine mdifferentiable_const.mul ?_
    have := (ModularFormClass.holo f).slash k (S : GL (Fin 2) ℝ)
    rw [← ModularForm.SL_slash] at this
    exact this.slash k (Dm p)

lemma f_nice : Nice ⇑f := by
  refine ⟨SlashInvariantFormClass.periodic_comp_ofComplex f (by simp), ModularFormClass.holo f,
    f_bdd p f⟩

end nice

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup Function
open scoped Manifold


lemma PI_of_mul {p : ℕ} {W B : PowerSeries ℂ} (hW0 : W.coeff 0 = 1) (hW : PI p W)
    (hA : PI p (W * B)) : PI p B :=
  fun n ↦ trunc_div hW0 hW n (fun j _ ↦ hA j) n le_rfl

lemma coeff_unique' {φ : ℍ → ℂ} {c : ℕ → ℂ} (hφ : AnalyticAt ℂ (cuspFunction 1 φ) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam 1 τ ^ m) (φ τ)) (m : ℕ) :
    c m = (qExpansion 1 φ).coeff m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos hφ hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 φ)
      (.ofScalars ℂ fun m ↦ (qExpansion 1 φ).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hφ.hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)

/-- `P(X^p)` -/
noncomputable def Ex (p : ℕ) (P : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦ if p ∣ j then P.coeff (j / p) else 0

lemma Ex_PI {p : ℕ} {P : PowerSeries ℂ} (hP : PI p P) : PI p (Ex p P) := by
  intro j
  simp only [Ex, PowerSeries.coeff_mk]
  split_ifs
  · exact hP _
  · exact Subring.zero_mem _

lemma Ex_coeff_zero (p : ℕ) (P : PowerSeries ℂ) : (Ex p P).coeff 0 = P.coeff 0 := by
  simp [Ex]

lemma coeff_X_mul' (U : PowerSeries ℂ) (i : ℕ) :
    (PowerSeries.X * U).coeff i = if i = 0 then 0 else U.coeff (i - 1) := by
  rcases i with _ | i
  · simp
  · rw [PowerSeries.coeff_succ_X_mul]; simp

lemma Ex_X_mul {p : ℕ} (hp : 0 < p) (U : PowerSeries ℂ) :
    Ex p (PowerSeries.X * U) = PowerSeries.X ^ p * Ex p U := by
  ext j
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [Ex, PowerSeries.coeff_mk, coeff_X_mul']
  by_cases hj : p ∣ j
  · obtain ⟨t, rfl⟩ := hj
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp]
    rcases t with _ | t
    · simp; omega
    · rw [if_neg (by omega), if_pos (by nlinarith),
        show p * (t + 1) - p = p * t by rw [Nat.mul_succ]; omega,
        if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp]
      simp
  · rw [if_neg hj]
    split_ifs with h1 h2
    · exfalso; apply hj
      have e : j = (j - p) + p := by omega
      rw [e]; exact dvd_add h2 (dvd_refl p)
    · rfl
    · rfl

section qexp
variable (p : ℕ) [hp : Fact p.Prime]

lemma qParam_Dm (τ : ℍ) : Function.Periodic.qParam 1 ((Dm p • τ : ℍ) : ℂ) =
    Function.Periodic.qParam 1 (τ : ℂ) ^ p := by
  simp only [Function.Periodic.qParam, coe_Dm_smul, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]; congr 1; ring

lemma qdV_eq : qExpansion 1 (fun τ ↦ ModularForm.discriminant (Dm p • τ)) = Ex p (qExpansion 1 ModularForm.discriminant) := by
  ext j
  refine (coeff_unique' (φ := fun τ ↦ ModularForm.discriminant (Dm p • τ))
    (c := fun j ↦ (Ex p (qExpansion 1 ModularForm.discriminant)).coeff j) (dV_nice p).analytic
    (fun τ ↦ ?_) j).symm
  have h := disc_nice.hasSum (Dm p • τ)
  rw [qParam_Dm] at h
  have hinj : Injective (fun n : ℕ ↦ p * n) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp.out.pos h
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext n
    simp only [comp_apply, Ex, PowerSeries.coeff_mk, if_pos (dvd_mul_right p n),
      Nat.mul_div_cancel_left _ hp.out.pos, smul_eq_mul]
    rw [pow_mul]
  · intro j hj
    simp only [Ex, PowerSeries.coeff_mk]
    rw [if_neg, zero_smul]
    rintro ⟨t, rfl⟩
    exact hj ⟨t, rfl⟩

/-- the unit part of `ModularForm.discriminant` -/
noncomputable abbrev UDel : PowerSeries ℂ := shift1 (qExpansion 1 ModularForm.discriminant)

lemma qdV_eq' : qExpansion 1 (fun τ ↦ ModularForm.discriminant (Dm p • τ)) = PowerSeries.X ^ p * Ex p UDel := by
  rw [qdV_eq, qDelta_X_mul, Ex_X_mul hp.out.pos]

lemma ExU0 : (Ex p UDel).coeff 0 = 1 := by rw [Ex_coeff_zero]; exact shift_qDelta_coeff_zero

lemma ExU_PI : PI p (Ex p UDel) := Ex_PI (shift_qDelta_PI p)

lemma pow_coeff_zero {P : PowerSeries ℂ} (h : P.coeff 0 = 1) (n : ℕ) : (P ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, h]

lemma qHf_rel (a : ℕ) : qExpansion 1 (Hf p a) * Ex p UDel ^ a = UDel ^ (p * a) := by
  have e : Hf p a * (fun τ ↦ ModularForm.discriminant (Dm p • τ)) ^ a = ModularForm.discriminant ^ (p * a) := by
    funext τ
    simp only [Hf, Pi.mul_apply, Pi.pow_apply]
    have := pow_ne_zero a (disc_ne (Dm p • τ))
    field_simp
  have h := congrArg (qExpansion 1) e
  rw [qExp_mul (Hf_nice p a) ((dV_nice p).pow a), qExp_pow (dV_nice p), qExp_pow disc_nice,
    qdV_eq', qDelta_X_mul] at h
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ (p * a) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  apply mul_left_cancel₀ hX
  rw [mul_pow, mul_pow, ← pow_mul] at h
  calc PowerSeries.X ^ (p * a) * (qExpansion 1 (Hf p a) * Ex p UDel ^ a)
      = qExpansion 1 (Hf p a) * (PowerSeries.X ^ (p * a) * Ex p UDel ^ a) := by ring
    _ = _ := h

lemma qHf_PI (a : ℕ) : PI p (qExpansion 1 (Hf p a)) := by
  refine PI_of_mul (W := Ex p UDel ^ a) (pow_coeff_zero (ExU0 p) a) ((ExU_PI p).pow a) ?_
  rw [mul_comm, qHf_rel]
  exact (shift_qDelta_PI p).pow _

/-- the unit part of `Ht` -/
noncomputable def Wt (a : ℕ) : PowerSeries ℂ := Ex p UDel ^ (p * a) * (UDel ^ a)⁻¹

lemma UDela_const (a : ℕ) : PowerSeries.constantCoeff (UDel ^ a) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_coeff_zero shift_qDelta_coeff_zero]
  exact one_ne_zero

lemma Wt_mul (a : ℕ) : Wt p a * UDel ^ a = Ex p UDel ^ (p * a) := by
  rw [Wt, mul_assoc, PowerSeries.inv_mul_cancel _ (UDela_const a), mul_one]

lemma Wt_PI (a : ℕ) : PI p (Wt p a) := by
  refine PI_of_mul (W := UDel ^ a) (pow_coeff_zero shift_qDelta_coeff_zero a)
    ((shift_qDelta_PI p).pow a) ?_
  rw [mul_comm, Wt_mul]
  exact (ExU_PI p).pow _

lemma Wt_coeff0 (a : ℕ) : (Wt p a).coeff 0 = 1 := by
  have h := congrArg (fun P : PowerSeries ℂ ↦ P.coeff 0) (Wt_mul p a)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    pow_coeff_zero shift_qDelta_coeff_zero, pow_coeff_zero (ExU0 p), mul_one] at h
  exact h

lemma qHt_eq (a q : ℕ) (hq : p = q + 1) :
    qExpansion 1 (Ht p a) = PowerSeries.X ^ ((q * q + 2 * q) * a) * Wt p a := by
  have e : Ht p a * ModularForm.discriminant ^ a = (fun τ ↦ ModularForm.discriminant (Dm p • τ)) ^ (p * a) := by
    funext τ
    simp only [Ht, Pi.mul_apply, Pi.pow_apply]
    have := pow_ne_zero a (disc_ne τ)
    field_simp
  have h := congrArg (qExpansion 1) e
  rw [qExp_mul (Ht_nice p a) (disc_nice.pow a), qExp_pow (dV_nice p), qExp_pow disc_nice,
    qdV_eq', qDelta_X_mul] at h
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ a ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hU : UDel ^ a ≠ 0 := fun h0 ↦ UDela_const a (by rw [h0]; simp)
  apply mul_left_cancel₀ hX
  apply mul_right_cancel₀ hU
  rw [mul_pow, mul_pow, ← pow_mul] at h
  calc PowerSeries.X ^ a * qExpansion 1 (Ht p a) * UDel ^ a
      = qExpansion 1 (Ht p a) * (PowerSeries.X ^ a * UDel ^ a) := by ring
    _ = PowerSeries.X ^ (p * (p * a)) * Ex p UDel ^ (p * a) := h
    _ = PowerSeries.X ^ a * (PowerSeries.X ^ ((q * q + 2 * q) * a) * Wt p a) * UDel ^ a := by
      rw [mul_assoc, mul_assoc, Wt_mul, ← mul_assoc (PowerSeries.X ^ a), ← pow_add, hq]
      congr 2; ring

end qexp

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup Function
open scoped Manifold


lemma sum_zmod_eq_range (p : ℕ) [NeZero p] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ b : ZMod p, F b.val = ∑ t ∈ Finset.range p, F t := by
  refine Finset.sum_bij (fun b _ ↦ b.val) (fun b _ ↦ by simpa using ZMod.val_lt b)
    (fun b _ c _ h ↦ ZMod.val_injective p h) (fun t ht ↦ ⟨(t : ZMod p), Finset.mem_univ _, ?_⟩)
    (fun b _ ↦ rfl)
  exact ZMod.val_cast_of_lt (by simpa using ht)

lemma root_sum (p : ℕ) (hp : p ≠ 0) (j : ℕ) :
    ∑ t ∈ Finset.range p, (Complex.exp (2 * Real.pi * Complex.I / p) ^ j) ^ t =
      if p ∣ j then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    rw [pow_mul, hζ.pow_eq_one, one_pow]; simp
  · have hx : ζ ^ j ≠ 1 := fun h1 ↦ h ((hζ.pow_eq_one_iff_dvd j).mp h1)
    rw [geom_sum_eq hx, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

section phi
variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
  (Matrix.SpecialLinearGroup.mapGL ℝ)) k)

lemma qParam_u (τ : ℍ) (t : ℕ) :
    Function.Periodic.qParam 1 (((Dm p)⁻¹ • ((t : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * τ / p) *
        Complex.exp (2 * Real.pi * Complex.I / p) ^ t := by
  simp only [Function.Periodic.qParam, coe_Dinv_smul, coe_vadd, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eps_pow (τ : ℍ) : Complex.exp (2 * Real.pi * Complex.I * τ / p) ^ p =
    Function.Periodic.qParam 1 (τ : ℂ) := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  have := pC_ne p
  field_simp

lemma term_apply (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (τ : ℍ) (t : ℕ) :
    term (Kw p k a) (Ff p f a) (t : ℤ) τ = (p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ *
      (OMA.S_mo_232980.fricke p k f * Ht p a) ((Dm p)⁻¹ • ((t : ℝ) +ᵥ τ)) := by
  unfold term
  rw [SlashAction.slash_mul, ModularForm.SL_slash_apply, modular_T_zpow_smul]
  have hd : denom (T ^ (t : ℤ) : SL(2, ℤ)) τ = 1 := by
    rw [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]; simp
  erw [hd]
  rw [one_zpow, mul_one, FfS_apply p f m a q hk hq]
  simp

lemma terms_hasSum (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ * p *
        (qExpansion 1 (OMA.S_mo_232980.fricke p k f * Ht p a)).coeff (p * n)) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      ((∑ b : ZMod p, term (Kw p k a) (Ff p f a) ((b.val : ℕ) : ℤ)) τ) := by
  set G := OMA.S_mo_232980.fricke p k f * Ht p a with hG
  have hGn : Nice G := (g_nice p f m hk).mul (Ht_nice p a)
  set C0 := (p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹
  set ε := Complex.exp (2 * Real.pi * Complex.I * τ / p)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  rw [Finset.sum_apply, sum_zmod_eq_range p (fun t ↦ term (Kw p k a) (Ff p f a) (t : ℤ) τ)]
  simp_rw [term_apply p f m a q hk hq τ]
  have h1 : ∀ t ∈ Finset.range p, HasSum (fun j : ℕ ↦ C0 * ((qExpansion 1 G).coeff j *
      (ε ^ j * (ζ ^ j) ^ t))) (C0 * G ((Dm p)⁻¹ • ((t : ℝ) +ᵥ τ))) := by
    intro t _
    have := (hGn.hasSum ((Dm p)⁻¹ • ((t : ℝ) +ᵥ τ))).mul_left C0
    rw [qParam_u] at this
    have e : (fun j : ℕ ↦ C0 * ((qExpansion 1 G).coeff j * (ε ^ j * (ζ ^ j) ^ t))) =
        fun i ↦ C0 * ((qExpansion 1 G).coeff i • (ε * ζ ^ t) ^ i) := by
      funext j
      rw [smul_eq_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm t j]
    rw [e]; exact this
  have h2 := hasSum_sum h1
  have hinj : Injective (fun n : ℕ ↦ p * n) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp.out.pos h
  have h3 : (fun j : ℕ ↦ ∑ t ∈ Finset.range p, C0 * ((qExpansion 1 G).coeff j *
      (ε ^ j * (ζ ^ j) ^ t))) = fun j ↦ if p ∣ j then C0 * p * (qExpansion 1 G).coeff j * ε ^ j
        else 0 := by
    funext j
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, root_sum p hp.out.ne_zero j]
    split_ifs <;> ring
  rw [h3, ← hinj.hasSum_iff] at h2
  · convert h2 using 1
    funext n
    simp only [comp_apply, if_pos (dvd_mul_right p n), smul_eq_mul]
    rw [pow_mul, eps_pow]
  · intro j hj
    rw [if_neg]
    rintro ⟨t, rfl⟩
    exact hj ⟨t, rfl⟩

lemma Phi_coeff (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (n : ℕ) :
    (qExpansion 1 (PhiMF p f m a q hk hq)).coeff n =
      (qExpansion 1 f * qExpansion 1 (Hf p a)).coeff n +
      (p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ * p *
        (qExpansion 1 (OMA.S_mo_232980.fricke p k f) * qExpansion 1 (Ht p a)).coeff (p * n) := by
  have hFf : Ff p f a = ⇑f * Hf p a := rfl
  have hFn : Nice (Ff p f a) := by rw [hFf]; exact (f_nice p f).mul (Hf_nice p a)
  rw [← qExp_mul (f_nice p f) (Hf_nice p a), ← hFf,
    ← qExp_mul (g_nice p f m hk) (Ht_nice p a)]
  refine (coeff_unique' (φ := ⇑(PhiMF p f m a q hk hq))
    (c := fun n ↦ (qExpansion 1 (Ff p f a)).coeff n + (p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ * p *
      (qExpansion 1 (OMA.S_mo_232980.fricke p k f * Ht p a)).coeff (p * n))
    (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
    (fun τ ↦ ?_) n).symm
  have hA := hFn.hasSum τ
  have hB := terms_hasSum p f m a q hk hq τ
  rw [PhiMF_apply, trace, Pi.add_apply]
  convert hA.add hB using 1
  funext j
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, add_mul]

end phi

end OMA.Aux232980


namespace OMA.Aux232980
open Filter Asymptotics ModularGroup Function
open scoped Manifold

lemma one_step {p : ℕ} {U B : PowerSeries ℂ} (hU0 : U.coeff 0 = 1) (hU : PI p U) (j : ℕ)
    (hB : ∀ i < j, B.coeff i ∈ Zp p) (hA : (U * B).coeff j ∈ Zp p) : B.coeff j ∈ Zp p := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at hA
  simp only [Nat.sub_zero, hU0, one_mul] at hA
  have hrest : (∑ i ∈ Finset.range j, U.coeff (i + 1) * B.coeff (j - (i + 1))) ∈ Zp p :=
    Subring.sum_mem _ fun i hi ↦ Subring.mul_mem _ (hU _) (hB _ (by simp at hi; omega))
  simpa using Subring.sub_mem _ hA hrest

section final
variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma0 p).map
  (Matrix.SpecialLinearGroup.mapGL ℝ)) k)

lemma key_coeff (m a q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (hf : PI p (qExpansion 1 f))
    (ha : (q + 1) * (m + 1) ≤ a) (n0 j : ℕ) (hj : j + (q * q + 2 * q) * a = p * n0) :
    (qExpansion 1 (OMA.S_mo_232980.fricke p k f) * Wt p a).coeff j ∈ Zp p := by
  set Φ := PhiMF p f m a q hk hq
  set s := (q * q + 2 * q) * a
  have hHt := qHt_eq p a q hq
  have hFI : PI p (qExpansion 1 f * qExpansion 1 (Hf p a)) := hf.mul (qHf_PI p a)
  have hzero : ∀ n, p * n < s →
      (qExpansion 1 (OMA.S_mo_232980.fricke p k f) * qExpansion 1 (Ht p a)).coeff (p * n) = 0 := by
    intro n hn
    rw [hHt, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hK : (Kw p k a).toNat = 2 * m + 12 * q * a := by
    rw [Kw, hk, hq]; push_cast
    rw [show (2 * (m : ℤ) + 12 * ((q : ℤ) + 1 - 1) * a) = ((2 * m + 12 * q * a : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have hq1 : 1 ≤ q := by have := hp.out.two_le; omega
  have hΦI : PI p (qExpansion 1 Φ) := by
    refine lvl1 p _ _ rfl Φ fun n hn ↦ ?_
    rw [hK] at hn
    have hn12 : 12 * n ≤ 2 * m + 12 * q * a := by
      have := Nat.div_mul_le_self (2 * m + 12 * q * a) 12; omega
    have hlt : p * n < s := by
      rw [hq]
      have h1 : n ≤ m + q * a := by linarith
      have h2 : (q + 1) * n ≤ (q + 1) * (m + q * a) := Nat.mul_le_mul_left _ h1
      have h3 : (q + 1) * m < q * a := by
        have : q * ((q + 1) * (m + 1)) ≤ q * a := Nat.mul_le_mul_left _ ha
        nlinarith
      show (q + 1) * n < (q * q + 2 * q) * a
      nlinarith
    rw [Phi_coeff, hzero n hlt, mul_zero, add_zero]
    exact hFI n
  have h := hΦI n0
  rw [Phi_coeff] at h
  have h2 : ((p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ * p *
      (qExpansion 1 (OMA.S_mo_232980.fricke p k f) * qExpansion 1 (Ht p a)).coeff (p * n0)) ∈ Zp p := by
    have := Subring.sub_mem _ h (hFI n0)
    simpa using this
  have h3 := Subring.mul_mem _ ((Zp p).pow_mem (nat_mem p p) m) h2
  have hp0 := pC_ne p
  rw [show (p : ℂ) ^ m * ((p : ℂ) ^ (12 * a) * ((p : ℂ) ^ m)⁻¹ * p *
      (qExpansion 1 (OMA.S_mo_232980.fricke p k f) * qExpansion 1 (Ht p a)).coeff (p * n0)) =
      (qExpansion 1 (OMA.S_mo_232980.fricke p k f) * qExpansion 1 (Ht p a)).coeff (p * n0) *
        (p : ℂ) ^ (12 * a + 1) by field_simp; ring] at h3
  have h4 := of_mul_pow_mem _ h3
  rw [← hj, hHt, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    Nat.add_sub_cancel] at h4
  exact h4

lemma main_even (m q : ℕ) (hk : k = 2 * m) (hq : p = q + 1) (hf : PI p (qExpansion 1 f)) :
    PI p (qExpansion 1 (OMA.S_mo_232980.fricke p k f)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  set a := (q + 1) * (m + 1) + j % (q + 1)
  have ha : (q + 1) * (m + 1) ≤ a := Nat.le_add_right _ _
  have hdiv : j + (q * q + 2 * q) * a =
      p * (j / (q + 1) + (q * q + 2 * q) * (m + 1) + (q + 1) * (j % (q + 1))) := by
    have e := Nat.div_add_mod j (q + 1)
    rw [hq]
    set d := j / (q + 1)
    set r := j % (q + 1)
    rw [← e]
    ring
  have hc := key_coeff p f m a q hk hq hf ha _ j hdiv
  rw [mul_comm] at hc
  exact one_step (Wt_coeff0 p a) (Wt_PI p a) j (fun i hi ↦ ih i hi) hc

end final

end OMA.Aux232980

theorem OMA.solution : type_of% @OMA.S_mo_232980.main := by
  intro p hp k f hf
  haveI : Fact p.Prime := ⟨hp⟩
  have hf' : OMA.Aux232980.PI p (qExpansion 1 f) := fun n ↦ hf n
  have hzero : f = 0 → OMA.S_mo_232980.hasIntegralExpansionAwayFrom p
      (OMA.S_mo_232980.fricke p k f) := by
    intro h0
    subst h0
    have e : OMA.S_mo_232980.fricke p k ⇑(0 : ModularForm ((CongruenceSubgroup.Gamma0 p).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) k) = 0 := by
      funext z
      simp [OMA.S_mo_232980.fricke]
    rw [e]
    intro n
    exact ⟨0, 0, by simp [qExpansion_zero]⟩
  rcases lt_or_ge k 0 with hneg | hnn
  · exact hzero (ModularForm.isZero_of_neg_weight hneg f)
  rcases Int.even_or_odd k with ⟨m', hm'⟩ | hodd
  · lift m' to ℕ using (by omega)
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    exact OMA.Aux232980.main_even p f m' q (by rw [hm']; ring) hq hf'
  · refine hzero (ModularForm.eq_zero_of_neg_one_mem ?_ hodd f)
    refine ⟨-1, OMA.Aux232980.neg_one_mem p, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]


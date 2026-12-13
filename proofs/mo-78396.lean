import OMAStatements.S_mo_78396
import Mathlib

namespace D78396
open NumberField Pointwise

abbrev Kb := AlgebraicClosure ℚ
abbrev G := OMA.S_mo_78396.AbsGal ℚ

noncomputable abbrev F : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

noncomputable def cC : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom

theorem cC_apply (z : ℂ) : cC z = (starRingEnd ℂ) z := rfl

noncomputable def tauH : F →ₐ[ℚ] F :=
  (cC.comp F.val).codRestrict F.toSubalgebra (fun x => by
    have hx : IsAlgebraic ℚ (x : ℂ) := mem_algebraicClosure_iff.mp x.2
    exact mem_algebraicClosure_iff.mpr (hx.algHom cC))

theorem tauH_apply (x : F) : ((tauH x : F) : ℂ) = (starRingEnd ℂ) (x : ℂ) := rfl

theorem tauH_tauH : tauH.comp tauH = AlgHom.id ℚ F := by
  ext x
  simp [tauH_apply]

noncomputable def tau : F ≃ₐ[ℚ] F := AlgEquiv.ofAlgHom tauH tauH tauH_tauH tauH_tauH

noncomputable def eqv : F ≃ₐ[ℚ] Kb :=
  letI : IsAlgClosure ℚ Kb := AlgebraicClosure.instIsAlgClosure ℚ
  letI : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)
  IsAlgClosure.equiv ℚ F Kb

noncomputable def sig : G := (eqv.symm.trans tau).trans eqv

theorem sig_sq : sig * sig = 1 := by
  ext x
  change eqv (tau (eqv.symm (eqv (tau (eqv.symm x))))) = x
  rw [AlgEquiv.symm_apply_apply]
  have : tau (tau (eqv.symm x)) = eqv.symm x := by
    apply Subtype.ext
    change (starRingEnd ℂ) ((starRingEnd ℂ) _) = _
    simp
  rw [this, AlgEquiv.apply_symm_apply]

theorem isAlg_I : IsAlgebraic ℚ Complex.I :=
  ⟨Polynomial.X ^ 2 + 1, by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this, by simp⟩

noncomputable def iF : F := ⟨Complex.I, mem_algebraicClosure_iff.mpr isAlg_I⟩

noncomputable def I : Kb := eqv iF

theorem I_mul_I : I * I = -1 := by
  have : iF * iF = -1 := Subtype.ext (by simp [iF])
  simp [I, ← map_mul, this]

theorem I_ne_zero : I ≠ 0 := by
  intro h; have := I_mul_I; rw [h] at this; norm_num at this

theorem sig_I : sig I = -I := by
  have : tau iF = -iF := Subtype.ext (by
    change (starRingEnd ℂ) Complex.I = -Complex.I
    simp)
  change eqv (tau (eqv.symm (eqv iF))) = -eqv iF
  rw [AlgEquiv.symm_apply_apply, this, map_neg]

theorem sig_I_ne : sig I ≠ I := by
  rw [sig_I]; intro h
  apply I_ne_zero
  have : (2:Kb) * I = 0 := by linear_combination -h
  simpa using this


def trivAct : DistribMulAction G (ZMod 2) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

open Classical in
noncomputable def chi (g : G) : ZMod 2 := if g I = I then 0 else 1

noncomputable def cc (y : Fin 2 → G) : ZMod 2 := chi (y 0) * chi (y 1)

noncomputable def sgn (z : ZMod 2) : Kb := if z = 0 then 1 else -1

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem sgn_one : sgn 1 = -1 := by
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [sgn, this]

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, zmod2_one_add_one]

theorem sgn_inj {a b : ZMod 2} {v : Kb} (hv : v ≠ 0) (h : sgn a * v = sgn b * v) : a = b := by
  have h2 : (2:Kb) * v ≠ 0 := mul_ne_zero two_ne_zero hv
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · exfalso; simp only [sgn_zero, sgn_one] at h; apply h2; linear_combination h
  · exfalso; simp only [sgn_zero, sgn_one] at h; apply h2; linear_combination -h
  · rfl

theorem map_sgn (g : G) (z : ZMod 2) (v : Kb) : g (sgn z * v) = sgn z * g v := by
  rw [map_mul]; congr 1
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

theorem g_I (g : G) : g I = sgn (chi g) * I := by
  have h : g I * g I = I * I := by rw [← map_mul, I_mul_I, map_neg, map_one]
  by_cases h1 : g I = I
  · have : chi g = 0 := by simp [chi, h1]
    rw [this, sgn_zero, one_mul, h1]
  · have : chi g = 1 := by simp [chi, h1]
    rw [this, sgn_one]
    rcases mul_self_eq_mul_self_iff.mp h with h2 | h2
    · exact absurd h2 h1
    · rw [h2]; ring

theorem chi_mul (g h : G) : chi (g * h) = chi g + chi h := by
  have e1 : (g * h) I = sgn (chi (g * h)) * I := g_I _
  have e2 : (g * h) I = sgn (chi g + chi h) * I := by
    rw [AlgEquiv.mul_apply, g_I h, map_sgn, g_I g, sgn_add]; ring
  exact sgn_inj I_ne_zero (e1.symm.trans e2)

theorem lc_of_sub {α : Type*} (f : G → α) (U : Subgroup G) (hU : IsOpen (U : Set G))
    (hf : ∀ g, ∀ u ∈ U, f (g * u) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (U : Set G),
    hU.preimage (continuous_const.mul continuous_id), by simp [U.one_mem], ?_⟩
  intro y hy
  have := hf x _ hy
  simpa using this

theorem stab_open (x : Kb) : IsOpen ((MulAction.stabilizer G x : Subgroup G) : Set G) := by
  haveI : Algebra.IsIntegral ℚ Kb :=
    (AlgebraicClosure.instIsAlgClosure ℚ).isAlgebraic.isIntegral
  exact stabilizer_isOpen_of_isIntegral x

theorem chi_lc : IsLocallyConstant chi := by
  refine lc_of_sub chi (MulAction.stabilizer G I) (stab_open I) ?_
  intro g u hu
  rw [MulAction.mem_stabilizer_iff] at hu
  have hu' : u I = I := hu
  have : (g * u) I = g I := by rw [AlgEquiv.mul_apply, hu']
  unfold chi; rw [this]

theorem cc_lc : IsLocallyConstant cc :=
  IsLocallyConstant.comp₂
    (chi_lc.comp_continuous (by fun_prop : Continuous fun y : Fin 2 → G => y 0))
    (chi_lc.comp_continuous (by fun_prop : Continuous fun y : Fin 2 → G => y 1))
    (· * ·)

theorem d1_eval {Γ : Type*} [Group Γ] [DistribMulAction Γ (ZMod 2)]
    (htriv : ∀ (g : Γ) (m : ZMod 2), g • m = m)
    (h : (Fin 1 → Γ) → ZMod 2) (x : Fin 2 → Γ) :
    OMA.S_mo_78396.cochainD 1 h x =
      h (fun _ => x 1) - h (fun _ => x 0 * x 1) + h (fun _ => x 0) := by
  have e1 : (fun i : Fin 1 => x i.succ) = fun _ => x 1 := by funext i; fin_cases i; rfl
  have e2 : (fun i : Fin 1 => x i.castSucc) = fun _ => x 0 := by funext i; fin_cases i; rfl
  have e3 : OMA.S_mo_78396.merge x 0 = fun _ => x 0 * x 1 := by
    funext i; fin_cases i; simp [OMA.S_mo_78396.merge]
  simp only [OMA.S_mo_78396.cochainD, htriv, e1, e2, e3, Fin.sum_univ_one]
  simp
  generalize h (fun _ => x 1) = a
  generalize h (fun _ => x 0 * x 1) = b
  revert a b; decide

theorem cc_cocycle : letI := trivAct; OMA.S_mo_78396.IsCocycle 2 cc := by
  letI := trivAct
  refine ⟨cc_lc, ?_⟩
  funext x
  have htriv : ∀ (g : G) (m : ZMod 2), g • m = m := fun _ _ => rfl
  simp [OMA.S_mo_78396.cochainD, OMA.S_mo_78396.merge, Fin.sum_univ_two, htriv, cc, chi_mul]
  generalize chi (x 0) = a
  generalize chi (x 1) = b
  generalize chi (x 2) = c
  revert a b c; decide

theorem lhs_fails : letI := trivAct;
    ¬ OMA.S_mo_78396.IsCoboundary (Γ := (Subgroup.zpowers sig).topologicalClosure) 2
      (fun x => cc (fun j => ((x j : (Subgroup.zpowers sig).topologicalClosure) : G))) := by
  letI := trivAct
  rintro ⟨h, -, hd⟩
  let s : (Subgroup.zpowers sig).topologicalClosure :=
    ⟨sig, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers sig)⟩
  have h1 := congrFun hd ![s, s]
  have h2 := congrFun hd ![1, 1]
  rw [d1_eval (fun _ _ => rfl)] at h1 h2
  have ss : s * s = 1 := Subtype.ext sig_sq
  have c1 : chi sig = 1 := by simp [chi, sig_I_ne]
  have c0 : chi 1 = 0 := by simp [chi]
  simp [ss, cc, c1, c0, s] at h1 h2
  generalize h (fun _ => s) = a at h1
  generalize h (fun _ => 1) = b at h1 h2
  revert a b; decide


open Classical in
noncomputable def sel (β β' : Kb) (g : G) : Kb := if chi g = 0 then β else β'

open Classical in
noncomputable def ee (β β' : Kb) (g : G) : ZMod 2 := if g β = sel β β' g then 0 else 1

theorem chi_eq_one {g : G} (h : ¬ chi g = 0) : chi g = 1 := by
  rcases zmod2_cases (chi g) with h1 | h1
  · exact absurd h1 h
  · exact h1

theorem g_beta (X Y β β' : Kb) (hX : ∀ g : G, g X = X) (hY : ∀ g : G, g Y = Y)
    (hβ : X + I * Y = β * β) (hβ' : X - I * Y = β' * β') (g : G) :
    g β = sel β β' g ∨ g β = -(sel β β' g) := by
  apply mul_self_eq_mul_self_iff.mp
  rw [← map_mul, ← hβ, map_add, map_mul, hX, hY, g_I g]
  unfold sel
  by_cases h : chi g = 0
  · rw [if_pos h, h, sgn_zero, one_mul, hβ]
  · rw [if_neg h, chi_eq_one h, sgn_one]
    linear_combination hβ'

theorem ee_spec (β β' : Kb) (g : G) (hb : g β = sel β β' g ∨ g β = -(sel β β' g)) :
    g β = sgn (ee β β' g) * sel β β' g := by
  unfold ee
  by_cases h : g β = sel β β' g
  · rw [if_pos h, sgn_zero, one_mul, h]
  · rw [if_neg h, sgn_one]
    rcases hb with h1 | h1
    · exact absurd h1 h
    · rw [h1]; ring

theorem sel_ne (β β' : Kb) (h0 : β ≠ 0) (h0' : β' ≠ 0) (g : G) : sel β β' g ≠ 0 := by
  unfold sel; split_ifs <;> assumption

theorem sel_mul_sel (β β' : Kb) (g : G) : sel β β' g * sel β' β g = β * β' := by
  unfold sel; split_ifs <;> ring

theorem sel_swap (β β' : Kb) (g h : G) (hh : chi h = 1) :
    sel β β' (g * h) = sel β' β g := by
  unfold sel
  rw [chi_mul, hh]
  rcases zmod2_cases (chi g) with h1 | h1
  · rw [h1]; simp
  · rw [h1, zmod2_one_add_one]; simp

theorem sel_same (β β' : Kb) (g h : G) (hh : chi h = 0) :
    sel β β' (g * h) = sel β β' g := by
  unfold sel
  rw [chi_mul, hh, add_zero]

theorem ee_mul (X Y β β' : Kb) (hX : ∀ g : G, g X = X) (hY : ∀ g : G, g Y = Y)
    (hβ : X + I * Y = β * β) (hβ' : X - I * Y = β' * β') (h0 : β ≠ 0) (h0' : β' ≠ 0)
    (g h : G) :
    ee β β' (g * h) = ee β β' h + (if chi h = 0 then ee β β' g else ee β' β g) := by
  have hY' : ∀ g : G, g (-Y) = -Y := fun g => by rw [map_neg, hY]
  have hb1 : X + I * -Y = β' * β' := by linear_combination hβ'
  have hb2 : X - I * -Y = β * β := by linear_combination hβ
  have sp : ∀ k : G, k β = sgn (ee β β' k) * sel β β' k :=
    fun k => ee_spec β β' k (g_beta X Y β β' hX hY hβ hβ' k)
  have sp' : ∀ k : G, k β' = sgn (ee β' β k) * sel β' β k :=
    fun k => ee_spec β' β k (g_beta X (-Y) β' β hX hY' hb1 hb2 k)
  have A : (g * h) β = sgn (ee β β' h) * g (sel β β' h) := by
    rw [AlgEquiv.mul_apply, sp h, map_sgn]
  rw [sp (g * h)] at A
  by_cases hh : chi h = 0
  · rw [if_pos hh]
    have s1 : sel β β' h = β := by unfold sel; rw [if_pos hh]
    rw [s1, sp g, sel_same β β' g h hh, ← mul_assoc, ← sgn_add] at A
    exact sgn_inj (sel_ne β β' h0 h0' g) A
  · rw [if_neg hh]
    have h1 := chi_eq_one hh
    have s1 : sel β β' h = β' := by unfold sel; rw [if_neg hh]
    rw [s1, sp' g, sel_swap β β' g h h1, ← mul_assoc, ← sgn_add] at A
    exact sgn_inj (sel_ne β' β h0' h0 g) A

theorem fix_gamma (X Y β β' : Kb) (hX : ∀ g : G, g X = X) (hY : ∀ g : G, g Y = Y)
    (hβ : X + I * Y = β * β) (hβ' : X - I * Y = β' * β') (h0 : β ≠ 0) (h0' : β' ≠ 0)
    (g : G) (hg : g (I * β * β') = I * β * β') :
    chi g + ee β β' g + ee β' β g = 0 := by
  have hY' : ∀ g : G, g (-Y) = -Y := fun g => by rw [map_neg, hY]
  have hb1 : X + I * -Y = β' * β' := by linear_combination hβ'
  have hb2 : X - I * -Y = β * β := by linear_combination hβ
  have sp := ee_spec β β' g (g_beta X Y β β' hX hY hβ hβ' g)
  have sp' := ee_spec β' β g (g_beta X (-Y) β' β hX hY' hb1 hb2 g)
  have hne : I * β * β' ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero h0) h0'
  have A : g (I * β * β') = sgn (chi g + ee β β' g + ee β' β g) * (I * β * β') := by
    rw [map_mul, map_mul, g_I g, sp, sp', sgn_add, sgn_add]
    have := sel_mul_sel β β' g
    linear_combination (sgn (chi g) * sgn (ee β β' g) * sgn (ee β' β g) * I) * this
  rw [hg] at A
  have B : sgn 0 * (I * β * β') = sgn (chi g + ee β β' g + ee β' β g) * (I * β * β') := by
    rw [sgn_zero, one_mul]; exact A
  exact (sgn_inj hne B).symm

theorem ee_lc (β β' : Kb) : IsLocallyConstant (ee β β') := by
  refine lc_of_sub (ee β β') (MulAction.stabilizer G β ⊓ MulAction.stabilizer G I)
    (by rw [Subgroup.coe_inf]; exact (stab_open β).inter (stab_open I)) ?_
  intro g u hu
  rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hu
  have hu1 : u β = β := hu.1
  have hu2 : u I = I := hu.2
  have c0 : chi u = 0 := by unfold chi; rw [if_pos hu2]
  have e1 : (g * u) β = g β := by rw [AlgEquiv.mul_apply, hu1]
  unfold ee
  rw [e1, sel_same β β' g u c0]

theorem cob_of_fix (X Y β β' : Kb) (hX : ∀ g : G, g X = X) (hY : ∀ g : G, g Y = Y)
    (hβ : X + I * Y = β * β) (hβ' : X - I * Y = β' * β') (h0 : β ≠ 0) (h0' : β' ≠ 0)
    (H : Subgroup G) (hH : ∀ g ∈ H, g (I * β * β') = I * β * β') :
    letI := trivAct;
    OMA.S_mo_78396.IsCoboundary (Γ := H) 2 (fun x => cc (fun j => ((x j : H) : G))) := by
  letI := trivAct
  refine ⟨fun x => ee β β' ((x 0 : H) : G),
    (ee_lc β β').comp_continuous (by fun_prop), ?_⟩
  funext x
  rw [d1_eval (fun _ _ => rfl)]
  have m := ee_mul X Y β β' hX hY hβ hβ' h0 h0' (x 0) (x 1)
  have k := fix_gamma X Y β β' hX hY hβ hβ' h0 h0' (x 0) (hH _ (x 0).2)
  simp only [cc, Subgroup.coe_mul]
  rw [m]
  rcases zmod2_cases (chi (x 1)) with h1 | h1
  · rw [if_pos h1, h1, mul_zero]
    generalize ee β β' (x 1) = a
    generalize ee β β' (x 0) = b
    revert a b; decide
  · have h1' : ¬ chi (x 1) = 0 := by rw [h1]; decide
    rw [if_neg h1', h1]
    generalize ee β β' (x 1) = a at k ⊢
    generalize ee β β' (x 0) = b at k ⊢
    generalize ee β' β (x 0) = c at k ⊢
    generalize chi (x 0) = d at k ⊢
    revert a b c d; decide


theorem fix_alg (g : G) (z : 𝓞 ℚ) : g (algebraMap (𝓞 ℚ) Kb z) = algebraMap (𝓞 ℚ) Kb z := by
  have h : ((g.toRingEquiv.toRingHom.comp (algebraMap (𝓞 ℚ) Kb)).comp
      Rat.ringOfIntegersEquiv.symm.toRingHom) =
      (algebraMap (𝓞 ℚ) Kb).comp Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
  have h2 := RingHom.congr_fun h (Rat.ringOfIntegersEquiv z)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] at h2
  exact h2

theorem exists_xy (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ∃ x y : 𝓞 ℚ, x ^ 2 + y ^ 2 + 1 ∈ p.asIdeal := by
  letI : Field (𝓞 ℚ ⧸ p.asIdeal) := Ideal.Quotient.field _
  have hc : ringChar (𝓞 ℚ ⧸ p.asIdeal) ≠ 0 := by
    intro h0
    haveI : CharP (𝓞 ℚ ⧸ p.asIdeal) 0 := h0 ▸ ringChar.charP _
    haveI : CharZero (𝓞 ℚ ⧸ p.asIdeal) := CharP.charP_to_charZero _
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
    have e : a = ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) := by
      apply Rat.ringOfIntegersEquiv.injective; simp
    have hz : Ideal.Quotient.mk p.asIdeal a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [e, map_intCast, Int.cast_eq_zero] at hz
    apply ha0; rw [e, hz, Int.cast_zero]
  haveI : NeZero (ringChar (𝓞 ℚ ⧸ p.asIdeal)) := ⟨hc⟩
  obtain ⟨a, b, hab⟩ := CharP.sq_add_sq (𝓞 ℚ ⧸ p.asIdeal) (ringChar (𝓞 ℚ ⧸ p.asIdeal)) (-1)
  refine ⟨(a : 𝓞 ℚ), (b : 𝓞 ℚ), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_add, map_pow, map_pow, map_natCast,
    map_natCast, hab, map_one]
  simp

noncomputable abbrev RR := integralClosure (𝓞 ℚ) Kb

theorem local_cob (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (h2 : (2 : 𝓞 ℚ) ∉ p.asIdeal)
    (P : Ideal RR) (hP : P.IsPrime)
    (hc : P.comap (algebraMap (𝓞 ℚ) RR) = p.asIdeal) :
    letI := trivAct;
    OMA.S_mo_78396.IsCoboundary
      (Γ := MulAction.stabilizer G ((fun x : RR => (x : Kb)) '' (P : Set RR))) 2
      (fun x => cc (fun j =>
        ((x j : MulAction.stabilizer G ((fun x : RR => (x : Kb)) '' (P : Set RR))) : G))) := by
  obtain ⟨x, y, hxy⟩ := exists_xy p
  set X := algebraMap (𝓞 ℚ) Kb x with hXdef
  set Y := algebraMap (𝓞 ℚ) Kb y with hYdef
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_eq_mul_self (X + I * Y)
  obtain ⟨β', hβ'⟩ := IsAlgClosed.exists_eq_mul_self (X - I * Y)
  have iI : IsIntegral (𝓞 ℚ) I :=
    IsIntegral.of_pow two_pos (by rw [pow_two, I_mul_I]; exact isIntegral_one.neg)
  have iX : IsIntegral (𝓞 ℚ) X := isIntegral_algebraMap
  have iY : IsIntegral (𝓞 ℚ) Y := isIntegral_algebraMap
  have iβ : IsIntegral (𝓞 ℚ) β :=
    IsIntegral.of_pow two_pos (by rw [pow_two, ← hβ]; exact iX.add (iI.mul iY))
  have iβ' : IsIntegral (𝓞 ℚ) β' :=
    IsIntegral.of_pow two_pos (by rw [pow_two, ← hβ']; exact iX.sub (iI.mul iY))
  have iγ : IsIntegral (𝓞 ℚ) (I * β * β') := (iI.mul iβ).mul iβ'
  let γR : RR := ⟨I * β * β', iγ⟩
  have coeA : ∀ r : 𝓞 ℚ, ((algebraMap (𝓞 ℚ) RR r : RR) : Kb) = algebraMap (𝓞 ℚ) Kb r :=
    fun r => rfl
  have gsq : (I * β * β') * (I * β * β') = -(X ^ 2 + Y ^ 2) := by
    linear_combination (-(I * I) * (β' * β')) * hβ + (-(I * I) * (X + I * Y)) * hβ' +
      (X ^ 2 - Y ^ 2 * (I * I - 1)) * I_mul_I
  have hmem : algebraMap (𝓞 ℚ) RR (x ^ 2 + y ^ 2 + 1) ∈ P := by
    rw [← Ideal.mem_comap, hc]; exact hxy
  have key : (γR - 1) * (γR + 1) = -(algebraMap (𝓞 ℚ) RR (x ^ 2 + y ^ 2 + 1)) := by
    apply Subtype.ext
    change (I * β * β' - 1) * (I * β * β' + 1) = -(algebraMap (𝓞 ℚ) Kb (x ^ 2 + y ^ 2 + 1))
    rw [map_add, map_add, map_pow, map_pow, map_one, ← hXdef, ← hYdef]
    linear_combination gsq
  have hor : γR - 1 ∈ P ∨ γR + 1 ∈ P := hP.mem_or_mem (by rw [key]; exact P.neg_mem hmem)
  have hγ0 : I * β * β' ≠ 0 := by
    intro h0
    have hz : γR = 0 := Subtype.ext h0
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    rcases hor with hm | hm
    · rw [hz, zero_sub] at hm; exact (P.neg_mem_iff).mp hm
    · rw [hz, zero_add] at hm; exact hm
  have h0 : β ≠ 0 := by intro h; apply hγ0; rw [h]; ring
  have h0' : β' ≠ 0 := by intro h; apply hγ0; rw [h]; ring
  refine cob_of_fix X Y β β' (fun g => fix_alg g x) (fun g => fix_alg g y) hβ hβ'
    h0 h0' _ ?_
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  have img : ∀ r ∈ P, ∃ r' ∈ P, (r' : Kb) = g (r : Kb) := by
    intro r hr
    have hm : g • (r : Kb) ∈ g • ((fun x : RR => (x : Kb)) '' (P : Set RR)) :=
      Set.smul_mem_smul_set ⟨r, hr, rfl⟩
    rw [hg] at hm
    obtain ⟨r', hr', e⟩ := hm
    exact ⟨r', hr', e⟩
  have sq : g (I * β * β') = I * β * β' ∨ g (I * β * β') = -(I * β * β') := by
    apply mul_self_eq_mul_self_iff.mp
    rw [← map_mul, gsq, map_neg, map_add, map_pow, map_pow, fix_alg g x, fix_alg g y]
  rcases sq with h | h
  · exact h
  exfalso
  apply h2
  rcases hor with hm | hm
  · obtain ⟨r', hr', e⟩ := img _ hm
    have hs : (γR - 1) + r' = algebraMap (𝓞 ℚ) RR (-2) := by
      apply Subtype.ext
      change (I * β * β' - 1) + (r' : Kb) = algebraMap (𝓞 ℚ) Kb (-2)
      rw [e]
      change (I * β * β' - 1) + g (I * β * β' - 1) = algebraMap (𝓞 ℚ) Kb (-2)
      rw [map_sub, h, map_one, map_neg, map_ofNat]
      ring
    have hm2 : algebraMap (𝓞 ℚ) RR (-2) ∈ P := hs ▸ P.add_mem hm hr'
    rw [← Ideal.mem_comap, hc] at hm2
    simpa using p.asIdeal.neg_mem hm2
  · obtain ⟨r', hr', e⟩ := img _ hm
    have hs : (γR + 1) + r' = algebraMap (𝓞 ℚ) RR 2 := by
      apply Subtype.ext
      change (I * β * β' + 1) + (r' : Kb) = algebraMap (𝓞 ℚ) Kb 2
      rw [e]
      change (I * β * β' + 1) + g (I * β * β' + 1) = algebraMap (𝓞 ℚ) Kb 2
      rw [map_add, h, map_one, map_ofNat]
      ring
    have hm2 : algebraMap (𝓞 ℚ) RR 2 ∈ P := hs ▸ P.add_mem hm hr'
    rw [← Ideal.mem_comap, hc] at hm2
    exact hm2

theorem two_ne : (2 : 𝓞 ℚ) ≠ 0 := by
  intro h
  have := congrArg (algebraMap (𝓞 ℚ) ℚ) h
  norm_num at this

end D78396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78396.main) := by
  intro hmain
  letI := D78396.trivAct
  have hopen : ∀ m : ZMod 2,
      IsOpen ((MulAction.stabilizer D78396.G m : Subgroup D78396.G) : Set D78396.G) := by
    intro m
    have : ((MulAction.stabilizer D78396.G m : Subgroup D78396.G) : Set D78396.G) = Set.univ :=
      Set.eq_univ_of_forall (fun g => MulAction.mem_stabilizer_iff.mpr rfl)
    rw [this]; exact isOpen_univ
  have key := @hmain ℚ _ _ (ZMod 2) _ D78396.trivAct hopen 2 D78396.cc D78396.cc_cocycle
  apply D78396.lhs_fails
  refine key.mpr ?_ D78396.sig
  rw [Filter.eventually_cofinite]
  refine (Ideal.finite_factors (I := Ideal.span {(2 : NumberField.RingOfIntegers ℚ)}) ?_).subset ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact D78396.two_ne
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    by_contra h2
    apply hp
    intro P hP hc
    exact D78396.local_cob p h2 P hP hc

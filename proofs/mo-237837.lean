import OMAStatements.S_mo_237837

-- Credit: @pankajarm

open OMA.S_mo_237837
open scoped unitInterval ENNReal BigOperators

namespace OMA.P_mo_237837

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable abbrev P := {x : H // x ≠ 0}

theorem exponent_pos : 0 < (2 : ℝ≥0∞).toReal := by simp

noncomputable def shiftSeq (x : H) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

theorem shiftSummable (x : H) :
    Summable (fun n => ‖shiftSeq x n‖ ^ (2 : ℝ≥0∞).toReal) := by
  apply (summable_nat_add_iff 1).mp
  exact (lp.memℓp x).summable exponent_pos

noncomputable def shift (x : H) : H := ⟨shiftSeq x, memℓp_gen (shiftSummable x)⟩

@[simp] theorem shift_zero_coord (x : H) : shift x 0 = 0 := rfl

@[simp] theorem shift_succ_coord (x : H) (n : ℕ) : shift x (n + 1) = x n := rfl

theorem shift_norm (x : H) : ‖shift x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow exponent_pos, lp.norm_eq_tsum_rpow exponent_pos x]
  congr 1
  calc
    (∑' n, ‖shift x n‖ ^ (2 : ℝ≥0∞).toReal) =
        ‖shift x 0‖ ^ (2 : ℝ≥0∞).toReal + ∑' n, ‖shift x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal :=
      (shiftSummable x).tsum_eq_zero_add
    _ = _ := by simp [Real.zero_rpow exponent_pos.ne']

noncomputable def shiftLinear : H →ₗ[ℝ] H where
  toFun := shift
  map_add' x y := lp.ext (funext fun n => by cases n <;> simp)
  map_smul' t x := lp.ext (funext fun n => by cases n <;> simp)

theorem shift_continuous : Continuous shift := by
  let f := shiftLinear.mkContinuous 1 (fun x => by
    change ‖shift x‖ ≤ 1 * ‖x‖
    rw [shift_norm, one_mul])
  exact f.continuous

theorem shift_ne_zero {x : H} (hx : x ≠ 0) : shift x ≠ 0 := by
  intro hs
  exact hx (norm_eq_zero.mp (by rw [← shift_norm, hs, norm_zero]))

theorem first_ne_zero (x : P) (t : ℝ) : (1 - t) • x.val + t • shift x.val ≠ 0 := by
  intro h
  by_cases ht : 1 - t = 0
  · have ht' : t = 1 := by linarith
    exact shift_ne_zero x.prop (by simpa [ht'] using h)
  · apply x.prop
    apply lp.ext
    funext n
    induction n with
    | zero =>
      have he := congrArg (fun y : H => y 0) h
      change (1 - t) • x.val 0 + t • shift x.val 0 = 0 at he
      have hz : (1 - t) • x.val 0 = 0 := by simpa only [shift_zero_coord, smul_zero, add_zero] using he
      exact (smul_eq_zero.mp hz).resolve_left ht
    | succ n ih =>
      have he := congrArg (fun y : H => y (n + 1)) h
      change x.val n = 0 at ih
      change (1 - t) • x.val (n + 1) + t • shift x.val (n + 1) = 0 at he
      have hz : (1 - t) • x.val (n + 1) = 0 := by
        simpa only [shift_succ_coord, ih, smul_zero, add_zero] using he
      exact (smul_eq_zero.mp hz).resolve_left ht

noncomputable def basisZero : H := lp.single 2 0 (1 : ℂ)

@[simp] theorem basis_zero_coord : basisZero 0 = 1 := lp.single_apply_self _ _ _

theorem basis_ne_zero : basisZero ≠ 0 := by
  intro h
  have he := congrArg (fun y : H => y 0) h
  simpa using he

theorem second_ne_zero (x : P) (t : ℝ) :
    (1 - t) • shift x.val + t • basisZero ≠ 0 := by
  intro h
  by_cases ht : t = 0
  · exact shift_ne_zero x.prop (by simpa [ht] using h)
  · have he := congrArg (fun y : H => y 0) h
    change (1 - t) • shift x.val 0 + t • basisZero 0 = 0 at he
    have hz : t • (1 : ℂ) = 0 := by
      simpa only [shift_zero_coord, basis_zero_coord, smul_zero, zero_add] using he
    exact (smul_eq_zero.mp hz).elim ht one_ne_zero

noncomputable def shiftMap : C(P, P) where
  toFun x := ⟨shift x.val, shift_ne_zero x.prop⟩
  continuous_toFun := (shift_continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def firstHom : (ContinuousMap.id P).Homotopy shiftMap where
  toFun z := ⟨(1 - (z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • shift z.2.val,
    first_ne_zero z.2 z.1⟩
  continuous_toFun := by
    have ht : Continuous (fun z : I × P => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × P => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (((continuous_const.sub ht).smul hx).add
      (ht.smul (shift_continuous.comp hx))).subtype_mk _
  map_zero_left x := Subtype.ext (by change (1 - (0 : ℝ)) • x.val + (0 : ℝ) • shift x.val = _; simp)
  map_one_left x := Subtype.ext (by change (1 - (1 : ℝ)) • x.val + (1 : ℝ) • shift x.val = _; simp [shiftMap])

noncomputable def secondHom : shiftMap.Homotopy (ContinuousMap.const P ⟨basisZero, basis_ne_zero⟩) where
  toFun z := ⟨(1 - (z.1 : ℝ)) • shift z.2.val + (z.1 : ℝ) • basisZero,
    second_ne_zero z.2 z.1⟩
  continuous_toFun := by
    have ht : Continuous (fun z : I × P => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × P => shift z.2.val) :=
      shift_continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_const.sub ht).smul hx).add
      (ht.smul continuous_const)).subtype_mk _
  map_zero_left x := Subtype.ext (by change (1 - (0 : ℝ)) • shift x.val + (0 : ℝ) • basisZero = _; simp [shiftMap])
  map_one_left x := Subtype.ext (by change (1 - (1 : ℝ)) • shift x.val + (1 : ℝ) • basisZero = _; simp)

end OMA.P_mo_237837

open OMA.P_mo_237837

theorem OMA.solution : type_of% @OMA.S_mo_237837.main := by
  exact (contractible_iff_id_nullhomotopic P).mpr
    ⟨⟨basisZero, basis_ne_zero⟩,
      ContinuousMap.Homotopic.trans ⟨firstHom⟩ ⟨secondHom⟩⟩

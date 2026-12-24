import OMAStatements.S_mo_408047

open OMA.S_mo_408047
open Matrix

namespace OMA.P_mo_408047

lemma normal_norm (x : ℚ_[3]ˣ) :
    ‖(x : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(x : ℚ_[3]).valuation)‖ = 1 := by
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation x.ne_zero,
    show ‖(3 : ℚ_[3]) ^ (-(x : ℚ_[3]).valuation)‖ =
      (3 : ℝ) ^ (x : ℚ_[3]).valuation by
        simpa using Padic.norm_p_zpow (p := 3) (-(x : ℚ_[3]).valuation)]
  simp only [Nat.cast_ofNat]
  rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  simp

noncomputable def normalUnit : ℚ_[3]ˣ →* ℤ_[3]ˣ where
  toFun x := PadicInt.mkUnits (normal_norm x)
  map_one' := by
    apply Units.ext
    apply Subtype.ext
    change (1 : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(1 : ℚ_[3]).valuation) = 1
    simp
  map_mul' x y := by
    apply Units.ext
    apply Subtype.ext
    change ((x : ℚ_[3]) * y) * (3 : ℚ_[3]) ^ (-((x : ℚ_[3]) * y).valuation) =
      ((x : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(x : ℚ_[3]).valuation)) *
        ((y : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(y : ℚ_[3]).valuation))
    rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add,
      zpow_add₀ (by norm_num : (3 : ℚ_[3]) ≠ 0)]
    ring

noncomputable def res : ℚ_[3]ˣ →* (ZMod 3)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp normalUnit

lemma res_loc : IsLocallyConstant res := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y : ℚ_[3]ˣ => (y : ℚ_[3])) ⁻¹' Metric.ball (x : ℚ_[3]) ‖(x : ℚ_[3])‖,
    Metric.isOpen_ball.preimage Units.continuous_val, ?_, ?_⟩
  · exact Metric.mem_ball_self (norm_pos_iff.mpr x.ne_zero)
  intro y hy
  have h : ‖(y : ℚ_[3]) - x‖ < ‖(x : ℚ_[3])‖ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hv : (y : ℚ_[3]).valuation = (x : ℚ_[3]).valuation := by
    have he := Padic.norm_eq_of_norm_sub_lt_right h
    rw [Padic.norm_eq_zpow_neg_valuation y.ne_zero, Padic.norm_eq_zpow_neg_valuation x.ne_zero] at he
    exact neg_injective ((zpow_right_inj₀ (by norm_num : 0 < (3 : ℝ))
      (by norm_num : (3 : ℝ) ≠ 1)).mp he)
  have hd : ‖((normalUnit y : ℤ_[3]ˣ) : ℤ_[3]) - ((normalUnit x : ℤ_[3]ˣ) : ℤ_[3])‖ < 1 := by
    change ‖(y : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(y : ℚ_[3]).valuation) -
      (x : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(x : ℚ_[3]).valuation)‖ < 1
    rw [hv, ← sub_mul, norm_mul, ← normal_norm x, norm_mul]
    exact mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (zpow_ne_zero _ (by norm_num)))
  apply Units.ext
  change PadicInt.toZMod (normalUnit y : ℤ_[3]) =
    PadicInt.toZMod (normalUnit x : ℤ_[3])
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
  exact hd

noncomputable def signHom : (ZMod 3)ˣ →* ℂˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h : ∀ z : (ZMod 3)ˣ, z = 1 ∨ z = -1 := by decide
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
      simp [show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]

noncomputable def a : Character ℚ_[3] :=
  ⟨signHom.comp res, res_loc.comp signHom⟩

lemma a_neg : ((a.val (-1) : ℂˣ) : ℂ) = -1 := by
  have hn : normalUnit (-1) = -1 := by
    apply Units.ext
    apply Subtype.ext
    change (-1 : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(-1 : ℚ_[3]).valuation) = -1
    have hv : (-1 : ℚ_[3]).valuation = 0 := by
      have h := Padic.norm_eq_zpow_neg_valuation (x := (-1 : ℚ_[3])) (by norm_num)
      simp only [norm_neg, norm_one, Nat.cast_ofNat] at h
      exact neg_eq_zero.mp ((zpow_right_inj₀ (by norm_num : 0 < (3 : ℝ))
        (by norm_num : (3 : ℝ) ≠ 1)).mp (by simpa only [zpow_zero] using h.symm))
    rw [hv]
    simp
  have hr : res (-1) = -1 := by
    apply Units.ext
    change PadicInt.toZMod (normalUnit (-1) : ℤ_[3]) = -1
    rw [hn]
    simp
  change ((signHom (res (-1)) : ℂˣ) : ℂ) = -1
  rw [hr]
  simp [signHom, show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]

universe u

noncomputable instance liftNormed : NontriviallyNormedField (ULift.{u} ℚ_[3]) where
  toNorm := inferInstance
  toField := inferInstance
  toMetricSpace := inferInstance
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul x y := norm_mul x.down y.down
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[3])
    exact ⟨ULift.up x, hx⟩

instance liftUltra : IsUltrametricDist (ULift.{u} ℚ_[3]) :=
  ⟨fun x y z => dist_triangle_max x.down y.down z.down⟩

instance liftCompact : LocallyCompactSpace (ULift.{u} ℚ_[3]) :=
  Homeomorph.ulift.locallyCompactSpace_iff.mpr inferInstance

instance liftCharZero : CharZero (ULift.{u} ℚ_[3]) where
  cast_injective := fun _ _ h => Nat.cast_injective (R := ℚ_[3]) (congrArg ULift.down h)

noncomputable def aa : Character (ULift.{u} ℚ_[3]) :=
  ⟨a.val.comp (Units.map ULift.ringEquiv.toMonoidHom),
    a.property.comp_continuous (Continuous.units_map
      (ULift.ringEquiv.toMonoidHom : ULift.{u} ℚ_[3] →* ℚ_[3])
      (by exact Homeomorph.ulift.continuous))⟩

lemma aa_neg : ((aa.{u}.val (-1) : ℂˣ) : ℂ) = -1 := by
  have h : Units.map (ULift.ringEquiv.toMonoidHom :
      ULift.{u} ℚ_[3] →* ℚ_[3]) (-1) = -1 := by
    apply Units.ext
    rfl
  change ((a.val (Units.map ULift.ringEquiv.toMonoidHom (-1 : (ULift.{u} ℚ_[3])ˣ)) : ℂˣ) : ℂ) = -1
  rw [h, a_neg]

noncomputable def b (F : Type*) [Field F] [TopologicalSpace F] : Character F :=
  ⟨1, IsLocallyConstant.const 1⟩

noncomputable def c (F : Type*) [Field F] : borel F 3 :=
  ⟨⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩, Matrix.blockTriangular_one.neg⟩

lemma c_entry (F : Type*) [Field F] (i : Fin 3) : torusEntry (c F) i = -1 := by
  apply Units.ext
  change (-1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) (Sum.inl i) (Sum.inl i) = -1
  simp

lemma c_haar (F : Type*) [NontriviallyNormedField F] [LocallyCompactSpace F] :
    haarAbs (-1 : Fˣ) = 1 := by
  have h := (MeasureTheory.distribHaarChar F).map_mul (-1 : Fˣ) (-1)
  simp at h
  have hn : 0 ≤ haarAbs (-1 : Fˣ) := NNReal.coe_nonneg _
  have hs : haarAbs (-1 : Fˣ) * haarAbs (-1 : Fˣ) = 1 := by
    unfold haarAbs
    exact_mod_cast h.symm
  nlinarith

lemma c_act {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
    (χ : Fin 3 → Character F) (f : inducedSpace χ) :
    principalSeries χ (c F).val f = inducingFactor χ (c F) • f := by
  apply Subtype.ext
  funext x
  change f.val (x * (c F).val) = inducingFactor χ (c F) * f.val x
  have h : x * (c F).val = (c F).val * x := by
    apply Subtype.ext
    change x.val * (-1) = (-1) * x.val
    simp
  rw [h]
  exact f.property.1 (c F) x

end OMA.P_mo_408047

open OMA.P_mo_408047

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408047.main) := by
  intro h
  let F := ULift.{_} ℚ_[3]
  let χ : Fin 3 → Character F := ![aa,aa,b F]
  let χ' : Fin 3 → Character F := ![aa,b F,b F]
  have hs : characterSet χ = characterSet χ' := by
    ext t
    simp [characterSet, χ, χ', Fin.exists_fin_succ]
  obtain ⟨T, hT⟩ := (h (F := F) 3 χ χ').2 hs
  have hχ : inducingFactor χ (c F) = 1 := by
    simp [inducingFactor, c_entry, c_haar, Fin.prod_univ_succ, χ, b, F, aa_neg]
  have hχ' : inducingFactor χ' (c F) = -1 := by
    simp [inducingFactor, c_entry, c_haar, Fin.prod_univ_succ, χ', b, F, aa_neg]
  apply hT
  apply DFunLike.ext
  intro f
  have hh := Representation.IntertwiningMap.isIntertwining (principalSeries χ) (principalSeries χ') T (c F).val f
  rw [c_act, c_act, hχ, hχ', one_smul] at hh
  change T f = 0
  apply Subtype.ext
  funext x
  have hx := congrArg (fun v : inducedSpace χ' => v.val x) hh
  change (T f).val x = (-1 : ℂ) * (T f).val x at hx
  change (T f).val x = 0
  linear_combination (1 / 2 : ℂ) * hx

import OMAStatements.S_mo_111881
import Mathlib

namespace OMA.SubringProof

open OMA.S_mo_111881 MvPowerSeries
private abbrev S (n : ℕ) := MvPowerSeries (Fin n) ℚ

/-- Translate the first coordinate by a monomial in a different coordinate. -/
private noncomputable def vars {n : ℕ} (j : Fin n) (d : ℕ) (r : ℚ) : Fin (n+1) → S (n+1) :=
  Fin.cases (X 0 + C r * X j.succ ^ (d+1)) (fun k => X k.succ)

private lemma valid {n : ℕ} (j : Fin n) (d : ℕ) (r : ℚ) : HasSubst (vars j d r) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  cases i using Fin.cases <;> simp [vars]

private lemma shift_X {n : ℕ} (j : Fin n) (d : ℕ) (r : ℚ) (i : Fin (n+1)) :
    subst (vars j d r) (X i : S (n+1)) = vars j d r i := subst_X (valid ..) _

private lemma shift_cancel {n : ℕ} (j : Fin n) (d : ℕ) (r : ℚ) (a : S (n+1)) :
    subst (vars j d (-r)) (subst (vars j d r) a) = a := by
  rw [subst_comp_subst_apply (valid ..) (valid ..)]
  have he : (fun i => subst (vars j d (-r)) (vars j d r i)) = X := by
    funext i
    cases i using Fin.cases with
    | zero =>
      simp [vars, subst_add (valid ..), subst_mul (valid ..), subst_pow (valid ..),
        subst_C, subst_X (valid ..)]
    | succ i => simp [vars, subst_X (valid ..)]
  rw [he, subst_self, id_eq]

private noncomputable def shear {n : ℕ} (j : Fin n) (d : ℕ) (r : ℚ) :
    S (n+1) ≃ₐ[ℚ] S (n+1) :=
  AlgEquiv.ofAlgHom (substAlgHom (valid j d r)) (substAlgHom (valid j d (-r)))
    (by ext1 a; simpa using shift_cancel j d (-r) a)
    (by ext1 a; simpa using shift_cancel j d r a)

private lemma ambientEquiv : Nonempty (Ambient ≃+* CoordinateSeries) := by
  let e := (shear (1 : Fin 2) 1 1).trans (finSuccEquiv ℚ 2)
  let h := PowerSeries.constantCoeff.comp e.toRingEquiv.toRingHom
  have hg : e (X (0 : Fin 3) - X (2 : Fin 3) ^ 2) = PowerSeries.X := by
    change finSuccEquiv ℚ 2 (substAlgHom (R := ℚ) (valid (1 : Fin 2) 1 1) (X 0 - X 2 ^ 2 : S 3)) = _
    rw [substAlgHom_apply]
    rw [subst_sub (valid ..), subst_pow (valid ..), shift_X, shift_X]
    change finSuccEquiv ℚ 2 ((X 0 + C 1 * X 2 ^ 2) - X 2 ^ 2) = _
    simp
  have hk : relationIdeal = RingHom.ker h := by
    ext1 p
    rw [relationIdeal, Ideal.mem_span_singleton, RingHom.mem_ker, ← map_dvd_iff e, hg,
      PowerSeries.X_dvd_iff]
    rfl
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective
    (PowerSeries.constantCoeff_surj.comp e.surjective))⟩

/-- Specialize the three variables subject to the defining relation. -/
private lemma quotientSpecialize {n : ℕ} (y z : S n)
    (hy : constantCoeff y = 0) (hz : constantCoeff z = 0) :
    ∃ h : Ambient →+* S n,
      (∀ a, h (coordinates a) = subst ![z^2, y] a) ∧
      h ((Ideal.Quotient.mk relationIdeal) (X (2 : Fin 3))) = z := by
  let t : Fin 3 → S n := ![z^2,y,z]
  have ht : HasSubst t := hasSubst_of_constantCoeff_zero (by
    intro i; fin_cases i <;> simp [t, hy, hz])
  let g := (substAlgHom (R := ℚ) ht).toRingHom
  have hg : relationIdeal ≤ RingHom.ker g := by
    rw [relationIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change g (X 0 - X 2 ^ 2) = 0
    rw [map_sub, map_pow]
    simp [g, subst_X ht, t]
  let h := Ideal.Quotient.lift relationIdeal g (fun a ha => hg ha)
  refine ⟨h, ?_, ?_⟩
  · intro a
    change substAlgHom (R := ℚ) ht (rename (Fin.castLE (by decide : 2 ≤ 3)) a) = _
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) ht]
    congr 1
    funext i
    fin_cases i <;> simp [subst_X ht, t]
  · change substAlgHom (R := ℚ) ht (X (2 : Fin 3)) = z
    rw [substAlgHom_X]; rfl

private lemma coordinates_injective : Function.Injective coordinates := by
  obtain ⟨h, hh, _⟩ := quotientSpecialize ((X (1 : Fin 2) : S 2)^2) (X 0) (by simp) (by simp)
  have he (a : S 2) : h (coordinates a) = expand 2 (by decide) a := by
    rw [hh]
    rw [expand, substAlgHom_apply]
    congr 1; funext i; fin_cases i <;> rfl
  intro a b hab
  have h' := congrArg h hab
  rw [he, he] at h'
  ext1 m
  rw [← coeff_expand_smul 2 (by decide) a m, h', coeff_expand_smul]

private lemma no_extension (N : ℕ) :
    ¬ ∃ β : Ambient ≃+* Ambient, ∀ a, β (coordinates a) =
      coordinates (shear (0 : Fin 1) (2*N) 1 a) := by
  rintro ⟨β, hβ⟩
  let q := Ideal.Quotient.mk relationIdeal
  have hrel : coordinates (X 0) = q (X 2) ^ 2 := by
    change q (rename (Fin.castLE (by decide : 2 ≤ 3)) (X 0)) = _
    rw [rename_X, ← map_pow]
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨h, hh, _⟩ := quotientSpecialize (X (0 : Fin 1) : S 1) 0 (by simp) (by simp)
  have hx := congrArg h (hβ (X 0))
  rw [hrel, map_pow, map_pow, hh] at hx
  have hs : shear (0 : Fin 1) (2*N) 1 (X 0) = X 0 + X 1 ^ (2*N+1) := by
    change substAlgHom (R := ℚ) (valid ..) (X 0) = _
    rw [substAlgHom_X]; simp [vars]
  have hv : HasSubst (![0^2, X 0] : Fin 2 → S 1) :=
    hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp)
  rw [hs, subst_add hv, subst_pow hv, subst_X hv, subst_X hv] at hx
  have hpow : (h (β (q (X 2))))^2 = (X 0 : S 1)^(2*N+1) := by simpa using hx
  have he := congrArg (finSuccEquiv ℚ 0) hpow
  rw [map_pow, map_pow, finSuccEquiv_X_zero] at he
  have ho := congrArg PowerSeries.order he
  rw [PowerSeries.order_pow, PowerSeries.order_X_pow] at ho
  generalize (finSuccEquiv ℚ 0 (h (β (q (X 2))))).order = k at ho
  cases k using ENat.recTopCoe with
  | top =>
    rw [two_nsmul, top_add] at ho
    exact ENat.top_ne_natCast _ ho
  | coe k =>
    rw [two_nsmul, ← Nat.cast_add] at ho
    exact (by omega : k+k ≠ 2*N+1) (ENat.natCast_inj.mp ho)

/-- Split off the terms of degree zero in a distinguished variable. -/
private lemma splitFirst (F : S 3) : ∃ (b : S 2) (c : S 3),
    F = rename (Fin.succEmb 2) b + X 0 * c := by
  let e := finSuccEquiv ℚ 2
  let b := PowerSeries.constantCoeff (e F)
  have h0 : PowerSeries.constantCoeff (e (rename (Fin.succEmb 2) b)) = b := by
    ext1 m
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv]
    have hm : m.cons 0 = Finsupp.embDomain (Fin.succEmb 2) m := by
      ext i
      cases i using Fin.cases with
      | zero => rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range]; simp
      | succ i =>
        change m.cons 0 i.succ = Finsupp.embDomain _ m ((Fin.succEmb 2) i)
        rw [Finsupp.cons_succ, Finsupp.embDomain_apply_self]
    rw [hm, coeff_embDomain_rename]
  have hd : X 0 ∣ F - rename (Fin.succEmb 2) b := by
    rw [← map_dvd_iff e, map_sub]
    have he0 : e (X 0) = PowerSeries.X := finSuccEquiv_X_zero
    rw [he0, PowerSeries.X_dvd_iff, map_sub, h0, sub_self]
  obtain ⟨c, hc⟩ := hd
  exact ⟨b, c, by rw [← hc]; ring⟩

private noncomputable def insertVar (v : S 2) : Fin 3 → S 2 := ![v, X 0, X 1]
private lemma insertValid {v : S 2} (hv : constantCoeff v = 0) : HasSubst (insertVar v) :=
  hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [insertVar, hv])

private lemma insert_rename {v : S 2} (hv : constantCoeff v = 0) (b : S 2) :
    subst (insertVar v) (rename (Fin.succEmb 2) b) = b := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) (insertValid hv)]
  have he : (fun i => subst (insertVar v) ((X ∘ Fin.succEmb 2) i : S 3)) = X := by
    funext i
    change subst (insertVar v) (X ((Fin.succEmb 2) i) : S 3) = X i
    rw [subst_X (insertValid hv)]
    fin_cases i <;> rfl
  rw [he, subst_self, id_eq]

private noncomputable def shifted : Fin 2 → S 3 := ![X 1 + X 0, X 2]
private lemma shiftedValid : HasSubst shifted :=
  hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [shifted])

private lemma insert_shifted {v : S 2} (hv : constantCoeff v = 0) (a : S 2) :
    subst (insertVar v) (subst shifted a) = subst ![X 0 + v, X 1] a := by
  rw [subst_comp_subst_apply shiftedValid (insertValid hv)]
  congr 1; funext i; fin_cases i
  · change subst (insertVar v) (X 1 + X 0 : S 3) = X 0 + v
    rw [subst_add (insertValid hv), subst_X (insertValid hv), subst_X (insertValid hv)]
    rfl
  · exact subst_X (insertValid hv) 2

private lemma shear_jet (N : ℕ) (a : S 2) :
    shear (0 : Fin 1) (2*N) 1 a - a ∈ (IsLocalRing.maximalIdeal (S 2))^(N+1) := by
  let M := IsLocalRing.maximalIdeal (S 2)
  let v : S 2 := X 1 ^ (2*N+1)
  have hv : constantCoeff v = 0 := by simp [v]
  have hz : constantCoeff (0 : S 2) = 0 := by simp
  have hM : (X 1 : S 2) ∈ M := by
    change ¬ IsUnit (X 1 : S 2)
    simp [isUnit_iff_constantCoeff]
  have hvM : v ∈ M^(N+1) := Ideal.pow_le_pow_right (by omega : N+1 ≤ 2*N+1)
    (Ideal.pow_mem_pow hM (2*N+1))
  obtain ⟨b,c, hc⟩ := splitFirst (subst shifted a)
  have ev (w : S 2) (hw : constantCoeff w = 0) :
      subst ![X 0 + w, X 1] a = b + w * subst (insertVar w) c := by
    rw [← insert_shifted hw, hc, subst_add (insertValid hw), subst_mul (insertValid hw),
      insert_rename hw, subst_X (insertValid hw)]
    rfl
  have e0 : (![(X 0 : S 2) + 0, X 1] : Fin 2 → S 2) = X := by
    funext i; fin_cases i <;> simp
  have e1 : vars (0 : Fin 1) (2*N) 1 = ![X 0 + v, X 1] := by
    funext i; fin_cases i <;> simp [vars, v]
    rfl
  have hbase := ev 0 hz
  rw [e0, subst_self, id_eq, zero_mul, add_zero] at hbase
  change substAlgHom (R := ℚ) (valid ..) a - a ∈ M^(N+1)
  rw [substAlgHom_apply, e1, ev v hv, hbase, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ hvM

end OMA.SubringProof

open OMA.SubringProof

theorem OMA.solution : type_of% @OMA.S_mo_111881.main := by
  refine ⟨coordinates_injective, ambientEquiv, fun N => ?_⟩
  exact ⟨(shear (0 : Fin 1) (2*N) 1).toRingEquiv, shear_jet N, no_extension N⟩

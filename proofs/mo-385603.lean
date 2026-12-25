import OMAStatements.S_mo_385603

open OMA.S_mo_385603

namespace OMA.P_mo_385603

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1))

private abbrev Gr :=
  F 0 × DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1)))

private lemma shift_lof (n : ℕ) (x : F n) :
    shift F hF (DirectSum.lof R ℕ (fun k => F k) n x) =
      DirectSum.lof R ℕ (fun k => F k) (n + 1) (Submodule.inclusion (hF n) x) := by
  simp [shift]

private lemma shift_apply_succ (v : Rees F) (n : ℕ) :
    shift F hF v (n + 1) = Submodule.inclusion (hF n) (v n) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of m x =>
    change shift F hF (DirectSum.lof R ℕ (fun k => F k) m x) (n + 1) =
      Submodule.inclusion (hF n) (DirectSum.lof R ℕ (fun k => F k) m x n)
    rw [shift_lof]
    by_cases h : m = n
    · subst h
      simp [DirectSum.lof_eq_of]
    · have h' : m + 1 ≠ n + 1 := fun h1 => h (Nat.succ.inj h1)
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h'),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  | add v w hv hw =>
    simp [map_add, hv, hw]

private lemma shift_injective : Function.Injective (shift F hF) := by
  intro v w hvw
  apply DirectSum.ext
  intro n
  apply Submodule.inclusion_injective (hF n)
  have h1 := congrArg (fun u : Rees F => u (n + 1)) hvw
  simpa [shift_apply_succ] using h1

private noncomputable def toGr : Rees F →ₗ[R] Gr F :=
  DirectSum.toModule R ℕ (Gr F) fun k =>
    match k with
    | 0 => LinearMap.inl R (F 0) _
    | n + 1 =>
      (LinearMap.inr R (F 0) _).comp
        ((DirectSum.lof R ℕ (fun i => F (i + 1) ⧸ (F i).submoduleOf (F (i + 1))) n).comp
          ((F n).submoduleOf (F (n + 1))).mkQ)

private lemma toGr_shift (v : Rees F) : toGr F (shift F hF v) = 0 := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    change toGr F (shift F hF (DirectSum.lof R ℕ (fun k => F k) n x)) = 0
    rw [shift_lof]
    simp only [toGr, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.inr_apply,
      Submodule.mkQ_apply]
    have hmem : Submodule.inclusion (hF n) x ∈ (F n).submoduleOf (F (n + 1)) := x.2
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem]
    simp
  | add u w hu hw =>
    simp [map_add, hu, hw]

private noncomputable def toGrQ :
    (Rees F ⧸ LinearMap.range (shift F hF)) →ₗ[R] Gr F :=
  { QuotientAddGroup.lift (LinearMap.range (shift F hF)).toAddSubgroup
      (toGr F).toAddMonoidHom (by rintro _ ⟨v, rfl⟩; exact toGr_shift F hF v) with
    map_smul' := by
      rintro r ⟨v⟩
      exact (toGr F).map_smul r v }

private lemma toGrQ_mk (v : Rees F) :
    toGrQ F hF (Submodule.Quotient.mk v) = toGr F v := rfl

private noncomputable def fromGrTail :
    DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1))) →ₗ[R]
      Rees F ⧸ LinearMap.range (shift F hF) :=
  DirectSum.toModule R ℕ _ fun n =>
    Submodule.liftQ ((F n).submoduleOf (F (n + 1)))
      ((LinearMap.range (shift F hF)).mkQ.comp (DirectSum.lof R ℕ (fun k => F k) (n + 1)))
      (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨DirectSum.lof R ℕ (fun k => F k) n ⟨x.1, hx⟩, ?_⟩
        rw [shift_lof]
        rfl)

private noncomputable def fromGr :
    Gr F →ₗ[R] Rees F ⧸ LinearMap.range (shift F hF) :=
  LinearMap.coprod
    ((LinearMap.range (shift F hF)).mkQ.comp (DirectSum.lof R ℕ (fun k => F k) 0))
    (fromGrTail F hF)

private lemma toGrQ_comp_fromGr :
    (toGrQ F hF).comp (fromGr F hF) = LinearMap.id := by
  have htail : (toGrQ F hF).comp (fromGrTail F hF) = LinearMap.inr R (F 0) _ := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change toGrQ F hF (fromGrTail F hF (DirectSum.lof R ℕ _ n (Submodule.Quotient.mk x))) =
        (0, DirectSum.lof R ℕ _ n (Submodule.Quotient.mk x))
      simp [fromGrTail, toGrQ_mk, toGr, Submodule.mkQ_apply]
  apply LinearMap.ext
  rintro ⟨a, b⟩
  change toGrQ F hF (fromGr F hF (a, b)) = (a, b)
  rw [fromGr, LinearMap.coprod_apply, map_add]
  dsimp only [LinearMap.comp_apply]
  have ha : toGrQ F hF
      ((LinearMap.range (shift F hF)).mkQ (DirectSum.lof R ℕ (fun k => F k) 0 a)) = (a, 0) := by
    simp [toGrQ_mk, toGr, Submodule.mkQ_apply]
  have hb : toGrQ F hF (fromGrTail F hF b) = (0, b) := by
    have := congrArg (fun f => f b) htail
    simpa [LinearMap.comp_apply] using this
  rw [ha, hb]
  simp

private lemma fromGr_comp_toGrQ :
    (fromGr F hF).comp (toGrQ F hF) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply DirectSum.linearMap_ext
  intro k
  apply LinearMap.ext
  intro x
  cases k with
  | zero =>
    simp [toGrQ_mk, toGr, fromGr, Submodule.mkQ_apply]
  | succ n =>
    simp [toGrQ_mk, toGr, fromGr, fromGrTail, Submodule.mkQ_apply]

private noncomputable def cokerEquiv :
    (Rees F ⧸ LinearMap.range (shift F hF)) ≃ₗ[R] Gr F :=
  LinearEquiv.ofLinear (toGrQ F hF) (fromGr F hF)
    (toGrQ_comp_fromGr F hF) (fromGr_comp_toGrQ F hF)

end OMA.P_mo_385603

theorem OMA.solution : type_of% @OMA.S_mo_385603.main := by
  intro R M _ _ _ F hF
  refine ⟨?_, OMA.P_mo_385603.shift_injective F hF, ⟨OMA.P_mo_385603.cokerEquiv F hF⟩⟩
  let φ : Polynomial R →+* Module.End R (Rees F) :=
    (Polynomial.aeval (shift F hF)).toRingHom
  refine ⟨Module.compHom (Rees F) φ, ?_, ?_⟩
  · intro r v
    change (φ (Polynomial.C r)) v = r • v
    simp [φ, Polynomial.aeval_C, Module.algebraMap_end_apply]
  · intro v
    change (φ Polynomial.X) v = shift F hF v
    simp [φ, Polynomial.aeval_X]

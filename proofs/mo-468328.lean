import OMAStatements.S_mo_468328

/-!
# Proof for MO 468328

Proves the fermionic Fock-space basis theorem for CAR operators `A : Fin n → End 𝕜 V`
by induction on `n`:
- Base case `n = 0`: any basis of `V` serves as the vacuum basis.
- Inductive step `n + 1`: on `W = ker (A 0)`, the remaining operators `A i.succ` and their
  adjoints preserve `W` and restrict to CAR operators on `W` whose adjoints on `W` agree
  with the restrictions. Moreover `W × W ≃ₗ[𝕜] V` via `(w₀, w₁) ↦ w₀ + (A 0).adjoint w₁`,
  doubling the basis of `W` into a basis of `V` of the required `create` form.
-/

open Module

private lemma create_subtype_val {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {W : Submodule 𝕜 V} :
    ∀ {n : ℕ} (B : Fin n → End 𝕜 V) (hW : ∀ i (w : V), w ∈ W → B i w ∈ W)
      (s : Fin n → Bool) (w : W),
      (OMA.S_mo_468328.create (fun i => (B i).restrict (hW i)) s w).1 =
        OMA.S_mo_468328.create B s w.1
  | 0, _, _, _, _ => rfl
  | _ + 1, B, hW, s, w => by
    dsimp [OMA.S_mo_468328.create]
    cases hs : s 0 <;>
      simp [create_subtype_val (fun i => B i.succ) (fun i => hW i.succ) (fun i => s i.succ) w]

private lemma car_basis_aux (𝕜 : Type*) [RCLike 𝕜] :
    ∀ (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
      (A : Fin n → End 𝕜 V),
      (∀ i j, A i * A j + A j * A i = 0) →
      (∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0) →
      (∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) →
      ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
        (∀ i j, A i (vacuum j) = 0) ∧
        ∀ j s, b (j, s) = OMA.S_mo_468328.create (fun i => (A i).adjoint) s (vacuum j)
  | 0, V, _, _, _, A, _, _, _ => by
    let b₀ : Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V := Module.finBasis 𝕜 V
    let eIdx : Fin (Module.finrank 𝕜 V) × (Fin 0 → Bool) ≃ Fin (Module.finrank 𝕜 V) :=
      { toFun := Prod.fst
        invFun := fun j => (j, Fin.elim0)
        left_inv := fun ⟨j, s⟩ => Prod.ext rfl (funext fun i => i.elim0)
        right_inv := fun _ => rfl }
    refine ⟨Module.finrank 𝕜 V, b₀, b₀.reindex eIdx.symm, fun i => i.elim0, fun j s => ?_⟩
    simp [b₀, eIdx, OMA.S_mo_468328.create]
  | n + 1, V, _, _, _, A, hAA, hAdj, hAA' => by
    let A0 : End 𝕜 V := A 0
    let B0 : End 𝕜 V := A0.adjoint
    have hA0_sq : A0 * A0 = 0 := by
      have h2 : (2 : 𝕜) • (A0 * A0) = 0 := by
        rw [two_smul]
        exact hAA 0 0
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hB0_sq : B0 * B0 = 0 := by
      have h2 : (2 : 𝕜) • (B0 * B0) = 0 := by
        rw [two_smul]
        exact hAdj 0 0
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h00 : A0 * B0 + B0 * A0 = 1 := by
      simpa [A0, B0] using hAA' 0 0
    let W : Submodule 𝕜 V := LinearMap.ker A0
    have hW_A : ∀ (i : Fin n) (w : V), w ∈ W → A i.succ w ∈ W := by
      intro i w hw
      rw [LinearMap.mem_ker]
      have hw0 : A0 w = 0 := LinearMap.mem_ker.mp hw
      have hsum : A0 (A i.succ w) + A i.succ (A0 w) = 0 :=
        congrArg (fun f : End 𝕜 V => f w) (hAA 0 i.succ)
      rw [hw0, map_zero, add_zero] at hsum
      exact hsum
    have hW_Adj : ∀ (i : Fin n) (w : V), w ∈ W → (A i.succ).adjoint w ∈ W := by
      intro i w hw
      rw [LinearMap.mem_ker]
      have hw0 : A0 w = 0 := LinearMap.mem_ker.mp hw
      have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have h0i := hAA' 0 i.succ
      rw [if_neg hne] at h0i
      have hsum : A0 ((A i.succ).adjoint w) + (A i.succ).adjoint (A0 w) = 0 :=
        congrArg (fun f : End 𝕜 V => f w) h0i
      rw [hw0, map_zero, add_zero] at hsum
      exact hsum
    let A' : Fin n → End 𝕜 W := fun i => (A i.succ).restrict (hW_A i)
    have hAdj'_eq : ∀ i : Fin n, (A' i).adjoint = (A i.succ).adjoint.restrict (hW_Adj i) := by
      intro i
      refine (LinearMap.eq_adjoint_iff ((A i.succ).adjoint.restrict (hW_Adj i)) (A' i)).mpr
        (fun x y => ?_) |>.symm
      exact LinearMap.adjoint_inner_left (A i.succ) y.1 x.1
    have hA'A' : ∀ i j, A' i * A' j + A' j * A' i = 0 := by
      intro i j
      ext ⟨w, hw⟩
      exact congrArg (fun f : End 𝕜 V => f w) (hAA i.succ j.succ)
    have hA'Adj : ∀ i j, (A' i).adjoint * (A' j).adjoint + (A' j).adjoint * (A' i).adjoint = 0 := by
      intro i j
      ext ⟨w, hw⟩
      simp only [hAdj'_eq]
      exact congrArg (fun f : End 𝕜 V => f w) (hAdj i.succ j.succ)
    have hA'A'Adj : ∀ i j, A' i * (A' j).adjoint + (A' j).adjoint * A' i = if i = j then 1 else 0 := by
      intro i j
      ext ⟨w, hw⟩
      simp only [hAdj'_eq]
      have h := congrArg (fun f : End 𝕜 V => f w) (hAA' i.succ j.succ)
      by_cases hij : i = j
      · subst hij
        simpa [A'] using h
      · have hsucc : i.succ ≠ j.succ := fun hEq => hij (Fin.succ_inj.mp hEq)
        simpa [A', hij, hsucc] using h
    obtain ⟨m, vacW, bW, hvacW, hbW⟩ := car_basis_aux 𝕜 n W A' hA'A' hA'Adj hA'A'Adj
    let eV : (W × W) ≃ₗ[𝕜] V :=
      { toFun := fun p => p.1.1 + B0 p.2.1
        map_add' := fun p q => by
          simp [map_add]
          abel
        map_smul' := fun r p => by
          simp [map_smul, smul_add]
        invFun := fun v =>
          (⟨(A0 * B0) v, by
            rw [LinearMap.mem_ker]
            exact congrArg (fun f : End 𝕜 V => f (B0 v)) hA0_sq⟩,
           ⟨A0 v, by
            rw [LinearMap.mem_ker]
            exact congrArg (fun f : End 𝕜 V => f v) hA0_sq⟩)
        left_inv := fun ⟨w₀, w₁⟩ => by
          have hw₀ : A0 w₀.1 = 0 := LinearMap.mem_ker.mp w₀.2
          have hw₁ : A0 w₁.1 = 0 := LinearMap.mem_ker.mp w₁.2
          have hABw₀ : (A0 * B0) w₀.1 = w₀.1 := by
            have h := congrArg (fun f : End 𝕜 V => f w₀.1) h00
            simpa [hw₀] using h
          have hABw₁ : (A0 * B0) w₁.1 = w₁.1 := by
            have h := congrArg (fun f : End 𝕜 V => f w₁.1) h00
            simpa [hw₁] using h
          have hABBw₁ : (A0 * B0) (B0 w₁.1) = 0 := by
            have h := congrArg (fun f : End 𝕜 V => f w₁.1) hB0_sq
            simp only [Module.End.mul_apply, LinearMap.zero_apply] at h ⊢
            rw [h, map_zero]
          ext
          · simp [map_add, hABw₀, hABBw₁]
          · simp [map_add, hw₀]
            exact hABw₁
        right_inv := fun v => by
          have h := congrArg (fun f : End 𝕜 V => f v) h00
          simpa using h }
    let idxEquiv : (Fin m × (Fin (n + 1) → Bool)) ≃
        (Fin m × (Fin n → Bool)) ⊕ (Fin m × (Fin n → Bool)) :=
      { toFun := fun ⟨j, s⟩ =>
          if s 0 then Sum.inr (j, fun i => s i.succ) else Sum.inl (j, fun i => s i.succ)
        invFun := Sum.elim (fun ⟨j, s'⟩ => (j, Fin.cons false s'))
          (fun ⟨j, s'⟩ => (j, Fin.cons true s'))
        left_inv := fun ⟨j, s⟩ => by
          by_cases hs : s 0
          · simp only [hs, ↓reduceIte, Sum.elim_inr]
            refine Prod.ext rfl (funext fun i => ?_)
            cases i using Fin.cases <;> simp [hs]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
            refine Prod.ext rfl (funext fun i => ?_)
            cases i using Fin.cases with
            | zero => simp [hs]
            | succ k => simp
        right_inv := fun p => by
          rcases p with ⟨j, s'⟩ | ⟨j, s'⟩ <;> simp }
    let vacuum : Fin m → V := fun j => (vacW j).1
    let b : Basis (Fin m × (Fin (n + 1) → Bool)) 𝕜 V := ((bW.prod bW).map eV).reindex idxEquiv.symm
    refine ⟨m, vacuum, b, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero => exact LinearMap.mem_ker.mp (vacW j).2
      | succ k => exact congrArg Subtype.val (hvacW k j)
    · intro j s
      have hsub := create_subtype_val (fun i => (A i.succ).adjoint) hW_Adj
        (fun i => s i.succ) (vacW j)
      have hbW_eq : (bW (j, fun i => s i.succ)).1 =
          OMA.S_mo_468328.create (fun i => (A i.succ).adjoint) (fun i => s i.succ) (vacuum j) := by
        rw [hbW j (fun i => s i.succ)]
        have hA'cr : OMA.S_mo_468328.create (fun i => (A' i).adjoint) =
            OMA.S_mo_468328.create (fun i => (A i.succ).adjoint.restrict (hW_Adj i)) := by
          congr 1
          funext i
          exact hAdj'_eq i
        rw [hA'cr]
        exact hsub
      dsimp only [b]
      rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
      by_cases hs : s 0
      · have hidx : idxEquiv (j, s) = Sum.inr (j, fun i => s i.succ) := by
          simp [idxEquiv, hs]
        rw [hidx]
        dsimp [eV]
        rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
        simp only [ZeroMemClass.coe_zero, zero_add]
        rw [hbW_eq]
        dsimp [OMA.S_mo_468328.create, B0, A0]
        rw [if_pos hs]
      · have hidx : idxEquiv (j, s) = Sum.inl (j, fun i => s i.succ) := by
          simp [idxEquiv, hs]
        rw [hidx]
        dsimp [eV]
        rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]
        simp only [ZeroMemClass.coe_zero, map_zero, add_zero]
        rw [hbW_eq]
        dsimp [OMA.S_mo_468328.create]
        rw [if_neg hs]

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ n A hAA hAdj hAA'
  exact car_basis_aux 𝕜 n V A hAA hAdj hAA'

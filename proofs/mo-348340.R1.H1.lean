import OMAReductions.R_mo_348340_R1

-- MO 348340, reduction R1.H1: bounded dimension over a finite field gives
-- finitely many algebra isomorphism classes.
-- Proof copied verbatim from the reduction file (boundedFiniteField).
-- Credit: @jeonbik

open OMA.S_mo_348340 (QuiverConnected HasQuiver RepFinite GlDimLE)

theorem OMA.solution : OMA.R_mo_348340_R1.H1 := by
  classical
  intro K _ _ D
  letI : Fintype K := Fintype.ofFinite K
  let M := Fintype.card K ^ D
  let Code := Σ m : Fin (M + 1),
    (Fin m.val → Fin m.val → Fin m.val) × (Fin m.val → Fin m.val → Fin m.val) ×
      (K → Fin m.val)
  letI : Fintype Code := by
    dsimp [Code]
    infer_instance
  let realizes (B : AlgCat.{0} K) (c : Code) : Prop :=
    ∃ e : B ≃ Fin c.1.val,
      (∀ x y, e (x + y) = c.2.1 (e x) (e y)) ∧
      (∀ x y, e (x * y) = c.2.2.1 (e x) (e y)) ∧
      (∀ r, e (algebraMap K B r) = c.2.2.2 r)
  have same (B C : AlgCat.{0} K) (c : Code) (hB : realizes B c) (hC : realizes C c) :
      Nonempty (B ≃ₐ[K] C) := by
    obtain ⟨e, heAdd, heMul, heMap⟩ := hB
    obtain ⟨f, hfAdd, hfMul, hfMap⟩ := hC
    refine ⟨{ toEquiv := e.trans f.symm
              map_mul' := ?_
              map_add' := ?_
              commutes' := ?_ }⟩
    · intro x y
      apply f.injective
      change f (f.symm (e (x * y))) = f (f.symm (e x) * f.symm (e y))
      simp only [Equiv.apply_symm_apply, heMul, hfMul]
    · intro x y
      apply f.injective
      change f (f.symm (e (x + y))) = f (f.symm (e x) + f.symm (e y))
      simp only [Equiv.apply_symm_apply, heAdd, hfAdd]
    · intro r
      apply f.injective
      change f (f.symm (e (algebraMap K B r))) = f (algebraMap K C r)
      simp only [Equiv.apply_symm_apply, heMap, hfMap]
  let T := {c : Code // ∃ B : AlgCat.{0} K, realizes B c}
  letI : Fintype T := Fintype.ofFinite T
  let pick (c : T) : AlgCat.{0} K := Classical.choose c.property
  have hpick (c : T) : realizes (pick c) c.val := Classical.choose_spec c.property
  let enum := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => pick (enum i), ?_⟩
  intro A _ _ _ hA
  letI : Finite A := Module.finite_iff_finite.mp (inferInstance : Module.Finite K A)
  letI : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card A ≤ M := by
    rw [Module.card_eq_pow_finrank (K := K) (V := A)]
    exact pow_right_mono₀ (Fintype.card_pos : 1 ≤ Fintype.card K) hA
  let m : Fin (M + 1) := ⟨Fintype.card A, Nat.lt_succ_of_le hcard⟩
  let e : A ≃ Fin m.val := Fintype.equivFin A
  let c : Code := ⟨m, (fun x y => e (e.symm x + e.symm y)),
    (fun x y => e (e.symm x * e.symm y)), (fun r => e (algebraMap K A r))⟩
  have hc : realizes (AlgCat.of K A) c := by
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x y
      change e (x + y) = e (e.symm (e x) + e.symm (e y))
      simp only [Equiv.symm_apply_apply]
    · intro x y
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      simp only [Equiv.symm_apply_apply]
    · intro r
      rfl
  let t : T := ⟨c, ⟨AlgCat.of K A, hc⟩⟩
  obtain ⟨i, hi⟩ := enum.surjective t
  refine ⟨i, ?_⟩
  change Nonempty (A ≃ₐ[K] pick (enum i))
  rw [hi]
  exact same (AlgCat.of K A) (pick t) c hc (hpick t)

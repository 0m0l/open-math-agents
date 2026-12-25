import OMAStatements.S_mo_234616

open OMA.S_mo_234616

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  classical
  intro G X k _ _ _ F _ _ act hid hmul
  constructor
  · rintro ⟨Q, addQ, modQ, e, he⟩ x g h v
    exact (e x).injective (heq_iff_eq.mp (he g x x h v))
  · intro hstab
    have compAct (a b c : G) (x y z : X) (hb : b • x = y)
        (ha : a • y = z) (hc : c • x = z) (hab : a * b = c) :
        act c x z hc = (act a y z ha).comp (act b x y hb) := by
      subst c
      exact hmul a b x y z hb ha
    have uniqueAct (a b : G) (x y : X) (ha : a • x = y) (hb : b • x = y) :
        act a x y ha = act b x y hb := by
      have hs : (a⁻¹ * b) • x = x := by
        rw [mul_smul, hb, ← ha, inv_smul_smul]
      have hc := compAct a (a⁻¹ * b) b x x y hs ha hb (by group)
      apply LinearMap.ext
      intro v
      have hv := DFunLike.congr_fun hc v
      change act b x y hb v = act a x y ha (act (a⁻¹ * b) x x hs v) at hv
      rw [hstab x (a⁻¹ * b) hs v] at hv
      exact hv.symm
    let C := MulAction.orbitRel.Quotient G X
    let π : X → C := Quotient.mk (MulAction.orbitRel G X)
    let Q : C → Type := fun q => F q.out
    letI addQ : ∀ q, AddCommGroup (Q q) := fun q => inferInstanceAs (AddCommGroup (F q.out))
    letI modQ : ∀ q, Module k (Q q) := fun q => inferInstanceAs (Module k (F q.out))
    have reach (x : X) (q : C) (p : π x = q) : ∃ a : G, a • x = q.out := by
      have hr : MulAction.orbitRel G X q.out x :=
        Quotient.exact ((Quotient.out_eq q).trans p.symm)
      exact MulAction.mem_orbit_iff.mp hr
    let a (x : X) (q : C) (p : π x = q) := (reach x q p).choose
    have ha (x : X) (q : C) (p : π x = q) : a x q p • x = q.out :=
      (reach x q p).choose_spec
    let E (x : X) (q : C) (p : π x = q) : F x ≃ₗ[k] Q q := by
      let b := a x q p
      have hb : b • x = q.out := ha x q p
      have hi : b⁻¹ • q.out = x := by rw [← hb, inv_smul_smul]
      exact LinearEquiv.ofLinearMap (act b x q.out hb) (act b⁻¹ q.out x hi)
        (by
          rw [← compAct b b⁻¹ 1 q.out x q.out hi hb (one_smul G q.out) (mul_inv_cancel b)]
          exact LinearMap.ext (hid q.out))
        (by
          rw [← compAct b⁻¹ b 1 x q.out x hb hi (one_smul G x) (inv_mul_cancel b)]
          exact LinearMap.ext (hid x))
    have applyE (x : X) (q : C) (p : π x = q) (v : F x) :
        E x q p v = act (a x q p) x q.out (ha x q p) v := rfl
    refine ⟨Q, addQ, modQ, (fun x => E x (π x) rfl), ?_⟩
    intro g x y h v
    have same : π y = π x := Quotient.sound
      (show MulAction.orbitRel G X y x from MulAction.mem_orbit_iff.mpr ⟨g, h⟩)
    have compat (qx qy : C) (p : qx = qy) :
        ∀ (px : π x = qx) (py : π y = qy),
          HEq (E y qy py (act g x y h v)) (E x qx px v) := by
      cases p
      intro px py
      apply heq_of_eq
      rw [applyE y qx py, applyE x qx px]
      have hz : (a y qx py * g) • x = qx.out := by rw [mul_smul, h, ha y qx py]
      have hc := compAct (a y qx py) g (a y qx py * g) x y qx.out
        h (ha y qx py) hz rfl
      have hu := uniqueAct (a y qx py * g) (a x qx px) x qx.out hz (ha x qx px)
      exact DFunLike.congr_fun (hc.symm.trans hu) v
    exact compat (π x) (π y) same.symm rfl rfl

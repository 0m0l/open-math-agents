import OMAStatements.S_mo_318960
import Mathlib

-- Problem: mo-318960
-- Upstream: https://mathoverflow.net/questions/318960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_318960 in
theorem OMA.mo318960_ne {k : Type} [Field k] (lam : k) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (Q : E2) (x : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : x ≠ lam) :
    transX lam Q x ≠ 0 ∧ transX lam Q x ≠ 1 ∧ transX lam Q x ≠ lam := by
  have a1 : x - 1 ≠ 0 := fun h => hx1 (by grind)
  have a2 : x - lam ≠ 0 := fun h => hxl (by grind)
  have hl1' : (1 : k) - lam ≠ 0 := fun h => hl1 (by grind)
  have hl1'' : lam - 1 ≠ 0 := fun h => hl1 (by grind)
  have b1 : (1 : k) - x ≠ 0 := fun h => hx1 (by grind)
  have m1 := mul_ne_zero hl0 b1
  have m2 := mul_ne_zero hx0 hl1'
  have m3 := mul_ne_zero hx0 hl1''
  have m4 := mul_ne_zero hl0 hl1''
  cases Q <;> simp only [transX] <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> grind

open OMA.S_mo_318960 in
theorem OMA.mo318960_leg {k : Type} [Field k] (lam : k)
    (P : E2) (x y : k) (hE : OnLegendre lam x y) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : x ≠ lam) :
    OnLegendre lam (transX lam P x) (transY lam P x y) := by
  unfold OnLegendre at hE ⊢
  have a1 : x - 1 ≠ 0 := fun h => hx1 (by grind)
  have a2 : x - lam ≠ 0 := fun h => hxl (by grind)
  have s0 := mul_ne_zero hx0 hx0
  have s1 := mul_ne_zero a1 a1
  have s2 := mul_ne_zero a2 a2
  cases P <;> simp only [transX, transY] <;> grind

open OMA.S_mo_318960 in
theorem OMA.mo318960_compX {k : Type} [Field k] (lam : k) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (P Q : E2) (x : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : x ≠ lam) :
    transX lam P (transX lam Q x) = transX lam (e2Add P Q) x := by
  obtain ⟨X0, X1, Xl⟩ := OMA.mo318960_ne lam hl0 hl1 Q x hx0 hx1 hxl
  have a1 : x - 1 ≠ 0 := fun h => hx1 (by grind)
  have a2 : x - lam ≠ 0 := fun h => hxl (by grind)
  have hl1' : (1 : k) - lam ≠ 0 := fun h => hl1 (by grind)
  generalize hX : transX lam Q x = X at X0 X1 Xl ⊢
  have c1 : X - 1 ≠ 0 := fun h => X1 (by grind)
  have c2 : X - lam ≠ 0 := fun h => Xl (by grind)
  cases P <;> cases Q <;> simp only [transX, e2Add] at hX ⊢ <;> grind

open OMA.S_mo_318960 in
theorem OMA.mo318960_compY {k : Type} [Field k] (lam : k) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (P Q : E2) (x y : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : x ≠ lam) :
    transY lam P (transX lam Q x) (transY lam Q x y) = transY lam (e2Add P Q) x y := by
  obtain ⟨X0, X1, Xl⟩ := OMA.mo318960_ne lam hl0 hl1 Q x hx0 hx1 hxl
  have c1 : transX lam Q x - 1 ≠ 0 := fun h => X1 (by grind)
  have c2 : transX lam Q x - lam ≠ 0 := fun h => Xl (by grind)
  have a1 : x - 1 ≠ 0 := fun h => hx1 (by grind)
  have a2 : x - lam ≠ 0 := fun h => hxl (by grind)
  clear hx1 hxl X1 Xl
  cases P
  · cases Q <;> rfl
  · simp only [transY]
    rw [div_eq_iff (mul_ne_zero X0 X0)]
    clear X0 c1 c2
    cases Q <;> simp only [transX, e2Add, div_eq_mul_inv, mul_inv] <;> grind
  · simp only [transY]
    rw [div_eq_iff (mul_ne_zero c1 c1)]
    clear X0 c1 c2
    cases Q <;> simp only [transX, e2Add, div_eq_mul_inv, mul_inv] <;> grind
  · simp only [transY]
    rw [div_eq_iff (mul_ne_zero c2 c2)]
    clear X0 c1 c2
    cases Q <;> simp only [transX, e2Add, div_eq_mul_inv, mul_inv] <;> grind

open OMA.S_mo_318960 in
theorem OMA.mo318960_canon {k : Type} [Field k] (lam : k) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (P Q : E2) (x : k) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : x ≠ lam) :
    canonFn lam P x * canonFn lam Q (transX lam P x) =
      thetaCocycle lam P Q * canonFn lam (e2Add P Q) x := by
  obtain ⟨X0, X1, Xl⟩ := OMA.mo318960_ne lam hl0 hl1 P x hx0 hx1 hxl
  have a1 : x - 1 ≠ 0 := fun h => hx1 (by grind)
  have a2 : x - lam ≠ 0 := fun h => hxl (by grind)
  have hl1' : (1 : k) - lam ≠ 0 := fun h => hl1 (by grind)
  generalize hX : transX lam P x = X at X0 X1 Xl ⊢
  cases P <;> cases Q <;> simp only [canonFn, thetaCocycle, e2Add, transX] at hX ⊢ <;> grind

open OMA.S_mo_318960 in
theorem OMA.mo318960_cocy {k : Type} [Field k] (lam : k)
    (P Q R : E2) : thetaCocycle lam P Q * thetaCocycle lam (e2Add P Q) R =
      thetaCocycle lam Q R * thetaCocycle lam P (e2Add Q R) := by
  cases P <;> cases Q <;> cases R <;> simp only [thetaCocycle, e2Add] <;> grind

open OMA.S_mo_318960 in
theorem OMA.solution : type_of% @OMA.S_mo_318960.main := by
  intro k _ lam h2 hl0 hl1
  have hl1' : (1 : k) - lam ≠ 0 := fun h => hl1 (by grind)
  have hl1'' : lam - 1 ≠ 0 := fun h => hl1 (by grind)
  have hω : ∀ P Q : E2, thetaCocycle lam P Q ≠ 0 := by
    intro P Q
    cases P <;> cases Q <;> simp only [thetaCocycle] <;> grind
  have hadd : ∀ P Q R : E2, e2Add (e2Add P Q) R = e2Add P (e2Add Q R) := by
    intro P Q R
    cases P <;> cases Q <;> cases R <;> rfl
  have hcoc : ∀ P Q R : E2, thetaCocycle lam P Q * thetaCocycle lam (e2Add P Q) R =
      thetaCocycle lam Q R * thetaCocycle lam P (e2Add Q R) :=
    OMA.mo318960_cocy lam
  have hself : ∀ P : E2, e2Add P P = E2.inf := by
    intro P
    cases P <;> rfl
  have hinfr : ∀ P : E2, e2Add P E2.inf = P := by
    intro P
    cases P <;> rfl
  have hωr : ∀ P : E2, thetaCocycle lam P E2.inf = 1 := by
    intro P
    cases P <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q x y hE hx0 hx1 hxl
    exact ⟨OMA.mo318960_leg lam P x y hE hx0 hx1 hxl,
      OMA.mo318960_compX lam hl0 hl1 P Q x hx0 hx1 hxl,
      OMA.mo318960_compY lam hl0 hl1 P Q x y hx0 hx1 hxl⟩
  · intro P Q x hx0 hx1 hxl
    exact OMA.mo318960_canon lam hl0 hl1 P Q x hx0 hx1 hxl
  · intro g h r
    obtain ⟨P, a⟩ := g
    obtain ⟨Q, b⟩ := h
    obtain ⟨R, c⟩ := r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ha hb
      simp only [thetaMul]
      exact mul_ne_zero (mul_ne_zero ha hb) (hω P Q)
    · intro ha
      simp only [thetaInv]
      exact inv_ne_zero (mul_ne_zero ha (hω P P))
    · simp only [thetaMul, ThetaElem.mk.injEq]
      have := hcoc P Q R
      refine ⟨hadd P Q R, ?_⟩
      grind
    · simp only [thetaMul, thetaOne, e2Add, thetaCocycle, one_mul, mul_one]
    · simp only [thetaMul, thetaOne, hinfr, hωr, mul_one]
    · intro ha
      simp only [thetaMul, thetaInv, thetaOne, ThetaElem.mk.injEq]
      have := hω P P
      refine ⟨hself P, ?_⟩
      grind
    · intro ha
      simp only [thetaMul, thetaInv, thetaOne, ThetaElem.mk.injEq]
      have := hω P P
      refine ⟨hself P, ?_⟩
      grind
    · cases P <;> cases Q <;> simp only [thetaMul, weilPairing, e2Add, thetaCocycle,
        ThetaElem.mk.injEq] <;> grind
  · intro g hg
    obtain ⟨P, a⟩ := g
    simp only at hg ⊢
    constructor
    · intro H
      cases P
      · rfl
      · have := H ⟨E2.p1, 1⟩ one_ne_zero
        simp only [thetaMul, e2Add, thetaCocycle, ThetaElem.mk.injEq] at this
        exfalso
        grind
      · have := H ⟨E2.p0, 1⟩ one_ne_zero
        simp only [thetaMul, e2Add, thetaCocycle, ThetaElem.mk.injEq] at this
        exfalso
        grind
      · have := H ⟨E2.p0, 1⟩ one_ne_zero
        simp only [thetaMul, e2Add, thetaCocycle, ThetaElem.mk.injEq] at this
        exfalso
        grind
    · intro hP h hh
      subst hP
      obtain ⟨Q, b⟩ := h
      cases Q <;> simp only [thetaMul, e2Add, thetaCocycle, ThetaElem.mk.injEq] <;> grind
  · intro g h s
    obtain ⟨P, a⟩ := g
    obtain ⟨Q, b⟩ := h
    obtain ⟨c0, c1⟩ := s
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hx1 hxl
      have a1 : x - 1 ≠ 0 := fun h => hx1 (by grind)
      have a2 : x - lam ≠ 0 := fun h => hxl (by grind)
      cases P <;> simp only [evalSection, thetaAct, canonFn, transX] <;> grind
    · simp only [thetaAct, thetaOne, one_mul]
    · cases P <;> cases Q <;> simp only [thetaAct, thetaMul, e2Add, thetaCocycle,
        SectionH0.mk.injEq] <;> grind
  · rintro ⟨⟨c0, c1⟩, hne, H⟩
    obtain ⟨a, ha⟩ := H ⟨E2.p0, 1⟩ one_ne_zero
    obtain ⟨b, hb⟩ := H ⟨E2.p1, 1⟩ one_ne_zero
    simp only [thetaAct, smulSection, SectionH0.mk.injEq] at ha hb hne
    grind
  · intro mu nu hmu hnu
    have hnu0 : nu ≠ 0 := fun h => hl1' (by grind)
    have hmu0 : mu ≠ 0 := fun h => hl0 (by grind)
    have hmu1 : 1 + mu ≠ 0 := fun h => hl1 (by grind)
    have hden : 2 * mu * (1 + mu) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hmu0) hmu1
    simp only [thetaMul, thetaOne, thetaAct, theta0, theta1, smulSection, addSection, e2Add,
      thetaCocycle, ThetaElem.mk.injEq, SectionH0.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · intro s
      obtain ⟨c0, c1⟩ := s
      refine ⟨(c0 * mu + c1) / (2 * mu), nu * (c0 * mu - c1) / (2 * mu * (1 + mu)), ?_, ?_⟩
      · simp only [SectionH0.mk.injEq]
        grind
      · intro a' b' h
        simp only [SectionH0.mk.injEq] at h
        obtain ⟨h1, h1'⟩ := h
        subst h1 h1'
        have h2mu : 2 * mu ≠ 0 := mul_ne_zero h2 hmu0
        constructor
        · grind
        · grind

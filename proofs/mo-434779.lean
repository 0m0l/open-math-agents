import OMAStatements.S_mo_434779
import Mathlib

/-!
Part 1 is the short five lemma, by a diagram chase with the raw group axioms. Part 2 is a
direct computation: the needed identities of abelian groups are proved once by turning the
raw operations into a Mathlib `AddCommGroup` and calling `abel`. Part 3: equivariance for
`x` and `y` gives `y * phi(x) = phi(x * y) = x * phi(y)`, so `phi(x)` has no term of
`x`-degree `0`; the same argument with `x ^ 2 * y` handles the principal parts module.
-/

open OMA.S_mo_434779 in
theorem OMA.solution : type_of% @OMA.S_mo_434779.main := by
  have ab : ∀ (X : Type) (G : AbGroupData X), IsAbGroup G →
      (∀ x u v : X, G.add x (G.neg (G.add u v)) = G.add (G.add x (G.neg v)) (G.neg u)) ∧
      (∀ y : X, G.add y y = y → y = G.zero) ∧
      (∀ x y : X, G.add x y = G.zero → y = G.neg x) ∧
      (∀ a b u v : X, G.add (G.add a b) (G.neg (G.add u v)) =
        G.add (G.add a (G.neg u)) (G.add b (G.neg v))) ∧
      (∀ x : X, G.add x (G.neg G.zero) = x) ∧
      (∀ a u b : X, G.add (G.add a (G.neg u)) (G.add u b) = G.add a b) ∧
      (∀ x y : X, G.add (G.add x y) (G.neg y) = x) ∧
      (∀ x y : X, G.add (G.add x (G.neg y)) y = x) ∧
      (∀ x y : X, G.add x (G.neg y) = G.zero → x = y) := by
    intro X G hG
    obtain ⟨ass, zl, zr, cm, ng⟩ := hG
    let _ : AddCommGroup X :=
      { add := G.add
        zero := G.zero
        neg := G.neg
        add_assoc := ass
        zero_add := zl
        add_zero := zr
        add_comm := cm
        neg_add_cancel := fun x => (cm _ _).trans (ng x)
        sub := fun a b => G.add a (G.neg b)
        sub_eq_add_neg := fun _ _ => rfl
        nsmul := @nsmulRec X ⟨G.zero⟩ ⟨G.add⟩
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul := @zsmulRec X ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec X ⟨G.zero⟩ ⟨G.add⟩)
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x u v
      show x + -(u + v) = x + -v + -u
      abel
    · intro y h
      have h' : y + y = y := h
      exact show y = 0 from add_eq_left.mp h'
    · intro x y h
      have h' : x + y = 0 := h
      exact show y = -x from eq_neg_of_add_eq_zero_right h'
    · intro a b u v
      show a + b + -(u + v) = a + -u + (b + -v)
      abel
    · intro x
      show x + -0 = x
      rw [neg_zero, add_zero]
    · intro a u b
      show a + -u + (u + b) = a + b
      abel
    · intro x y
      show x + y + -y = x
      abel
    · intro x y
      show x + -y + y = x
      abel
    · intro x y h
      have h' : x + -y = 0 := h
      exact show x = y from add_neg_eq_zero.mp h'
  refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩
  · intro A B C AU BU CU GA GB GC GAU GBU GCU i p iU pU rA rB rC _ hGB _ _ hGBU hGCU
      hi _ hiU hpU hrA hrB hrC psurj pex iUinj pUex sqA sqC rAinj rAsurj rCinj rCsurj
    have gB := ab B GB hGB
    have gBU := ab BU GBU hGBU
    obtain ⟨-, -, -, -, ngBU⟩ := hGBU
    obtain ⟨-, -, -, -, ngCU⟩ := hGCU
    obtain ⟨i0, -, -⟩ := hi
    obtain ⟨iU0, -, -⟩ := hiU
    obtain ⟨pU0, pUa, pUn⟩ := hpU
    obtain ⟨rA0, -, -⟩ := hrA
    obtain ⟨-, rBa, rBn⟩ := hrB
    obtain ⟨rC0, -, -⟩ := hrC
    constructor
    · intro b1 b2 hb
      apply gB.2.2.2.2.2.2.2.2
      have h1 : rB (GB.add b1 (GB.neg b2)) = GBU.zero := by
        rw [rBa, rBn, hb, ngBU]
      have h2 : p (GB.add b1 (GB.neg b2)) = GC.zero := by
        apply rCinj
        rw [sqC, h1, pU0, rC0]
      obtain ⟨a, ha⟩ := (pex _).1 h2
      have h3 : a = GA.zero := by
        apply rAinj
        apply iUinj
        rw [← sqA, ha, h1, rA0, iU0]
      rw [← ha, h3, i0]
    · intro bU
      obtain ⟨c, hc⟩ := rCsurj (pU bU)
      obtain ⟨b, hb⟩ := psurj c
      have h1 : pU (GBU.add bU (GBU.neg (rB b))) = GCU.zero := by
        rw [pUa, pUn, ← sqC, hb, hc, ngCU]
      obtain ⟨aU, haU⟩ := (pUex _).1 h1
      obtain ⟨a, ha⟩ := rAsurj aU
      refine ⟨GB.add (i a) b, ?_⟩
      rw [rBa, sqA, ha, haU]
      exact gBU.2.2.2.2.2.2.2.1 bU (rB b)
  · intro R M Rg GM smul D hR hM hD
    obtain ⟨Rass, Rzl, Rzr, Rcm, Rng, -, -, Mcm, Mdist⟩ := hR
    obtain ⟨hGM, -, msm, asm, sma⟩ := hM
    obtain ⟨Dadd, Dmul⟩ := hD
    have gM := ab M GM hGM
    have gR := ab R ⟨Rg.zero, Rg.add, Rg.neg⟩ ⟨Rass, Rzl, Rzr, Rcm, Rng⟩
    obtain ⟨-, Mzl, -, -, Mng⟩ := hGM
    have S0 : ∀ r : R, smul r GM.zero = GM.zero := by
      intro r
      apply gM.2.1
      rw [← sma, Mzl]
    have SN : ∀ (r : R) (m : M), smul r (GM.neg m) = GM.neg (smul r m) := by
      intro r m
      apply gM.2.2.1
      rw [← sma, Mng, S0]
    have LD : ∀ r x y : R, Rg.mul r (Rg.add x y) = Rg.add (Rg.mul r x) (Rg.mul r y) := by
      intro r x y
      rw [Mcm r (Rg.add x y), Mdist, Mcm x r, Mcm y r]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s p
      refine Prod.ext ?_ ?_
      · show smul (Rg.mul r s) p.1 = smul r (smul s p.1)
        exact msm r s p.1
      · show GM.add (smul (Rg.mul r s) p.2) (GM.neg (smul (D (Rg.mul r s)) p.1)) =
          GM.add (smul r (GM.add (smul s p.2) (GM.neg (smul (D s) p.1))))
            (GM.neg (smul (D r) (smul s p.1)))
        rw [Dmul, asm, msm, msm, msm, sma, SN]
        exact gM.1 _ _ _
    · intro r s p
      refine Prod.ext ?_ ?_
      · show smul (Rg.add r s) p.1 = GM.add (smul r p.1) (smul s p.1)
        exact asm r s p.1
      · show GM.add (smul (Rg.add r s) p.2) (GM.neg (smul (D (Rg.add r s)) p.1)) =
          GM.add (GM.add (smul r p.2) (GM.neg (smul (D r) p.1)))
            (GM.add (smul s p.2) (GM.neg (smul (D s) p.1)))
        rw [Dadd, asm, asm]
        exact gM.2.2.2.1 _ _ _ _
    · intro r m
      refine Prod.ext ?_ ?_
      · show smul r GM.zero = GM.zero
        exact S0 r
      · show GM.add (smul r m) (GM.neg (smul (D r) GM.zero)) = smul r m
        rw [S0]
        exact gM.2.2.2.2.1 _
    · intro r p
      rfl
    · intro p
      constructor
      · intro h
        exact ⟨p.2, Prod.ext h.symm rfl⟩
      · rintro ⟨m, rfl⟩
        rfl
    · intro r p
      refine Prod.ext rfl ?_
      show Rg.add (Rg.add (Rg.mul r p.2) (Rg.neg (Rg.mul (D r) p.1))) (D (Rg.mul r p.1)) =
        Rg.mul r (Rg.add p.2 (D p.1))
      rw [Dmul, LD]
      exact gR.2.2.2.2.2.1 _ _ _
    · intro q
      refine ⟨(q.1, Rg.add q.2 (Rg.neg (D q.1))), ?_, ?_⟩
      · refine Prod.ext rfl ?_
        show Rg.add (Rg.add q.2 (Rg.neg (D q.1))) (D q.1) = q.2
        exact gR.2.2.2.2.2.2.2.1 _ _
      · intro p' hp'
        subst hp'
        refine Prod.ext rfl ?_
        show p'.2 = Rg.add (Rg.add p'.2 (D p'.1)) (Rg.neg (D p'.1))
        exact (gR.2.2.2.2.2.2.1 _ _).symm
  · intro phi hx hy
    have h1 : phi (mulY (mulX psOne)) = mulY (phi (mulX psOne)) := hy (mulX psOne) rfl
    have h2 : phi (mulX (mulY psOne)) = mulX (phi (mulY psOne)) := hx (mulY psOne) rfl
    have hcomm : mulY (mulX psOne) = mulX (mulY psOne) := by
      funext i j
      cases i <;> cases j <;> rfl
    have key : mulY (phi (mulX psOne)) = mulX (phi (mulY psOne)) := by
      rw [← h1, hcomm, h2]
    funext i j
    cases i with
    | zero => exact (congrFun (congrFun key 0) (j + 1)).symm
    | succ i => rfl
  · funext i j
    rfl
  · intro m hm h
    have h1 : m 0 0 = 0 := hm
    rw [h] at h1
    have h2 : (1 : Int) = 0 := h1
    omega
  · intro psi hx hy
    have zX : mulX psZero = psZero := by
      funext i j
      cases i <;> rfl
    have zY : mulY psZero = psZero := by
      funext i j
      cases j <;> rfl
    have c3 : mulY (mulX (mulX psOne)) = mulX (mulX (mulY psOne)) := by
      funext i j
      rcases i with _ | _ | i <;> cases j <;> rfl
    have e1 : psi (mulY (mulX (mulX psOne)), mulY psZero, mulY psZero) =
        mulY (psi (mulX (mulX psOne), psZero, psZero)) :=
      hy (mulX (mulX psOne), psZero, psZero) rfl
    have e2 : psi (mulX (mulY psOne), mulX psZero, mulX psZero) =
        mulX (psi (mulY psOne, psZero, psZero)) :=
      hx (mulY psOne, psZero, psZero) rfl
    have e3 : psi (mulX (mulX (mulY psOne)), mulX psZero, mulX psZero) =
        mulX (psi (mulX (mulY psOne), psZero, psZero)) :=
      hx (mulX (mulY psOne), psZero, psZero) rfl
    rw [zY, c3] at e1
    rw [zX] at e2 e3
    have key : mulY (psi (mulX (mulX psOne), psZero, psZero)) =
        mulX (mulX (psi (mulY psOne, psZero, psZero))) := by
      rw [← e1, e3, e2]
    funext i j
    rcases i with _ | _ | i
    · exact (congrFun (congrFun key 0) (j + 1)).symm
    · exact (congrFun (congrFun key 1) (j + 1)).symm
    · rfl
  · funext i j
    rfl
  · intro t ht h
    have h1 : t.1 0 0 = 0 := ht
    rw [h] at h1
    have h2 : (1 : Int) = 0 := h1
    omega

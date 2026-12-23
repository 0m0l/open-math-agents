import OMAStatements.S_mo_30350

noncomputable section

namespace OMA_mo_30350_Proof

open OMA.S_mo_30350

/-! ### Helper lemmas for `KaehlerDiff` -/

private def kDiff {R : Type} [CommRing R] (a b : R) : KaehlerDiff R :=
  Quot.mk _ (KaehlerExpr.diff a b)

private lemma kDiff_add_left {R : Type} [CommRing R] (a₁ a₂ b : R) :
    kDiff (a₁ + a₂) b = kDiff a₁ b + kDiff a₂ b :=
  Quot.sound (KaehlerRel.add_left a₁ a₂ b)

private lemma kDiff_add_right {R : Type} [CommRing R] (a b₁ b₂ : R) :
    kDiff a (b₁ + b₂) = kDiff a b₁ + kDiff a b₂ :=
  Quot.sound (KaehlerRel.add_right a b₁ b₂)

private lemma kDiff_leibniz {R : Type} [CommRing R] (a b c : R) :
    kDiff a (b * c) = kDiff (a * b) c + kDiff (a * c) b :=
  Quot.sound (KaehlerRel.leibniz a b c)

private lemma kDiff_zero_left {R : Type} [CommRing R] (b : R) : kDiff (0 : R) b = 0 := by
  have h : kDiff (0 : R) b + kDiff (0 : R) b = kDiff (0 : R) b := by
    rw [← kDiff_add_left, zero_add]
  have h' := congrArg (· + -kDiff (0 : R) b) h
  simpa [add_assoc] using h'

private lemma kDiff_zero_right {R : Type} [CommRing R] (a : R) : kDiff a (0 : R) = 0 := by
  have h : kDiff a (0 : R) + kDiff a (0 : R) = kDiff a (0 : R) := by
    rw [← kDiff_add_right, zero_add]
  have h' := congrArg (· + -kDiff a (0 : R)) h
  simpa [add_assoc] using h'

private lemma kDiff_neg_left {R : Type} [CommRing R] (a b : R) :
    kDiff (-a) b = -kDiff a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← kDiff_add_left, neg_add_cancel, kDiff_zero_left]

private lemma kDiff_neg_right {R : Type} [CommRing R] (a b : R) :
    kDiff a (-b) = -kDiff a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← kDiff_add_right, neg_add_cancel, kDiff_zero_right]

/-! ### Part 1: van der Kallen's isomorphism `RelK2Dual R ≃+ KaehlerDiff R` -/

private def phiExpr {R : Type} [CommRing R] : RelK2Expr R → KaehlerDiff R
  | .zero => 0
  | .add a b => phiExpr a + phiExpr b
  | .neg a => -phiExpr a
  | .sym x y _ => kDiff x.eps y.re - kDiff y.eps x.re

private def phi {R : Type} [CommRing R] : RelK2Dual R →+ KaehlerDiff R where
  toFun := Quot.lift phiExpr (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
    | neg_congr _ ih => exact congrArg Neg.neg ih
    | add_assoc _ _ _ => exact add_assoc _ _ _
    | zero_add _ => exact zero_add _
    | add_comm _ _ => exact add_comm _ _
    | neg_add_cancel _ => exact neg_add_cancel _
    | ds1 x y _ _ =>
        simp only [phiExpr, DualNum.neg, kDiff_neg_left, kDiff_neg_right, neg_neg]
        rw [sub_add_sub_cancel, sub_self]
    | ds2 x y z hxy hxz _ =>
        simp only [phiExpr, DualNum.add, DualNum.mul]
        rcases hxy with hx | hy
        · simp only [hx, zero_mul, add_zero, kDiff_zero_right, sub_zero, kDiff_add_right]
        · rcases hxz with hx | hz
          · simp only [hx, zero_mul, add_zero, kDiff_zero_right, sub_zero, kDiff_add_right]
          · simp only [hy, hz, zero_mul, mul_zero, add_zero, kDiff_zero_right,
              zero_sub, kDiff_add_left, neg_add]
    | ds3 x y z _ _ _ =>
        simp only [phiExpr, DualNum.mul, kDiff_leibniz, kDiff_add_left]
        have h3 : kDiff (z.eps * x.re) y.re = kDiff (x.re * z.eps) y.re := by rw [mul_comm]
        have h4 : kDiff (y.eps * x.re) z.re = kDiff (x.re * y.eps) z.re := by rw [mul_comm]
        have h5 : kDiff (z.eps * y.re) x.re = kDiff (y.re * z.eps) x.re := by rw [mul_comm]
        have h6 : kDiff (y.eps * z.re) x.re = kDiff (z.re * y.eps) x.re := by rw [mul_comm]
        rw [h3, h4, h5, h6]
        have hcancel : ∀ a b c d e f : KaehlerDiff R,
            a + b - (c + d) = (e + a - (f + c)) + (f + b - (e + d)) := by
          intro a b c d e f
          simp only [sub_eq_add_neg, neg_add]
          rw [add_assoc e a, add_comm a (-f + -c), ← add_assoc e (-f + -c),
            add_assoc f b, add_comm b (-e + -d), ← add_assoc f (-e + -d)]
          simp only [add_assoc, add_left_comm, add_comm]
          have h1 : e + (-e + (-f + (f + (a + (b + (-c + -d)))))) = a + (b + (-c + -d)) := by
            rw [add_neg_cancel_left, neg_add_cancel_left]
          simpa only [add_assoc, add_left_comm, add_comm] using h1.symm
        exact hcancel _ _ _ _ _ _)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private def rSym {R : Type} [CommRing R] (x y : DualNum R) (h : x.re = 0 ∨ y.re = 0) :
    RelK2Dual R :=
  Quot.mk _ (RelK2Expr.sym x y h)

private lemma rSym_ds1 {R : Type} [CommRing R] (x y : DualNum R)
    (h : x.re = 0 ∨ y.re = 0)
    (h' : (DualNum.neg y).re = 0 ∨ (DualNum.neg x).re = 0) :
    rSym x y h + rSym (DualNum.neg y) (DualNum.neg x) h' = 0 :=
  Quot.sound (RelK2Rel.ds1 x y h h')

private lemma rSym_ds2 {R : Type} [CommRing R] (x y z : DualNum R)
    (hxy : x.re = 0 ∨ y.re = 0) (hxz : x.re = 0 ∨ z.re = 0)
    (hxyz : x.re = 0 ∨
      (DualNum.add (DualNum.add y z) (DualNum.mul x (DualNum.mul y z))).re = 0) :
    rSym x y hxy + rSym x z hxz =
      rSym x (DualNum.add (DualNum.add y z) (DualNum.mul x (DualNum.mul y z))) hxyz :=
  Quot.sound (RelK2Rel.ds2 x y z hxy hxz hxyz)

private lemma rSym_ds3 {R : Type} [CommRing R] (x y z : DualNum R)
    (h1 : x.re = 0 ∨ (DualNum.mul y z).re = 0)
    (h2 : (DualNum.mul x y).re = 0 ∨ z.re = 0)
    (h3 : (DualNum.mul x z).re = 0 ∨ y.re = 0) :
    rSym x (DualNum.mul y z) h1 =
      rSym (DualNum.mul x y) z h2 + rSym (DualNum.mul x z) y h3 :=
  Quot.sound (RelK2Rel.ds3 x y z h1 h2 h3)

private lemma rSym_zero_right {R : Type} [CommRing R] (x : DualNum R) :
    rSym x ⟨0, 0⟩ (Or.inr rfl) = 0 := by
  have h := rSym_ds2 x ⟨0, 0⟩ ⟨0, 0⟩ (Or.inr rfl) (Or.inr rfl) (Or.inr (by simp [DualNum.add, DualNum.mul]))
  have h0 : DualNum.add (DualNum.add ⟨(0 : R), 0⟩ ⟨0, 0⟩)
      (DualNum.mul x (DualNum.mul ⟨0, 0⟩ ⟨0, 0⟩)) = ⟨0, 0⟩ := by
    simp [DualNum.add, DualNum.mul, add_comm]
  simp only [h0] at h
  have h' := congrArg (· + -rSym x ⟨0, 0⟩ (Or.inr rfl)) h
  simpa [add_assoc] using h'

private lemma rSym_zero_left {R : Type} [CommRing R] (y : DualNum R) :
    rSym ⟨0, 0⟩ y (Or.inl rfl) = 0 := by
  have h := rSym_ds1 ⟨0, 0⟩ y (Or.inl rfl) (Or.inr (by simp [DualNum.neg]))
  have h0 : DualNum.neg ⟨(0 : R), 0⟩ = ⟨0, 0⟩ := by simp [DualNum.neg]
  simp only [h0, rSym_zero_right, add_zero] at h
  exact h

private lemma rSym_eps_eps_add {R : Type} [CommRing R] (a b c : R) :
    rSym ⟨0, a⟩ ⟨0, b⟩ (Or.inl rfl) + rSym ⟨0, a⟩ ⟨0, c⟩ (Or.inl rfl) =
      rSym ⟨0, a⟩ ⟨0, b + c⟩ (Or.inl rfl) := by
  have h := rSym_ds2 ⟨0, a⟩ ⟨0, b⟩ ⟨0, c⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have heq : DualNum.add (DualNum.add ⟨(0 : R), b⟩ ⟨0, c⟩)
      (DualNum.mul ⟨0, a⟩ (DualNum.mul ⟨0, b⟩ ⟨0, c⟩)) = ⟨0, b + c⟩ := by
    simp [DualNum.add, DualNum.mul, add_comm]
  simpa only [heq] using h

private lemma rSym_eps_eps_eq_one {R : Type} [CommRing R] (a c : R) :
    rSym ⟨0, a⟩ ⟨0, c⟩ (Or.inl rfl) = rSym ⟨0, 1⟩ ⟨0, a * c⟩ (Or.inl rfl) := by
  have h := rSym_ds3 ⟨0, (1 : R)⟩ ⟨a, 0⟩ ⟨0, c⟩ (Or.inl rfl)
    (Or.inl (by simp [DualNum.mul])) (Or.inl (by simp [DualNum.mul]))
  have h1 : DualNum.mul ⟨a, (0 : R)⟩ ⟨0, c⟩ = ⟨0, a * c⟩ := by simp [DualNum.mul]
  have h2 : DualNum.mul ⟨(0 : R), 1⟩ ⟨a, 0⟩ = ⟨0, a⟩ := by simp [DualNum.mul]
  have h3 : DualNum.mul ⟨(0 : R), 1⟩ ⟨0, c⟩ = ⟨0, 0⟩ := by simp [DualNum.mul]
  simp only [h1, h2, h3, rSym_zero_left, add_zero] at h
  exact h.symm

private lemma rSym_eps_eps_zero (R : CommRing2) (a c : R.carrier) :
    rSym ⟨0, a⟩ ⟨0, c⟩ (Or.inl rfl) = 0 := by
  have h2 : ∀ x : R.carrier,
      rSym ⟨0, 1⟩ ⟨0, x⟩ (Or.inl rfl) + rSym ⟨0, 1⟩ ⟨0, x⟩ (Or.inl rfl) = 0 := by
    intro x
    have h1 := rSym_ds1 ⟨0, (1 : R.carrier)⟩ ⟨0, x⟩ (Or.inl rfl) (Or.inl (by simp [DualNum.neg]))
    have hneg1 : DualNum.neg ⟨(0 : R.carrier), x⟩ = ⟨0, -x⟩ := by simp [DualNum.neg]
    have hneg2 : DualNum.neg ⟨(0 : R.carrier), 1⟩ = ⟨0, -1⟩ := by simp [DualNum.neg]
    simp only [hneg1, hneg2] at h1
    rw [rSym_eps_eps_eq_one (-x) (-1), neg_mul_neg, mul_one] at h1
    exact h1
  rcases R.two_isUnit with ⟨u, hu⟩
  have hmul : ((u⁻¹ : R.carrierˣ) : R.carrier) * (a * c) +
      ((u⁻¹ : R.carrierˣ) : R.carrier) * (a * c) = a * c := by
    calc ((u⁻¹ : R.carrierˣ) : R.carrier) * (a * c) + ((u⁻¹ : R.carrierˣ) : R.carrier) * (a * c)
        = (2 * ((u⁻¹ : R.carrierˣ) : R.carrier)) * (a * c) := by ring
      _ = ((u : R.carrier) * ((u⁻¹ : R.carrierˣ) : R.carrier)) * (a * c) := by rw [hu]
      _ = 1 * (a * c) := by rw [Units.mul_inv]
      _ = a * c := one_mul _
  rw [rSym_eps_eps_eq_one a c, ← hmul, ← rSym_eps_eps_add, h2]

private lemma rSym_eps_drop (R : CommRing2) (a b c : R.carrier) :
    rSym ⟨0, a⟩ ⟨b, c⟩ (Or.inl rfl) = rSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  have h := rSym_ds2 ⟨0, a⟩ ⟨b, 0⟩ ⟨0, c⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have heq : DualNum.add (DualNum.add ⟨b, (0 : R.carrier)⟩ ⟨0, c⟩)
      (DualNum.mul ⟨0, a⟩ (DualNum.mul ⟨b, 0⟩ ⟨0, c⟩)) = ⟨b, c⟩ := by
    simp [DualNum.add, DualNum.mul, add_comm]
  simp only [heq, rSym_eps_eps_zero R, add_zero] at h
  exact h.symm

private lemma rSym_eps_add_left {R : Type} [CommRing R] (a₁ a₂ b : R) :
    rSym ⟨0, a₁ + a₂⟩ ⟨b, 0⟩ (Or.inl rfl) =
      rSym ⟨0, a₁⟩ ⟨b, 0⟩ (Or.inl rfl) + rSym ⟨0, a₂⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  have hneg : ∀ a : R, rSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) =
      -rSym ⟨-b, 0⟩ ⟨0, -a⟩ (Or.inr rfl) := by
    intro a
    have h := rSym_ds1 ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) (Or.inr (by simp [DualNum.neg]))
    have h1 : DualNum.neg ⟨b, (0 : R)⟩ = ⟨-b, 0⟩ := by simp [DualNum.neg]
    have h2 : DualNum.neg ⟨(0 : R), a⟩ = ⟨0, -a⟩ := by simp [DualNum.neg]
    simp only [h1, h2] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hneg (a₁ + a₂), hneg a₁, hneg a₂, ← neg_add]
  congr 1
  have h := rSym_ds2 ⟨-b, 0⟩ ⟨0, -a₁⟩ ⟨0, -a₂⟩ (Or.inr rfl) (Or.inr rfl)
    (Or.inr (by simp [DualNum.add, DualNum.mul]))
  have heq : DualNum.add (DualNum.add ⟨(0 : R), -a₁⟩ ⟨0, -a₂⟩)
      (DualNum.mul ⟨-b, 0⟩ (DualNum.mul ⟨0, -a₁⟩ ⟨0, -a₂⟩)) = ⟨0, -(a₁ + a₂)⟩ := by
    simp [DualNum.add, DualNum.mul, add_comm]
  simpa only [heq] using h.symm

private def psiExpr (R : CommRing2) : KaehlerExpr R.carrier → RelK2Dual R.carrier
  | .zero => 0
  | .add a b => psiExpr R a + psiExpr R b
  | .neg a => -psiExpr R a
  | .diff a b => rSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl)

private def psi (R : CommRing2) : KaehlerDiff R.carrier →+ RelK2Dual R.carrier where
  toFun := Quot.lift (psiExpr R) (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
    | neg_congr _ ih => exact congrArg Neg.neg ih
    | add_assoc _ _ _ => exact add_assoc _ _ _
    | zero_add _ => exact zero_add _
    | add_comm _ _ => exact add_comm _ _
    | neg_add_cancel _ => exact neg_add_cancel _
    | add_left a₁ a₂ b => exact rSym_eps_add_left a₁ a₂ b
    | add_right a b₁ b₂ =>
        have h := rSym_ds2 ⟨0, a⟩ ⟨b₁, 0⟩ ⟨b₂, 0⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        have heq : DualNum.add (DualNum.add ⟨b₁, (0 : R.carrier)⟩ ⟨b₂, 0⟩)
            (DualNum.mul ⟨0, a⟩ (DualNum.mul ⟨b₁, 0⟩ ⟨b₂, 0⟩)) = ⟨b₁ + b₂, a * (b₁ * b₂)⟩ := by
          simp [DualNum.add, DualNum.mul, add_comm]
        simp only [heq, rSym_eps_drop R] at h
        exact h.symm
    | leibniz a b c =>
        have h := rSym_ds3 ⟨0, a⟩ ⟨b, 0⟩ ⟨c, 0⟩ (Or.inl rfl)
          (Or.inl (by simp [DualNum.mul])) (Or.inl (by simp [DualNum.mul]))
        have h1 : DualNum.mul ⟨b, (0 : R.carrier)⟩ ⟨c, 0⟩ = ⟨b * c, 0⟩ := by simp [DualNum.mul]
        have h2 : DualNum.mul ⟨(0 : R.carrier), a⟩ ⟨b, 0⟩ = ⟨0, a * b⟩ := by
          simp [DualNum.mul, mul_comm]
        have h3 : DualNum.mul ⟨(0 : R.carrier), a⟩ ⟨c, 0⟩ = ⟨0, a * c⟩ := by
          simp [DualNum.mul, mul_comm]
        simp only [h1, h2, h3] at h
        exact h)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private def vanDerKallenEquiv (R : CommRing2) : RelK2Dual R.carrier ≃+ KaehlerDiff R.carrier where
  toFun := phi
  invFun := psi R
  map_add' := phi.map_add
  left_inv x := by
    refine Quot.inductionOn x fun e => ?_
    induction e with
    | zero => rfl
    | add a b iha ihb =>
        change psi R (phi (Quot.mk _ a) + phi (Quot.mk _ b)) =
          Quot.mk _ a + Quot.mk _ b
        rw [map_add, iha, ihb]
    | neg a iha =>
        change psi R (-phi (Quot.mk _ a)) = -Quot.mk _ a
        rw [map_neg, iha]
    | sym x y h =>
        rcases h with hx | hy
        · cases x with
          | mk x0 x1 =>
            dsimp at hx
            subst hx
            change psi R (kDiff x1 y.re - kDiff y.eps 0) = rSym ⟨0, x1⟩ y (Or.inl rfl)
            rw [kDiff_zero_right, sub_zero]
            exact (rSym_eps_drop R x1 y.re y.eps).symm
        · cases y with
          | mk y0 y1 =>
            dsimp at hy
            subst hy
            change psi R (kDiff x.eps 0 - kDiff y1 x.re) = rSym x ⟨0, y1⟩ (Or.inr rfl)
            rw [kDiff_zero_right, zero_sub, map_neg]
            have h1 := rSym_ds1 x ⟨0, y1⟩ (Or.inr rfl) (Or.inl (by simp [DualNum.neg]))
            have hneg1 : DualNum.neg ⟨(0 : R.carrier), y1⟩ = ⟨0, -y1⟩ := by simp [DualNum.neg]
            have hneg2 : DualNum.neg x = ⟨-x.re, -x.eps⟩ := rfl
            simp only [hneg1, hneg2] at h1
            rw [rSym_eps_drop R (-y1) (-x.re) (-x.eps)] at h1
            have hneg_eq : rSym ⟨0, -y1⟩ ⟨-x.re, 0⟩ (Or.inl rfl) =
                rSym ⟨0, y1⟩ ⟨x.re, 0⟩ (Or.inl rfl) := by
              have h2 : psi R (kDiff (-y1) (-x.re)) = psi R (kDiff y1 x.re) := by
                rw [kDiff_neg_left, kDiff_neg_right, neg_neg]
              exact h2
            rw [hneg_eq] at h1
            exact (eq_neg_of_add_eq_zero_left h1).symm
  right_inv x := by
    refine Quot.inductionOn x fun e => ?_
    induction e with
    | zero => rfl
    | add a b iha ihb =>
        change phi (psi R (Quot.mk _ a) + psi R (Quot.mk _ b)) =
          Quot.mk _ a + Quot.mk _ b
        rw [map_add, iha, ihb]
    | neg a iha =>
        change phi (-psi R (Quot.mk _ a)) = -Quot.mk _ a
        rw [map_neg, iha]
    | diff a b =>
        change kDiff a b - kDiff 0 0 = kDiff a b
        rw [kDiff_zero_right, sub_zero]

private lemma vanDerKallen_natural {R S : CommRing2} (f : R.carrier →+* S.carrier)
    (x : RelK2Dual R.carrier) :
    vanDerKallenEquiv S (RelK2Dual.map f x) = KaehlerDiff.map f (vanDerKallenEquiv R x) := by
  refine Quot.inductionOn x fun e => ?_
  induction e with
  | zero => rfl
  | add a b iha ihb =>
      change phi (RelK2Dual.map f (Quot.mk _ a) + RelK2Dual.map f (Quot.mk _ b)) =
        KaehlerDiff.map f (phi (Quot.mk _ a) + phi (Quot.mk _ b))
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) iha ihb
  | neg a iha =>
      change phi (-RelK2Dual.map f (Quot.mk _ a)) = KaehlerDiff.map f (-phi (Quot.mk _ a))
      rw [map_neg, map_neg]
      exact congrArg Neg.neg iha
  | sym x y h =>
      change kDiff (f x.eps) (f y.re) - kDiff (f y.eps) (f x.re) =
        KaehlerDiff.map f (kDiff x.eps y.re - kDiff y.eps x.re)
      rw [map_sub]
      rfl

/-! ### Part 2: Global Cech H^2 splitting -/

private def cechH2Map {I : Type} {F G : PresheafAb I}
    (η : ∀ s, F.obj s →+ G.obj s)
    (hnat : ∀ (s t : List I) (h : ∀ i, i ∈ s → i ∈ t) (x : F.obj s),
      η t (F.res s t h x) = G.res s t h (η s x)) :
    CechH2 F →+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => η [i, j, k] (β.1 i j k), fun i j k l => by
      have h := congrArg (η [i, j, k, l]) (β.2 i j k l)
      simp only [cechD2, map_sub, map_add, map_zero, hnat] at h ⊢
      exact h⟩)
    (fun β₁ β₂ ⟨α, hα⟩ => Quot.sound ⟨fun i j => η [i, j] (α i j), fun i j k => by
      have h := congrArg (η [i, j, k]) (hα i j k)
      simp only [cechD1, map_sub, map_add, hnat] at h ⊢
      exact h⟩)
  map_zero' := Quot.sound ⟨fun _ _ => 0, fun i j k => by simp [cechD1]⟩
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by simp [cechD1]⟩

private def cechH2ProdTo {I : Type} (F G : PresheafAb I) :
    CechH2 (ProdPresheaf F G) → CechH2 F × CechH2 G :=
  Quot.lift
    (fun β =>
      (Quot.mk _ ⟨fun i j k => (β.1 i j k).1, fun i j k l => congrArg Prod.fst (β.2 i j k l)⟩,
       Quot.mk _ ⟨fun i j k => (β.1 i j k).2, fun i j k l => congrArg Prod.snd (β.2 i j k l)⟩))
    (fun β₁ β₂ ⟨α, hα⟩ => Prod.ext
      (Quot.sound ⟨fun i j => (α i j).1, fun i j k => congrArg Prod.fst (hα i j k)⟩)
      (Quot.sound ⟨fun i j => (α i j).2, fun i j k => congrArg Prod.snd (hα i j k)⟩))

private def cechH2ProdInv {I : Type} (F G : PresheafAb I) (p : CechH2 F × CechH2 G) :
    CechH2 (ProdPresheaf F G) :=
  Quot.lift₂
    (fun β₁ β₂ => Quot.mk _ ⟨fun i j k => (β₁.1 i j k, β₂.1 i j k),
      fun i j k l => Prod.ext (β₁.2 i j k l) (β₂.2 i j k l)⟩)
    (fun β₁ _ _ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (0, α i j),
      fun i j k => Prod.ext
        (by change β₁.1 i j k - β₁.1 i j k =
              F.res _ _ _ 0 - F.res _ _ _ 0 + F.res _ _ _ 0
            simp)
        (hα i j k)⟩)
    (fun _ _ β₃ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (α i j, 0),
      fun i j k => Prod.ext
        (hα i j k)
        (by change β₃.1 i j k - β₃.1 i j k =
              G.res _ _ _ 0 - G.res _ _ _ 0 + G.res _ _ _ 0
            simp)⟩)
    p.1 p.2

private def cechH2ProdEquiv {I : Type} (F G : PresheafAb I) :
    CechH2 (ProdPresheaf F G) ≃+ (CechH2 F × CechH2 G) where
  toFun := cechH2ProdTo F G
  invFun := cechH2ProdInv F G
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv := fun ⟨p1, p2⟩ => Quot.inductionOn p1 fun _ => Quot.inductionOn p2 fun _ => rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private def cechH2RelK2Equiv {I : Type} (O : PresheafRing I) :
    CechH2 (RelK2Presheaf O) ≃+ CechH2 (KaehlerPresheaf O) :=
  let toF := cechH2Map (F := RelK2Presheaf O) (G := KaehlerPresheaf O)
    (fun s => (vanDerKallenEquiv (O.obj s)).toAddMonoidHom)
    (fun s t h x => vanDerKallen_natural (O.res s t h) x)
  let invF := cechH2Map (F := KaehlerPresheaf O) (G := RelK2Presheaf O)
    (fun s => (vanDerKallenEquiv (O.obj s)).symm.toAddMonoidHom)
    (fun s t h y => by
      apply (vanDerKallenEquiv (O.obj t)).injective
      change vanDerKallenEquiv (O.obj t) ((vanDerKallenEquiv (O.obj t)).symm (KaehlerDiff.map (O.res s t h) y)) =
        vanDerKallenEquiv (O.obj t) (RelK2Dual.map (O.res s t h) ((vanDerKallenEquiv (O.obj s)).symm y))
      have h1 : vanDerKallenEquiv (O.obj s) ((vanDerKallenEquiv (O.obj s)).symm y) = y :=
        (vanDerKallenEquiv (O.obj s)).apply_symm_apply y
      rw [(vanDerKallenEquiv (O.obj t)).apply_symm_apply, vanDerKallen_natural, h1])
  { toFun := toF
    invFun := invF
    map_add' := toF.map_add
    left_inv := fun x => Quot.inductionOn x fun β =>
      Quot.sound ⟨fun _ _ => 0, fun i j k =>
        (sub_eq_zero.mpr ((vanDerKallenEquiv (O.obj [i, j, k])).symm_apply_apply (β.1 i j k))).trans
          (by simp [cechD1]; rfl)⟩
    right_inv := fun x => Quot.inductionOn x fun β =>
      Quot.sound ⟨fun _ _ => 0, fun i j k =>
        (sub_eq_zero.mpr ((vanDerKallenEquiv (O.obj [i, j, k])).apply_symm_apply (β.1 i j k))).trans
          (by simp [cechD1]; rfl)⟩ }

private theorem part2 (I : Type) (O : PresheafRing I) (K2X : PresheafAb I) :
    (∃ e : CechH2 (ProdPresheaf K2X (RelK2Presheaf O)) ≃+
           (CechH2 K2X × CechH2 (KaehlerPresheaf O)),
      ∀ x, (e x).1 = cechH2Fst K2X (RelK2Presheaf O) x) ∧
    Function.Surjective (cechH2Fst K2X (RelK2Presheaf O)) ∧
    (Function.Injective (cechH2Fst K2X (RelK2Presheaf O)) ↔
      ∀ ω : CechH2 (KaehlerPresheaf O), ω = 0) := by
  let e : CechH2 (ProdPresheaf K2X (RelK2Presheaf O)) ≃+
      (CechH2 K2X × CechH2 (KaehlerPresheaf O)) :=
    (cechH2ProdEquiv K2X (RelK2Presheaf O)).trans
      (AddEquiv.prodCongr (AddEquiv.refl (CechH2 K2X)) (cechH2RelK2Equiv O))
  have he1 : ∀ x, (e x).1 = cechH2Fst K2X (RelK2Presheaf O) x := fun x =>
    Quot.inductionOn x fun _ => rfl
  refine ⟨⟨e, he1⟩, ?_, ?_⟩
  · intro y
    refine ⟨e.symm (y, 0), ?_⟩
    rw [← he1, e.apply_symm_apply]
  · constructor
    · intro hinj ω
      have h1 : cechH2Fst K2X (RelK2Presheaf O) (e.symm (0, ω)) =
          cechH2Fst K2X (RelK2Presheaf O) (e.symm (0, 0)) := by
        rw [← he1, ← he1, e.apply_symm_apply, e.apply_symm_apply]
      have h2 := congrArg (fun z => (e z).2) (hinj h1)
      simpa using h2
    · intro hzero x y hxy
      apply e.injective
      exact Prod.ext (by rw [he1, he1, hxy]) (by rw [hzero (e x).2, hzero (e y).2])

/-! ### Part 3: Non-triviality on `Polynomial ℚ` -/

private def evalDerivExpr : KaehlerExpr (Polynomial ℚ) → Polynomial ℚ
  | .zero => 0
  | .add a b => evalDerivExpr a + evalDerivExpr b
  | .neg a => -evalDerivExpr a
  | .diff a b => a * Polynomial.derivative b

private def evalDeriv : KaehlerDiff (Polynomial ℚ) →+ Polynomial ℚ where
  toFun := Quot.lift evalDerivExpr (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
    | neg_congr _ ih => exact congrArg Neg.neg ih
    | add_assoc _ _ _ => exact add_assoc _ _ _
    | zero_add _ => exact zero_add _
    | add_comm _ _ => exact add_comm _ _
    | neg_add_cancel _ => exact neg_add_cancel _
    | add_left a₁ a₂ b =>
        simp only [evalDerivExpr, add_mul]
    | add_right a b₁ b₂ =>
        simp only [evalDerivExpr, map_add, mul_add]
    | leibniz a b c =>
        simp only [evalDerivExpr, Polynomial.derivative_mul]
        ring)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private theorem part3 : ∃ x : RelK2Dual (Polynomial ℚ), x ≠ 0 := by
  let x : RelK2Dual (Polynomial ℚ) := rSym ⟨0, 1⟩ ⟨Polynomial.X, 0⟩ (Or.inl rfl)
  refine ⟨x, fun hx => ?_⟩
  have h1 : evalDeriv (phi x) = evalDeriv (phi 0) := congrArg (fun z => evalDeriv (phi z)) hx
  have h0 : evalDeriv (phi (0 : RelK2Dual (Polynomial ℚ))) = 0 := by simp
  have hx' : evalDeriv (phi x) = 1 := by
    change evalDeriv (kDiff 1 Polynomial.X - kDiff 0 0) = 1
    rw [kDiff_zero_right, sub_zero]
    change (1 : Polynomial ℚ) * Polynomial.derivative Polynomial.X = 1
    simp
  rw [hx', h0] at h1
  exact one_ne_zero h1

end OMA_mo_30350_Proof

theorem OMA.solution : type_of% @OMA.S_mo_30350.main :=
  ⟨⟨OMA_mo_30350_Proof.vanDerKallenEquiv, OMA_mo_30350_Proof.vanDerKallen_natural⟩,
   OMA_mo_30350_Proof.part2,
   OMA_mo_30350_Proof.part3⟩

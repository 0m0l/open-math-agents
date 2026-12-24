import OMAStatements.S_mo_380168
import Mathlib
-- Credit: @pankajarm

namespace OMA.X97w4d
open OMA.S_mo_380168

instance instAddF (A : FilteredDGA) : Add A.Carrier := ⟨A.add⟩
instance instZeroF (A : FilteredDGA) : Zero A.Carrier := ⟨A.zero⟩
instance instNegF (A : FilteredDGA) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : FilteredDGA) : AddCommGroup A.Carrier :=
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

theorem eadd (A : FilteredDGA) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem eneg (A : FilteredDGA) (x : A.Carrier) : A.neg x = -x := rfl
theorem ezero (A : FilteredDGA) : A.zero = (0 : A.Carrier) := rfl
theorem esub (A : FilteredDGA) (x y : A.Carrier) : A.sub x y = x - y := by
  rw [sub_eq_add_neg]; rfl

theorem mul_zero' (A : FilteredDGA) (x : A.Carrier) : A.mul x 0 = 0 := by
  have h := A.mul_add x 0 0
  rw [eadd, eadd, add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem zero_mul' (A : FilteredDGA) (x : A.Carrier) : A.mul 0 x = 0 := by
  have h := A.add_mul 0 0 x
  rw [eadd, eadd, add_zero] at h
  exact (add_eq_left.mp h.symm)

instance instNUR (A : FilteredDGA) : NonUnitalRing A.Carrier where
  mul := A.mul
  left_distrib := A.mul_add
  right_distrib := A.add_mul
  zero_mul := zero_mul' A
  mul_zero := mul_zero' A
  mul_assoc := A.mul_assoc

theorem emul (A : FilteredDGA) (x y : A.Carrier) : A.mul x y = x * y := rfl

theorem d_add' (A : FilteredDGA) (x y : A.Carrier) : A.d (x + y) = A.d x + A.d y := A.d_add x y

theorem d_zero' (A : FilteredDGA) : A.d 0 = 0 := by
  have h := d_add' A 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem d_neg' (A : FilteredDGA) (x : A.Carrier) : A.d (-x) = - A.d x := by
  have h := d_add' A (-x) x
  rw [neg_add_cancel, d_zero'] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem d_sub' (A : FilteredDGA) (x y : A.Carrier) : A.d (x - y) = A.d x - A.d y := by
  rw [sub_eq_add_neg, d_add', d_neg', ← sub_eq_add_neg]

theorem d_mul' (A : FilteredDGA) (p : Int) (x y : A.Carrier) (h : A.HasDeg p x) :
    A.d (x * y) = A.d x * y + (if p % 2 = 0 then x * A.d y else -(x * A.d y)) := by
  have := A.d_mul p x y h
  rw [emul, eadd, emul, emul] at this
  rw [this]
  split_ifs <;> simp [eneg]

theorem sgn_eq (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.sgn p x = if p % 2 = 0 then x else -x := rfl

theorem d_sgn (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.d (A.sgn p x) = A.sgn p (A.d x) := by
  rw [sgn_eq, sgn_eq]; split_ifs
  · rfl
  · exact d_neg' A x

theorem deg_cast (A : FilteredDGA) {p q : Int} {x : A.Carrier} (h : A.HasDeg p x) (e : p = q) :
    A.HasDeg q x := e ▸ h

theorem deg_sgn (A : FilteredDGA) (k p : Int) (x : A.Carrier) (h : A.HasDeg p x) :
    A.HasDeg p (A.sgn k x) := by
  rw [sgn_eq]; split_ifs
  · exact h
  · exact A.deg_neg p x h

theorem filt_le (A : FilteredDGA) {p q : Int} {x : A.Carrier} (h : A.Filt p x) (e : q ≤ p) :
    A.Filt q x := A.filt_mono q p x e h

theorem filt_sgn (A : FilteredDGA) (k p : Int) (x : A.Carrier) (h : A.Filt p x) :
    A.Filt p (A.sgn k x) := by
  rw [sgn_eq]; split_ifs
  · exact h
  · exact A.filt_neg p x h

theorem filt_sub (A : FilteredDGA) (p : Int) (x y : A.Carrier) (hx : A.Filt p x) (hy : A.Filt p y) :
    A.Filt p (A.sub x y) := A.filt_add p x _ hx (A.filt_neg p y hy)

theorem filt_mul' (A : FilteredDGA) {p q r : Int} {x y : A.Carrier} (hx : A.Filt p x)
    (hy : A.Filt q y) (e : r ≤ p + q) : A.Filt r (A.mul x y) :=
  filt_le A (A.filt_mul p q x y hx hy) e

theorem t1 : MasseyCocycleTheorem := by
  intro A d1 d2 d3 a1 a2 a3 u v h1 h2 h3 hu hv da1 da2 da3 du dv
  constructor
  · unfold FilteredDGA.masseyRep
    apply A.deg_add
    · exact deg_sgn A _ _ _ (deg_cast A (A.deg_mul _ _ _ _ h1 hv) (by ring))
    · exact deg_cast A (A.deg_mul _ _ _ _ hu h3) (by ring)
  · unfold FilteredDGA.masseyRep
    rw [eadd, d_add', d_sgn, emul, emul, d_mul' A d1 a1 v h1, d_mul' A _ u a3 hu]
    rw [emul] at du dv
    rw [da1, da3, dv, du, ezero, sgn_eq]
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    split_ifs <;> first | omega | simp [mul_assoc]

theorem t2 : MayMasseyLeibnizTheorem := by
  intro A d1 d2 d3 p1 p2 p3 r s a1 a2 a3 u v h1 h2 h3 hu hv du dv
  have hdm : A.d (A.masseyRep d1 a1 a3 u v) =
      A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))) := by
    unfold FilteredDGA.masseyRep
    rw [eadd, d_add', d_sgn, emul, emul, d_mul' A d1 a1 v h1, d_mul' A _ u a3 hu]
    rw [emul] at du dv
    rw [dv, du, sgn_eq, sgn_eq, sgn_eq, emul, emul, eadd]
    split_ifs <;> first | omega | (simp only [neg_add, neg_neg, mul_assoc]; abel)
  refine ⟨hdm, ?_⟩
  · intro ha1 ha2 ha3 hfu hfv
    unfold FilteredDGA.InZr at *
    constructor
    · unfold FilteredDGA.masseyRep
      apply A.filt_add
      · exact filt_sgn A _ _ _ (filt_mul' A ha1.1 hfv (by omega))
      · exact filt_mul' A hfu ha3.1 (by omega)
    · rw [hdm]
      apply A.filt_add
      · exact filt_sgn A _ _ _ (filt_mul' A ha1.2 hfv (by omega))
      · exact filt_sgn A _ _ _ (filt_mul' A hfu ha3.2 (by omega))

theorem t3 : DifferentialHitsMasseyTheorem := by
  intro A e1 e2 e3 p1 p2 p3 r1 r2 r3 s1 s2 x1 x2 x3 u v h1 h2 h3 hu hv du dv
  have h12 : A.HasDeg (e1 + (e2 + 1)) (x1 * A.d x2) := A.deg_mul _ _ _ _ h1 (A.deg_d _ _ h2)
  have hxi : A.d (A.masseyTransgression e1 e2 x1 x2 x3 u v) =
      A.masseyRep (e1 + 1) (A.d x1) (A.d x3) u v := by
    unfold FilteredDGA.masseyTransgression FilteredDGA.masseyRep
    rw [eadd, d_add', d_sgn, d_sgn, esub, d_sub', emul, emul, emul, emul,
      d_mul' A _ (x1 * A.d x2) x3 h12, d_mul' A e1 x1 (A.d x2) h1, d_mul' A e1 x1 v h1,
      d_mul' A _ u x3 hu, A.d_d]
    rw [emul] at du dv
    rw [dv, du, sgn_eq, sgn_eq, sgn_eq, emul, emul, eadd, ezero]
    simp only [mul_zero, zero_mul, add_zero, neg_zero]
    split_ifs <;> first
      | omega
      | (simp only [neg_add, neg_neg, mul_assoc, mul_neg, neg_mul, mul_zero, zero_mul, add_zero,
          neg_zero, ezero, add_mul]; abel)
  refine ⟨hxi, ?_, ?_⟩
  · intro hx1 hx2 hx3 hfu hfv
    unfold FilteredDGA.InZr at *
    constructor
    · unfold FilteredDGA.masseyTransgression
      apply A.filt_add
      · exact filt_sgn A _ _ _ (filt_mul' A hx1.1 hfv (by omega))
      · apply filt_sgn
        apply filt_sub
        · exact filt_mul' A hfu hx3.1 (by omega)
        · exact filt_mul' A (filt_mul' A hx1.1 hx2.2 (le_refl _)) hx3.1 (by omega)
    · rw [hxi]
      unfold FilteredDGA.masseyRep
      apply A.filt_add
      · exact filt_sgn A _ _ _ (filt_mul' A hx1.2 hfv (by omega))
      · exact filt_mul' A hfu hx3.2 (by omega)
  · intro r s hrs hx1 hx2 hx3 hfu hfv
    unfold FilteredDGA.InZr at *
    constructor
    · unfold FilteredDGA.masseyTransgression
      apply A.filt_add
      · exact filt_sgn A _ _ _ (filt_mul' A hx1.1 hfv (by omega))
      · apply filt_sgn
        apply filt_sub
        · exact filt_mul' A hfu hx3.1 (by omega)
        · exact filt_mul' A (filt_mul' A hx1.1 hx2.2 (le_refl _)) hx3.1 (by omega)
    · rw [hxi]
      unfold FilteredDGA.masseyRep
      apply A.filt_add
      · exact filt_sgn A _ _ _ (filt_mul' A hx1.2 hfv (by omega))
      · exact filt_mul' A hfu hx3.2 (by omega)

theorem t4 : MasseyIndeterminacyTheorem := by
  intro A d1 a1 a3 u v α β
  unfold FilteredDGA.masseyRep
  rw [esub]
  simp only [eadd, emul, mul_add, add_mul, sgn_eq]
  split_ifs <;> (try simp only [neg_add]) <;> abel

abbrev V5 := Fin 5 → ZMod 2

def wmul (v w : V5) : V5 := ![0, 0, 0, v 2 * w 0 + v 0 * w 2, v 2 * w 1 + v 1 * w 2]
def wd (v : V5) : V5 := ![0, v 0, 0, 0, v 3]
def wfilt (p : Int) (v : V5) : Prop :=
  (0 < p → v 0 = 0) ∧ (2 < p → v 1 = 0) ∧ (3 < p → v 2 = 0) ∧ (3 < p → v 3 = 0) ∧
    (5 < p → v 4 = 0)

theorem two_self (z : ZMod 2) : z + z = 0 := by revert z; decide

def W : FilteredDGA where
  Carrier := V5
  zero := 0
  add := (· + ·)
  neg v := v
  mul := wmul
  d := wd
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg x := by funext i; exact two_self (x i)
  mul_assoc x y z := by funext i; fin_cases i <;> simp [wmul]
  mul_add x y z := by funext i; fin_cases i <;> simp [wmul] <;> ring
  add_mul x y z := by funext i; fin_cases i <;> simp [wmul] <;> ring
  d_add x y := by funext i; fin_cases i <;> simp [wd]
  d_d x := by funext i; fin_cases i <;> simp [wd]
  HasDeg _ _ := True
  deg_zero _ := trivial
  deg_add _ _ _ _ _ := trivial
  deg_neg _ _ _ := trivial
  deg_mul _ _ _ _ _ _ := trivial
  deg_d _ _ _ := trivial
  d_mul p x y _ := by
    rw [ite_self]
    funext i; fin_cases i <;> simp [wd, wmul] <;> ring
  Filt := wfilt
  filt_mono p q x hpq h := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨fun h => h0 (by omega), fun h => h1 (by omega), fun h => h2 (by omega),
      fun h => h3 (by omega), fun h => h4 (by omega)⟩
  filt_zero p := by simp [wfilt]
  filt_add p x y hx hy := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    obtain ⟨k0, k1, k2, k3, k4⟩ := hy
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [h0, h1, h2, h3, h4, k0, k1, k2, k3, k4, h]
  filt_neg p x h := h
  filt_d p x hx := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [wd]
    · exact h0 (by omega)
    · exact h3 (by omega)
  filt_mul p q x y hx hy := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    obtain ⟨k0, k1, k2, k3, k4⟩ := hy
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [wmul]
    · simp [wmul]
    · simp [wmul]
    · simp only [wmul]
      have e1 : x 2 * y 0 = 0 := by
        by_cases hp : 3 < p
        · simp [h2 hp]
        · simp [k0 (by omega)]
      have e2 : x 0 * y 2 = 0 := by
        by_cases hp : 0 < p
        · simp [h0 hp]
        · simp [k2 (by omega)]
      simp [e1, e2]
    · simp only [wmul]
      have e1 : x 2 * y 1 = 0 := by
        by_cases hp : 3 < p
        · simp [h2 hp]
        · simp [k1 (by omega)]
      have e2 : x 1 * y 2 = 0 := by
        by_cases hp : 2 < p
        · simp [h1 hp]
        · simp [k2 (by omega)]
      simp [e1, e2]

theorem t5 : ConcreteNonDegenerateWitness := by
  refine ⟨W, ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], 0, 0,
    trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [W, FilteredDGA.InZr, FilteredDGA.masseyRep, FilteredDGA.sgn,
      FilteredDGA.masseyTransgression, FilteredDGA.sub, wfilt, wd, wmul] <;>
    decide

end OMA.X97w4d

theorem OMA.solution : type_of% @OMA.S_mo_380168.main :=
  ⟨OMA.X97w4d.t1, OMA.X97w4d.t2, OMA.X97w4d.t3, OMA.X97w4d.t4, OMA.X97w4d.t5⟩

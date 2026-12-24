import OMAStatements.S_mo_298650
import Mathlib

open OMA.S_mo_298650
open Polynomial

namespace OMA.P_mo_298650

section Gen
variable {K : Type}

theorem bf_add_zero (F : BaseField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem bf_self (F : BaseField K) (x : K) (h : F.add x x = x) : x = F.zero := by
  have h2 := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h2
  exact h2

theorem bf_zero_mul (F : BaseField K) (a : K) : F.mul F.zero a = F.zero := by
  apply bf_self
  rw [F.mul_comm, ← F.mul_add, F.zero_add]

def bfn (F : BaseField K) : ℕ → K → K
  | 0, _ => F.zero
  | n + 1, a => F.add (bfn F n a) a

def bfz (F : BaseField K) : ℤ → K → K
  | Int.ofNat n, a => bfn F n a
  | Int.negSucc n, a => F.neg (bfn F (n + 1) a)

def ringOf (F : BaseField K) : CommRing K where
  add := F.add
  add_assoc := F.add_assoc
  zero := F.zero
  zero_add := F.zero_add
  add_zero := bf_add_zero F
  nsmul := bfn F
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  add_comm := F.add_comm
  mul := F.mul
  left_distrib := F.mul_add
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.mul_add, F.mul_comm c, F.mul_comm c]
  zero_mul := bf_zero_mul F
  mul_zero := fun a => by
    show F.mul a F.zero = F.zero
    rw [F.mul_comm]; exact bf_zero_mul F a
  mul_assoc := F.mul_assoc
  one := F.one
  one_mul := F.one_mul
  mul_one := fun a => by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  neg := F.neg
  zsmul := bfz F
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := F.neg_add_cancel
  mul_comm := F.mul_comm

noncomputable def fieldOf (F : BaseField K) : Field K :=
  letI := ringOf F
  IsField.toField ⟨⟨F.zero, F.one, fun h => F.one_ne_zero h.symm⟩, fun a b => F.mul_comm a b,
    fun {a} ha => ⟨F.inv a, F.mul_inv_cancel a ha⟩⟩

structure Compat [Field K] (F : BaseField K) : Prop where
  zero : F.zero = 0
  one : F.one = 1
  add : ∀ a b, F.add a b = a + b
  neg : ∀ a, F.neg a = -a
  mul : ∀ a b, F.mul a b = a * b

theorem compatOf (F : BaseField K) : @Compat K (fieldOf F) F := by
  letI := fieldOf F
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Compat.nat [Field K] {F : BaseField K} (hF : Compat F) (n : ℕ) :
    natCast F n = (n : K) := by
  induction n with
  | zero => simp [natCast, hF.zero]
  | succ n ih => simp [natCast, hF.add, hF.one, ih]

theorem Compat.pow [Field K] {F : BaseField K} (hF : Compat F) (a : K) (n : ℕ) :
    powK F a n = a ^ n := by
  induction n with
  | zero => simp [powK, hF.one]
  | succ n ih => simp [powK, hF.mul, ih, pow_succ']

theorem charZeroOf [Field K] {F : BaseField K} (hF : Compat F) (hc : IsCharZero F) :
    CharZero K := by
  refine charZero_of_inj_zero (fun n hn => ?_)
  cases n with
  | zero => rfl
  | succ m =>
    exfalso
    apply hc m
    rw [hF.nat, hF.zero]
    exact_mod_cast hn

end Gen

section P1
variable {D : Type} {R : AssocRing D}

theorem lm_add_zero {M : Type} (L : LeftMod R M) (x : M) : L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

theorem lm_self {M : Type} (L : LeftMod R M) (x : M) (h : L.add x x = x) : x = L.zero := by
  have h2 := congrArg (L.add (L.neg x)) h
  rw [← L.add_assoc, L.neg_add_cancel, L.zero_add] at h2
  exact h2

theorem lm_smul_zero {M : Type} (L : LeftMod R M) (d : D) : L.smul d L.zero = L.zero :=
  lm_self L _ (by rw [← L.smul_add, L.zero_add])

theorem lm_neg_zero {M : Type} (L : LeftMod R M) : L.neg L.zero = L.zero := by
  have := L.neg_add_cancel L.zero
  rwa [lm_add_zero] at this

theorem hom_zero {M₁ M₂ : Type} {L₁ : LeftMod R M₁} {L₂ : LeftMod R M₂}
    (f : LeftModHom L₁ L₂) : f.toFun L₁.zero = L₂.zero :=
  lm_self L₂ _ (by rw [← f.map_add, L₁.zero_add])

theorem rm_self {N : Type} (L : RightMod R N) (x : N) (h : L.add x x = x) : x = L.zero := by
  have h2 := congrArg (L.add (L.neg x)) h
  rw [← L.add_assoc, L.neg_add_cancel, L.zero_add] at h2
  exact h2

theorem ring_add_zero (a : D) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem aug_zero {Ω : Type} {RΩ : RightMod R Ω} (res : TwoTermFreeRes RΩ) :
    res.aug R.zero = RΩ.zero :=
  rm_self RΩ _ (by rw [← res.aug_add, R.zero_add])

theorem aug_neg_add {Ω : Type} {RΩ : RightMod R Ω} (res : TwoTermFreeRes RΩ) (d : D) :
    RΩ.add (res.aug (R.neg d)) (res.aug d) = RΩ.zero := by
  rw [← res.aug_add, R.neg_add_cancel, aug_zero]

theorem cyc {Ω : Type} {RΩ : RightMod R Ω} (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (s : C.obj 0) (hs : IsZeroCocycle C s) (d : D) :
    IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero) := by
  have hs' : (C.diff 0).toFun s = (C.mod 1).zero := hs
  refine ⟨?_, ?_⟩
  · show (C.mod 1).add ((C.diff 0).toFun ((C.mod 0).smul d s))
      ((C.mod 1).smul res.gen (C.mod 1).zero) = (C.mod 1).zero
    rw [(C.diff 0).map_smul, hs', lm_smul_zero, lm_smul_zero, (C.mod 1).zero_add]
  · exact hom_zero (C.diff 1)

def Phi {Ω : Type} {RΩ : RightMod R Ω} (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (s : C.obj 0) (hs : IsZeroCocycle C s) : Ω → TotH0 res C :=
  fun ω => totH0Mk res C ⟨((C.mod 0).smul (res.rep ω) s, (C.mod 1).zero), cyc res C s hs (res.rep ω)⟩

theorem mk_congr {Ω : Type} {RΩ : RightMod R Ω} (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (a b : C.obj 0 × C.obj 1) (ha : IsTot0Cocycle res C a) (hb : IsTot0Cocycle res C b)
    (h : a = b) : totH0Mk res C ⟨a, ha⟩ = totH0Mk res C ⟨b, hb⟩ := by
  subst h; rfl

theorem Phi_aug {Ω : Type} {RΩ : RightMod R Ω} (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R)
    (s : C.obj 0) (hs : IsZeroCocycle C s) (d : D) :
    Phi res C s hs (res.aug d) =
      totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), cyc res C s hs d⟩ := by
  have hs' : (C.diff 0).toFun s = (C.mod 1).zero := hs
  have h1 : res.aug (R.add (res.rep (res.aug d)) (R.neg d)) = RΩ.zero := by
    rw [res.aug_add, res.aug_rep, RΩ.add_comm, aug_neg_add]
  obtain ⟨q, hq⟩ := (res.exact_zero _).1 h1
  have h2 : res.rep (res.aug d) = R.add (R.mul res.gen q) d := by
    rw [← hq, R.add_assoc, R.neg_add_cancel, ring_add_zero]
  apply Quot.sound
  refine ⟨(C.mod 0).smul q s, ?_, ?_⟩
  · show (C.mod 0).smul (res.rep (res.aug d)) s =
      (C.mod 0).add ((C.mod 0).smul d s) ((C.mod 0).smul res.gen ((C.mod 0).smul q s))
    rw [h2, (C.mod 0).add_smul, (C.mod 0).mul_smul, (C.mod 0).add_comm]
  · show (C.mod 1).zero =
      (C.mod 1).add (C.mod 1).zero ((C.mod 1).neg ((C.diff 0).toFun ((C.mod 0).smul q s)))
    rw [(C.diff 0).map_smul, hs', lm_smul_zero, lm_neg_zero, (C.mod 1).zero_add]

def unitMod : LeftMod R Unit where
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

end P1

section Fld
variable {K : Type} [Field K]

noncomputable def toP : List K → K[X]
  | [] => 0
  | a :: ps => C a + X * toP ps

variable {F : BaseField K}

theorem pc_toP (hF : Compat F) (p : List K) (n : ℕ) : polyCoeff F p n = (toP p).coeff n := by
  induction p generalizing n with
  | nil => simp [polyCoeff, toP, hF.zero]
  | cons a ps ih =>
    cases n with
    | zero => simp [polyCoeff, toP]
    | succ n => simp [polyCoeff, toP, ih]

theorem polyEq_iff (hF : Compat F) (p q : List K) : PolyEq F p q ↔ toP p = toP q := by
  constructor
  · intro h; ext n; rw [← pc_toP hF, ← pc_toP hF]; exact h n
  · intro h n; rw [pc_toP hF, pc_toP hF, h]

theorem toP_add (hF : Compat F) (p q : List K) : toP (polyAddRaw F p q) = toP p + toP q := by
  induction p generalizing q with
  | nil => simp [polyAddRaw, toP]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAddRaw, toP]
    | cons b qs => simp [polyAddRaw, toP, ih, hF.add]; ring

theorem toP_neg (hF : Compat F) (p : List K) : toP (polyNegRaw F p) = - toP p := by
  unfold polyNegRaw
  induction p with
  | nil => simp [toP]
  | cons a ps ih => simp [toP, ih, hF.neg]; ring

theorem toP_smul (hF : Compat F) (c : K) (p : List K) :
    toP (polySmulRaw F c p) = C c * toP p := by
  unfold polySmulRaw
  induction p with
  | nil => simp [toP]
  | cons a ps ih => simp [toP, ih, hF.mul]; ring

theorem toP_mul (hF : Compat F) (p q : List K) : toP (polyMulRaw F p q) = toP p * toP q := by
  induction p with
  | nil => simp [polyMulRaw, toP]
  | cons a ps ih => simp [polyMulRaw, toP_add hF, toP_smul hF, toP, ih, hF.zero]; ring

theorem toP_derivAux (hF : Compat F) (k : ℕ) (ps : List K) :
    toP (polyDerivAux F k ps) = (k : K[X]) * toP ps + X * derivative (toP ps) := by
  induction ps generalizing k with
  | nil => simp [polyDerivAux, toP]
  | cons b qs ih =>
    simp [polyDerivAux, toP, ih, hF.mul, hF.nat, derivative_mul]
    ring

theorem toP_deriv (hF : Compat F) (p : List K) :
    toP (polyDerivRaw F p) = derivative (toP p) := by
  cases p with
  | nil => simp [polyDerivRaw, toP]
  | cons a ps =>
    simp [polyDerivRaw, toP_derivAux hF, toP, derivative_mul]

theorem toP_surj (hF : Compat F) (q : K[X]) : ∃ p : List K, toP p = q := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨[a], by simp [toP]⟩
  | add p q hp hq =>
    obtain ⟨p1, h1⟩ := hp
    obtain ⟨p2, h2⟩ := hq
    exact ⟨polyAddRaw F p1 p2, by rw [toP_add hF, h1, h2]⟩
  | monomial n a ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨F.zero :: p, by simp [toP, hp, hF.zero]; ring⟩

theorem wc_eq (P : List (List K)) (j i : ℕ) :
    weylCoeff F P j i = polyCoeff F (P.getD j []) i := by
  induction P generalizing j with
  | nil => simp [weylCoeff, polyCoeff]
  | cons c r ih =>
    cases j with
    | zero => simp [weylCoeff]
    | succ j => simp [weylCoeff, ih]

theorem weylEq_iff (hF : Compat F) (P Q : List (List K)) :
    WeylEq F P Q ↔ ∀ j, toP (P.getD j []) = toP (Q.getD j []) := by
  constructor
  · intro h j; ext i; rw [← pc_toP hF, ← pc_toP hF, ← wc_eq, ← wc_eq]; exact h j i
  · intro h j i; rw [wc_eq, wc_eq, pc_toP hF, pc_toP hF, h j]

theorem resp {α : Type} (G : List (List K) → α) (z : α) (step : K[X] → α → α)
    (h0 : G [] = z) (h1 : ∀ c r, G (c :: r) = step (toP c) (G r)) (hz : step 0 z = z) :
    ∀ P Q : List (List K), (∀ j, toP (P.getD j []) = toP (Q.getD j [])) → G P = G Q := by
  have hzero : ∀ Q : List (List K), (∀ j, toP (Q.getD j []) = 0) → G Q = z := by
    intro Q
    induction Q with
    | nil => intro _; exact h0
    | cons d Q ih =>
      intro h
      rw [h1, ih (fun j => by simpa using h (j+1))]
      have := h 0
      simp at this
      rw [this, hz]
  intro P
  induction P with
  | nil =>
    intro Q h
    rw [h0, hzero Q (fun j => by rw [← h j]; simp [toP])]
  | cons c P ih =>
    intro Q h
    cases Q with
    | nil => rw [h0, hzero _ (fun j => by rw [h j]; simp [toP])]
    | cons d Q =>
      rw [h1, h1, ih Q (fun j => by simpa using h (j+1))]
      have := h 0
      simp at this
      rw [this]

noncomputable def Tw : List (List K) → K[X] → K[X]
  | [], _ => 0
  | c :: r, f => toP c * f + Tw r (derivative f)

noncomputable def Uw : List (List K) → K[X] → K[X]
  | [], _ => 0
  | c :: r, f => toP c * f - derivative (Uw r f)

noncomputable def Yop : Module.End K K[X] := -(derivative : K[X] →ₗ[K] K[X])

noncomputable def Vw : List (List K) → K[X] → K[X]
  | [], _ => 0
  | c :: r, h => aeval Yop (toP c) h + Vw r (X * h)

theorem Yop_apply (h : K[X]) : Yop h = - derivative h := by
  simp [Yop]

theorem ae_C (a : K) (h : K[X]) : aeval Yop (C a) h = C a * h := by
  simp [aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul]

theorem ae_mul (p q h : K[X]) : aeval Yop (p * q) h = aeval Yop p (aeval Yop q h) := by
  rw [map_mul, Module.End.mul_apply]

theorem ae_mulX (p h : K[X]) : aeval Yop (p * X) h = aeval Yop p (- derivative h) := by
  rw [ae_mul, aeval_X, Yop_apply]

theorem ae_add (p q h : K[X]) : aeval Yop (p + q) h = aeval Yop p h + aeval Yop q h := by
  rw [map_add, LinearMap.add_apply]

theorem ae_comm (p : K[X]) : ∀ h : K[X],
    X * aeval Yop p h = aeval Yop p (X * h) + aeval Yop (derivative p) h := by
  induction p using Polynomial.induction_on with
  | C a => intro h; simp <;> ring
  | add p q hp hq =>
    intro h
    rw [ae_add, ae_add, derivative_add, ae_add, mul_add, hp, hq]; ring
  | monomial n a ih =>
    intro h
    have e : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    rw [e, ae_mulX, ae_mulX, show derivative (C a * X ^ n * X) =
      derivative (C a * X ^ n) * X + C a * X ^ n by rw [derivative_mul, derivative_X, mul_one],
      ae_add, ae_mulX, ih]
    have e2 : - derivative (X * h) = X * (- derivative h) - h := by
      simp [derivative_mul]; ring
    rw [e2, map_sub]
    ring

theorem ae_one (p : K[X]) : aeval Yop p 1 = C (p.coeff 0) := by
  induction p using Polynomial.induction_on with
  | C a => rw [ae_C, mul_one, coeff_C_zero]
  | add p q hp hq => rw [ae_add, hp, hq, coeff_add, map_add]
  | monomial n a _ =>
    have e : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    rw [e, ae_mulX]
    simp

theorem Tw_hadd (P : List (List K)) (f g : K[X]) : Tw P (f + g) = Tw P f + Tw P g := by
  induction P generalizing f g with
  | nil => simp [Tw]
  | cons c r ih => simp [Tw, ih, derivative_add]; ring

theorem Uw_hadd (P : List (List K)) (f g : K[X]) : Uw P (f + g) = Uw P f + Uw P g := by
  induction P generalizing f g with
  | nil => simp [Uw]
  | cons c r ih => simp [Uw, ih, derivative_add]; ring

theorem Uw_hneg (P : List (List K)) (f : K[X]) : Uw P (-f) = - Uw P f := by
  induction P generalizing f with
  | nil => simp [Uw]
  | cons c r ih => simp [Uw, ih]; ring

theorem Uw_hzero (P : List (List K)) : Uw P 0 = 0 := by
  induction P with
  | nil => simp [Uw]
  | cons c r ih => simp [Uw, ih]

theorem Vw_hadd (P : List (List K)) (f g : K[X]) : Vw P (f + g) = Vw P f + Vw P g := by
  induction P generalizing f g with
  | nil => simp [Vw]
  | cons c r ih => simp [Vw, ih, mul_add]; ring

theorem Tw_add (hF : Compat F) (P Q : List (List K)) (f : K[X]) :
    Tw (weylAddRaw F P Q) f = Tw P f + Tw Q f := by
  induction P generalizing Q f with
  | nil => simp [weylAddRaw, Tw]
  | cons c ps ih =>
    cases Q with
    | nil => simp [weylAddRaw, Tw]
    | cons d qs => simp [weylAddRaw, Tw, ih, toP_add hF]; ring

theorem Uw_add (hF : Compat F) (P Q : List (List K)) (f : K[X]) :
    Uw (weylAddRaw F P Q) f = Uw P f + Uw Q f := by
  induction P generalizing Q f with
  | nil => simp [weylAddRaw, Uw]
  | cons c ps ih =>
    cases Q with
    | nil => simp [weylAddRaw, Uw]
    | cons d qs => simp [weylAddRaw, Uw, ih, toP_add hF]; ring

theorem Vw_add (hF : Compat F) (P Q : List (List K)) (f : K[X]) :
    Vw (weylAddRaw F P Q) f = Vw P f + Vw Q f := by
  induction P generalizing Q f with
  | nil => simp [weylAddRaw, Vw]
  | cons c ps ih =>
    cases Q with
    | nil => simp [weylAddRaw, Vw]
    | cons d qs => simp [weylAddRaw, Vw, ih, toP_add hF, ae_add]; ring

theorem Tw_neg (hF : Compat F) (P : List (List K)) (f : K[X]) :
    Tw (P.map (polyNegRaw F)) f = - Tw P f := by
  induction P generalizing f with
  | nil => simp [Tw]
  | cons c r ih => simp [Tw, ih, toP_neg hF]; ring

theorem Tw_mulPoly (hF : Compat F) (c : List K) (Q : List (List K)) (f : K[X]) :
    Tw (weylMulPolyRaw F c Q) f = toP c * Tw Q f := by
  unfold weylMulPolyRaw
  induction Q generalizing f with
  | nil => simp [Tw]
  | cons d r ih => simp [Tw, ih, toP_mul hF]; ring

theorem Uw_mulPoly (hF : Compat F) (c : List K) (Q : List (List K)) (f : K[X]) :
    Uw (weylMulPolyRaw F c Q) f = Uw Q (toP c * f) := by
  unfold weylMulPolyRaw
  induction Q generalizing f with
  | nil => simp [Uw]
  | cons d r ih => simp [Uw, ih, toP_mul hF]; ring

theorem Vw_mulPoly (hF : Compat F) (c : List K) (Q : List (List K)) (f : K[X]) :
    Vw (weylMulPolyRaw F c Q) f = aeval Yop (toP c) (Vw Q f) := by
  unfold weylMulPolyRaw
  induction Q generalizing f with
  | nil => simp [Vw]
  | cons d r ih => simp [Vw, ih, toP_mul hF, ae_mul]

theorem Tw_D (hF : Compat F) (Q : List (List K)) (f : K[X]) :
    Tw (weylMulDLeftRaw F Q) f = derivative (Tw Q f) := by
  unfold weylMulDLeftRaw
  rw [Tw_add hF]
  have aux : ∀ f, Tw (Q.map (polyDerivRaw F)) f + Tw Q (derivative f) = derivative (Tw Q f) := by
    induction Q with
    | nil => intro f; simp [Tw]
    | cons d r ih =>
      intro f
      simp only [List.map_cons, Tw, toP_deriv hF, derivative_add, derivative_mul]
      rw [← ih (derivative f)]
      ring
  rw [← aux f]
  simp [Tw, toP]

theorem Uw_D (hF : Compat F) (Q : List (List K)) (f : K[X]) :
    Uw (weylMulDLeftRaw F Q) f = - Uw Q (derivative f) := by
  unfold weylMulDLeftRaw
  rw [Uw_add hF]
  have aux : ∀ f, Uw (Q.map (polyDerivRaw F)) f - derivative (Uw Q f) = - Uw Q (derivative f) := by
    induction Q with
    | nil => intro f; simp [Uw]
    | cons d r ih =>
      intro f
      have h2 := congrArg derivative (ih f)
      simp only [derivative_sub, derivative_neg] at h2
      simp only [List.map_cons, Uw, toP_deriv hF, derivative_sub, derivative_mul]
      linear_combination (-1 : K[X]) * h2
  rw [← aux f]
  simp [Uw, toP]
  ring

theorem Vw_D (hF : Compat F) (Q : List (List K)) (f : K[X]) :
    Vw (weylMulDLeftRaw F Q) f = X * Vw Q f := by
  unfold weylMulDLeftRaw
  rw [Vw_add hF]
  have aux : ∀ f, Vw (Q.map (polyDerivRaw F)) f + Vw Q (X * f) = X * Vw Q f := by
    induction Q with
    | nil => intro f; simp [Vw]
    | cons d r ih =>
      intro f
      simp only [List.map_cons, Vw, toP_deriv hF]
      rw [mul_add, ae_comm, ← ih (X * f)]
      ring
  rw [← aux f]
  simp [Vw, toP]

theorem Tw_mul (hF : Compat F) (P Q : List (List K)) (f : K[X]) :
    Tw (weylMulRaw F P Q) f = Tw P (Tw Q f) := by
  induction P generalizing Q f with
  | nil => simp [weylMulRaw, Tw]
  | cons c r ih =>
    simp only [weylMulRaw, Tw_add hF, Tw_mulPoly hF, ih, Tw_D hF, Tw]

theorem Uw_mul (hF : Compat F) (P Q : List (List K)) (f : K[X]) :
    Uw (weylMulRaw F P Q) f = Uw Q (Uw P f) := by
  induction P generalizing Q f with
  | nil => simp [weylMulRaw, Uw, Uw_hzero]
  | cons c r ih =>
    simp only [weylMulRaw, Uw_add hF, Uw_mulPoly hF, ih, Uw_D hF, Uw, sub_eq_add_neg,
      Uw_hadd, Uw_hneg]

theorem Vw_mul (hF : Compat F) (P Q : List (List K)) (f : K[X]) :
    Vw (weylMulRaw F P Q) f = Vw P (Vw Q f) := by
  induction P generalizing Q f with
  | nil => simp [weylMulRaw, Vw]
  | cons c r ih =>
    simp only [weylMulRaw, Vw_add hF, Vw_mulPoly hF, ih, Vw_D hF, Vw]

theorem toP_spencer (hF : Compat F) (P : List (List K)) : toP (spencerAugRaw F P) = Uw P 1 := by
  induction P with
  | nil => simp [spencerAugRaw, Uw, toP]
  | cons c r ih =>
    simp [spencerAugRaw, toP_add hF, toP_neg hF, toP_deriv hF, ih, Uw]
    ring

theorem toP_om (hF : Compat F) (g : List K) (P : List (List K)) :
    toP (omega1ActRaw F g P) = Uw P (toP g) := by
  unfold omega1ActRaw
  rw [toP_spencer hF, Uw_mulPoly hF, mul_one]

theorem toP_dAP (hF : Compat F) (c h : List K) :
    toP (deltaActPolyRaw F c h) = aeval Yop (toP c) (toP h) := by
  induction c generalizing h with
  | nil => simp [deltaActPolyRaw, toP]
  | cons a cs ih =>
    simp only [deltaActPolyRaw, toP_add hF, toP_smul hF, ih, toP_neg hF, toP_deriv hF, toP]
    rw [mul_comm X, ae_add, ae_C, ae_mulX]

theorem toP_dA (hF : Compat F) (P : List (List K)) (h : List K) :
    toP (deltaActRaw F P h) = Vw P (toP h) := by
  induction P generalizing h with
  | nil => simp [deltaActRaw, toP, Vw]
  | cons c r ih =>
    simp only [deltaActRaw, toP_add hF, toP_dAP hF, ih, Vw, toP, hF.zero, map_zero, zero_add]

theorem T_resp (hF : Compat F) {P Q : List (List K)} (h : WeylEq F P Q) : Tw P = Tw Q :=
  resp Tw (fun _ => 0) (fun c g f => c * f + g (derivative f)) (by funext f; rfl)
    (fun c r => by funext f; rfl) (by funext f; simp) P Q ((weylEq_iff hF P Q).1 h)

theorem U_resp (hF : Compat F) {P Q : List (List K)} (h : WeylEq F P Q) : Uw P = Uw Q :=
  resp Uw (fun _ => 0) (fun c g f => c * f - derivative (g f)) (by funext f; rfl)
    (fun c r => by funext f; rfl) (by funext f; simp) P Q ((weylEq_iff hF P Q).1 h)

theorem V_resp (hF : Compat F) {P Q : List (List K)} (h : WeylEq F P Q) : Vw P = Vw Q :=
  resp Vw (fun _ => 0) (fun c g f => aeval Yop c f + g (X * f)) (by funext f; rfl)
    (fun c r => by funext f; rfl) (by funext f; simp) P Q ((weylEq_iff hF P Q).1 h)

theorem Tsum (P : List (List K)) (f : K[X]) :
    Tw P f = ∑ j ∈ Finset.range P.length, toP (P.getD j []) * derivative^[j] f := by
  induction P generalizing f with
  | nil => simp [Tw]
  | cons c r ih =>
    rw [Tw, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Function.iterate_succ_apply,
      Function.iterate_zero, id]
    ring

theorem TsumN (P : List (List K)) (f : K[X]) (N : ℕ) (hN : P.length ≤ N) :
    Tw P f = ∑ j ∈ Finset.range N, toP (P.getD j []) * derivative^[j] f := by
  rw [Tsum]
  apply Finset.sum_subset (Finset.range_subset_range.2 hN)
  intro j _ hj'
  simp only [Finset.mem_range, not_lt] at hj'
  rw [List.getD_eq_default _ _ hj']
  simp [toP]

theorem faith [CharZero K] (N : ℕ) (b : ℕ → K[X])
    (h : ∀ k : ℕ, ∑ j ∈ Finset.range N, b j * derivative^[j] (X ^ k) = 0) :
    ∀ j, j < N → b j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hk := h j
    rw [Finset.sum_eq_single j] at hk
    · rw [iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self] at hk
      rcases mul_eq_zero.1 hk with h1 | h1
      · exact h1
      · exfalso
        rw [C_eq_zero] at h1
        exact (Nat.factorial_ne_zero j) (by exact_mod_cast h1)
    · intro i hi hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [ih i hlt (by simp at hi; omega)]; ring
      · rw [iterate_derivative_X_pow_eq_C_mul, (Nat.descFactorial_eq_zero_iff_lt).2 hgt]; simp
    · intro hj'; simp at hj'; omega

theorem T_inj [CharZero K] (P Q : List (List K)) (h : ∀ f, Tw P f = Tw Q f) :
    ∀ j, toP (P.getD j []) = toP (Q.getD j []) := by
  have key : ∀ k, ∑ j ∈ Finset.range (max P.length Q.length),
      (toP (P.getD j []) - toP (Q.getD j [])) * derivative^[j] (X ^ k) = 0 := by
    intro k
    have := h (X ^ k)
    rw [TsumN P (X ^ k) (max P.length Q.length) (le_max_left _ _),
      TsumN Q (X ^ k) (max P.length Q.length) (le_max_right _ _)] at this
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [this, sub_self]
  intro j
  by_cases hj : j < max P.length Q.length
  · exact sub_eq_zero.1 (faith _ _ key j hj)
  · push_neg at hj
    rw [List.getD_eq_default _ _ (le_trans (le_max_left _ _) hj),
      List.getD_eq_default _ _ (le_trans (le_max_right _ _) hj)]

theorem wiff [CharZero K] (hF : Compat F) (P Q : List (List K)) :
    Quot.mk (WeylEq F) P = Quot.mk (WeylEq F) Q ↔ ∀ f, Tw P f = Tw Q f := by
  constructor
  · intro h f
    have := congrArg (Quot.lift (fun P => Tw P) (fun _ _ h => T_resp hF h) :
      Weyl1 F → K[X] → K[X]) h
    exact congrFun this f
  · intro h
    exact Quot.sound ((weylEq_iff hF P Q).2 (T_inj P Q h))

theorem piff (hF : Compat F) (p q : List K) :
    Quot.mk (PolyEq F) p = Quot.mk (PolyEq F) q ↔ toP p = toP q := by
  constructor
  · intro h
    exact congrArg (Quot.lift toP (fun a b h => (polyEq_iff hF a b).1 h) : Poly F → K[X]) h
  · intro h
    exact Quot.sound ((polyEq_iff hF p q).2 h)

noncomputable def pv (hF : Compat F) : Poly F → K[X] := Quot.lift toP (fun a b h => (polyEq_iff hF a b).1 h)

theorem pv_inj (hF : Compat F) (a b : Poly F) (h : pv hF a = pv hF b) : a = b := by
  rcases Quot.exists_rep a with ⟨p, rfl⟩
  rcases Quot.exists_rep b with ⟨q, rfl⟩
  exact (piff hF p q).2 h

noncomputable def wadd [CharZero K] (hF : Compat F) : Weyl1 F → Weyl1 F → Weyl1 F :=
  Quot.lift₂ (fun P Q => Quot.mk (WeylEq F) (weylAddRaw F P Q))
    (fun P Q1 Q2 h => (wiff hF _ _).2 (fun f => by rw [Tw_add hF, Tw_add hF, T_resp hF h]))
    (fun P1 P2 Q h => (wiff hF _ _).2 (fun f => by rw [Tw_add hF, Tw_add hF, T_resp hF h]))

noncomputable def wneg [CharZero K] (hF : Compat F) : Weyl1 F → Weyl1 F :=
  Quot.lift (fun P => Quot.mk (WeylEq F) (P.map (polyNegRaw F)))
    (fun P Q h => (wiff hF _ _).2 (fun f => by rw [Tw_neg hF, Tw_neg hF, T_resp hF h]))

noncomputable def wmul [CharZero K] (hF : Compat F) : Weyl1 F → Weyl1 F → Weyl1 F :=
  Quot.lift₂ (fun P Q => Quot.mk (WeylEq F) (weylMulRaw F P Q))
    (fun P Q1 Q2 h => (wiff hF _ _).2 (fun f => by rw [Tw_mul hF, Tw_mul hF, T_resp hF h]))
    (fun P1 P2 Q h => (wiff hF _ _).2 (fun f => by rw [Tw_mul hF, Tw_mul hF, T_resp hF h]))

theorem wadd_mk [CharZero K] (hF : Compat F) (P Q : List (List K)) :
    wadd hF (Quot.mk (WeylEq F) P) (Quot.mk (WeylEq F) Q) = Quot.mk (WeylEq F) (weylAddRaw F P Q) :=
  rfl

theorem wneg_mk [CharZero K] (hF : Compat F) (P : List (List K)) :
    wneg hF (Quot.mk (WeylEq F) P) = Quot.mk (WeylEq F) (P.map (polyNegRaw F)) := rfl

theorem wmul_mk [CharZero K] (hF : Compat F) (P Q : List (List K)) :
    wmul hF (Quot.mk (WeylEq F) P) (Quot.mk (WeylEq F) Q) = Quot.mk (WeylEq F) (weylMulRaw F P Q) :=
  rfl

theorem T_one (hF : Compat F) (f : K[X]) : Tw [[F.one]] f = f := by
  simp [Tw, toP, hF.one]

noncomputable def weylRing [CharZero K] (hF : Compat F) : AssocRing (Weyl1 F) where
  zero := Quot.mk (WeylEq F) []
  one := Quot.mk (WeylEq F) [[F.one]]
  add := wadd hF
  neg := wneg hF
  mul := wmul hF
  add_assoc := by
    intro a b c
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep c with ⟨c, rfl⟩
    simp only [wadd_mk]; apply (wiff hF _ _).2; intro f; simp only [Tw_add hF]; ring
  add_comm := by
    intro a b
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    simp only [wadd_mk]; apply (wiff hF _ _).2; intro f; simp only [Tw_add hF]; ring
  zero_add := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [wadd_mk]; apply (wiff hF _ _).2; intro f; simp [Tw_add hF, Tw]
  neg_add_cancel := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [wadd_mk, wneg_mk]; apply (wiff hF _ _).2; intro f; simp [Tw_add hF, Tw_neg hF, Tw]
  mul_assoc := by
    intro a b c
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep c with ⟨c, rfl⟩
    simp only [wmul_mk]; apply (wiff hF _ _).2; intro f; simp only [Tw_mul hF]
  one_mul := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [wmul_mk]; apply (wiff hF _ _).2; intro f; simp only [Tw_mul hF, T_one hF]
  mul_one := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [wmul_mk]; apply (wiff hF _ _).2; intro f; simp only [Tw_mul hF, T_one hF]
  mul_add := by
    intro a b c
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep c with ⟨c, rfl⟩
    simp only [wmul_mk, wadd_mk]; apply (wiff hF _ _).2; intro f
    simp only [Tw_mul hF, Tw_add hF, Tw_hadd]
  add_mul := by
    intro a b c
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep c with ⟨c, rfl⟩
    simp only [wmul_mk, wadd_mk]; apply (wiff hF _ _).2; intro f
    simp only [Tw_mul hF, Tw_add hF]

theorem wr_add [CharZero K] (hF : Compat F) : (weylRing hF).add = wadd hF := rfl
theorem wr_mul [CharZero K] (hF : Compat F) : (weylRing hF).mul = wmul hF := rfl

noncomputable def padd (hF : Compat F) : Poly F → Poly F → Poly F :=
  Quot.lift₂ (fun p q => Quot.mk (PolyEq F) (polyAddRaw F p q))
    (fun p q1 q2 h => (piff hF _ _).2 (by rw [toP_add hF, toP_add hF, (polyEq_iff hF _ _).1 h]))
    (fun p1 p2 q h => (piff hF _ _).2 (by rw [toP_add hF, toP_add hF, (polyEq_iff hF _ _).1 h]))

noncomputable def pneg (hF : Compat F) : Poly F → Poly F :=
  Quot.lift (fun p => Quot.mk (PolyEq F) (polyNegRaw F p))
    (fun p q h => (piff hF _ _).2 (by rw [toP_neg hF, toP_neg hF, (polyEq_iff hF _ _).1 h]))

noncomputable def psmul (hF : Compat F) : Poly F → Weyl1 F → Poly F :=
  Quot.lift₂ (fun g P => Quot.mk (PolyEq F) (omega1ActRaw F g P))
    (fun g P1 P2 h => (piff hF _ _).2 (by rw [toP_om hF, toP_om hF, U_resp hF h]))
    (fun g1 g2 P h => (piff hF _ _).2 (by rw [toP_om hF, toP_om hF, (polyEq_iff hF _ _).1 h]))

noncomputable def dsmul (hF : Compat F) : Weyl1 F → Poly F → Poly F :=
  Quot.lift₂ (fun P h => Quot.mk (PolyEq F) (deltaActRaw F P h))
    (fun P h1 h2 h => (piff hF _ _).2 (by rw [toP_dA hF, toP_dA hF, (polyEq_iff hF _ _).1 h]))
    (fun P1 P2 h hw => (piff hF _ _).2 (by rw [toP_dA hF, toP_dA hF, V_resp hF hw]))

theorem padd_mk (hF : Compat F) (p q : List K) :
    padd hF (Quot.mk (PolyEq F) p) (Quot.mk (PolyEq F) q) = Quot.mk (PolyEq F) (polyAddRaw F p q) :=
  rfl
theorem pneg_mk (hF : Compat F) (p : List K) :
    pneg hF (Quot.mk (PolyEq F) p) = Quot.mk (PolyEq F) (polyNegRaw F p) := rfl
theorem psmul_mk (hF : Compat F) (g : List K) (P : List (List K)) :
    psmul hF (Quot.mk (PolyEq F) g) (Quot.mk (WeylEq F) P) = Quot.mk (PolyEq F) (omega1ActRaw F g P) :=
  rfl
theorem dsmul_mk (hF : Compat F) (P : List (List K)) (h : List K) :
    dsmul hF (Quot.mk (WeylEq F) P) (Quot.mk (PolyEq F) h) = Quot.mk (PolyEq F) (deltaActRaw F P h) :=
  rfl

noncomputable def omegaMod [CharZero K] (hF : Compat F) : RightMod (weylRing hF) (Poly F) where
  zero := Quot.mk (PolyEq F) []
  add := padd hF
  neg := pneg hF
  smul := psmul hF
  add_assoc := by
    intro a b c
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep c with ⟨c, rfl⟩
    simp only [padd_mk]; apply (piff hF _ _).2; simp only [toP_add hF]; ring
  add_comm := by
    intro a b
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    simp only [padd_mk]; apply (piff hF _ _).2; simp only [toP_add hF]; ring
  zero_add := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [padd_mk]; apply (piff hF _ _).2; simp [toP_add hF, toP]
  neg_add_cancel := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [padd_mk, pneg_mk]; apply (piff hF _ _).2; simp [toP_add hF, toP_neg hF, toP]
  smul_add := by
    intro a b d
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep d with ⟨d, rfl⟩
    simp only [padd_mk, psmul_mk]; apply (piff hF _ _).2
    simp only [toP_add hF, toP_om hF, Uw_hadd]
  add_smul := by
    intro a d1 d2
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep d1 with ⟨d1, rfl⟩
    rcases Quot.exists_rep d2 with ⟨d2, rfl⟩
    simp only [wr_add, wadd_mk, padd_mk, psmul_mk]; apply (piff hF _ _).2
    simp only [toP_add hF, toP_om hF, Uw_add hF]
  mul_smul := by
    intro a d1 d2
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep d1 with ⟨d1, rfl⟩
    rcases Quot.exists_rep d2 with ⟨d2, rfl⟩
    simp only [wr_mul, wmul_mk, psmul_mk]; apply (piff hF _ _).2
    simp only [toP_om hF, Uw_mul hF]
  one_smul := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    show Quot.mk (PolyEq F) (omega1ActRaw F a [[F.one]]) = _
    apply (piff hF _ _).2
    simp [toP_om hF, Uw, toP, hF.one]

noncomputable def deltaMod [CharZero K] (hF : Compat F) : LeftMod (weylRing hF) (Poly F) where
  zero := Quot.mk (PolyEq F) []
  add := padd hF
  neg := pneg hF
  smul := dsmul hF
  add_assoc := by
    intro a b c
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep c with ⟨c, rfl⟩
    simp only [padd_mk]; apply (piff hF _ _).2; simp only [toP_add hF]; ring
  add_comm := by
    intro a b
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    simp only [padd_mk]; apply (piff hF _ _).2; simp only [toP_add hF]; ring
  zero_add := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [padd_mk]; apply (piff hF _ _).2; simp [toP_add hF, toP]
  neg_add_cancel := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    simp only [padd_mk, pneg_mk]; apply (piff hF _ _).2; simp [toP_add hF, toP_neg hF, toP]
  smul_add := by
    intro d a b
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep b with ⟨b, rfl⟩
    rcases Quot.exists_rep d with ⟨d, rfl⟩
    simp only [padd_mk, dsmul_mk]; apply (piff hF _ _).2
    simp only [toP_add hF, toP_dA hF, Vw_hadd]
  add_smul := by
    intro d1 d2 a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep d1 with ⟨d1, rfl⟩
    rcases Quot.exists_rep d2 with ⟨d2, rfl⟩
    simp only [wr_add, wadd_mk, padd_mk, dsmul_mk]; apply (piff hF _ _).2
    simp only [toP_add hF, toP_dA hF, Vw_add hF]
  mul_smul := by
    intro d1 d2 a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    rcases Quot.exists_rep d1 with ⟨d1, rfl⟩
    rcases Quot.exists_rep d2 with ⟨d2, rfl⟩
    simp only [wr_mul, wmul_mk, dsmul_mk]; apply (piff hF _ _).2
    simp only [toP_dA hF, Vw_mul hF]
  one_smul := by
    intro a
    rcases Quot.exists_rep a with ⟨a, rfl⟩
    show Quot.mk (PolyEq F) (deltaActRaw F [[F.one]] a) = _
    apply (piff hF _ _).2
    simp [toP_dA hF, Vw, toP, hF.one]

def Qraw (F : BaseField K) : List (List K) → List (List K)
  | [] => []
  | _ :: r => weylAddRaw F [spencerAugRaw F r] (weylMulRaw F (Qraw F r) [[], [F.one]])

theorem T_gen (hF : Compat F) (f : K[X]) : Tw [[], [F.one]] f = derivative f := by
  simp [Tw, toP, hF.one]

theorem U_gen (hF : Compat F) : Uw [[], [F.one]] 1 = 0 := by
  simp [Uw, toP, hF.one]

theorem V_gen (hF : Compat F) (h : K[X]) : Vw [[], [F.one]] h = X * h := by
  simp [Vw, toP, hF.one]

theorem decomp (hF : Compat F) (P : List (List K)) (f : K[X]) :
    Tw P f = Uw P 1 * f + derivative (Tw (Qraw F P) f) := by
  induction P generalizing f with
  | nil => simp [Tw, Uw, Qraw]
  | cons c r ih =>
    simp only [Tw, Uw, Qraw, Tw_add hF, Tw_mul hF, T_gen hF, toP_spencer hF, ih,
      derivative_add, derivative_mul, mul_one]
    simp only [toP, map_zero, zero_mul, zero_add, add_zero, hF.one, map_one, mul_one]
    ring

theorem getD_wadd (hF : Compat F) (P Q : List (List K)) (j : ℕ) :
    toP ((weylAddRaw F P Q).getD j []) = toP (P.getD j []) + toP (Q.getD j []) := by
  induction P generalizing Q j with
  | nil => simp [weylAddRaw, toP]
  | cons c ps ih =>
    cases Q with
    | nil => simp [weylAddRaw, toP]
    | cons d qs =>
      cases j with
      | zero => simp [weylAddRaw, toP_add hF]
      | succ j => simp only [weylAddRaw, List.getD_cons_succ]; exact ih qs j

theorem getD_mapD (hF : Compat F) (Q : List (List K)) (j : ℕ) :
    toP ((Q.map (polyDerivRaw F)).getD j []) = derivative (toP (Q.getD j [])) := by
  induction Q generalizing j with
  | nil => simp [toP]
  | cons d r ih =>
    cases j with
    | zero => simp [toP_deriv hF]
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

theorem getD_DS (hF : Compat F) (Q : List (List K)) (j : ℕ) :
    toP ((weylMulDLeftRaw F Q).getD (j + 1) []) =
      derivative (toP (Q.getD (j + 1) [])) + toP (Q.getD j []) := by
  unfold weylMulDLeftRaw
  rw [getD_wadd hF, getD_mapD hF, List.getD_cons_succ]

theorem T_D_eq [CharZero K] (hF : Compat F) (Q : List (List K)) :
    Quot.mk (WeylEq F) (weylMulRaw F [[], [F.one]] Q) =
      Quot.mk (WeylEq F) (weylMulDLeftRaw F Q) := by
  apply (wiff hF _ _).2; intro f; rw [Tw_mul hF, T_gen hF, Tw_D hF]

theorem left_inj [CharZero K] (hF : Compat F) (Q1 Q2 : List (List K))
    (h : Quot.mk (WeylEq F) (weylMulRaw F [[], [F.one]] Q1) =
      Quot.mk (WeylEq F) (weylMulRaw F [[], [F.one]] Q2)) :
    Quot.mk (WeylEq F) Q1 = Quot.mk (WeylEq F) Q2 := by
  rw [T_D_eq hF, T_D_eq hF, wiff hF] at h
  have hc := T_inj _ _ h
  apply Quot.sound
  rw [weylEq_iff hF]
  set b : ℕ → K[X] := fun j => toP (Q1.getD j []) - toP (Q2.getD j []) with hb
  have hrec : ∀ j, b j = - derivative (b (j + 1)) := by
    intro j
    have := hc (j + 1)
    rw [getD_DS hF, getD_DS hF] at this
    simp only [hb, derivative_sub]
    linear_combination this
  have hbig : ∀ k j, max Q1.length Q2.length ≤ j + k → b j = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [hb]
      rw [List.getD_eq_default _ _ (le_trans (le_max_left _ _) (by omega)),
        List.getD_eq_default _ _ (le_trans (le_max_right _ _) (by omega)), sub_self]
    | succ k ih =>
      intro j hj
      rw [hrec j, ih (j + 1) (by omega)]
      simp
  intro j
  have := hbig (max Q1.length Q2.length) j (by omega)
  simp only [hb] at this
  exact sub_eq_zero.1 this

noncomputable def paug [CharZero K] (hF : Compat F) : Weyl1 F → Poly F :=
  Quot.lift (fun P => Quot.mk (PolyEq F) (spencerAugRaw F P))
    (fun P Q h => (piff hF _ _).2 (by rw [toP_spencer hF, toP_spencer hF, U_resp hF h]))

noncomputable def prep (hF : Compat F) : Poly F → Weyl1 F :=
  Quot.lift (fun g => Quot.mk (WeylEq F) [g])
    (fun g g' h => Quot.sound ((weylEq_iff hF _ _).2 (fun j => by
      cases j with
      | zero => simpa using (polyEq_iff hF _ _).1 h
      | succ j => simp)))

theorem paug_mk [CharZero K] (hF : Compat F) (P : List (List K)) :
    paug hF (Quot.mk (WeylEq F) P) = Quot.mk (PolyEq F) (spencerAugRaw F P) := rfl

noncomputable def omRes [CharZero K] (hF : Compat F) : TwoTermFreeRes (omegaMod hF) where
  gen := Quot.mk (WeylEq F) [[], [F.one]]
  aug := paug hF
  rep := prep hF
  aug_rep := by
    intro ω
    rcases Quot.exists_rep ω with ⟨g, rfl⟩
    show Quot.mk (PolyEq F) (spencerAugRaw F [g]) = _
    apply (piff hF _ _).2
    simp [toP_spencer hF, Uw]
  aug_add := by
    intro d1 d2
    rcases Quot.exists_rep d1 with ⟨d1, rfl⟩
    rcases Quot.exists_rep d2 with ⟨d2, rfl⟩
    show Quot.mk (PolyEq F) (spencerAugRaw F (weylAddRaw F d1 d2)) =
      Quot.mk (PolyEq F) (polyAddRaw F (spencerAugRaw F d1) (spencerAugRaw F d2))
    apply (piff hF _ _).2
    simp only [toP_spencer hF, toP_add hF, Uw_add hF]
  aug_smul := by
    intro d1 d2
    rcases Quot.exists_rep d1 with ⟨d1, rfl⟩
    rcases Quot.exists_rep d2 with ⟨d2, rfl⟩
    show Quot.mk (PolyEq F) (spencerAugRaw F (weylMulRaw F d1 d2)) =
      Quot.mk (PolyEq F) (omega1ActRaw F (spencerAugRaw F d1) d2)
    apply (piff hF _ _).2
    simp only [toP_spencer hF, toP_om hF, Uw_mul hF]
  exact_zero := by
    intro d
    rcases Quot.exists_rep d with ⟨P, rfl⟩
    constructor
    · intro h
      have h1 : Uw P 1 = 0 := by
        have := (piff hF _ _).1 h
        rw [toP_spencer hF] at this
        simpa [toP] using this
      refine ⟨Quot.mk (WeylEq F) (Qraw F P), ?_⟩
      show Quot.mk (WeylEq F) P = Quot.mk (WeylEq F) (weylMulRaw F [[], [F.one]] (Qraw F P))
      apply (wiff hF _ _).2; intro f
      rw [Tw_mul hF, T_gen hF, decomp hF, h1, zero_mul, zero_add]
    · rintro ⟨q, hq⟩
      rcases Quot.exists_rep q with ⟨Q, rfl⟩
      rw [hq]
      show Quot.mk (PolyEq F) (spencerAugRaw F (weylMulRaw F [[], [F.one]] Q)) =
        Quot.mk (PolyEq F) []
      apply (piff hF _ _).2
      rw [toP_spencer hF, Uw_mul hF, U_gen hF, Uw_hzero]
      rfl
  left_mul_inj := by
    intro q1 q2 h
    rcases Quot.exists_rep q1 with ⟨Q1, rfl⟩
    rcases Quot.exists_rep q2 with ⟨Q2, rfl⟩
    exact left_inj hF Q1 Q2 h

def Cobj (F : BaseField K) : ℕ → Type
  | 0 => Poly F
  | _ + 1 => Unit

noncomputable def Cmod [CharZero K] (hF : Compat F) : ∀ n, LeftMod (weylRing hF) (Cobj F n)
  | 0 => deltaMod hF
  | _ + 1 => unitMod

noncomputable def Cx [CharZero K] (hF : Compat F) : NonNegLeftComplex (weylRing hF) where
  obj := Cobj F
  mod := Cmod hF
  diff := fun n => { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  d_sq := fun _ _ => rfl

noncomputable def isoF [CharZero K] (hF : Compat F) : TotH0 (omRes hF) (Cx hF) → K :=
  Quot.lift (fun x => (pv hF x.val.1).coeff 0) (fun x y hxy => by
    obtain ⟨w, h1, _⟩ := hxy
    rw [h1]
    rcases Quot.exists_rep y.val.1 with ⟨p, hp⟩
    rcases Quot.exists_rep w with ⟨q, hq⟩
    show (pv hF (padd hF y.val.1 (dsmul hF (Quot.mk (WeylEq F) [[], [F.one]]) w))).coeff 0 = _
    rw [← hp, ← hq, dsmul_mk, padd_mk]
    show (toP (polyAddRaw F p (deltaActRaw F [[], [F.one]] q))).coeff 0 = (toP p).coeff 0
    rw [toP_add hF, toP_dA hF, V_gen hF]
    simp)

end Fld

section P3
variable {K : Type} [Field K] {F : BaseField K}

theorem part3a [CharZero K] (hF : Compat F) :
      (∃ (R : AssocRing (Weyl1 F))
         (RΩ : RightMod R (Poly F))
         (res : TwoTermFreeRes RΩ)
         (C : NonNegLeftComplex R)
         (s : C.obj 0)
         (iso : TotH0 res C → K)
         (Φ : Poly F → TotH0 res C),
        (∀ P Q : List (List K),
          R.mul (Quot.mk (WeylEq F) P) (Quot.mk (WeylEq F) Q) =
          Quot.mk (WeylEq F) (weylMulRaw F P Q)) ∧
        (res.gen = Quot.mk (WeylEq F) [[], [F.one]]) ∧
        (∀ P : List (List K),
          res.aug (Quot.mk (WeylEq F) P) = Quot.mk (PolyEq F) (spencerAugRaw F P)) ∧
        (∀ (g : List K) (P : List (List K)),
          RΩ.smul (Quot.mk (PolyEq F) g) (Quot.mk (WeylEq F) P) =
          Quot.mk (PolyEq F) (omega1ActRaw F g P)) ∧
        (∃ e : C.obj 0 → Poly F,
          (∀ x y, e x = e y → x = y) ∧
          (∀ h, ∃ x, e x = h) ∧
          (e s = Quot.mk (PolyEq F) [F.one]) ∧
          (∀ (P : List (List K)) (x : C.obj 0) (h : List K),
            e x = Quot.mk (PolyEq F) h →
            e ((C.mod 0).smul (Quot.mk (WeylEq F) P) x) =
            Quot.mk (PolyEq F) (deltaActRaw F P h))) ∧
        (∀ u v, iso u = iso v → u = v) ∧
        (∀ c, ∃ u, iso u = c) ∧
        (∀ d : Weyl1 F, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
          Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
        (∀ g : List K, iso (Φ (Quot.mk (PolyEq F) g)) = polyCoeff F g 0) ∧
        (IsZeroCocycle C s) ∧
        (iso (Φ (Quot.mk (PolyEq F) [F.one])) ≠ F.zero)) := by
  have hs : IsZeroCocycle (Cx hF) (Quot.mk (PolyEq F) [F.one] : Poly F) := rfl
  have key : ∀ g : List K,
      isoF hF (Phi (omRes hF) (Cx hF) (Quot.mk (PolyEq F) [F.one] : Poly F) hs
        (Quot.mk (PolyEq F) g)) = polyCoeff F g 0 := by
    intro g
    show (toP (deltaActRaw F [g] [F.one])).coeff 0 = polyCoeff F g 0
    rw [toP_dA hF, pc_toP hF]
    simp [Vw, toP, hF.one, ae_one]
  refine ⟨weylRing hF, omegaMod hF, omRes hF, Cx hF, (Quot.mk (PolyEq F) [F.one] : Poly F),
    isoF hF, Phi (omRes hF) (Cx hF) (Quot.mk (PolyEq F) [F.one] : Poly F) hs,
    fun P Q => rfl, rfl, fun P => rfl, fun g P => rfl, ?_, ?_, ?_, ?_, key, hs, ?_⟩
  · refine ⟨fun x => x, fun x y h => h, fun h => ⟨h, rfl⟩, rfl, ?_⟩
    intro P x h hx
    have hx' : x = Quot.mk (PolyEq F) h := hx
    subst hx'
    rfl
  · intro u v huv
    rcases Quot.exists_rep u with ⟨x, rfl⟩
    rcases Quot.exists_rep v with ⟨y, rfl⟩
    have h0 : (pv hF x.val.1).coeff 0 = (pv hF y.val.1).coeff 0 := huv
    obtain ⟨q, hq⟩ := toP_surj hF (divX (pv hF x.val.1 - pv hF y.val.1))
    apply Quot.sound
    refine ⟨Quot.mk (PolyEq F) q, ?_, rfl⟩
    apply pv_inj hF
    rcases Quot.exists_rep y.val.1 with ⟨p, hp⟩
    show pv hF x.val.1 = pv hF (padd hF y.val.1 (dsmul hF (Quot.mk (WeylEq F) [[], [F.one]])
      (Quot.mk (PolyEq F) q)))
    rw [← hp, dsmul_mk, padd_mk]
    show pv hF x.val.1 = toP (polyAddRaw F p (deltaActRaw F [[], [F.one]] q))
    rw [toP_add hF, toP_dA hF, V_gen hF, hq]
    have hp' : pv hF y.val.1 = toP p := by rw [← hp]; rfl
    have e := X_mul_divX_add (pv hF x.val.1 - pv hF y.val.1)
    rw [coeff_sub, h0, sub_self, map_zero, add_zero] at e
    rw [e, hp']
    ring
  · intro c
    refine ⟨Quot.mk _ ⟨((Quot.mk (PolyEq F) [c] : Poly F), ()), ⟨rfl, rfl⟩⟩, ?_⟩
    show (toP [c]).coeff 0 = c
    simp [toP]
  · intro d
    exact ⟨cyc _ _ _ hs d, Phi_aug _ _ _ hs d⟩
  · rw [key]
    exact F.one_ne_zero

theorem toP_rep (hF : Compat F) (k : ℕ) (p : List K) :
    toP (List.replicate k F.zero ++ p) = X ^ k * toP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, toP, ih, hF.zero, map_zero, zero_add]; ring

theorem toP_gl (hF : Compat F) (lam a : K) (k : ℕ) : ∀ j,
    toP (gl1PullbackAux F lam j (List.replicate k F.zero ++ [a])) = X ^ k * C (a * lam ^ (j + k)) := by
  induction k with
  | zero => intro j; simp [gl1PullbackAux, toP, hF.mul, hF.pow]
  | succ k ih =>
    intro j
    simp only [List.replicate_succ, List.cons_append, gl1PullbackAux, toP]
    rw [ih]
    simp only [hF.mul, hF.zero, zero_mul, map_zero, zero_add]
    rw [show j + 1 + k = j + (k + 1) by omega]
    ring

theorem part3b [CharZero K] (hF : Compat F) :
    ∀ θ : Poly F → K, IsKLinearPoly F θ → IsGL1Equivariant F θ →
        ∀ ω : Poly F, θ ω = F.zero := by
  intro θ hlin heq ω
  obtain ⟨hadd, hsm⟩ := hlin
  have hθ : ∀ p q : List K, toP p = toP q → θ (Quot.mk _ p) = θ (Quot.mk _ q) :=
    fun p q h => by rw [(piff hF p q).2 h]
  have hmono : ∀ (k : ℕ) (a : K), θ (Quot.mk _ (List.replicate k F.zero ++ [a])) = 0 := by
    intro k a
    have h2 : F.add F.one F.one ≠ F.zero := by
      rw [hF.add, hF.one, hF.zero]; norm_num
    have e1 := heq (F.add F.one F.one) h2 (List.replicate k F.zero ++ [a])
    unfold gl1PullbackRaw at e1
    rw [hθ _ (polySmulRaw F ((2 : K) ^ (k + 1)) (List.replicate k F.zero ++ [a])) (by
      rw [toP_gl hF, toP_smul hF, toP_rep hF, hF.add, hF.one, one_add_one_eq_two]
      simp only [map_mul, map_pow, toP, mul_zero, add_zero]; ring)] at e1
    rw [hsm, hF.mul] at e1
    have e3 : ((2 : K) ^ (k + 1) - 1) * θ (Quot.mk _ (List.replicate k F.zero ++ [a])) = 0 := by
      linear_combination e1
    rcases mul_eq_zero.1 e3 with h | h
    · exfalso
      have h4 : ((2 ^ (k + 1) : ℕ) : K) = ((1 : ℕ) : K) := by
        push_cast; linear_combination h
      have h5 := Nat.cast_injective h4
      have h6 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · exact h
  have main : ∀ (p : List K) (k : ℕ), θ (Quot.mk _ (List.replicate k F.zero ++ p)) = 0 := by
    intro p
    induction p with
    | nil =>
      intro k
      rw [hθ _ [] (by rw [toP_rep hF]; simp [toP])]
      have := hsm F.zero []
      simp only [polySmulRaw, List.map_nil, hF.mul, hF.zero, zero_mul] at this
      exact this
    | cons a ps ih =>
      intro k
      rw [hθ _ (polyAddRaw F (List.replicate k F.zero ++ [a]) (List.replicate (k + 1) F.zero ++ ps))
        (by rw [toP_add hF, toP_rep hF, toP_rep hF, toP_rep hF]; simp [toP]; ring)]
      rw [hadd, hmono, ih, hF.add]; simp
  rcases Quot.exists_rep ω with ⟨p, rfl⟩
  have := main p 0
  simpa [hF.zero] using this

end P3

section P2
variable {K : Type} [Field K] {F : BaseField K}

theorem pc_neg (hF : Compat F) (p : List K) (n : ℕ) :
    polyCoeff F (polyNegRaw F p) n = - polyCoeff F p n := by
  rw [pc_toP hF, pc_toP hF, toP_neg hF, coeff_neg]

theorem pc_tail (p : List K) (n : ℕ) : polyCoeff F p.tail n = polyCoeff F p (n + 1) := by
  cases p <;> rfl

theorem part2a (hF : Compat F) : ∀ p q : List K,
    LaurentEq F (cechDiffP1Raw F p q) ([], []) → PolyEq F p [] ∧ PolyEq F q [] := by
  intro p q h
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have := h (Int.ofNat (n + 1 + 1))
    exact this
  · cases n with
    | zero =>
      have := h (Int.ofNat 0)
      have e : F.neg (polyCoeff F q 0) = F.zero := this
      show polyCoeff F q 0 = F.zero
      rw [hF.neg, hF.zero, neg_eq_zero] at e
      rw [e, hF.zero]
    | succ n =>
      have := h (Int.negSucc n)
      have e : polyCoeff F (polyNegRaw F q.tail) n = F.zero := this
      show polyCoeff F q (n + 1) = F.zero
      rw [pc_neg hF, pc_tail, hF.zero, neg_eq_zero] at e
      rw [e, hF.zero]

end P2

def ratBF : BaseField ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_add := mul_add
  one_ne_zero := one_ne_zero
  mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha

theorem ratBF_nat (n : ℕ) : natCast ratBF n = (n : ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natCast, ih]; push_cast; rfl

end OMA.P_mo_298650

open OMA.P_mo_298650

theorem OMA.solution : type_of% @OMA.S_mo_298650.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D R Ω RΩ res C s hs
    refine ⟨Phi res C s hs, fun d => ⟨cyc res C s hs d, Phi_aug res C s hs d⟩, fun d₁ d₂ => ?_⟩
    have hc := cyc res C s hs (R.add d₁ d₂)
    rw [(C.mod 0).add_smul] at hc
    refine ⟨hc, ?_⟩
    rw [← res.aug_add, Phi_aug]
    exact mk_congr res C _ _ _ _ (by rw [(C.mod 0).add_smul])
  · intro K F
    letI := fieldOf F
    have hF : Compat F := compatOf F
    refine ⟨part2a hF, ?_, ?_, ?_⟩
    · intro f
      constructor
      · intro h1
        refine ⟨f.1.tail.tail, F.neg (polyCoeff F f.1 0) :: polyNegRaw F f.2, ?_⟩
        intro m
        rcases m with n | n
        · rcases n with _ | _ | n
          · show F.neg (F.neg (polyCoeff F f.1 0)) = polyCoeff F f.1 0
            rw [hF.neg, hF.neg, neg_neg]
          · show F.zero = polyCoeff F f.1 1
            exact h1.symm
          · show polyCoeff F f.1.tail.tail n = polyCoeff F f.1 (n + 1 + 1)
            rw [pc_tail, pc_tail]
        · show polyCoeff F (polyNegRaw F (polyNegRaw F f.2)) n = polyCoeff F f.2 n
          rw [pc_neg hF, pc_neg hF, neg_neg]
      · rintro ⟨p, q, h⟩
        have := h (Int.ofNat 1)
        exact this.symm
    · intro c
      exact ⟨([F.zero, c], []), rfl⟩
    · intro φ hφ c
      rcases hc : φ c with ⟨a, b⟩
      rcases Quot.exists_rep a with ⟨p, rfl⟩
      rcases Quot.exists_rep b with ⟨q, rfl⟩
      have h1 := hφ c p q hc
      have h2 : LaurentEq F (cechDiffP1Raw F p q) ([], []) := by
        intro m
        exact congrFun (congrArg (Quot.lift (laurentCoeff F) (fun a b h => funext h) :
          Laurent F → Int → K) h1) m
      obtain ⟨hp, hq⟩ := part2a hF p q h2
      exact Prod.ext (Quot.sound hp) (Quot.sound hq)
  · intro K F hc
    letI := fieldOf F
    have hF : Compat F := compatOf F
    haveI : CharZero K := charZeroOf hF hc
    exact ⟨part3a hF, part3b hF⟩
  · refine ⟨ℚ, ratBF, fun n => ?_⟩
    rw [ratBF_nat]
    show ((n + 1 : ℕ) : ℚ) ≠ 0
    positivity

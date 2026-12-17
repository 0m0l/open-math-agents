import OMAStatements.S_mo_407134
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209w1B

open OMA.S_mo_407134

theorem fd_add_zero (F : FieldData) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem fd_mul_one (F : FieldData) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem fd_right_distrib (F : FieldData) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]

theorem fd_add_left_cancel (F : FieldData) {a b c : F.Carrier} (h : F.add a b = F.add a c) :
    b = c := by
  have := congrArg (F.add (F.neg a)) h
  rwa [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at this

theorem fd_mul_zero (F : FieldData) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  apply fd_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, fd_add_zero]

theorem fd_zero_mul (F : FieldData) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact fd_mul_zero F a

instance fdZero (F : FieldData) : Zero F.Carrier := ⟨F.zero⟩
instance fdOne (F : FieldData) : One F.Carrier := ⟨F.one⟩
instance fdAdd (F : FieldData) : Add F.Carrier := ⟨F.add⟩
instance fdMul (F : FieldData) : Mul F.Carrier := ⟨F.mul⟩
instance fdNeg (F : FieldData) : Neg F.Carrier := ⟨F.neg⟩
instance fdSub (F : FieldData) : Sub F.Carrier := ⟨fun a b => F.add a (F.neg b)⟩
instance fdNatCast (F : FieldData) : NatCast F.Carrier := ⟨fieldNatCast F⟩
instance fdIntCast (F : FieldData) : IntCast F.Carrier := ⟨fieldIntCast F⟩

instance fdCommRing (F : FieldData) : CommRing F.Carrier where
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fd_add_zero F
  add_comm := F.add_comm
  neg_add_cancel := F.neg_add
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fd_mul_one F
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := fd_right_distrib F
  zero_mul := fd_zero_mul F
  mul_zero := fd_mul_zero F
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl

theorem fd_add_eq (F : FieldData) (a b : F.Carrier) : F.add a b = a + b := rfl
theorem fd_mul_eq (F : FieldData) (a b : F.Carrier) : F.mul a b = a * b := rfl
theorem fd_zero_eq (F : FieldData) : F.zero = 0 := rfl

theorem fd_mul_inv (F : FieldData) (a : F.Carrier) (h : a ≠ 0) : a * F.inv a = 1 :=
  F.mul_inv a h

theorem fd_inv_ne (F : FieldData) (a : F.Carrier) (h : a ≠ 0) : F.inv a ≠ 0 := by
  intro h0
  have := fd_mul_inv F a h
  rw [h0, mul_zero] at this
  exact F.one_ne_zero this.symm

theorem fd_mul_ne (F : FieldData) (a b : F.Carrier) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h0
  apply ha
  have := fd_mul_inv F b hb
  linear_combination (F.inv b) * h0 - a * this

theorem fd_inv_mul (F : FieldData) (a b : F.Carrier) (ha : a ≠ 0) (hb : b ≠ 0) :
    F.inv (a * b) = F.inv a * F.inv b := by
  have h1 := fd_mul_inv F a ha
  have h2 := fd_mul_inv F b hb
  have h3 := fd_mul_inv F (a * b) (fd_mul_ne F a b ha hb)
  linear_combination (-(F.inv (a * b))) * h1 - (F.inv (a * b)) * a * F.inv a * h2 +
    F.inv a * F.inv b * h3

instance omZero {k : FieldData} (X : SmoothProjCurveData k) : Zero X.Omega1 := ⟨X.Ωzero⟩
instance omAdd {k : FieldData} (X : SmoothProjCurveData k) : Add X.Omega1 := ⟨X.Ωadd⟩
instance omNeg {k : FieldData} (X : SmoothProjCurveData k) : Neg X.Omega1 := ⟨X.Ωneg⟩

instance omegaACG {k : FieldData} (X : SmoothProjCurveData k) : AddCommGroup X.Omega1 where
  add_assoc := X.Ωadd_assoc
  zero_add := X.Ωzero_add
  add_zero a := by
    show X.Ωadd a X.Ωzero = a
    rw [X.Ωadd_comm]; exact X.Ωzero_add a
  add_comm := X.Ωadd_comm
  neg_add_cancel := X.Ωneg_add
  nsmul := nsmulRec
  zsmul := zsmulRec

section curve

variable {k : FieldData} (X : SmoothProjCurveData k)

theorem res_add' (P : X.Point) (a b : X.Omega1) : X.res P (a + b) = X.res P a + X.res P b :=
  X.res_add P a b

theorem smul_mul' (a b : X.K.Carrier) (ω : X.Omega1) : X.smul (a * b) ω = X.smul a (X.smul b ω) :=
  X.smul_mul a b ω

theorem smul_add' (a : X.K.Carrier) (ω₁ ω₂ : X.Omega1) :
    X.smul a (ω₁ + ω₂) = X.smul a ω₁ + X.smul a ω₂ :=
  X.smul_add a ω₁ ω₂

theorem om_smul_zero (a : X.K.Carrier) : X.smul a 0 = 0 := by
  have h := X.smul_add a 0 0
  have h' : X.smul a 0 + 0 = X.smul a 0 + X.smul a 0 := by
    rw [add_zero]; exact (congrArg (X.smul a) (add_zero (0 : X.Omega1)).symm).trans h
  exact (add_left_cancel h').symm

theorem res_zero (P : X.Point) : X.res P 0 = 0 := by
  have h := X.res_add P 0 0
  have h' : X.res P 0 + 0 = X.res P 0 + X.res P 0 := by
    rw [add_zero]; exact (congrArg (X.res P) (add_zero (0 : X.Omega1)).symm).trans h
  exact (add_left_cancel h').symm

theorem res_neg (P : X.Point) (ω : X.Omega1) : X.res P (-ω) = - X.res P ω := by
  have h := res_add' X P (-ω) ω
  rw [neg_add_cancel, res_zero] at h
  linear_combination -h

/-- logarithmic derivative -/
noncomputable def dlog (f : X.K.Carrier) : X.Omega1 := X.smul (X.K.inv f) (X.d f)

theorem dlog_mul (f g : X.K.Carrier) (hf : f ≠ 0) (hg : g ≠ 0) :
    dlog X (f * g) = dlog X f + dlog X g := by
  unfold dlog
  have hd : X.d (f * g) = X.smul f (X.d g) + X.smul g (X.d f) := X.d_mul f g
  rw [hd, fd_inv_mul _ f g hf hg, smul_add', ← smul_mul', ← smul_mul']
  have e1 : X.K.inv f * X.K.inv g * f = X.K.inv g := by
    linear_combination (X.K.inv g) * fd_mul_inv _ f hf
  have e2 : X.K.inv f * X.K.inv g * g = X.K.inv f := by
    linear_combination (X.K.inv f) * fd_mul_inv _ g hg
  rw [e1, e2, add_comm]

theorem dlog_one : dlog X 1 = 0 := by
  unfold dlog
  have : X.d 1 = 0 := X.d_one
  rw [this, om_smul_zero]

theorem dlog_inv (f : X.K.Carrier) (hf : f ≠ 0) : dlog X (X.K.inv f) = - dlog X f := by
  have h := dlog_mul X f (X.K.inv f) hf (fd_inv_ne _ f hf)
  rw [fd_mul_inv _ f hf, dlog_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem natPow_ne (t : X.K.Carrier) (ht : t ≠ 0) (n : ℕ) : fieldNatPow X.K t n ≠ 0 := by
  induction n with
  | zero => exact X.K.one_ne_zero
  | succ n ih => exact fd_mul_ne _ t _ ht ih

theorem zPow_ne (t : X.K.Carrier) (ht : t ≠ 0) (m : ℤ) : fieldZPow X.K t m ≠ 0 := by
  cases m with
  | ofNat n => exact natPow_ne X t ht n
  | negSucc n => exact fd_inv_ne _ _ (natPow_ne X t ht (n + 1))

theorem res_dlog_natPow (P : X.Point) (n : ℕ) :
    X.res P (dlog X (fieldNatPow X.K (X.uniformizer P) n)) =
      (n : k.Carrier) * (X.ptDeg P : k.Carrier) := by
  induction n with
  | zero =>
    show X.res P (dlog X 1) = _
    rw [dlog_one, res_zero]; simp
  | succ n ih =>
    show X.res P (dlog X (X.uniformizer P * fieldNatPow X.K (X.uniformizer P) n)) = _
    rw [dlog_mul X _ _ (X.uniformizer_ne_zero P) (natPow_ne X _ (X.uniformizer_ne_zero P) n)]
    rw [res_add', ih]
    have h2 : X.res P (dlog X (X.uniformizer P)) = (X.ptDeg P : k.Carrier) :=
      X.res_dlog_uniformizer P
    rw [h2]; push_cast; ring

theorem res_dlog_zPow (P : X.Point) (m : ℤ) :
    X.res P (dlog X (fieldZPow X.K (X.uniformizer P) m)) =
      (m : k.Carrier) * (X.ptDeg P : k.Carrier) := by
  cases m with
  | ofNat n =>
    show X.res P (dlog X (fieldNatPow X.K (X.uniformizer P) n)) = _
    rw [res_dlog_natPow]; simp
  | negSucc n =>
    show X.res P (dlog X (X.K.inv (fieldNatPow X.K (X.uniformizer P) (n + 1)))) = _
    rw [dlog_inv X _ (natPow_ne X _ (X.uniformizer_ne_zero P) _), res_neg, res_dlog_natPow,
      Int.cast_negSucc]
    ring

theorem res_conn (L : LineBundleWithConnection X) (P : X.Point) :
    X.res P L.connForm = ((L.order P * (X.ptDeg P : ℤ) : ℤ) : k.Carrier) := by
  obtain ⟨u, η, hu, hη, h⟩ := L.local_regular P
  have h' : dlog X (u * fieldZPow X.K (X.uniformizer P) (L.order P)) + η = L.connForm := h
  have hu0 := X.localUnit_ne_zero P u hu
  have hz := zPow_ne X _ (X.uniformizer_ne_zero P) (L.order P)
  rw [← h', dlog_mul X _ _ hu0 hz, res_add', res_add', X.res_regular P η hη,
    X.res_regular P (dlog X u) (X.regular_dlog_unit P u hu), res_dlog_zPow]
  push_cast
  show 0 + _ + 0 = _
  ring

theorem listSum_cast {α : Type} (f : α → ℤ) (l : List α) :
    fieldListSum k (l.map (fun P => ((f P : ℤ) : k.Carrier))) =
      ((intListSum (l.map f) : ℤ) : k.Carrier) := by
  induction l with
  | nil => show (0 : k.Carrier) = ((0 : ℤ) : k.Carrier); simp
  | cons x xs ih =>
    show ((f x : ℤ) : k.Carrier) + fieldListSum k (xs.map (fun P => ((f P : ℤ) : k.Carrier))) =
      ((f x + intListSum (xs.map f) : ℤ) : k.Carrier)
    rw [ih, Int.cast_add]

end curve

theorem part1 (k : FieldData) (X : SmoothProjCurveData k) (L : LineBundleWithConnection X) :
    fieldIntCast k (lineBundleDeg L) = k.zero := by
  have hout : ∀ P, P ∉ L.support → X.res P L.connForm = k.zero := by
    intro P hP
    rw [res_conn, L.order_zero_outside P hP]
    simp
    rfl
  have h := X.residue_theorem L.connForm L.support L.support_nodup hout
  have hmap : L.support.map (X.res · L.connForm) =
      L.support.map (fun P => ((L.order P * (X.ptDeg P : ℤ) : ℤ) : k.Carrier)) :=
    List.map_congr_left (fun P _ => res_conn X L P)
  rw [hmap, listSum_cast (fun P => L.order P * (X.ptDeg P : ℤ))] at h
  exact h

theorem part4 (k : FieldData) (m : ℤ) : hasP1Connection k m ↔ fieldIntCast k m = k.zero := by
  constructor
  · rintro ⟨f, g, h⟩
    exact (h (Int.negSucc 0)).symm
  · intro h
    refine ⟨[], [], fun e => ?_⟩
    rcases e with n | _ | j
    · rfl
    · exact h.symm
    · show -(0 : k.Carrier) = 0
      exact neg_zero

theorem part5 (p : ℕ) (hp : 2 ≤ p) (d : ℤ) (h : ∀ e : ℕ, ((p ^ e : ℕ) : ℤ) ∣ d) : d = 0 := by
  by_contra hd
  have h1 := Int.natCast_dvd.mp (h d.natAbs)
  have h2 : p ^ d.natAbs ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h1
  have h3 : d.natAbs < 2 ^ d.natAbs := Nat.lt_two_pow_self
  have h4 : 2 ^ d.natAbs ≤ p ^ d.natAbs := Nat.pow_le_pow_left hp _
  omega

end OMA.X209w1B

open OMA.X209w1B in
theorem OMA.solution : type_of% @OMA.S_mo_407134.main := by
  refine ⟨part1, fun k hk X L => hk _ (part1 k X L), fun k p hk X L => (hk.2 _).mp (part1 k X L),
    part4, fun k p hk => ⟨?_, (part4 k p).mpr ((hk.2 p).mpr dvd_rfl)⟩, part5⟩
  have := hk.1
  omega

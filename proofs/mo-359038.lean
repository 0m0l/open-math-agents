import OMAStatements.S_mo_359038
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_359038

/-! ## rational model -/

def qToRat : QCarrier → ℚ :=
  Quotient.lift (s := qSetoid) (fun p : Int × Nat => (p.1 : ℚ) / ((p.2 : ℚ) + 1)) (by
    intro a b h
    have h' : a.1 * Int.ofNat (b.2 + 1) = b.1 * Int.ofNat (a.2 + 1) := h
    have ha : ((a.2 : ℚ) + 1) ≠ 0 := by positivity
    have hb : ((b.2 : ℚ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff ha hb]
    have h'' : ((a.1 * Int.ofNat (b.2 + 1) : Int) : ℚ) = ((b.1 * Int.ofNat (a.2 + 1) : Int) : ℚ) := by
      rw [h']
    push_cast [Int.ofNat_eq_coe] at h''
    linarith)

def ratToQ (q : ℚ) : QCarrier := Quotient.mk qSetoid (q.num, q.den - 1)

theorem qToRat_mk (p : Int × Nat) : qToRat (Quotient.mk qSetoid p) = (p.1 : ℚ) / ((p.2 : ℚ) + 1) := rfl

theorem den_sub_one (q : ℚ) : (((q.den - 1 : Nat) : ℚ) + 1) = (q.den : ℚ) := by
  have := q.den_pos
  have h : q.den - 1 + 1 = q.den := Nat.sub_add_cancel this
  exact_mod_cast h

def qEquiv : QCarrier ≃ ℚ where
  toFun := qToRat
  invFun := ratToQ
  left_inv x := by
    induction x using Quotient.ind with
    | _ p =>
    apply Quotient.sound
    show (qToRat (Quotient.mk qSetoid p)).num * Int.ofNat (p.2 + 1) =
      p.1 * Int.ofNat ((qToRat (Quotient.mk qSetoid p)).den - 1 + 1)
    rw [qToRat_mk]
    set q : ℚ := (p.1 : ℚ) / ((p.2 : ℚ) + 1) with hq
    have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
    rw [hd]
    have h1 := Rat.num_div_den q
    have ha : ((p.2 : ℚ) + 1) ≠ 0 := by positivity
    have hden : (q.den : ℚ) ≠ 0 := by have := q.den_pos; positivity
    have key : (q.num : ℚ) * ((p.2 : ℚ) + 1) = (p.1 : ℚ) * (q.den : ℚ) := by
      have e1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      rw [e1, hq]; field_simp
    have : ((q.num * Int.ofNat (p.2 + 1) : Int) : ℚ) = ((p.1 * Int.ofNat q.den : Int) : ℚ) := by
      push_cast [Int.ofNat_eq_coe]; linarith
    exact_mod_cast this
  right_inv q := by
    show qToRat (Quotient.mk qSetoid (q.num, q.den - 1)) = q
    rw [qToRat_mk]
    simp only
    rw [den_sub_one, Rat.num_div_den]

theorem qrec (n : Nat) :
    qEquiv (Nat.rec (motive := fun _ => QCarrier) (qEquiv.symm 0)
      (fun _ acc => qEquiv.symm (qEquiv acc + 1)) n) = (n : ℚ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    show qEquiv (qEquiv.symm (qEquiv (Nat.rec (motive := fun _ => QCarrier) (qEquiv.symm 0)
      (fun _ acc => qEquiv.symm (qEquiv acc + 1)) k) + 1)) = _
    rw [Equiv.apply_symm_apply, ih]; push_cast; ring

def QField : CharZeroField where
  carrier := QCarrier
  zero := qEquiv.symm 0
  one := qEquiv.symm 1
  add a b := qEquiv.symm (qEquiv a + qEquiv b)
  neg a := qEquiv.symm (-qEquiv a)
  mul a b := qEquiv.symm (qEquiv a * qEquiv b)
  invNat n := qEquiv.symm (1 / ((n : ℚ) + 1))
  add_assoc a b c := by simp [add_assoc]
  zero_add a := by simp
  add_zero a := by simp
  add_comm a b := by simp [add_comm]
  add_left_neg a := by simp
  mul_assoc a b c := by simp [mul_assoc]
  one_mul a := by simp
  mul_one a := by simp
  mul_comm a b := by simp [mul_comm]
  left_distrib a b c := by simp [mul_add]
  mul_invNat n := by
    show qEquiv.symm (qEquiv (Nat.rec (motive := fun _ => QCarrier) (qEquiv.symm 0)
      (fun _ acc => qEquiv.symm (qEquiv acc + qEquiv (qEquiv.symm 1))) (n + 1)) *
        qEquiv (qEquiv.symm (1 / ((n : ℚ) + 1)))) = qEquiv.symm 1
    simp only [Equiv.apply_symm_apply]
    rw [qrec]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    congr 1
    push_cast
    field_simp
  one_ne_zero h := by
    have := congrArg qEquiv h
    simp at this

/-! ## module algebra -/

def KMod.acg {K : CharZeroField} (M : KMod K) : AddCommGroup M.carrier :=
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := M.add_zero
    add_comm := M.add_comm
    neg_add_cancel := M.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem KMod.add_def {K : CharZeroField} (M : KMod K) (a b : M.carrier) :
    M.add a b = (letI := M.acg; a + b) := rfl
theorem KMod.neg_def {K : CharZeroField} (M : KMod K) (a : M.carrier) :
    M.neg a = (letI := M.acg; -a) := rfl
theorem KMod.zero_def {K : CharZeroField} (M : KMod K) :
    M.zero = (letI := M.acg; (0 : M.carrier)) := rfl

theorem KMod.add_neg' {K : CharZeroField} (M : KMod K) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  letI := M.acg; exact add_neg_cancel x

theorem KMod.neg_zero' {K : CharZeroField} (M : KMod K) : M.neg M.zero = M.zero := by
  letI := M.acg; exact neg_zero

theorem KMod.smul_zero' {K : CharZeroField} (M : KMod K) (c : K.carrier) :
    M.smul c M.zero = M.zero := by
  letI := M.acg
  have h := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h
  have h' : M.smul c M.zero = M.smul c M.zero + M.smul c M.zero := h
  have : M.smul c M.zero + M.smul c M.zero + -M.smul c M.zero =
      M.smul c M.zero + -M.smul c M.zero := by rw [← h']
  have h3 : M.smul c M.zero = 0 := by simpa using this
  exact h3

theorem KMod.smul_neg' {K : CharZeroField} (M : KMod K) (c : K.carrier) (x : M.carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  letI := M.acg
  have h := M.smul_add c (M.neg x) x
  rw [M.add_left_neg, M.smul_zero'] at h
  have h' : (0 : M.carrier) = M.smul c (M.neg x) + M.smul c x := h
  show M.smul c (M.neg x) = -M.smul c x
  exact (eq_neg_of_add_eq_zero_left h'.symm)

theorem KLinear.map_neg' {K : CharZeroField} {M N : KMod K} (f : KLinear M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  letI := N.acg
  have h := f.map_add (M.neg x) x
  rw [M.add_left_neg, f.map_zero] at h
  have h' : (0 : N.carrier) = f.toFun (M.neg x) + f.toFun x := h
  show f.toFun (M.neg x) = -f.toFun x
  exact (eq_neg_of_add_eq_zero_left h'.symm)

def selfMod (K : CharZeroField) : KMod K where
  carrier := K.carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K.add_zero
  add_comm := K.add_comm
  add_left_neg := K.add_left_neg
  smul_add := K.left_distrib
  add_smul a b x := by rw [K.mul_comm, K.left_distrib, K.mul_comm x a, K.mul_comm x b]
  mul_smul := K.mul_assoc
  one_smul := K.one_mul

def unitMod (K : CharZeroField) : KMod K where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

theorem K_mul_zero (K : CharZeroField) (a : K.carrier) : K.mul a K.zero = K.zero :=
  (selfMod K).smul_zero' a

theorem K_mul_sub (K : CharZeroField) (c a b : K.carrier) :
    K.mul c (K.add a (K.neg b)) = K.add (K.mul c a) (K.neg (K.mul c b)) := by
  rw [K.left_distrib]
  congr 1
  exact (selfMod K).smul_neg' c b

def zeroLin {K : CharZeroField} (M N : KMod K) : KLinear M N where
  toFun _ := N.zero
  map_zero := rfl
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul c _ := (N.smul_zero' c).symm

def idLin {K : CharZeroField} (M : KMod K) : KLinear M M where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

def omegaSpec (K : CharZeroField) : Omega1PathSpec K where
  zeroMod := selfMod K
  oneMod := unitMod K
  one0 := K.one
  mul00 := K.mul
  mul01 _ _ := ()
  d0 := zeroLin _ _
  c0 a := a
  ev0 a := a
  ev1 a := a
  integ := zeroLin _ _
  mul00_assoc := K.mul_assoc
  mul00_comm := K.mul_comm
  one_mul00 := K.one_mul
  leibniz00 _ _ := rfl
  c0_mul _ _ := rfl
  c0_d0 _ := rfl
  ev0_mul _ _ := rfl
  ev1_mul _ _ := rfl
  ev0_c0 _ := rfl
  ev1_c0 _ := rfl
  contraction0 f := ((selfMod K).add_neg' f).symm
  contraction1 _ := rfl

def pathSpec (K : CharZeroField) : FunctorialPathSpec K where
  P A := A
  mapP f := f
  c A := cochainId A
  ev0 A := cochainId A
  ev1 A := cochainId A
  ev0_comp_c _ _ _ := rfl
  ev1_comp_c _ _ _ := rfl
  contraction A :=
    { h := fun n => zeroLin _ _
      homotopy_eq := fun n x => by
        show (A.obj (n + 1)).add ((A.d n).toFun (A.obj n).zero) (A.obj (n + 1)).zero =
          (A.obj (n + 1)).sub x x
        rw [(A.d n).map_zero, (A.obj (n + 1)).add_zero]
        exact ((A.obj (n + 1)).add_neg' x).symm }
  mapP_id _ _ _ := rfl
  mapP_comp _ _ _ _ := rfl
  mapP_c _ _ _ := rfl
  mapP_ev0 _ _ _ := rfl
  mapP_ev1 _ _ _ := rfl

def KMod.prod {K : CharZeroField} (M N : KMod K) : KMod K where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add a b := (M.add a.1 b.1, N.add a.2 b.2)
  neg a := (M.neg a.1, N.neg a.2)
  smul c a := (M.smul c a.1, N.smul c a.2)
  add_assoc a b c := Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  zero_add a := Prod.ext (M.zero_add _) (N.zero_add _)
  add_zero a := Prod.ext (M.add_zero _) (N.add_zero _)
  add_comm a b := Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  add_left_neg a := Prod.ext (M.add_left_neg _) (N.add_left_neg _)
  smul_add c a b := Prod.ext (M.smul_add _ _ _) (N.smul_add _ _ _)
  add_smul c d a := Prod.ext (M.add_smul _ _ _) (N.add_smul _ _ _)
  mul_smul c d a := Prod.ext (M.mul_smul _ _ _) (N.mul_smul _ _ _)
  one_smul a := Prod.ext (M.one_smul _) (N.one_smul _)

def polySpec (K : CharZeroField) : PolyCDGACylSpec K where
  baseMod := selfMod K
  baseOne := K.one
  baseMul := K.mul
  deg0Mod := (selfMod K).prod (selfMod K)
  degNeg1Mod := selfMod K
  cylOne := (K.one, K.one)
  mul00 f g := (K.mul f.1 g.1, K.mul f.2 g.2)
  mul0N1 f g := K.mul f.2 g
  dNeg1 :=
    { toFun := fun g => (K.zero, g)
      map_zero := rfl
      map_add := fun x y => Prod.ext (K.zero_add K.zero).symm rfl
      map_smul := fun c x => Prod.ext (K_mul_zero K c).symm rfl }
  i0 :=
    { toFun := fun a => (a, a)
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  i1 :=
    { toFun := fun a => (a, K.zero)
      map_zero := rfl
      map_add := fun x y => Prod.ext rfl (K.zero_add K.zero).symm
      map_smul := fun c x => Prod.ext rfl (K_mul_zero K c).symm }
  p0 :=
    { toFun := fun f => f.1
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  contraction :=
    { toFun := fun f => K.add f.2 (K.neg f.1)
      map_zero := by
        show K.add K.zero (K.neg K.zero) = K.zero
        exact (selfMod K).add_neg' K.zero
      map_add := fun x y => by
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        letI := (selfMod K).acg
        show (x2 + y2) + -(x1 + y1) = (x2 + -x1) + (y2 + -y1)
        abel
      map_smul := fun c x => by
        obtain ⟨x1, x2⟩ := x
        exact (K_mul_sub K c x2 x1).symm }
  mul00_assoc f g h := Prod.ext (K.mul_assoc _ _ _) (K.mul_assoc _ _ _)
  mul00_comm f g := Prod.ext (K.mul_comm _ _) (K.mul_comm _ _)
  one_mul00 f := Prod.ext (K.one_mul _) (K.one_mul _)
  leibniz0N1 f g := Prod.ext (K_mul_zero K f.1).symm rfl
  i0_mul _ _ := rfl
  i1_mul a b := Prod.ext rfl (K_mul_zero K K.zero).symm
  p0_mul _ _ := rfl
  p0_dNeg1 _ := rfl
  p0_i0 _ := rfl
  p0_i1 _ := rfl
  homotopy0 f := by
    obtain ⟨f1, f2⟩ := f
    letI := (selfMod K).acg
    apply Prod.ext
    · show (0 : (selfMod K).carrier) = f1 + -f1
      abel
    · rfl
  homotopyNeg1 g := by
    letI := (selfMod K).acg
    show (g : (selfMod K).carrier) + -(0 : (selfMod K).carrier) = g
    abel
  coprod_separates := ⟨K.one, fun h => K.one_ne_zero (congrArg Prod.snd h)⟩

theorem polyFold (K : CharZeroField) : FoldObstruction K (polySpec K) := by
  refine ⟨(K.zero, K.one), fun h => K.one_ne_zero (congrArg Prod.snd h), rfl, ?_⟩
  intro P Φ _ hΦ
  exact hΦ _ _ rfl

end OMA.S_mo_359038

namespace OMA.S_mo_359038

theorem KLinear.ext' {K : CharZeroField} {M N : KMod K} :
    ∀ {f g : KLinear M N}, (∀ x, f.toFun x = g.toFun x) → f = g := by
  rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h
  have : f = g := funext h
  subst this
  rfl

theorem CochainMap.ext' {K : CharZeroField} {V W : CochainComplex K} :
    ∀ {F G : CochainMap V W}, (∀ n x, (F.app n).toFun x = (G.app n).toFun x) → F = G := by
  rintro ⟨Fa, _⟩ ⟨Ga, _⟩ h
  have : Fa = Ga := funext fun n => KLinear.ext' (h n)
  subst this
  rfl

theorem ChainHomotopy.ext' {K : CharZeroField} {V W : CochainComplex K} {f g : CochainMap V W} :
    ∀ {H H' : ChainHomotopy f g}, (∀ n x, (H.h n).toFun x = (H'.h n).toFun x) → H = H' := by
  rintro ⟨Ha, _⟩ ⟨Hb, _⟩ h
  have : Ha = Hb := funext fun n => KLinear.ext' (h n)
  subst this
  rfl

theorem HomotopyTriple.ext' {K : CharZeroField} {V W : CochainComplex K} :
    ∀ {T T' : HomotopyTriple V W},
    (∀ n x, (T.f0.app n).toFun x = (T'.f0.app n).toFun x) →
    (∀ n x, (T.f1.app n).toFun x = (T'.f1.app n).toFun x) →
    (∀ n x, (T.hom.h n).toFun x = (T'.hom.h n).toFun x) → T = T' := by
  rintro ⟨a0, a1, ha⟩ ⟨b0, b1, hb⟩ h0 h1 hh
  have e0 : a0 = b0 := CochainMap.ext' h0
  have e1 : a1 = b1 := CochainMap.ext' h1
  subst e0
  subst e1
  have : ha = hb := ChainHomotopy.ext' hh
  subst this
  rfl

def KLinear.comp' {K : CharZeroField} {L M N : KMod K} (g : KLinear M N) (f : KLinear L M) :
    KLinear L N where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]

def cylObj {K : CharZeroField} (V : CochainComplex K) (n : Int) : KMod K :=
  (V.obj n).prod ((V.obj n).prod (V.obj (n + 1)))

def cylD {K : CharZeroField} (V : CochainComplex K) (n : Int) :
    KLinear (cylObj V n) (cylObj V (n + 1)) where
  toFun := fun (z : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier)) =>
    (((V.obj (n + 1)).add ((V.d n).toFun z.1) ((V.obj (n + 1)).neg z.2.2),
      ((V.obj (n + 1)).add ((V.d n).toFun z.2.1) z.2.2,
       (V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun z.2.2))) :
      (V.obj (n + 1)).carrier × ((V.obj (n + 1)).carrier × (V.obj (n + 1 + 1)).carrier))
  map_zero := by
    show (((V.obj (n + 1)).add ((V.d n).toFun (V.obj n).zero) ((V.obj (n + 1)).neg (V.obj (n + 1)).zero),
      ((V.obj (n + 1)).add ((V.d n).toFun (V.obj n).zero) (V.obj (n + 1)).zero,
       (V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun (V.obj (n + 1)).zero))) :
      (V.obj (n + 1)).carrier × ((V.obj (n + 1)).carrier × (V.obj (n + 1 + 1)).carrier)) =
      ((V.obj (n + 1)).zero, ((V.obj (n + 1)).zero, (V.obj (n + 1 + 1)).zero))
    rw [(V.d n).map_zero, (V.d (n + 1)).map_zero, KMod.neg_zero', KMod.neg_zero', KMod.add_zero]
  map_add a b := by
    obtain ⟨x, y, s⟩ := a
    obtain ⟨x', y', s'⟩ := b
    show (((V.obj (n + 1)).add ((V.d n).toFun ((V.obj n).add x x'))
        ((V.obj (n + 1)).neg ((V.obj (n + 1)).add s s')),
      ((V.obj (n + 1)).add ((V.d n).toFun ((V.obj n).add y y')) ((V.obj (n + 1)).add s s'),
       (V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun ((V.obj (n + 1)).add s s')))) :
      (V.obj (n + 1)).carrier × ((V.obj (n + 1)).carrier × (V.obj (n + 1 + 1)).carrier)) =
      ((V.obj (n + 1)).add ((V.obj (n + 1)).add ((V.d n).toFun x) ((V.obj (n + 1)).neg s))
          ((V.obj (n + 1)).add ((V.d n).toFun x') ((V.obj (n + 1)).neg s')),
        ((V.obj (n + 1)).add ((V.obj (n + 1)).add ((V.d n).toFun y) s)
          ((V.obj (n + 1)).add ((V.d n).toFun y') s'),
         (V.obj (n + 1 + 1)).add ((V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun s))
          ((V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun s'))))
    rw [(V.d n).map_add, (V.d n).map_add, (V.d (n + 1)).map_add]
    simp only [KMod.add_def, KMod.neg_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · letI := (V.obj (n + 1)).acg; dsimp only; abel
    · letI := (V.obj (n + 1)).acg; dsimp only; abel
    · letI := (V.obj (n + 1 + 1)).acg; dsimp only; abel
  map_smul c a := by
    obtain ⟨x, y, s⟩ := a
    show (((V.obj (n + 1)).add ((V.d n).toFun ((V.obj n).smul c x))
        ((V.obj (n + 1)).neg ((V.obj (n + 1)).smul c s)),
      ((V.obj (n + 1)).add ((V.d n).toFun ((V.obj n).smul c y)) ((V.obj (n + 1)).smul c s),
       (V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun ((V.obj (n + 1)).smul c s)))) :
      (V.obj (n + 1)).carrier × ((V.obj (n + 1)).carrier × (V.obj (n + 1 + 1)).carrier)) =
      ((V.obj (n + 1)).smul c ((V.obj (n + 1)).add ((V.d n).toFun x) ((V.obj (n + 1)).neg s)),
        ((V.obj (n + 1)).smul c ((V.obj (n + 1)).add ((V.d n).toFun y) s),
         (V.obj (n + 1 + 1)).smul c ((V.obj (n + 1 + 1)).neg ((V.d (n + 1)).toFun s))))
    rw [(V.d n).map_smul, (V.d n).map_smul, (V.d (n + 1)).map_smul, KMod.smul_add, KMod.smul_add,
      KMod.smul_neg', KMod.smul_neg']

def cyl {K : CharZeroField} (V : CochainComplex K) : CochainComplex K where
  obj := cylObj V
  d := cylD V
  d_sq n z := by
    obtain ⟨x, y, s⟩ := z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylD, cylObj, KMod.prod]
    · rw [(V.d (n + 1)).map_add, KLinear.map_neg', V.d_sq]
      simp only [KMod.add_def, KMod.neg_def, KMod.zero_def]
      letI := (V.obj (n + 1 + 1)).acg; abel
    · rw [(V.d (n + 1)).map_add, V.d_sq]
      simp only [KMod.add_def, KMod.neg_def, KMod.zero_def]
      letI := (V.obj (n + 1 + 1)).acg; abel
    · rw [KLinear.map_neg', V.d_sq, KMod.neg_zero', KMod.neg_zero']

def i0Lin {K : CharZeroField} (V : CochainComplex K) (n : Int) : KLinear (V.obj n) (cylObj V n) where
  toFun x := ((x, ((V.obj n).zero, (V.obj (n + 1)).zero)) :
    (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier))
  map_zero := rfl
  map_add a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.zero_add]
  map_smul c a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.smul_zero']

def i1Lin {K : CharZeroField} (V : CochainComplex K) (n : Int) : KLinear (V.obj n) (cylObj V n) where
  toFun x := (((V.obj n).zero, (x, (V.obj (n + 1)).zero)) :
    (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier))
  map_zero := rfl
  map_add a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.zero_add]
  map_smul c a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.smul_zero']

def i2Lin {K : CharZeroField} (V : CochainComplex K) (n : Int) :
    KLinear (V.obj (n + 1)) (cylObj V n) where
  toFun x := (((V.obj n).zero, ((V.obj n).zero, x)) :
    (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier))
  map_zero := rfl
  map_add a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.zero_add]
  map_smul c a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.smul_zero']

def pLin {K : CharZeroField} (V : CochainComplex K) (n : Int) : KLinear (cylObj V n) (V.obj n) where
  toFun := fun (z : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier)) =>
    (V.obj n).add z.1 z.2.1
  map_zero := (V.obj n).zero_add _
  map_add a b := by
    obtain ⟨x, y, s⟩ := a
    obtain ⟨x', y', s'⟩ := b
    dsimp only [cylObj, KMod.prod]
    simp only [KMod.add_def]
    letI := (V.obj n).acg; abel
  map_smul c a := by
    obtain ⟨x, y, s⟩ := a
    dsimp only [cylObj, KMod.prod]
    rw [KMod.smul_add]

def cylI0 {K : CharZeroField} (V : CochainComplex K) : CochainMap V (cyl V) where
  app := i0Lin V
  comm_d n x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cyl, cylD, cylObj, KMod.prod, i0Lin] <;>
      simp only [KMod.neg_zero', KMod.add_zero, KLinear.map_zero]

def cylI1 {K : CharZeroField} (V : CochainComplex K) : CochainMap V (cyl V) where
  app := i1Lin V
  comm_d n x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cyl, cylD, cylObj, KMod.prod, i1Lin] <;>
      simp only [KMod.neg_zero', KMod.add_zero, KLinear.map_zero]

def cylP {K : CharZeroField} (V : CochainComplex K) : CochainMap (cyl V) V where
  app := pLin V
  comm_d n z := by
    obtain ⟨x, y, s⟩ := z
    dsimp only [cyl, cylD, cylObj, KMod.prod, pLin]
    rw [(V.d n).map_add]
    simp only [KMod.add_def, KMod.neg_def]
    letI := (V.obj (n + 1)).acg; abel

def cylMapLin {K : CharZeroField} {V W : CochainComplex K} (f : CochainMap V W) (n : Int) :
    KLinear (cylObj V n) (cylObj W n) where
  toFun := fun (z : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier)) =>
    (((f.app n).toFun z.1, ((f.app n).toFun z.2.1, (f.app (n + 1)).toFun z.2.2)) :
      (W.obj n).carrier × ((W.obj n).carrier × (W.obj (n + 1)).carrier))
  map_zero := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KLinear.map_zero]
  map_add a b := by
    obtain ⟨x, y, s⟩ := a
    obtain ⟨x', y', s'⟩ := b
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KLinear.map_add]
  map_smul c a := by
    obtain ⟨x, y, s⟩ := a
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KLinear.map_smul]

def cylMap {K : CharZeroField} {V W : CochainComplex K} (f : CochainMap V W) :
    CochainMap (cyl V) (cyl W) where
  app := cylMapLin f
  comm_d n z := by
    obtain ⟨x, y, s⟩ := z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cyl, cylD, cylObj, KMod.prod, cylMapLin] <;>
      simp only [f.comm_d, KLinear.map_add, KLinear.map_neg']

def cylH {K : CharZeroField} (V : CochainComplex K) (n : Int) :
    KLinear (cylObj V (n + 1)) (cylObj V n) where
  toFun := fun (z : (V.obj (n + 1)).carrier × ((V.obj (n + 1)).carrier × (V.obj (n + 1 + 1)).carrier)) =>
    (((V.obj n).zero, ((V.obj n).zero, z.2.1)) :
      (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier))
  map_zero := rfl
  map_add a b := by
    obtain ⟨x, y, s⟩ := a
    obtain ⟨x', y', s'⟩ := b
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.zero_add]
  map_smul c a := by
    obtain ⟨x, y, s⟩ := a
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylObj, KMod.prod] <;>
      simp only [KMod.smul_zero']

def cylContr {K : CharZeroField} (V : CochainComplex K) :
    ChainHomotopy (cochainComp (cylI0 V) (cylP V)) (cochainId (cyl V)) where
  h := cylH V
  homotopy_eq n z := by
    obtain ⟨x, y, s⟩ := z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp only [cyl, cylD, cylObj, KMod.prod, cylH, cylI0, cylP, i0Lin, pLin, cochainComp,
        cochainId, KMod.sub] <;>
      (try simp only [KLinear.map_zero]) <;>
      simp only [KMod.add_def, KMod.neg_def, KMod.zero_def]
    · letI := (V.obj (n + 1)).acg; abel
    · letI := (V.obj (n + 1)).acg; abel
    · letI := (V.obj (n + 1 + 1)).acg; abel

end OMA.S_mo_359038

namespace OMA.S_mo_359038

def cylFromTriple {K : CharZeroField} {V W : CochainComplex K} (T : HomotopyTriple V W) :
    CochainMap (cyl V) W where
  app n :=
    { toFun := fun (z : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier)) =>
        (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun z.1) ((T.f1.app n).toFun z.2.1))
          ((T.hom.h n).toFun z.2.2)
      map_zero := by
        show (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun (V.obj n).zero)
          ((T.f1.app n).toFun (V.obj n).zero)) ((T.hom.h n).toFun (V.obj (n + 1)).zero) =
          (W.obj n).zero
        simp only [KLinear.map_zero, KMod.add_zero]
      map_add := fun a b => by
        obtain ⟨x, y, s⟩ := a
        obtain ⟨x', y', s'⟩ := b
        dsimp only [cyl, cylObj, KMod.prod]
        simp only [KLinear.map_add]
        simp only [KMod.add_def]
        letI := (W.obj n).acg; abel
      map_smul := fun c a => by
        obtain ⟨x, y, s⟩ := a
        dsimp only [cyl, cylObj, KMod.prod]
        simp only [KLinear.map_smul, KMod.smul_add] }
  comm_d n z := by
    obtain ⟨x, y, s⟩ := z
    have hh := T.hom.homotopy_eq n s
    have hh' : (W.d n).toFun ((T.hom.h n).toFun s) =
        (W.obj (n + 1)).add ((W.obj (n + 1)).sub ((T.f1.app (n + 1)).toFun s)
          ((T.f0.app (n + 1)).toFun s))
          ((W.obj (n + 1)).neg ((T.hom.h (n + 1)).toFun ((V.d (n + 1)).toFun s))) := by
      rw [← hh]
      simp only [KMod.add_def, KMod.neg_def]
      letI := (W.obj (n + 1)).acg; abel
    dsimp only [cyl, cylD, cylObj, KMod.prod]
    simp only [KLinear.map_add, KLinear.map_neg']
    rw [T.f0.comm_d, T.f1.comm_d, hh']
    simp only [KMod.sub, KMod.add_def, KMod.neg_def]
    letI := (W.obj (n + 1)).acg; abel

def tripleFromCyl {K : CharZeroField} {V W : CochainComplex K} (F : CochainMap (cyl V) W) :
    HomotopyTriple V W where
  f0 := cochainComp F (cylI0 V)
  f1 := cochainComp F (cylI1 V)
  hom :=
    { h := fun n => KLinear.comp' (F.app n) (i2Lin V n)
      homotopy_eq := fun n x => by
        show (W.obj (n + 1)).add ((W.d n).toFun ((F.app n).toFun ((i2Lin V n).toFun x)))
          ((F.app (n + 1)).toFun ((i2Lin V (n + 1)).toFun ((V.d (n + 1)).toFun x))) =
          (W.obj (n + 1)).sub ((F.app (n + 1)).toFun ((i1Lin V (n + 1)).toFun x))
            ((F.app (n + 1)).toFun ((i0Lin V (n + 1)).toFun x))
        rw [F.comm_d n ((i2Lin V n).toFun x),
          ← (F.app (n + 1)).map_add (((cyl V).d n).toFun ((i2Lin V n).toFun x))
            ((i2Lin V (n + 1)).toFun ((V.d (n + 1)).toFun x)), KMod.sub,
          ← KLinear.map_neg' (F.app (n + 1)) ((i0Lin V (n + 1)).toFun x),
          ← (F.app (n + 1)).map_add ((i1Lin V (n + 1)).toFun x)
            (((cyl V).obj (n + 1)).neg ((i0Lin V (n + 1)).toFun x))]
        congr 1
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          dsimp only [cyl, cylD, cylObj, KMod.prod, i0Lin, i1Lin, i2Lin] <;>
          (try simp only [KLinear.map_zero]) <;>
          simp only [KMod.add_def, KMod.neg_def, KMod.zero_def]
        · letI := (V.obj (n + 1)).acg; abel
        · letI := (V.obj (n + 1)).acg; abel
        · letI := (V.obj (n + 1 + 1)).acg; abel }

def cylUniversal {K : CharZeroField} (V W : CochainComplex K) :
    CochainMap (cyl V) W ≃ HomotopyTriple V W where
  toFun := tripleFromCyl
  invFun := cylFromTriple
  left_inv F := by
    apply CochainMap.ext'
    intro n z
    obtain ⟨x, y, s⟩ := z
    show (W.obj n).add ((W.obj n).add ((F.app n).toFun ((i0Lin V n).toFun x))
      ((F.app n).toFun ((i1Lin V n).toFun y))) ((F.app n).toFun ((i2Lin V n).toFun s)) =
      (F.app n).toFun ((x, (y, s)) : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier))
    rw [← (F.app n).map_add ((i0Lin V n).toFun x) ((i1Lin V n).toFun y),
      ← (F.app n).map_add (((cyl V).obj n).add ((i0Lin V n).toFun x) ((i1Lin V n).toFun y))
        ((i2Lin V n).toFun s)]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cyl, cylObj, KMod.prod, i0Lin, i1Lin, i2Lin] <;>
      simp only [KMod.add_zero, KMod.zero_add]
  right_inv T := by
    apply HomotopyTriple.ext'
    · intro n x
      show (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun x) ((T.f1.app n).toFun (V.obj n).zero))
        ((T.hom.h n).toFun (V.obj (n + 1)).zero) = (T.f0.app n).toFun x
      simp only [KLinear.map_zero, KMod.add_zero]
    · intro n x
      show (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun (V.obj n).zero) ((T.f1.app n).toFun x))
        ((T.hom.h n).toFun (V.obj (n + 1)).zero) = (T.f1.app n).toFun x
      simp only [KLinear.map_zero, KMod.add_zero, KMod.zero_add]
    · intro n x
      show (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun (V.obj n).zero)
        ((T.f1.app n).toFun (V.obj n).zero)) ((T.hom.h n).toFun x) = (T.hom.h n).toFun x
      simp only [KLinear.map_zero, KMod.add_zero, KMod.zero_add]

def cylSpec (K : CharZeroField) : FunctorialCylSpec K where
  Cyl := cyl
  mapCyl f := cylMap f
  i0 := cylI0
  i1 := cylI1
  p := cylP
  p_comp_i0 V n x := (V.obj n).add_zero x
  p_comp_i1 V n x := (V.obj n).zero_add x
  coprod_inj V n x₁ y₁ x₂ y₂ h := by
    have h1 : (V.obj n).add x₁ (V.obj n).zero = (V.obj n).add x₂ (V.obj n).zero :=
      congrArg (fun z : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier) => z.1) h
    have h2 : (V.obj n).add (V.obj n).zero y₁ = (V.obj n).add (V.obj n).zero y₂ :=
      congrArg (fun z : (V.obj n).carrier × ((V.obj n).carrier × (V.obj (n + 1)).carrier) => z.2.1) h
    rw [KMod.add_zero, KMod.add_zero] at h1
    rw [KMod.zero_add, KMod.zero_add] at h2
    exact ⟨h1, h2⟩
  contraction := cylContr
  mapCyl_id _ _ _ := rfl
  mapCyl_comp _ _ _ _ := rfl
  mapCyl_i0 f n x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylMap, cylMapLin, cylI0, i0Lin, cyl, cylObj, KMod.prod] <;>
      simp only [KLinear.map_zero]
  mapCyl_i1 f n x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [cylMap, cylMapLin, cylI1, i1Lin, cyl, cylObj, KMod.prod] <;>
      simp only [KLinear.map_zero]
  mapCyl_p := @fun V W f n z => by
    obtain ⟨x, y, s⟩ := z
    show (W.obj n).add ((f.app n).toFun x) ((f.app n).toFun y) = (f.app n).toFun ((V.obj n).add x y)
    rw [(f.app n).map_add]
  universal V W := ⟨cylUniversal V W⟩

end OMA.S_mo_359038

open OMA.S_mo_359038 in
theorem OMA.solution : type_of% @OMA.S_mo_359038.main :=
  ⟨QField, rfl, fun K => ⟨omegaSpec K⟩, fun K => ⟨pathSpec K⟩, fun K => ⟨cylSpec K⟩,
    fun K => ⟨polySpec K, polyFold K⟩⟩

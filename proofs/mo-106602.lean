import OMAStatements.S_mo_106602
import Mathlib

open OMA.S_mo_106602 OMA.S_mo_106602.BocksteinFpAlg OMA.S_mo_106602.ModPkElem
namespace Aux106602

abbrev I := Fin 25
abbrev E := A2Elem
abbrev e := a2Basis
abbrev z := a2OfMask 0

lemma av (x y : E) : (a2Add x y).val = x.val ^^^ y.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)

lemma bit (x : E) (i : I) : a2Get x i = x.val.testBit i.val := by
  simp [a2Get, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

lemma ba (x y : E) (i : I) : a2Get (a2Add x y) i = (a2Get x i ^^ a2Get y i) := by
  simp only [bit, av, Nat.testBit_xor]

lemma be : ∀ i j : I, a2Get (e i) j = decide (i = j) := by decide +kernel

lemma extE {x y : E} (h : ∀ i : I, a2Get x i = a2Get y i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 25
  · simpa only [bit] using h ⟨i, hi⟩
  · have l : 2^25 ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt l),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt l)]

lemma bz (i : I) : a2Get z i = false := by rw [bit]; exact Nat.zero_testBit _

lemma az (x : E) : a2Add z x = x := by
  apply extE
  simp [ba, bz]

lemma aa (x y : E) : a2Add (a2Add x y) y = x := by
  apply extE
  simp [ba]

lemma supportE {D : I → Prop} {P : E → Prop} (hz : P z)
    (hs : ∀ x i, D i → P x → P (a2Add x (e i))) (x : E) (hx : ∀ i, a2Get x i = true → D i) : P x := by
  suffices ∀ n : Nat, ∀ y : E, (∀ i, a2Get y i = true → D i) → (∀ i : I, n ≤ i.val → a2Get y i = false) → P y from
    this 25 x hx (by intro i hi; omega)
  intro n
  induction n with
  | zero =>
    intro y hd h
    rw [show y = z from extE fun i => (h i (Nat.zero_le _)).trans (bz i).symm]
    exact hz
  | succ n ih =>
    intro y hd h
    by_cases hn : n < 25
    · let i : I := ⟨n, hn⟩
      cases hy : a2Get y i with
      | false =>
        apply ih y hd
        intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hy
        · exact h j (by have hne := mt (@Fin.ext 25 _ _) he; simp only [i] at hne; omega)
      | true =>
        rw [← aa y (e i)]
        apply hs _ _ (hd i hy)
        apply ih
        · intro j hj
          rw [ba, be] at hj
          by_cases he : i = j
          · exact he ▸ hd i hy
          · exact hd j (by simpa [he] using hj)
        intro j hj
        rw [ba, be]
        by_cases he : i = j
        · subst j; simp [hy]
        · rw [h j (by have hne := mt (@Fin.ext 25 _ _) he; simp only [i] at hne; omega)]; simp [he]
    · exact ih y hd (by intro j hj; omega)

def total (f : I → Nat) := foldFin 25 0 (fun a i => a ^^^ f i)

lemma foldX (a : Nat) (f : I → Nat) :
    foldFin 25 a (fun b i => b ^^^ f i) = a ^^^ total f := by
  suffices ∀ k (h : k ≤ 25) (b : Nat),
      foldFin.go 25 (fun c i => c ^^^ f i) k h (a ^^^ b) =
      a ^^^ foldFin.go 25 (fun c i => c ^^^ f i) k h b by
    simpa [total, foldFin] using this 25 le_rfl 0
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih => intro h b; simp only [foldFin.go, Nat.xor_assoc]; apply ih

lemma totalX (f g : I → Nat) :
    total (fun i => f i ^^^ g i) = total f ^^^ total g := by
  suffices ∀ k (h : k ≤ 25) (a b : Nat),
      foldFin.go 25 (fun c i => c ^^^ (f i ^^^ g i)) k h (a ^^^ b) =
      foldFin.go 25 (fun c i => c ^^^ f i) k h a ^^^
      foldFin.go 25 (fun c i => c ^^^ g i) k h b from this 25 le_rfl 0 0
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro h a b
    simp only [foldFin.go]
    rw [show ∀ x y : Nat, a ^^^ b ^^^ (x ^^^ y) = a ^^^ x ^^^ (b ^^^ y) by
      intro x y; simp only [Nat.xor_assoc]; rw [← Nat.xor_assoc b, Nat.xor_comm b, Nat.xor_assoc]]
    apply ih

lemma spanE {P : E → Prop} (hz : P z)
    (hs : ∀ x i, P x → P (a2Add x (e i))) (x : E) : P x :=
  supportE (D := fun _ => True) hz (fun y i _ => hs y i) x (by simp)

def entry (x y : E) (i j : I) :=
  if a2Get x i && a2Get y j then a2MulBasis i j else 0

lemma form (x y : E) :
    a2Mul x y = a2OfMask (total fun i => total (entry x y i)) := by
  unfold a2Mul
  congr 1
  unfold total
  congr 1
  funext a i
  cases h : a2Get x i
  · have t : total (fun _ => 0) = 0 := by decide
    simp only [entry, h, Bool.false_and, Bool.false_eq_true, if_false]
    rw [show foldFin 25 0 (fun c (_ : I) => c ^^^ 0) = 0 from t, Nat.xor_zero]
  · simp only [entry, h, Bool.true_and, if_true]
    refine Eq.trans ?_ (foldX a (fun j => if a2Get y j then a2MulBasis i j else 0))
    congr 1
    funext c j
    split <;> simp_all

lemma dist (x y u v w t : E)
    (h : ∀ i j, entry x y i j = entry u v i j ^^^ entry w t i j) :
    a2Mul x y = a2Add (a2Mul u v) (a2Mul w t) := by
  simp only [form, show entry x y = _ from funext fun i => funext (h i), totalX]
  apply Fin.ext
  rw [av]
  exact Nat.xor_mod_two_pow

lemma dl (x y w : E) : a2Mul (a2Add x y) w = a2Add (a2Mul x w) (a2Mul y w) := by
  apply dist
  intro i j
  simp only [entry, ba]
  cases a2Get x i <;> cases a2Get y i <;> cases a2Get w j <;> simp

lemma dr (x y w : E) : a2Mul x (a2Add y w) = a2Add (a2Mul x y) (a2Mul x w) := by
  apply dist
  intro i j
  simp only [entry, ba]
  cases a2Get x i <;> cases a2Get y j <;> cases a2Get w j <;> simp

lemma zl (x : E) : a2Mul z x = z := by
  have h := dl z z x
  rw [az] at h
  exact h.trans (by apply extE; simp [ba, bz])

lemma zr (x : E) : a2Mul x z = z := by
  have h := dr x z z
  rw [az] at h
  exact h.trans (by apply extE; simp [ba, bz])

set_option maxHeartbeats 4000000 in
lemma table : ∀ i j : I, a2Mul (e i) (e j) = a2OfMask (a2MulBasis i j) := by decide +kernel

def prod (i j : I) := a2OfMask (a2MulBasis i j)

set_option maxHeartbeats 6000000 in
lemma low : ∀ i j k : I, a2MonDeg i + a2MonDeg j + a2MonDeg k ≤ 9 →
    a2Mul (prod i j) (e k) = a2Mul (e i) (prod j k) := by decide +kernel

lemma hzE (d : Nat) : a2Homog d z := by simp [a2Homog, bz]

lemma haE (d : Nat) (x y : E) (hx : a2Homog d x) (hy : a2Homog d y) :
    a2Homog d (a2Add x y) := by
  intro i hi
  rw [ba] at hi
  cases h : a2Get x i
  · exact hy i (by simpa [h] using hi)
  · exact hx i h

set_option maxHeartbeats 2000000 in
lemma graded : ∀ i j k : I, a2Get (prod i j) k = true →
    a2MonDeg k = a2MonDeg i + a2MonDeg j := by decide +kernel

lemma hmE (d f : Nat) (x y : E) (hx : a2Homog d x) (hy : a2Homog f y) :
    a2Homog (d+f) (a2Mul x y) := by
  refine supportE (P := fun a => a2Homog (d+f) (a2Mul a y)) ?_ ?_ x hx
  · rw [zl]; exact hzE _
  intro u i hi ih
  rw [dl]
  apply haE _ _ _ ih
  refine supportE (P := fun b => a2Homog (d+f) (a2Mul (e i) b)) ?_ ?_ y hy
  · rw [zr]; exact hzE _
  intro v j hj jh
  rw [dr, table]
  apply haE _ _ _ jh
  rw [← hi, ← hj]
  exact graded i j

lemma high (d : Nat) (x : E) (h : a2Homog d x) (hd : 9 < d) : x = z := by
  apply extE
  intro i
  rw [bz]
  cases hi : a2Get x i
  · rfl
  · have := h i hi
    have := (by decide : ∀ j : I, a2MonDeg j ≤ 9) i
    omega

lemma heE (i : I) : a2Homog (a2MonDeg i) (e i) := by
  intro j hj
  simp only [be, decide_eq_true_eq] at hj
  rw [hj]

lemma assocE (x y w : E) : a2Mul (a2Mul x y) w = a2Mul x (a2Mul y w) := by
  induction x using spanE with
  | hz => simp only [zl]
  | hs x i ih =>
    rw [dl, dl, dl, ih]
    congr 1
    clear ih
    induction y using spanE with
    | hz => simp only [zl, zr]
    | hs y j ih =>
      rw [dr, dl, dl, dr, ih]
      congr 1
      clear ih
      induction w using spanE with
      | hz => simp only [zr]
      | hs w k ih =>
        rw [dr, dr, dr, ih]
        congr 1
        by_cases h : a2MonDeg i + a2MonDeg j + a2MonDeg k ≤ 9
        · rw [table, table j k]
          exact low i j k h
        · exact (high _ _ (hmE _ _ _ _ (hmE _ _ _ _ (heE i) (heE j)) (heE k)) (by omega)).trans
            (high _ _ (hmE _ _ _ _ (heE i) (hmE _ _ _ _ (heE j) (heE k))) (by omega)).symm

def alg : BocksteinFpAlg 2 E where
  hp := le_rfl
  zero := z
  one := e 0
  add := a2Add
  neg := id
  mul := a2Mul
  add_assoc := by intros; apply Fin.ext; simp only [av, Nat.xor_assoc]
  add_comm := by intros; apply Fin.ext; simp only [av, Nat.xor_comm]
  zero_add := az
  add_left_neg := by intro x; apply extE; simp [ba, bz]
  mul_assoc := assocE
  one_mul := by
    intro x
    induction x using spanE with
    | hz => exact zr _
    | hs x i ih => rw [dr, ih, (by decide +kernel : ∀ j : I, a2Mul (e 0) (e j) = e j) i]
  mul_one := by
    intro x
    induction x using spanE with
    | hz => exact zl _
    | hs x i ih => rw [dl, ih, (by decide +kernel : ∀ j : I, a2Mul (e j) (e 0) = e j) i]
  left_distrib := dr
  right_distrib := dl
  char_p := by intro x; exact aa z x
  homog := a2Homog
  homog_zero := hzE
  homog_add := haE
  homog_neg := fun _ _ h => h
  homog_one := heE 0
  homog_mul := hmE
  beta := a2Sq1
  homog_beta := heE 1
  beta_sq := by decide +kernel

section
variable {p : Nat} {C : Type} (A : BocksteinFpAlg p C)

lemma qa (x y w : DoubleQuot A) : qAdd A (qAdd A x y) w = qAdd A x (qAdd A y w) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction w using Quotient.inductionOn
  exact congrArg (qMk A) (A.add_assoc _ _ _)

lemma qc (x y : DoubleQuot A) : qAdd A x y = qAdd A y x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact congrArg (qMk A) (A.add_comm _ _)

lemma ql (x : DoubleQuot A) : qAdd A (qZero A) x = x := by
  induction x using Quotient.inductionOn
  exact congrArg (qMk A) (A.zero_add _)

lemma qr (x : DoubleQuot A) : qAdd A x (qZero A) = x := (qc A _ _).trans (ql A _)

lemma qn (x : DoubleQuot A) : qAdd A (qNeg A x) x = qZero A := by
  induction x using Quotient.inductionOn
  exact congrArg (qMk A) (A.add_left_neg _)

lemma idemQ {x : DoubleQuot A} (h : x = qAdd A x x) : x = qZero A := by
  have t := congrArg (qAdd A (qNeg A x)) h
  rw [← qa, qn, ql] at t
  exact t.symm

lemma ta (x y w : DoubleQuot A) :
    qTwistMul A (qTwistMul A x y) w = qTwistMul A x (qTwistMul A y w) := by
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  induction w using Quotient.inductionOn with | _ c =>
  exact congrArg (qMk A) (show A.mul (A.mul (A.mul (A.mul a A.beta) b) A.beta) c =
    A.mul (A.mul a A.beta) (A.mul (A.mul b A.beta) c) by simp only [A.mul_assoc])

lemma tl (x y w : DoubleQuot A) :
    qTwistMul A (qAdd A x y) w = qAdd A (qTwistMul A x w) (qTwistMul A y w) := by
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  induction w using Quotient.inductionOn with | _ c =>
  exact congrArg (qMk A) (show A.mul (A.mul (A.add a b) A.beta) c =
    A.add (A.mul (A.mul a A.beta) c) (A.mul (A.mul b A.beta) c) by simp only [A.right_distrib])

lemma tr (x y w : DoubleQuot A) :
    qTwistMul A x (qAdd A y w) = qAdd A (qTwistMul A x y) (qTwistMul A x w) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction w using Quotient.inductionOn
  exact congrArg (qMk A) (A.left_distrib _ _ _)

lemma tz (x : DoubleQuot A) : qTwistMul A (qZero A) x = qZero A := by
  apply idemQ
  rw [← tl, ql]

lemma zt (x : DoubleQuot A) : qTwistMul A x (qZero A) = qZero A := by
  apply idemQ
  rw [← tr, ql]

lemma ns (n : Nat) (x : DoubleQuot A) :
    qNsmul A (n+1) x = qAdd A (qNsmul A n x) x := rfl
lemma nz (x : DoubleQuot A) : qNsmul A 0 x = qZero A := rfl
lemma no (x : DoubleQuot A) : qNsmul A 1 x = x := ql A x
lemma zn (n : Nat) : qNsmul A n (qZero A) = qZero A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ns, ih, ql]

lemma na (n m : Nat) (x : DoubleQuot A) :
    qNsmul A (n+m) x = qAdd A (qNsmul A n x) (qNsmul A m x) := by
  induction m with
  | zero => rw [Nat.add_zero, nz, qr]
  | succ m ih => rw [Nat.add_succ, ns, ih, ns A m, qa]

lemma nn (n m : Nat) (x : DoubleQuot A) :
    qNsmul A n (qNsmul A m x) = qNsmul A (n*m) x := by
  induction n with
  | zero => rw [Nat.zero_mul, nz, nz]
  | succ n ih => rw [ns, ih, Nat.succ_mul, na]

lemma nd (n : Nat) (x y : DoubleQuot A) :
    qNsmul A n (qAdd A x y) = qAdd A (qNsmul A n x) (qNsmul A n y) := by
  induction n with
  | zero => rw [nz, nz, nz, ql]
  | succ n ih =>
    rw [ns, ih, ns A n x, ns A n y, qa, ← qa A _ x y, qc A _ x, qa, qa]

lemma nt (n : Nat) (x y : DoubleQuot A) :
    qTwistMul A (qNsmul A n x) y = qNsmul A n (qTwistMul A x y) := by
  induction n with
  | zero => rw [nz, nz, tz]
  | succ n ih => rw [ns, tl, ih, ns]

lemma tn (n : Nat) (x y : DoubleQuot A) :
    qTwistMul A x (qNsmul A n y) = qNsmul A n (qTwistMul A x y) := by
  induction n with
  | zero => rw [nz, nz, zt]
  | succ n ih => rw [ns, tr, ih, ns]

lemma nmk (n : Nat) (a : C) :
    qNsmul A n (qMk A a) = qMk A (nsmulOf A.zero A.add n a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ns, ih]; rfl

lemma np (x : DoubleQuot A) : qNsmul A p x = qZero A := by
  induction x using Quotient.inductionOn with | _ a =>
  change qNsmul A p (qMk A a) = _
  rw [nmk, A.char_p]; rfl

lemma ndvd {n : Nat} (h : p ∣ n) (x : DoubleQuot A) : qNsmul A n x = qZero A := by
  obtain ⟨m,rfl⟩ := h
  rw [← nn, np]

lemma nm {k : Nat} (hk : 0 < k) (n : Nat) (x : DoubleQuot A) :
    qNsmul A (n % p^k) x = qNsmul A n x := by
  conv => rhs; rw [← Nat.mod_add_div n (p^k), na, ndvd A (dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') _), qr]

variable (k : Nat)

lemma meq {x y : ModPkElem A k} (h : x.c0.val = y.c0.val) (g : x.c1.val = y.c1.val)
    (a : x.m00 = y.m00) (b : x.m01 = y.m01) (c : x.m10 = y.m10) (d : x.m11 = y.m11) :
    x = y := by
  cases x; cases y
  simp_all [Fin.ext_iff]

lemma coords (n : Nat) (x : ModPkElem A k) :
    mpNsmul A k n x =
      ⟨modFin A k (n*x.c0.val), modFin A k (n*x.c1.val),
        qNsmul A n x.m00, qNsmul A n x.m01, qNsmul A n x.m10, qNsmul A n x.m11⟩ := by
  unfold mpNsmul
  induction n with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [nsmulOf, ih]
    apply meq <;> simp only [mpAdd, modFin, ns, Nat.succ_mul, Nat.mod_add_mod]

set_option maxHeartbeats 2000000 in
lemma massoc (hk : 0 < k) (x y w : ModPkElem A k) :
    mpMul A k (mpMul A k x y) w = mpMul A k x (mpMul A k y w) := by
  let : Std.Associative (qAdd A) := ⟨qa A⟩
  let : Std.Commutative (qAdd A) := ⟨qc A⟩
  apply meq <;> simp only [mpMul, modFin, nm A hk, na, nd, nn, tl, tr, nt, tn, ta, Nat.mul_comm]
  all_goals first
    | (apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
       simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
       ring)
    | ac_rfl

lemma mleft (hk : 0 < k) (x y w : ModPkElem A k) :
    mpMul A k x (mpAdd A k y w) = mpAdd A k (mpMul A k x y) (mpMul A k x w) := by
  let : Std.Associative (qAdd A) := ⟨qa A⟩
  let : Std.Commutative (qAdd A) := ⟨qc A⟩
  apply meq <;> simp only [mpMul, mpAdd, modFin, nm A hk, na, nd, tr]
  all_goals first
    | (apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
       simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
       ring)
    | ac_rfl

lemma mright (hk : 0 < k) (x y w : ModPkElem A k) :
    mpMul A k (mpAdd A k x y) w = mpAdd A k (mpMul A k x w) (mpMul A k y w) := by
  let : Std.Associative (qAdd A) := ⟨qa A⟩
  let : Std.Commutative (qAdd A) := ⟨qc A⟩
  apply meq <;> simp only [mpMul, mpAdd, modFin, nm A hk, na, nd, tl]
  all_goals first
    | (apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
       simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
       ring)
    | ac_rfl

lemma hqz (d : Nat) : qHomog A d (qZero A) := ⟨_, A.homog_zero d, rfl⟩

lemma hqa {d : Nat} {x y : DoubleQuot A} (hx : qHomog A d x) (hy : qHomog A d y) :
    qHomog A d (qAdd A x y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨_, A.homog_add d a b ha hb, rfl⟩

lemma hqn {d : Nat} {x : DoubleQuot A} (n : Nat) (hx : qHomog A d x) :
    qHomog A d (qNsmul A n x) := by
  induction n with
  | zero => exact hqz A d
  | succ n ih => exact hqa A ih hx

lemma hqt {d f : Nat} {x y : DoubleQuot A} (hx : qHomog A d x) (hy : qHomog A f y) :
    qHomog A (d+1+f) (qTwistMul A x y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨_, A.homog_mul _ _ _ _ (A.homog_mul _ _ _ _ ha A.homog_beta) hb, rfl⟩

set_option maxHeartbeats 1500000 in
lemma gradeM (i j : Nat) (x y : ModPkElem A k)
    (hx : mpHomog A k i x) (hy : mpHomog A k j y) :
    mpHomog A k (i+j) (mpMul A k x y) := by
  obtain _|_|i := i <;> obtain _|_|j := j <;>
    simp only [mpHomog] at hx hy <;>
    rcases hx with ⟨a,b,c,d,e⟩ <;> rcases hy with ⟨f,g,h,l,m⟩ <;>
    try rcases e with ⟨e,u⟩
  all_goals try rcases m with ⟨m,v⟩
  all_goals
    simp only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      mpHomog, mpMul, modFin, a,b,c,d,e,f,g,h,l,m, Nat.zero_mul, Nat.mul_zero,
      Nat.zero_mod, nz, zn, tz, zt, ql, qr, true_and, and_true]
  all_goals try simp only [show ∀ x y, Nat.add x y = x + y from fun _ _ => rfl, Nat.zero_add]
  · exact ⟨hqn A _ h, hqn A _ l, hqn A _ m, hqn A _ v⟩
  · exact ⟨hqz A _, hqz A _, hqz A _, hqz A _⟩
  · refine ⟨hqz A _, hqz A _, ?_, ?_⟩
    · convert hqn A x.c1.val h using 1; omega
    · convert hqn A x.c1.val l using 1; omega
  · exact ⟨hqn A _ c, hqn A _ d, hqn A _ e, hqn A _ u⟩
  · exact ⟨hqn A _ d, hqz A _, hqn A _ u, hqz A _⟩
  · refine ⟨hqa A ?_ ?_, hqa A ?_ ?_, hqa A ?_ ?_, hqa A ?_ ?_⟩
    · convert hqt A c h using 1; omega
    · convert hqt A d m using 1; omega
    · convert hqt A c l using 1; omega
    · convert hqt A d v using 1; omega
    · convert hqt A e h using 1; omega
    · convert hqt A u m using 1
    · convert hqt A e l using 1; omega
    · convert hqt A u v using 1; omega

include A in
lemma bound (hk : 2 ≤ k) : p < p^k := by
  simpa using Nat.pow_lt_pow_right (show 1 < p from A.hp) (show 1 < k from hk)

lemma twistM (hk : 2 ≤ k) (a b : DoubleQuot A) :
    mpMul A k (mpMul A k (mpA00 A k a) (mpBeta A k)) (mpA00 A k b) =
    mpA00 A k (qTwistMul A a b) := by
  have h := Nat.mod_eq_of_lt (show 1 < p^k from lt_trans A.hp (bound A k hk))
  simp [mpMul, mpA00, mpBeta, modFin, h, nz, zn, no, tz, zt, ql, qr]

lemma kill (x : ModPkElem A k) (h : x.c0.val = 0) (g : x.c1.val = 0) :
    mpNsmul A k p x = mpZero A k := by
  simp [coords, h, g, np, mpZero]

end

lemma smallQ (d : Nat) (hd : d ≤ 1) (x : DoubleQuot alg) (hx : qHomog alg d x) :
    x = qZero alg := by
  obtain ⟨y,hy,rfl⟩ := hx
  change a2Homog d y at hy
  refine supportE (P := fun a => qMk alg a = qZero alg) rfl ?_ y hy
  intro u i hi ih
  change qAdd alg (qMk alg u) (qMk alg (e i)) = _
  rw [ih, ql]
  have hi' := (by decide +kernel : ∀ j : I, a2MonDeg j ≤ 1 → j = 0 ∨ j = 1) i (hi.le.trans hd)
  apply Quotient.sound
  rcases hi' with rfl | rfl
  · exact ⟨1,z,z,by decide +kernel⟩
  · exact ⟨0,e 0,z,by decide +kernel⟩

lemma squareM (x : ModPkElem alg 2) (hx : mpHomog alg 2 2 x) :
    mpMul alg 2 x x = mpZero alg 2 := by
  obtain ⟨a,b,c,_,d,f⟩ := hx
  simp only [mpMul, mpZero, a, b, smallQ _ le_rfl _ c, smallQ _ (by decide : 0 ≤ 1) _ d,
    smallQ _ le_rfl _ f, Nat.zero_mul, Nat.zero_add, nz, tz, zt, ql]

lemma missL (x : E) : a2Get (a2Mul a2Sq1 x) 21 = false := by
  induction x using spanE with
  | hz => rw [zr, bz]
  | hs x i ih =>
    rw [dr, ba, ih, (by decide +kernel : ∀ j : I, a2Get (a2Mul a2Sq1 (e j)) 21 = false) i]
    rfl

lemma missR (x : E) : a2Get (a2Mul x a2Sq1) 21 = false := by
  induction x using spanE with
  | hz => rw [zl, bz]
  | hs x i ih =>
    rw [dl, ba, ih, (by decide +kernel : ∀ j : I, a2Get (a2Mul (e j) a2Sq1) 21 = false) i]
    rfl

lemma missN (n : Nat) : a2Get (nsmulOf z a2Add n (e 0)) 21 = false := by
  induction n with
  | zero => exact bz _
  | succ n ih => rw [nsmulOf, ba, ih]; decide

lemma survives : qMk alg a2Sq6Sq3 ≠ qZero alg := by
  intro h
  obtain ⟨n,x,y,t⟩ := Quotient.exact h
  change a2Add a2Sq6Sq3 z = a2Add (nsmulOf z a2Add n (e 0))
    (a2Add (a2Mul a2Sq1 x) (a2Mul y a2Sq1)) at t
  have g := congrArg (fun a => a2Get a 21) t
  simp only [ba, missN, missL, missR, bz, show a2Get a2Sq6Sq3 21 = true by decide] at g
  contradiction

section
variable (M : AbGroupBasic)

lemma ka (n : Nat) (x y w : KoszulComplex M n) :
    koszulAdd M n (koszulAdd M n x y) w = koszulAdd M n x (koszulAdd M n y w) := by
  induction n with
  | zero => exact M.add_assoc _ _ _
  | succ n ih => cases x; cases y; cases w; simp only [koszulAdd, ih]; rfl

lemma kc (n : Nat) (x y : KoszulComplex M n) :
    koszulAdd M n x y = koszulAdd M n y x := by
  induction n with
  | zero => exact M.add_comm _ _
  | succ n ih =>
    cases x; cases y
    apply Prod.ext <;> funext i <;> apply ih

lemma kl (n : Nat) (x : KoszulComplex M n) :
    koszulAdd M n (koszulZero M n) x = x := by
  induction n with
  | zero => exact M.zero_add _
  | succ n ih => cases x; simp only [koszulZero, koszulAdd, ih]; rfl

lemma kr (n : Nat) (x : KoszulComplex M n) :
    koszulAdd M n x (koszulZero M n) = x := (kc M n _ _).trans (kl M n x)

lemma kn (n : Nat) (x : KoszulComplex M n) :
    koszulAdd M n (koszulNeg M n x) x = koszulZero M n := by
  induction n with
  | zero => exact M.add_left_neg _
  | succ n ih => cases x; simp only [koszulZero, koszulAdd, koszulNeg, ih]; rfl

lemma knz (n : Nat) : koszulNeg M n (koszulZero M n) = koszulZero M n :=
  (kr M n _).symm.trans (kn M n _)

lemma cancelK (n : Nat) (x y : KoszulComplex M n)
    (h : koszulAdd M n x y = koszulZero M n) : x = koszulNeg M n y := by
  have t := congrArg (fun u => koszulAdd M n u (koszulNeg M n y)) h
  rw [ka, kc M n y, kn, kr, kl] at t
  exact t

lemma kdadd (n : Nat) (x y : KoszulComplex M n) :
    koszulDiff M n (koszulAdd M n x y) =
    koszulAdd M n (koszulDiff M n x) (koszulDiff M n y) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih =>
    let _ : Std.Associative (koszulAdd M n) := ⟨ka M n⟩
    let _ : Std.Commutative (koszulAdd M n) := ⟨kc M n⟩
    cases x; cases y
    apply Prod.ext
    · funext i
      cases i <;> simp only [koszulAdd, koszulDiff, ih]
      ac_rfl
    · funext i
      simp only [koszulAdd, koszulDiff, ih]
      symm
      apply cancelK
      rw [ka, ← ka M n (koszulNeg M n _) (koszulDiff M n _) _, kc M n (koszulNeg M n _) (koszulDiff M n _),
          ka M n (koszulDiff M n _), kn, kr, kn]

lemma kdz (n : Nat) : koszulDiff M n (koszulZero M n) = koszulZero M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext <;> funext i <;> cases i <;>
      simp only [koszulZero, koszulDiff, ih, kl, knz]

lemma kdneg (n : Nat) (x : KoszulComplex M n) :
    koszulDiff M n (koszulNeg M n x) = koszulNeg M n (koszulDiff M n x) := by
  apply cancelK
  rw [← kdadd, kn, kdz]
end

end Aux106602
open Aux106602

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_106602.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hk C A
    have hk' : 0 < k := by omega
    have hp := bound A k hk
    have h := Nat.mod_eq_of_lt (show 1 < p^k from lt_trans A.hp hp)
    have h' := Nat.mod_eq_of_lt hp
    refine ⟨?_, ?_, ?_, ?_, massoc A k hk', ?_, ?_, mleft A k hk', mright A k hk',
      ?_, gradeM A k, ?_, ?_, ?_, kill A k, ?_, ?_, ?_, twistM A k hk⟩
    · intro x y w
      apply meq <;> simp only [mpAdd, modFin, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, qa]
    · intro x y
      apply meq <;> simp only [mpAdd, modFin, Nat.add_comm, qc]
    · intro x
      apply meq <;> simp [mpAdd, mpZero, modFin, ql, Nat.mod_eq_of_lt x.c0.isLt,
        Nat.mod_eq_of_lt x.c1.isLt]
    · intro x
      apply meq <;> simp [mpAdd, mpNeg, mpZero, modFin, qn, Nat.mod_add_mod,
        Nat.sub_add_cancel x.c0.isLt.le, Nat.sub_add_cancel x.c1.isLt.le]
    · intro x
      apply meq <;> simp [mpMul, mpOne, modFin, h, nz, zn, no, tz, zt, ql, qr,
        Nat.mod_eq_of_lt x.c0.isLt, Nat.mod_eq_of_lt x.c1.isLt]
    · intro x
      apply meq <;> simp [mpMul, mpOne, modFin, h, nz, zn, no, tz, zt, ql, qr,
        Nat.mod_eq_of_lt x.c0.isLt, Nat.mod_eq_of_lt x.c1.isLt]
    · intro x
      simp [coords, ndvd A (dvd_pow_self p hk'.ne'), mpZero, modFin]
    · simp [mpMul, mpZero, mpBeta, modFin, zn, tz, ql]
    · intro he
      have hh := congrArg (fun x : ModPkElem A k => x.c0.val) he
      simp [coords, mpOne, mpZero, modFin, h, h'] at hh
      exact (by have := A.hp; omega)
    · intro he
      have hh := congrArg (fun x : ModPkElem A k => x.c1.val) he
      simp [coords, mpBeta, mpZero, modFin, h, h'] at hh
      exact (by have := A.hp; omega)
    · rintro ⟨q,hq⟩
      refine ⟨mpA00 A k q, fun he => hq (congrArg ModPkElem.m01 he),
        kill A k _ (Nat.zero_mod _) (Nat.zero_mod _), ?_⟩
      intro y he
      rw [coords] at he
      have t := congrArg ModPkElem.m01 he
      exact hq (t.symm.trans (ndvd A (dvd_pow_self p (by omega : k - 1 ≠ 0)) _))
    · intro a b
      simp [mpMul, mpZero, mpA00, modFin, nz, tz, zt, ql]
    · intro a b
      simp [mpMul, mpZero, mpA01, mpA10, modFin, nz, tz, zt, ql]
  · have hs : a2Mul (a2Mul a2Sq6 a2Sq1) a2Sq2 = a2Sq6Sq3 := by decide +kernel
    refine ⟨alg, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide,
      by decide +kernel, hs, ?_, squareM, ?_⟩
    · intro d hd hu
      interval_cases d <;> decide
    · rw [twistM alg 2 le_rfl]
      intro h
      have t := congrArg ModPkElem.m01 h
      change qMk alg (a2Mul (a2Mul a2Sq6 a2Sq1) a2Sq2) = qZero alg at t
      rw [hs] at t
      exact survives t
  · intro M N
    induction N with
    | zero =>
      refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      intro r
      change M.Carrier at r
      change M.add M.zero M.zero = M.add r (M.neg r)
      rw [M.zero_add, M.add_comm, M.add_left_neg]
    | succ n ih =>
      obtain ⟨dd,de,ae,ad,ht⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨f,g⟩
        apply Prod.ext <;> funext i <;> cases i <;>
          simp only [koszulDiff, koszulZero, kdadd, kdneg, dd, knz, kl]
        rw [kc, kn]
      · intro r
        apply Prod.ext <;> funext i <;> cases i <;>
          simp only [koszulEmbed, koszulDiff, koszulZero, de, kdz, knz, kl]
      · exact fun r => ae r
      · rintro ⟨f,g⟩
        exact ad (f 0)
      · rintro ⟨f,g⟩
        apply Prod.ext
        · funext i
          cases i with
          | zero => exact ht (f 0)
          | succ i =>
            simp only [koszulHomotopy, koszulDiff, koszulSub, koszulEmbed, koszulAug,
              koszulAdd, koszulNeg, kdz, knz, kl]
        · funext i
          simp only [koszulHomotopy, koszulDiff, koszulSub, koszulEmbed, koszulAug,
            koszulAdd, koszulNeg, knz, kr, ← ka, kn, kl]

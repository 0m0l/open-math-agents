import OMAStatements.S_mo_283880
import Mathlib

open OMA.S_mo_283880
namespace Proof283880
variable {F A : Type} {K : BaseField F} {R : Char2Ring A}

lemma cancel (R : Char2Ring A) {x y : A} (h : R.add x y = R.zero) : x = y := by
  calc
    x = R.add x (R.add y y) := by rw [R.add_self, R.add_comm, R.zero_add]
    _ = y := by rw [← R.add_assoc, h, R.zero_add]

lemma az (R : Char2Ring A) (x : A) : R.add x R.zero = x := by rw [R.add_comm, R.zero_add]

lemma mz (R : Char2Ring A) (x : A) : R.mul R.zero x = R.zero := by
  have h := R.right_distrib R.zero R.zero x
  rwa [R.add_self, R.add_self] at h

lemma cross (R : Char2Ring A) {x y z w : A}
    (h : R.add (R.add x y) (R.add z w) = R.add x w) : y = z := by
  apply cancel R
  let _ : Std.Associative R.add := ⟨R.add_assoc⟩
  let _ : Std.Commutative R.add := ⟨R.add_comm⟩
  calc
    _ = R.add (R.add y z) (R.add (R.add x w) (R.add x w)) := by
      rw [R.add_self, az]
    _ = R.add (R.add (R.add x y) (R.add z w)) (R.add x w) := by ac_rfl
    _ = _ := by rw [h, R.add_self]

abbrev cr (K : BaseField F) : CommRing F :=
  @CommRing.ofMinimalAxioms F ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add K.neg_add_cancel K.mul_assoc K.mul_comm K.one_mul K.left_distrib

lemma nz (K : BaseField F) {a b : F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  let _ := cr K
  intro h
  have e := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, K.inv_mul_cancel a ha, K.one_mul] at e
  exact hb (e.trans (mul_zero _))

variable (M : MilnorSymbol K R)

lemma unitSym : M.sym K.one = R.zero := by
  have h := M.sym_mul _ _ K.zero_ne_one.symm K.zero_ne_one.symm
  rwa [K.one_mul, R.add_self] at h

lemma invSym (a : F) (ha : a ≠ K.zero) : M.sym (K.inv a) = M.sym a := by
  let _ := cr K
  have hi : K.inv a ≠ K.zero := by
    intro h
    have e : K.inv a * a = 1 := K.inv_mul_cancel a ha
    rw [h, show K.zero = (0 : F) from rfl, zero_mul] at e
    exact K.zero_ne_one e
  apply cancel R
  rw [← M.sym_mul _ _ hi ha, K.inv_mul_cancel a ha, unitSym]

lemma anti (a : F) (ha : a ≠ K.zero) :
    R.mul (M.sym a) (M.sym (K.neg a)) = R.zero := by
  let _ := cr K
  by_cases e : a = K.one
  · subst a
    rw [unitSym]
    exact mz R _
  have hi : K.inv a * a = 1 := K.inv_mul_cancel a ha
  have hn : K.inv a ≠ 0 := fun h => K.zero_ne_one (by rw [h, zero_mul] at hi; exact hi)
  have he : K.inv a ≠ 1 := fun h => e (by rw [h, one_mul] at hi; exact hi)
  have hd : 1 + -K.inv a ≠ 0 := fun h =>
    he (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg] : 1 - K.inv a = 0)).symm
  have id : K.add K.one (K.neg a) =
      K.mul (K.neg a) (K.add K.one (K.neg (K.inv a))) := by
    change 1 + -a = -a * (1 + -K.inv a)
    rw [mul_add, mul_one, neg_mul_neg, mul_comm a, hi, add_comm]
  have h := M.steinberg a ha e
  have g := M.steinberg _ hn he
  rw [invSym M a ha] at g
  rw [id, M.sym_mul (K.neg a) (K.add K.one (K.neg (K.inv a))) (neg_ne_zero.mpr ha) hd,
    R.left_distrib, g, R.add_comm, R.zero_add] at h
  exact h

lemma negSym (a : F) (ha : a ≠ K.zero) :
    M.sym (K.neg a) = R.add (M.sym a) (M.sym (K.neg K.one)) := by
  let _ := cr K
  have e : K.neg K.one ≠ K.zero := neg_ne_zero.mpr K.zero_ne_one.symm
  rw [← M.sym_mul _ _ ha e]
  exact congrArg M.sym (show -a = a * -1 by simp)

lemma sq (a : F) (ha : a ≠ K.zero) :
    R.mul (M.sym a) (M.sym a) = R.mul (M.sym a) (M.sym (K.neg K.one)) := by
  apply cancel R
  rw [← R.left_distrib, ← negSym M a ha, anti M a ha]

lemma comm (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    R.mul (M.sym a) (M.sym b) = R.mul (M.sym b) (M.sym a) := by
  have h := sq M _ (nz K ha hb)
  rw [M.sym_mul a b ha hb, R.right_distrib, R.left_distrib, R.left_distrib,
      R.right_distrib, sq M a ha, sq M b hb] at h
  exact cross R h

lemma binary (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero)
    (hs : K.add a b ≠ K.zero) :
    R.mul (M.sym a) (M.sym b) =
      R.mul (M.sym (K.add a b)) (M.sym (K.mul (K.mul a b) (K.add a b))) := by
  let _ := cr K
  let s := K.add a b
  have hi : K.inv s * s = 1 := K.inv_mul_cancel s hs
  have hn : K.inv s ≠ K.zero := by
    change K.inv s ≠ 0
    intro h
    rw [h, zero_mul] at hi
    exact K.zero_ne_one hi
  have id : K.add K.one (K.neg (K.mul a (K.inv s))) = K.mul b (K.inv s) := by
    change 1 + -(a * K.inv s) = b * K.inv s
    rw [← hi, mul_comm (K.inv s)]
    change (a + b) * K.inv s + _ = _
    rw [add_mul, add_comm (a * _), add_assoc, add_neg_cancel, add_zero]
  have he : K.mul a (K.inv s) ≠ K.one := by
    intro e
    rw [e, K.add_comm, K.neg_add_cancel] at id
    exact nz K hb hn id.symm
  have h := M.steinberg _ (nz K ha hn) he
  rw [id, M.sym_mul _ _ ha hn, M.sym_mul _ _ hb hn, invSym M s hs,
      R.right_distrib, R.left_distrib, R.left_distrib, comm M a s ha hs] at h
  apply cancel R
  rw [M.sym_mul _ _ (nz K ha hb) hs, M.sym_mul _ _ ha hb, R.left_distrib, R.left_distrib,
      R.add_assoc]
  rwa [R.add_assoc] at h

lemma pair (R : Char2Ring A) (x y : A) :
    R.mul (R.add R.one x) (R.add R.one y) =
      R.add (R.add R.one (R.add x y)) (R.mul x y) := by
  rw [R.right_distrib, R.one_mul, R.left_distrib, R.mul_one]
  let _ : Std.Associative R.add := ⟨R.add_assoc⟩
  let _ : Std.Commutative R.add := ⟨R.add_comm⟩
  ac_rfl

lemma app (q r : List F) :
    totalSW K R M (q ++ r) = R.mul (totalSW K R M q) (totalSW K R M r) := by
  induction q with
  | nil => simp only [List.nil_append, totalSW, R.one_mul]
  | cons a q ih => rw [List.cons_append, totalSW, ih, totalSW, R.mul_assoc]

lemma invW (q r : List F) (e : WittIso K q r) : totalSW K R M q = totalSW K R M r := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih j => exact ih.trans j
  | congr_append _ _ ih j => rw [app, app, ih, j]
  | scale c a hc ha =>
    simp only [totalSW, M.sym_mul _ _ (nz K hc hc) ha, M.sym_mul _ _ hc hc,
      R.add_self, R.zero_add]
  | swap a b ha hb =>
    simp only [totalSW, R.mul_one, pair]
    rw [comm M a b ha hb, R.add_comm (M.sym a)]
  | binary a b ha hb hs =>
    simp only [totalSW, R.mul_one, pair]
    rw [binary M a b ha hb hs, M.sym_mul _ _ (nz K ha hb) hs, M.sym_mul a b ha hb,
      R.add_comm (M.sym (K.add a b)), R.add_assoc (R.add (M.sym a) (M.sym b)),
      R.add_self, az]

lemma triple (R : Char2Ring A) (x y t : A)
    (hx : R.mul x x = R.mul x t) (hy : R.mul y y = R.mul y t)
    (hc : R.mul y x = R.mul x y) (ht : R.mul t y = R.mul y t) :
    R.mul (R.add R.one x) (R.mul (R.add R.one y) (R.add R.one (R.add x y))) =
      R.add R.one (R.add (R.add (R.mul x t) (R.mul y t)) (R.mul x y)) := by
  have h : R.mul (R.mul x y) (R.add x y) = R.zero := by
    rw [R.left_distrib, R.mul_assoc, hc, ← R.mul_assoc x x, hx,
      R.mul_assoc, ht, R.mul_assoc x y y, hy, R.add_self]
  rw [← R.mul_assoc, pair, R.right_distrib, pair, R.add_self, az,
      R.left_distrib (R.mul x y), h, az, R.mul_one, R.right_distrib, R.left_distrib,
      R.left_distrib, hx, hy, hc]
  rw [R.add_assoc (R.mul x t), ← R.add_assoc (R.mul x y), R.add_self, R.zero_add,
    R.add_assoc]

lemma pf (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    totalSW K R M [K.one, K.neg a, K.neg b, K.mul a b] =
      R.add R.one (R.add (R.mul (M.sym a) (M.sym b))
        (R.mul (M.sym (K.neg K.one)) (M.sym (K.neg K.one)))) := by
  let _ := cr K
  have na : K.neg a ≠ K.zero := neg_ne_zero.mpr ha
  have nb : K.neg b ≠ K.zero := neg_ne_zero.mpr hb
  have nt : K.neg K.one ≠ K.zero := neg_ne_zero.mpr K.zero_ne_one.symm
  have e : K.mul a b = K.mul (K.neg a) (K.neg b) := (neg_mul_neg a b).symm
  simp only [totalSW, R.mul_one, unitSym, az, R.one_mul]
  rw [e, M.sym_mul _ _ na nb, triple R _ _ _ (sq M _ na) (sq M _ nb)
    (comm M _ _ nb na) (comm M _ _ nt nb), negSym M a ha, negSym M b hb]
  simp only [R.left_distrib, R.right_distrib, comm M _ _ nt hb]
  let _ : Std.Associative R.add := ⟨R.add_assoc⟩
  let _ : Std.Commutative R.add := ⟨R.add_comm⟩
  let t := M.sym (K.neg K.one)
  let u := R.add (R.mul (M.sym a) t) (R.add (R.mul (M.sym b) t) (R.mul t t))
  symm
  calc
    _ = R.add (R.add u u) (R.add R.one (R.add (R.mul (M.sym a) (M.sym b)) (R.mul t t))) := by
      rw [R.add_self, R.zero_add]
    _ = _ := by unfold u t; ac_rfl

lemma sign (a : ℚ) : realSignSym a = ⟨false, decide (a < 0), false, false⟩ := by
  have h : a.num < 0 ↔ a < 0 := by
    simpa only [not_le] using (not_congr (Rat.num_nonneg (q := a)))
  simp [realSignSym, h]

def realM : MilnorSymbol ratField realKRing where
  sym := realSignSym
  sym_mul := by
    intro a b ha hb
    change a ≠ 0 at ha
    change b ≠ 0 at hb
    change realSignSym (a * b) = f2pAdd _ _
    rw [sign, sign, sign]
    rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with g|g <;>
      simp [f2pAdd, mul_neg_iff, h, g, not_lt.mpr h.le, not_lt.mpr g.le]
  steinberg := by
    intro a _ _
    change f2pMul (realSignSym a) (realSignSym (1 + -a)) = ⟨false,false,false,false⟩
    rw [sign, sign]
    by_cases h : a < 0
    · have h' : ¬ 1 + -a < 0 := by linarith
      simp [f2pMul, h']
    · simp [f2pMul, h]

abbrev Bits := Bool × Bool
def plus (x y : Bits) : Bits := (xor x.1 y.1, xor x.2 y.2)
def dot (x y : Bits) : Bool := xor (x.1 && y.1) (xor (x.1 && y.2) (x.2 && y.1))
def chi (z : ℤ) := isNonSq11 (z % 11).toNat
def code (z : ℤ) : Bits :=
  (decide (v11Nat z.natAbs % 2 = 1), xor (decide (z < 0)) (isNonSq11 (part11Nat z.natAbs)))

lemma unitCode (z : ℤ) (hz : z % 11 ≠ 0) : code z = (false, chi z) := by
  have hn : z.natAbs % 11 ≠ 0 := by omega
  unfold code
  cases e : z.natAbs with
  | zero => omega
  | succ n =>
    rw [e] at hn
    rw [v11Nat, part11Nat, if_neg hn, if_neg hn]
    by_cases h : z < 0
    · have hm : (n+1) % 11 = 11 - (z % 11).toNat := by omega
      have hh : ∀ i : Fin 11, i.val ≠ 0 →
          xor true (isNonSq11 (11 - i.val)) = isNonSq11 i.val := by decide
      have he := hh ⟨(z % 11).toNat, by omega⟩ (by simp; omega)
      unfold chi
      simp only [h, decide_true]
      have ht : (n+1) % 11 = (11 - (z % 11).toNat) % 11 := by omega
      unfold isNonSq11
      rw [ht]
      exact Prod.ext rfl he
    · have hm : n+1 = z.toNat := by omega
      have hh : (z % 11).toNat = z.toNat % 11 := by omega
      simp [chi, h, hm, hh, isNonSq11]

lemma step (z : ℤ) (hz : z ≠ 0) : code (11*z) = plus (true,false) (code z) := by
  have hn : z.natAbs ≠ 0 := by omega
  have e : (11*z).natAbs = 11*z.natAbs := by rw [Int.natAbs_mul]; rfl
  have g : 11*z < 0 ↔ z < 0 := by omega
  unfold code plus
  simp only [e, g]
  generalize z.natAbs = n at *
  obtain ⟨m, hm⟩ : ∃ m, 11*n = m+1 := ⟨11*n-1, by omega⟩
  rw [hm, v11Nat, part11Nat, if_pos (by omega), if_pos (by omega),
    show (m+1)/11 = n by omega]
  simp only [Bool.true_xor, Bool.false_xor, Prod.mk.injEq, and_true]
  by_cases h : v11Nat n % 2 = 1
  · simp [h, show (1+v11Nat n)%2 ≠ 1 by omega]
  · simp [h, show (1+v11Nat n)%2 = 1 by omega]

lemma strip (P : ℤ → Prop) (base : ∀ z, z % 11 ≠ 0 → P z)
    (next : ∀ z, z ≠ 0 → P z → P (11*z)) (z : ℤ) (hz : z ≠ 0) : P z := by
  induction z using WellFounded.induction (measure (fun x : ℤ => x.natAbs)).wf with
  | h z ih =>
    by_cases h : z % 11 = 0
    · obtain ⟨x, rfl⟩ := Int.dvd_of_emod_eq_zero h
      exact next x (by omega) (ih x (show x.natAbs < (11*x).natAbs by omega) (by omega))
    · exact base z h

lemma baseMul (x y : ℤ) (hx : x % 11 ≠ 0) (hy : y % 11 ≠ 0) :
    code (x*y) = plus (code x) (code y) := by
  have tab : ∀ i j : Fin 11, i.val ≠ 0 → j.val ≠ 0 →
      ((i.val : ℤ)*j.val) % 11 ≠ 0 ∧
        chi (i.val*j.val) = xor (chi i.val) (chi j.val) := by decide
  obtain ⟨hn, he⟩ := tab ⟨(x%11).toNat, by omega⟩ ⟨(y%11).toNat, by omega⟩
    (by simp; omega) (by simp; omega)
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (11:ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg y (by decide : (11:ℤ) ≠ 0))] at hn he
  rw [unitCode _ (by rw [Int.mul_emod]; exact hn), unitCode x hx, unitCode y hy]
  unfold chi at *
  rw [Int.mul_emod, he, Int.emod_emod, Int.emod_emod]
  rfl

lemma codeMul (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    code (x*y) = plus (code x) (code y) := by
  revert x
  apply strip (fun y => ∀ x, x ≠ 0 → code (x*y) = plus (code x) (code y)) _ _ y hy
  · intro b hb a ha
    apply strip (fun x => code (x*b) = plus (code x) (code b))
      (fun x h => baseMul x b h hb) _ a ha
    intro x h ih
    rw [mul_assoc, step _ (mul_ne_zero h (by omega)), ih, step _ h]
    simp [plus]
  · intro b hb ih a ha
    rw [mul_left_comm, step _ (mul_ne_zero ha hb), ih a ha, step b hb]
    simp [plus]

lemma steinInt (x z : ℤ) (hx : x ≠ 0) (hz : z ≠ 0) (hy : z-x ≠ 0) :
    dot (plus (code x) (code z)) (plus (code (z-x)) (code z)) = false := by
  revert x
  apply strip (fun z => ∀ x, x ≠ 0 → z-x ≠ 0 →
    dot (plus (code x) (code z)) (plus (code (z-x)) (code z)) = false) _ _ z hz
  · intro b hb a _ _
    rw [unitCode b hb]
    by_cases h : a % 11 = 0
    · rw [unitCode (b-a) (by omega),
        show chi (b-a) = chi b by unfold chi; rw [show (b-a)%11 = b%11 by omega]]
      simp [dot, plus]
    rw [unitCode a h]
    by_cases g : (b-a) % 11 = 0
    · rw [show chi a = chi b by unfold chi; rw [show a%11 = b%11 by omega]]
      simp [dot, plus]
    rw [unitCode _ g]
    simp [dot, plus]
  · intro b hb ih a ha hd
    by_cases h : a % 11 = 0
    · obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero h
      rw [← mul_sub, step u (by omega), step b hb, step (b-u) (by omega)]
      simpa [plus] using ih u (by omega) (by omega)
    have g : (11*b-a)%11 ≠ 0 := by omega
    have e : code (11*b-a) = plus (false,true) (code a) := by
      calc
        _ = code (-1*a) := by
          rw [unitCode _ g, unitCode (-1*a) (by omega)]
          unfold chi
          rw [show (11*b-a)%11 = (-1*a)%11 by omega]
        _ = _ := by rw [codeMul _ _ (by decide) ha, unitCode (-1) (by decide)]; rfl
    rw [e, unitCode a h]
    exact (by decide : ∀ (c : Bool) (d : Bits),
      dot (plus (false,c) d) (plus (plus (false,true) (false,c)) d) = false) _ _

def bits (r : ℚ) := plus (code r.num) (code r.den)
def embed (b : Bits) : K11Elem := ⟨false,b.1,b.2,false⟩

lemma rep (r : ℚ) : q11Sym r = embed (bits r) := by
  have e (x y : ℕ) : decide ((x+y)%2 = 1) = xor (decide (x%2 = 1)) (decide (y%2 = 1)) := by
    by_cases h : x%2 = 1 <;> by_cases g : y%2 = 1 <;>
      simp [h,g] <;> omega
  simp [q11Sym, embed, bits, plus, code, e, show ¬ (r.den : ℤ) < 0 by omega, Bool.xor_assoc]

lemma den (r : ℚ) : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero

lemma num (r : ℚ) (hr : r ≠ 0) : r.num ≠ 0 := by
  intro h
  apply hr
  simpa [h] using (Rat.num_div_den r).symm

lemma frac (r : ℚ) (hr : r ≠ 0) (x z : ℤ) (hz : z ≠ 0)
    (e : r * z = (x : ℚ)) : bits r = plus (code x) (code z) := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at e
    exact mul_ne_zero hr (by exact_mod_cast hz) e
  have eq : r.num * z = x * (r.den : ℤ) := by
    have g : (r.num : ℚ) * z = x * (r.den : ℚ) := by
      rw [← e, ← Rat.mul_den_eq_num]
      ring
    exact_mod_cast g
  have h := congrArg code eq
  rw [codeMul _ _ (num r hr) hz, codeMul _ _ hx (den r)] at h
  unfold bits
  exact (by decide : ∀ a b c d : Bits, plus a d = plus c b → plus a b = plus c d) _ _ _ _ h

def localM : MilnorSymbol ratField k11Ring where
  sym := q11Sym
  sym_mul := by
    intro a b ha hb
    change a ≠ 0 at ha
    change b ≠ 0 at hb
    change q11Sym (a*b) = k11Add _ _
    rw [rep, rep, rep, frac _ (mul_ne_zero ha hb) (a.num*b.num) _ (mul_ne_zero (den a) (den b))
      (by push_cast; rw [mul_mul_mul_comm, Rat.mul_den_eq_num, Rat.mul_den_eq_num]),
      codeMul _ _ (num a ha) (num b hb), codeMul _ _ (den a) (den b)]
    simp only [embed, bits, plus, k11Add, Bool.false_xor, Bool.xor_assoc,
      Bool.xor_comm, Bool.xor_left_comm]
  steinberg := by
    intro a ha he
    change a ≠ 0 at ha
    change a ≠ 1 at he
    change k11Mul (q11Sym a) (q11Sym (1 + -a)) = ⟨false,false,false,false⟩
    have hd : (a.den : ℤ) - a.num ≠ 0 := by
      intro h
      apply he
      rw [← Rat.num_div_den a, ← sub_eq_zero.mp h]
      push_cast
      exact div_self (by exact_mod_cast a.den_ne_zero)
    rw [rep, rep, frac _ (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (Ne.symm he) :
        (1:ℚ) + -a ≠ 0)
      _ _ (den a) (show (1 + -a) * ((a.den : ℤ) : ℚ) = (((a.den : ℤ)-a.num : ℤ) : ℚ) by
        push_cast; rw [add_mul, one_mul, neg_mul, Rat.mul_den_eq_num, sub_eq_add_neg])]
    have h := steinInt _ _ (num a ha) (den a) hd
    unfold dot at h
    simp only [embed, bits, k11Mul, Bool.false_and, Bool.and_false, Bool.false_xor, h]

lemma separate {B : Type} {S : Char2Ring B} (N : MilnorSymbol ratField S)
    {q r : List ℚ} (h : totalSW ratField S N q ≠ totalSW ratField S N r) :
    ¬ WittIso ratField q r := fun e => h (invW N q r e)

end Proof283880

open Proof283880

theorem OMA.solution : type_of% @OMA.S_mo_283880.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F A K R M
    refine ⟨unitSym M, ?_, invSym M, anti M, Proof283880.sq M, Proof283880.comm M, binary M⟩
    intro c hc
    rw [M.sym_mul c c hc hc, R.add_self]
  · intro F A K R M
    exact ⟨app M, invW M, pf M⟩
  · refine ⟨⟨realM, rfl⟩, ?_, ?_, ?_⟩ <;> apply separate realM <;> decide +kernel
  · refine ⟨⟨localM, rfl⟩, ?_, ?_⟩ <;> apply separate localM <;> decide +kernel

import OMAStatements.S_mo_331303
import Mathlib

open OMA.S_mo_331303
namespace Dihedral

lemma infiniteOrder (a b : Nat) (h : a*b ≥ 4) (k : Nat) (hk : k ≥ 1) :
    matPowZ (cartanRot a b) k ≠ matIdZ := by
  have hb : (0 : Int) < b := by
    have : b ≠ 0 := by intro e; simp [e] at h
    omega
  have hab : (4 : Int) ≤ (a : Int)*b := by exact_mod_cast h
  have aux (n : Nat) :
      let M := matPowZ (cartanRot a b) (n+1)
      0 < M.a21 ∧ 0 ≤ 2*M.a21 + b*M.a22 := by
    induction n with
    | zero => simp [matPowZ, matIdZ, cartanRot, cartanS1, cartanS2, matMulZ]; omega
    | succ n ih =>
      let M := matPowZ (cartanRot a b) (n+1)
      change 0 < M.a21 ∧ 0 ≤ 2*M.a21 + b*M.a22 at ih
      change let N := matMulZ M (cartanRot a b)
             0 < N.a21 ∧ 0 ≤ 2*N.a21 + b*N.a22
      dsimp [cartanRot, cartanS1, cartanS2, matMulZ]
      have ht := mul_nonneg (sub_nonneg.mpr hab) ih.1.le
      constructor <;> linarith [ih.1, ih.2]
  cases k with
  | zero => omega
  | succ n =>
    intro he
    have hp := (aux n).1
    rw [he] at hp
    exact (lt_irrefl (0 : Int)) hp

abbrev F := Nat → ZPhi

def pack (d : Nat) (f : F) : Poly2 :=
  fun i j => if i+j = d then f i else ZPhi.zero

def conv (d e : Nat) (f g : F) : F := fun i =>
  sumNat (i+1) fun a =>
    if a ≤ d ∧ i-a ≤ e then ZPhi.mul (f a) (g (i-a)) else ZPhi.zero

lemma single (n k : Nat) (f : F) (z : ∀ i, i < n → i ≠ k → f i = ZPhi.zero) :
    sumNat n f = if k < n then f k else ZPhi.zero := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat, ih (fun i h => z i (by omega))]
    by_cases h : n = k
    · subst k; simp [ZPhi.add, ZPhi.zero]
    · simp [z n (by omega) h, show (k < n+1) ↔ (k < n) by omega, ZPhi.add, ZPhi.zero]

lemma sums (n : Nat) (f g : F) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat, sumNat, ih (fun i t => h i (by omega)), h n (by omega)]

lemma product (d e : Nat) (f g : F) :
    polyMul (pack d f) (pack e g) = pack (d+e) (conv d e f g) := by
  funext i j
  unfold polyMul
  change _ = if i+j = d+e then conv d e f g i else ZPhi.zero
  have inner (a : Nat) (ha : a ≤ i) :
      sumNat (j+1) (fun b => ZPhi.mul (pack d f a b) (pack e g (i-a) (j-b))) =
      if i+j = d+e then
        (if a ≤ d ∧ i-a ≤ e then ZPhi.mul (f a) (g (i-a)) else ZPhi.zero)
      else ZPhi.zero := by
    rw [single _ (d-a)]
    · unfold pack
      split_ifs <;> first | rfl | omega | simp [ZPhi.mul, ZPhi.zero]
    · intro b _ h
      simp [pack, show a+b ≠ d by omega, ZPhi.mul, ZPhi.zero]
  split
  next h =>
    apply sums
    intro a ha
    simpa [h] using inner a (by omega)
  next h =>
    rw [single _ (i+1)]
    · simp
    · intro a ha _
      simpa [h] using inner a (by omega)

def idx : I25 → Nat
  | .e => 0
  | .s1 => 1
  | .s2 => 2
  | .s12 => 3
  | .s21 => 4
  | .s121 => 5
  | .s212 => 6
  | .s1212 => 7
  | .s2121 => 8
  | .w0 => 9

-- Each base-100 digit 10*a+b encodes a+b*phi, starting at alpha1 exponent zero.
def row : I25 → I25 → List Nat
  | .e, .e => [10]
  | .e, .s1 => [0,10]
  | .e, .s2 => [0,0,10]
  | .e, .s12 => [0,0,0,10]
  | .e, .s21 => [0,0,0,0,10]
  | .e, .s121 => [0,0,0,0,0,10]
  | .e, .s212 => [0,0,0,0,0,0,10]
  | .e, .s1212 => [0,0,0,0,0,0,0,10]
  | .e, .s2121 => [0,0,0,0,0,0,0,0,10]
  | .e, .w0 => [0,0,0,0,0,0,0,0,0,10]
  | .s1, .s1 => [0,1000,0,0,1]
  | .s1, .s2 => [0,0,0,10,10]
  | .s1, .s12 => [0,0,0,1000,0,10,1]
  | .s1, .s21 => [0,0,0,0,1001,1]
  | .s1, .s121 => [0,0,0,0,0,1101,0,0,10]
  | .s1, .s212 => [0,0,0,0,0,0,1001,1,10]
  | .s1, .s1212 => [0,0,0,0,0,0,0,1101,0,10]
  | .s1, .s2121 => [0,0,0,0,0,0,0,0,1111]
  | .s1, .w0 => [0,0,0,0,0,0,0,0,0,1111]
  | .s2, .s2 => [0,0,10,1]
  | .s2, .s12 => [0,0,0,110,0,0,1]
  | .s2, .s21 => [0,0,0,0,10,1,10]
  | .s2, .s121 => [0,0,0,0,0,110,0,10,1]
  | .s2, .s212 => [0,0,0,0,0,0,111,10]
  | .s2, .s1212 => [0,0,0,0,0,0,0,1111]
  | .s2, .s2121 => [0,0,0,0,0,0,0,0,111,10]
  | .s2, .w0 => [0,0,0,0,0,0,0,0,0,1111]
  | .s12, .s12 => [0,0,0,11000,0,0,211,10]
  | .s12, .s21 => [0,0,0,0,0,110,1001,1,1]
  | .s12, .s121 => [0,0,0,0,0,11000,0,1101,211,10]
  | .s12, .s212 => [0,0,0,0,0,0,11211,1111]
  | .s12, .s1212 => [0,0,0,0,0,0,0,122311]
  | .s12, .s2121 => [0,0,0,0,0,0,0,0,11211,1111]
  | .s12, .w0 => [0,0,0,0,0,0,0,0,0,122311]
  | .s21, .s21 => [0,0,0,0,1001,1102,0,0,10]
  | .s21, .s121 => [0,0,0,0,0,111201,0,0,1111]
  | .s21, .s212 => [0,0,0,0,0,0,1001,1102,111,10]
  | .s21, .s1212 => [0,0,0,0,0,0,0,111201,0,1111]
  | .s21, .s2121 => [0,0,0,0,0,0,0,0,112312]
  | .s21, .w0 => [0,0,0,0,0,0,0,0,0,112312]
  | .s121, .s121 => [0,0,0,0,0,11120100,0,0,122311]
  | .s121, .s212 => [0,0,0,0,0,0,0,111201,11211,1111]
  | .s121, .s1212 => [0,0,0,0,0,0,0,11120100,0,122311]
  | .s121, .s2121 => [0,0,0,0,0,0,0,0,11242411]
  | .s121, .w0 => [0,0,0,0,0,0,0,0,0,11242411]
  | .s212, .s212 => [0,0,0,0,0,0,11211,112312]
  | .s212, .s1212 => [0,0,0,0,0,0,0,11242411]
  | .s212, .s2121 => [0,0,0,0,0,0,0,0,11211,112312]
  | .s212, .w0 => [0,0,0,0,0,0,0,0,0,11242411]
  | .s1212, .s1212 => [0,0,0,0,0,0,0,1124241100]
  | .s1212, .s2121 => [0,0,0,0,0,0,0,0,0,11242411]
  | .s1212, .w0 => [0,0,0,0,0,0,0,0,0,1124241100]
  | .s2121, .s2121 => [0,0,0,0,0,0,0,0,11242411]
  | .s2121, .w0 => [0,0,0,0,0,0,0,0,0,11242411]
  | .w0, .w0 => [0,0,0,0,0,0,0,0,0,1124241100]
  | _, _ => []

def code (u v w : I25) : Nat :=
  let l := if idx u ≤ idx v then row u v else row v u
  l[idx w]?.getD 0

def coeff (u v w : I25) : F := fun i =>
  let n := code u v w / 100^i
  ⟨↑(n / 10 % 10), ↑(n % 10)⟩

def X (u x : I25) := coeff u x x
def basis (u x : I25) := pack (lenI25 u) (X u x)

def constants (u v w : I25) : Poly2 :=
  let n := lenI25 u + lenI25 v
  if lenI25 w ≤ n then pack (n - lenI25 w) (coeff u v w) else polyZero

def test (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n+1 => test p n && p (n+1)

lemma tested {p : Nat → Bool} {n i : Nat} (h : test p n = true) (hi : i ≤ n) :
    p i = true := by
  induction n with
  | zero =>
            have hi0 : i = 0 := by omega
            subst i
            exact h
  | succ n ih =>
    simp only [test, Bool.and_eq_true] at h
    by_cases e : i = n+1
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

def same (n : Nat) (f g : F) := test (fun i => decide (f i = g i)) n

lemma equal {n : Nat} {f g : F} (h : same n f g = true) :
    PolyEq (pack n f) (pack n g) := by
  intro i j
  unfold pack
  split
  · exact of_decide_eq_true (tested (p := fun i => decide (f i = g i)) (n := n) (i := i) h (by omega))
  · rfl

def term (u v x w : I25) : F :=
  let n := lenI25 u + lenI25 v
  if code u v w = 0 then fun _ => ZPhi.zero else
  if lenI25 w ≤ n then conv (n - lenI25 w) (lenI25 w) (coeff u v w) (X w x)
  else fun _ => ZPhi.zero

def total (f : I25 → F) : F := fun i =>
  ZPhi.add (f .e i) (ZPhi.add (f .s1 i) (ZPhi.add (f .s2 i) (ZPhi.add (f .s12 i) (ZPhi.add (f .s21 i) (ZPhi.add (f .s121 i) (ZPhi.add (f .s212 i) (ZPhi.add (f .s1212 i) (ZPhi.add (f .s2121 i) (f .w0 i)))))))))

def valid (u v x : I25) := same (lenI25 u + lenI25 v)
  (conv (lenI25 u) (lenI25 v) (X u x) (X v x)) (total (term u v x))

def every (f : I25 → Bool) : Bool :=
  f .e && f .s1 && f .s2 && f .s12 && f .s21 && f .s121 && f .s212 && f .s1212 && f .s2121 && f .w0

lemma each {f : I25 → Bool} (h : every f = true) (x : I25) : f x = true := by
  simp only [every, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,i⟩,j⟩,k⟩,l⟩ := h
  cases x <;> assumption

set_option maxHeartbeats 0 in
lemma verified (u v x : I25) : valid u v x = true := by
  cases u <;> cases v <;> cases x <;> decide +kernel

lemma zprod (p : Poly2) : polyMul polyZero p = polyZero ∧ polyMul p polyZero = polyZero := by
  have hz (n : Nat) : sumNat n (fun _ => ZPhi.zero) = ZPhi.zero := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumNat, ih]; rfl
  constructor <;> funext i j <;> simp [polyMul, polyZero, ZPhi.zero, ZPhi.mul, show ∀ n, sumNat n (fun _ => (⟨0,0⟩ : ZPhi)) = ⟨0,0⟩ from hz]

lemma term_eq (u v x w : I25) :
    polyMul (constants u v w) (basis w x) = pack (lenI25 u + lenI25 v) (term u v x w) := by
  unfold constants basis term
  dsimp only
  by_cases e : code u v w = 0
  · rw [if_pos e]
    have z : pack (lenI25 u + lenI25 v - lenI25 w) (coeff u v w) = polyZero := by
      funext i j
      simp [pack, coeff, e, polyZero, ZPhi.zero]
    rw [z, ite_self, (zprod _).1]
    funext i j
    simp [pack, polyZero]
  rw [if_neg e]
  split
  next h => rw [product, Nat.sub_add_cancel h]
  next h =>
    rw [(zprod _).1]
    funext i j
    simp [pack, polyZero]

lemma total_eq (n : Nat) (f : I25 → F) :
    sumI25 (fun w => pack n (f w)) = pack n (total f) := by
  funext i j
  by_cases h : i+j = n
  · simp only [sumI25, polyAdd, pack, h, if_true, total]
  · simp [sumI25, polyAdd, pack, h, ZPhi.add, ZPhi.zero]

lemma expansion (u v x : I25) :
    PolyEq (polyMul (basis u x) (basis v x))
      (sumI25 (fun w => polyMul (constants u v w) (basis w x))) := by
  simp only [basis, product, show ∀ w, polyMul (constants u v w) (pack (lenI25 w) (X w x)) =
    pack (lenI25 u + lenI25 v) (term u v x w) from term_eq u v x, total_eq]
  exact equal (verified u v x)

def root (v : I25) (s : Bool) : F := fun i =>
  if i = 0 then (if s then (repI25 v).a21 else (repI25 v).a22)
  else (if s then (repI25 v).a11 else (repI25 v).a12)

lemma root_eq (v : I25) (s : Bool) : rootPoly v s = pack 1 (root v s) := by
  funext i j
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 0, _+2 => rfl
  | 1, j+1 => simp [rootPoly, pack]
  | i+2, j => simp [rootPoly, pack, show i+2+j ≠ 1 by omega]

def diff (s : Bool) (t : I25) (w v : I25) : Bool :=
  same (lenI25 w)
    (fun i => ZPhi.sub (X w (mulI25 v t) i) (X w v i))
    (if lenI25 (mulI25 w t) < lenI25 w then
      conv 1 (lenI25 (mulI25 w t)) (root v s) (X (mulI25 w t) v)
    else fun _ => ZPhi.zero)

lemma step (s : Bool) (t : I25) (w v : I25)
    (h : diff s t w v = true)
    (hl : lenI25 (mulI25 w t) < lenI25 w → 1 + lenI25 (mulI25 w t) = lenI25 w) :
    PolyEq (polySub (basis w (mulI25 v t)) (basis w v))
      (polyMul (rootPoly v s) (if lenI25 (mulI25 w t) < lenI25 w then
        basis (mulI25 w t) v else polyZero)) := by
  have sub : polySub (basis w (mulI25 v t)) (basis w v) =
      pack (lenI25 w) (fun i => ZPhi.sub (X w (mulI25 v t) i) (X w v i)) := by
    funext i j
    simp only [polySub, basis, pack]
    split <;> rfl
  rw [sub, root_eq]
  unfold diff at h
  split
  next e =>
    rw [if_pos e] at h
    unfold basis
    rw [product, hl e]
    exact equal h
  next e =>
    rw [if_neg e] at h
    rw [(zprod _).2]
    intro i j
    exact (equal h i j).trans (by simp [pack, polyZero])

lemma constant_eq (f : F) (z : ZPhi) (h : f 0 = z) :
    PolyEq (pack 0 f) (polyConst z) := by
  intro i j
  cases i <;> cases j <;> simp [pack, polyConst, h]

set_option maxHeartbeats 0 in
lemma kk : IsKKSchubertBasis basis := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    apply constant_eq
    cases v <;> rfl
  · intro w hw i j
    have hz : code w .e .e = 0 := by cases w <;> first | rfl | contradiction
    simp [basis, pack, X, coeff, hz, polyZero, ZPhi.zero]
  · intro w v
    apply step
    · have h : every (fun a => every (diff true .s1 a)) = true := by decide +kernel
      exact each (each h w) v
    · cases w <;> decide
  · intro w v
    apply step
    · have h : every (fun a => every (diff false .s2 a)) = true := by decide +kernel
      exact each (each h w) v
    · cases w <;> decide

lemma unique (y : I25 → I25 → Poly2) (hy : IsKKSchubertBasis y) :
    ∀ w v, PolyEq (y w v) (basis w v) := by
  let P (v : I25) := ∀ w, y w v = basis w v
  have base : P .e := by
    intro w
    funext i j
    by_cases h : w = .e
    · subst w
      exact (hy.1 _ i j).trans (kk.1 _ i j).symm
    · exact (hy.2.1 w h i j).trans (kk.2.1 w h i j).symm
  have cancel (a b c : ZPhi) (h : ZPhi.sub a c = ZPhi.sub b c) : a = b := by
    cases a; cases b; simpa [ZPhi.sub] using h
  have s1 {v} (h : P v) : P (mulI25 v .s1) := by
    intro w
    funext i j
    apply cancel _ _ (basis w v i j)
    have t := hy.2.2.1 w v i j
    unfold P at h
    simp only [polySub, h] at t
    exact t.trans (kk.2.2.1 w v i j).symm
  have s2 {v} (h : P v) : P (mulI25 v .s2) := by
    intro w
    funext i j
    apply cancel _ _ (basis w v i j)
    have t := hy.2.2.2 w v i j
    unfold P at h
    simp only [polySub, h] at t
    exact t.trans (kk.2.2.2 w v i j).symm
  intro w v
  suffices h : P v from fun i j => congrFun (congrFun (h w) i) j
  cases v
  · exact base
  · exact s1 (base)
  · exact s2 (base)
  · exact s2 (s1 (base))
  · exact s1 (s2 (base))
  · exact s1 (s2 (s1 (base)))
  · exact s2 (s1 (s2 (base)))
  · exact s2 (s1 (s2 (s1 (base))))
  · exact s1 (s2 (s1 (s2 (base))))
  · exact s1 (s2 (s1 (s2 (s1 (base)))))

lemma positive (u v w : I25) : PolyInNatPhi (constants u v w) := by
  intro i j
  unfold constants
  split
  · unfold pack
    split
    · exact ⟨Int.ofNat_nonneg _, Int.ofNat_nonneg _⟩
    · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

end Dihedral

open Dihedral

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_331303.main := by
  refine ⟨?_, ?_, basis, kk, unique, constants, expansion, ?_, positive, ?_⟩
  · intro a b h
    have small (h' : a*b < 4) : a ≤ 3 ∧ b ≤ 3 := by
      by_cases ha : a = 0
      · exact ⟨by omega, by have := h.mp ha; omega⟩
      have hb : b ≠ 0 := mt h.mpr ha
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      constructor <;> nlinarith [Nat.mul_le_mul_left a hb1, Nat.mul_le_mul_right b ha1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, infiniteOrder a b, ?_⟩
    · simp [matPowZ, matIdZ, matMulZ, cartanS1]
    · simp [matPowZ, matIdZ, matMulZ, cartanS2]
    · intro hz
      have ha : a = 0 := (Nat.mul_eq_zero.mp hz).elim id h.mpr
      have hb := h.mp ha
      subst a b
      decide
    · intro hp
      obtain ⟨ha,hb⟩ := small (by omega)
      interval_cases a <;> interval_cases b <;> revert hp <;> decide +kernel
    · intro hp
      obtain ⟨ha,hb⟩ := small (by omega)
      interval_cases a <;> interval_cases b <;> revert hp <;> decide +kernel
    · intro hp
      obtain ⟨ha,hb⟩ := small (by omega)
      interval_cases a <;> interval_cases b <;> revert hp <;> decide +kernel
    · by_cases ht : a*b < 4
      · obtain ⟨ha,hb⟩ := small ht
        interval_cases a <;> interval_cases b <;> revert ht <;> decide +kernel
      · exact fun he => infiniteOrder a b (by omega) 5 (by decide) he.1
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro n he
      have h := congrArg ZPhi.b he
      exact (by decide : (1 : Int) ≠ 0) h
    · intro u v
      cases u <;> cases v <;> decide +kernel
    · intro u v
      cases u <;> cases v <;> decide +kernel
    · decide +kernel
  · intro u v w
    constructor
    · intro h i j
      simp [constants, Nat.not_le.mpr h]
    · intro h i j he
      simp [constants, h, pack, he]
  · exact constant_eq (coeff .s1 .s1 .s21) ZPhi.phi rfl

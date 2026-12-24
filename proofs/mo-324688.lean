import OMAStatements.S_mo_324688
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_324688

namespace OMA.P_mo_324688

/-! ## Section A: Basic FieldChar0 lemmas -/

section FieldLemmas

variable (K : FieldChar0)

lemma k_add_zero (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

lemma k_neg_add (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

lemma k_mul_one (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

lemma k_right_distrib (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

lemma k_add_left_cancel {a b c : K.Carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  simpa [← K.add_assoc, k_neg_add, K.zero_add] using h1

lemma k_mul_zero (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, k_add_zero]
  exact k_add_left_cancel K h

lemma k_zero_mul (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

lemma k_neg_zero : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rwa [K.zero_add] at h

lemma k_neg_neg (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg a) (K.neg (K.neg a)) = K.add (K.neg a) a := by
    rw [K.add_neg, k_neg_add]
  exact k_add_left_cancel K h

lemma k_neg_mul (a b : K.Carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul (K.neg a) b) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [← k_right_distrib, K.add_neg, k_zero_mul, K.add_neg]
  exact k_add_left_cancel K h

lemma k_mul_neg (a b : K.Carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_neg_mul, K.mul_comm]

lemma k_neg_add_distrib (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.neg (K.add a b)) =
      K.add (K.add a b) (K.add (K.neg a) (K.neg b)) := by
    rw [K.add_neg, K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a),
      K.add_assoc (K.neg a), K.add_neg, k_add_zero, K.add_neg]
  exact k_add_left_cancel K h

lemma k_eq_of_add_neg_eq_zero {a b : K.Carrier} (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h1 : K.add (K.neg b) a = K.add (K.neg b) b := by
    rw [K.add_comm, h, k_neg_add]
  exact k_add_left_cancel K h1

lemma k_mul_eq_zero {a b : K.Carrier} (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, k_mul_zero] at h1
    exact h1

lemma k_mul_ne_zero {a b : K.Carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  rcases k_mul_eq_zero K h with h1 | h2
  · exact ha h1
  · exact hb h2

def kPow (a : K.Carrier) : Nat → K.Carrier
  | 0 => K.one
  | n + 1 => K.mul a (kPow a n)

lemma kPow_ne_zero {a : K.Carrier} (ha : a ≠ K.zero) : ∀ n : Nat, kPow K a n ≠ K.zero
  | 0 => K.one_ne_zero
  | n + 1 => k_mul_ne_zero K ha (kPow_ne_zero ha n)

lemma k_fieldOfNat_eq_rec (n : Nat) :
    fieldOfNat K n = Nat.rec K.zero (fun _ acc => K.add acc K.one) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fieldOfNat, ih]

lemma k_fieldOfNat_ne_zero {n : Nat} (hn : n ≠ 0) : fieldOfNat K n ≠ K.zero := by
  rw [k_fieldOfNat_eq_rec]
  exact K.nat_ne_zero n hn

lemma k_fieldOfNat_add (m k : Nat) :
    fieldOfNat K (m + k) = K.add (fieldOfNat K m) (fieldOfNat K k) := by
  induction k with
  | zero => simp [fieldOfNat, k_add_zero]
  | succ k ih =>
    change fieldOfNat K (m + k + 1) = K.add (fieldOfNat K m) (K.add (fieldOfNat K k) K.one)
    simp [fieldOfNat, ih, K.add_assoc]

lemma k_fieldOfNat_inj : Function.Injective (fieldOfNat K) := by
  intro m n h
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have hdiff : n = m + (n - m) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
    rw [hdiff, k_fieldOfNat_add] at h
    have h0 : K.add (fieldOfNat K m) K.zero =
        K.add (fieldOfNat K m) (fieldOfNat K (n - m)) := by
      rw [k_add_zero]
      exact h
    have hz := (k_add_left_cancel K h0).symm
    exact absurd hz (k_fieldOfNat_ne_zero K (Nat.sub_ne_zero_of_lt hlt))
  · exact heq
  · have hdiff : m = n + (m - n) := (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
    rw [hdiff, k_fieldOfNat_add] at h
    have h0 : K.add (fieldOfNat K n) (fieldOfNat K (m - n)) =
        K.add (fieldOfNat K n) K.zero := by
      rw [k_add_zero]
      exact h
    have hz := k_add_left_cancel K h0
    exact absurd hz (k_fieldOfNat_ne_zero K (Nat.sub_ne_zero_of_lt hgt))

end FieldLemmas

/-! ## Section B: Univariate Polynomial Algebra and PolyQ -/

section PolyAlgebra

variable (K : FieldChar0)

lemma polyEq_refl (p : Poly K) : PolyEq K p p := fun _ => rfl

lemma polyEq_symm {p q : Poly K} (h : PolyEq K p q) : PolyEq K q p := fun n => (h n).symm

lemma polyEq_trans {p q r : Poly K} (h1 : PolyEq K p q) (h2 : PolyEq K q r) :
    PolyEq K p r := fun n => (h1 n).trans (h2 n)

def polySetoid : Setoid (Poly K) where
  r := PolyEq K
  iseqv := ⟨polyEq_refl K, polyEq_symm K, polyEq_trans K⟩

lemma polyCoeff_nil (n : Nat) : polyCoeff K [] n = K.zero := rfl

lemma polyCoeff_add (p q : Poly K) (n : Nat) :
    polyCoeff K (polyAdd K p q) n = K.add (polyCoeff K p n) (polyCoeff K q n) := by
  induction p generalizing q n with
  | nil => simp [polyAdd, polyCoeff, K.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff, k_add_zero]
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ n => simp [polyAdd, polyCoeff, ih]

lemma polyCoeff_neg (p : Poly K) (n : Nat) :
    polyCoeff K (polyNeg K p) n = K.neg (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => simp [polyNeg, polyCoeff, k_neg_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

lemma polyCoeff_scale (c : K.Carrier) (p : Poly K) (n : Nat) :
    polyCoeff K (polyScale K c p) n = K.mul c (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => simp [polyScale, polyCoeff, k_mul_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

lemma polyAdd_congr {p1 p2 q1 q2 : Poly K} (hp : PolyEq K p1 p2) (hq : PolyEq K q1 q2) :
    PolyEq K (polyAdd K p1 q1) (polyAdd K p2 q2) := by
  intro n
  simp [polyCoeff_add, hp n, hq n]

lemma polyNeg_congr {p1 p2 : Poly K} (hp : PolyEq K p1 p2) :
    PolyEq K (polyNeg K p1) (polyNeg K p2) := by
  intro n
  simp [polyCoeff_neg, hp n]

lemma polyAdd_assoc (p q r : Poly K) :
    PolyEq K (polyAdd K (polyAdd K p q) r) (polyAdd K p (polyAdd K q r)) := by
  intro n
  simp [polyCoeff_add, K.add_assoc]

lemma polyAdd_zero_left (p : Poly K) : PolyEq K (polyAdd K [] p) p := by
  intro n
  simp [polyCoeff_add, polyCoeff_nil, K.zero_add]

lemma polyAdd_neg_left (p : Poly K) : PolyEq K (polyAdd K (polyNeg K p) p) [] := by
  intro n
  simp [polyCoeff_add, polyCoeff_neg, k_neg_add, polyCoeff_nil]

lemma polyMul_cons_zero_left (p q : Poly K) :
    PolyEq K (polyMul K (K.zero :: p) q) (K.zero :: polyMul K p q) := by
  intro n
  simp [polyMul, polyCoeff_add, polyCoeff_scale, k_zero_mul, K.zero_add]

lemma polyMul_nil_right (p : Poly K) : PolyEq K (polyMul K p []) [] := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons c cs ih =>
    intro n
    cases n with
    | zero => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, k_add_zero]
    | succ n =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, K.zero_add]
      exact ih n

lemma polyMul_eq_zero_of_left {p q : Poly K} (hp : PolyEq K p []) :
    PolyEq K (polyMul K p q) [] := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons c cs ih =>
    have hc : c = K.zero := hp 0
    have hcs : PolyEq K cs [] := fun n => hp (n + 1)
    intro n
    cases n with
    | zero =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, hc, k_zero_mul, k_add_zero]
    | succ n =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, hc, k_zero_mul, K.zero_add]
      exact ih hcs n

lemma polyMul_congr_left {p1 p2 : Poly K} (hp : PolyEq K p1 p2) (q : Poly K) :
    PolyEq K (polyMul K p1 q) (polyMul K p2 q) := by
  induction p1 generalizing p2 with
  | nil =>
    exact polyEq_symm K (polyMul_eq_zero_of_left K (polyEq_symm K hp))
  | cons a p1' ih =>
    cases p2 with
    | nil =>
      exact polyMul_eq_zero_of_left K hp
    | cons b p2' =>
      have hab : a = b := hp 0
      have hp' : PolyEq K p1' p2' := fun n => hp (n + 1)
      have hrec := ih hp'
      intro n
      cases n with
      | zero => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, hab]
      | succ n =>
        simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, hab]
        rw [hrec n]

lemma polyMul_add_left (p q1 q2 : Poly K) :
    PolyEq K (polyMul K p (polyAdd K q1 q2)) (polyAdd K (polyMul K p q1) (polyMul K p q2)) := by
  induction p with
  | nil =>
    intro n
    simp [polyMul, polyCoeff_add, polyCoeff_nil, K.zero_add]
  | cons c cs ih =>
    intro n
    cases n with
    | zero =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, K.left_distrib, k_add_zero]
    | succ n =>
      simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff]
      rw [ih n, polyCoeff_add, K.left_distrib, K.add_assoc, K.add_assoc]
      congr 1
      rw [← K.add_assoc, K.add_comm (K.mul c (polyCoeff K q2 (n + 1))), K.add_assoc]

lemma polyMul_add_right (p1 p2 q : Poly K) :
    PolyEq K (polyMul K (polyAdd K p1 p2) q) (polyAdd K (polyMul K p1 q) (polyMul K p2 q)) := by
  induction p1 generalizing p2 with
  | nil =>
    intro n
    simp [polyAdd, polyMul, polyCoeff_add, polyCoeff_nil, K.zero_add]
  | cons a p1' ih =>
    cases p2 with
    | nil =>
      intro n
      simp [polyAdd, polyMul, polyCoeff_add, polyCoeff_nil, k_add_zero]
    | cons b p2' =>
      intro n
      cases n with
      | zero =>
        simp only [polyAdd, polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_add_zero]
        exact k_right_distrib K a b (polyCoeff K q 0)
      | succ n =>
        simp only [polyAdd, polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff]
        rw [ih p2' n, polyCoeff_add, k_right_distrib, K.add_assoc, K.add_assoc]
        congr 1
        rw [← K.add_assoc, K.add_comm (K.mul b (polyCoeff K q (n + 1))), K.add_assoc]

lemma polyMul_scale_left (c : K.Carrier) (p q : Poly K) :
    PolyEq K (polyMul K (polyScale K c p) q) (polyScale K c (polyMul K p q)) := by
  induction p with
  | nil =>
    intro n
    simp only [polyScale, List.map, polyMul, polyCoeff_nil, k_mul_zero]
  | cons a ps ih =>
    intro n
    change polyCoeff K (polyAdd K (polyScale K (K.mul c a) q) (K.zero :: polyMul K (polyScale K c ps) q)) n =
      polyCoeff K (polyScale K c (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q))) n
    cases n with
    | zero =>
      simp only [polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, k_add_zero, K.mul_assoc]
    | succ n =>
      simp only [polyCoeff_add, polyCoeff_scale, polyCoeff, K.left_distrib, K.mul_assoc]
      rw [ih n, polyCoeff_scale]

lemma polyMul_assoc (p q r : Poly K) :
    PolyEq K (polyMul K (polyMul K p q) r) (polyMul K p (polyMul K q r)) := by
  induction p with
  | nil =>
    intro n
    simp [polyMul, polyCoeff_nil]
  | cons c cs ih =>
    change PolyEq K (polyMul K (polyAdd K (polyScale K c q) (K.zero :: polyMul K cs q)) r)
      (polyAdd K (polyScale K c (polyMul K q r)) (K.zero :: polyMul K cs (polyMul K q r)))
    apply polyEq_trans K (polyMul_add_right K _ _ _)
    apply polyAdd_congr K (polyMul_scale_left K c q r)
    apply polyEq_trans K (polyMul_cons_zero_left K _ _)
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n

lemma polyMul_singleton (q : Poly K) (c : K.Carrier) :
    PolyEq K (polyMul K q [c]) (polyScale K c q) := by
  induction q with
  | nil => exact polyEq_refl K []
  | cons b qs ih =>
    intro n
    cases n with
    | zero =>
      simp [polyMul, polyScale, polyCoeff_add, polyCoeff_scale, polyCoeff, k_add_zero, K.mul_comm]
    | succ n =>
      simp [polyMul, polyScale, polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, K.zero_add]
      exact ih n

lemma polyMul_cons_zero_right (q ps : Poly K) :
    PolyEq K (polyMul K q (K.zero :: ps)) (K.zero :: polyMul K q ps) := by
  induction q with
  | nil =>
    intro n
    cases n <;> simp [polyMul, polyCoeff]
  | cons b qs ih =>
    intro n
    cases n with
    | zero =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, K.zero_add]
    | succ n =>
      simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff]
      exact congrArg (K.add (K.mul b (polyCoeff K ps n))) (ih n)

lemma polyMul_congr_right (p : Poly K) {q1 q2 : Poly K} (hq : PolyEq K q1 q2) :
    PolyEq K (polyMul K p q1) (polyMul K p q2) := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons c cs ih =>
    intro n
    cases n with
    | zero =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, hq 0]
    | succ n =>
      simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, hq (n + 1), ih n]

lemma polyMul_comm (p q : Poly K) : PolyEq K (polyMul K p q) (polyMul K q p) := by
  induction p with
  | nil => exact polyEq_symm K (polyMul_nil_right K q)
  | cons c cs ih =>
    have hsplit : PolyEq K (c :: cs) (polyAdd K [c] (K.zero :: cs)) := by
      intro n
      cases n <;> simp [polyCoeff_add, polyCoeff, k_add_zero, K.zero_add]
    have hr := polyMul_congr_right K q hsplit
    have hr2 := polyEq_trans K hr (polyMul_add_left K q [c] (K.zero :: cs))
    apply polyEq_symm K
    apply polyEq_trans K hr2
    apply polyAdd_congr K (polyMul_singleton K q c)
    apply polyEq_trans K (polyMul_cons_zero_right K q cs)
    intro n
    cases n with
    | zero => rfl
    | succ n => exact (ih n).symm

lemma polyMul_congr {p1 p2 q1 q2 : Poly K} (hp : PolyEq K p1 p2) (hq : PolyEq K q1 q2) :
    PolyEq K (polyMul K p1 q1) (polyMul K p2 q2) :=
  polyEq_trans K (polyMul_congr_left K hp q1) (polyMul_congr_right K p2 hq)

lemma polyMul_one_left (q : Poly K) : PolyEq K (polyMul K [K.one] q) q := by
  intro n
  cases n with
  | zero => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, K.one_mul, k_add_zero]
  | succ n => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, K.one_mul, k_add_zero]

abbrev PolyQ (K : FieldChar0) : Type := Quotient (polySetoid K)

def polyQAdd : PolyQ K → PolyQ K → PolyQ K :=
  Quotient.map₂ (polyAdd K) (fun _ _ hp _ _ hq => polyAdd_congr K hp hq)

def polyQNeg : PolyQ K → PolyQ K :=
  Quotient.map (polyNeg K) (fun _ _ hp => polyNeg_congr K hp)

def polyQMul : PolyQ K → PolyQ K → PolyQ K :=
  Quotient.map₂ (polyMul K) (fun _ _ hp _ _ hq => polyMul_congr K hp hq)

instance : Zero (PolyQ K) := ⟨Quotient.mk (polySetoid K) []⟩
instance : One (PolyQ K) := ⟨Quotient.mk (polySetoid K) [K.one]⟩
instance : Add (PolyQ K) := ⟨polyQAdd K⟩
instance : Neg (PolyQ K) := ⟨polyQNeg K⟩
instance : Mul (PolyQ K) := ⟨polyQMul K⟩

instance : CommRing (PolyQ K) :=
  CommRing.ofMinimalAxioms
    (fun a b c => Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyAdd_assoc K p q r))
    (fun a => Quotient.inductionOn a fun p => Quotient.sound (polyAdd_zero_left K p))
    (fun a => Quotient.inductionOn a fun p => Quotient.sound (polyAdd_neg_left K p))
    (fun a b c => Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyMul_assoc K p q r))
    (fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyMul_comm K p q))
    (fun a => Quotient.inductionOn a fun p => Quotient.sound (polyMul_one_left K p))
    (fun a b c => Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyMul_add_left K p q r))

@[simp] lemma polyQ_zero : (0 : PolyQ K) = Quotient.mk (polySetoid K) [] := rfl
@[simp] lemma polyQ_one : (1 : PolyQ K) = Quotient.mk (polySetoid K) [K.one] := rfl
@[simp] lemma polyQ_add (p q : Poly K) :
    Quotient.mk (polySetoid K) (polyAdd K p q) =
      Quotient.mk (polySetoid K) p + Quotient.mk (polySetoid K) q := rfl
@[simp] lemma polyQ_neg (p : Poly K) :
    Quotient.mk (polySetoid K) (polyNeg K p) = -Quotient.mk (polySetoid K) p := rfl
@[simp] lemma polyQ_mul (p q : Poly K) :
    Quotient.mk (polySetoid K) (polyMul K p q) =
      Quotient.mk (polySetoid K) p * Quotient.mk (polySetoid K) q := rfl

lemma polyEq_iff_polyQ (p q : Poly K) :
    PolyEq K p q ↔ Quotient.mk (polySetoid K) p = Quotient.mk (polySetoid K) q :=
  ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

lemma polyQ_scale (a : K.Carrier) (r : Poly K) :
    Quotient.mk (polySetoid K) (polyScale K a r) =
      Quotient.mk (polySetoid K) [a] * Quotient.mk (polySetoid K) r := by
  rw [← polyQ_mul, ← polyEq_iff_polyQ]
  exact polyEq_trans K (polyEq_symm K (polyMul_singleton K r a)) (polyMul_comm K r [a])

lemma polyQ_cons_zero (r : Poly K) :
    Quotient.mk (polySetoid K) (K.zero :: r) =
      Quotient.mk (polySetoid K) [K.zero, K.one] * Quotient.mk (polySetoid K) r := by
  rw [← polyQ_mul, ← polyEq_iff_polyQ]
  intro n
  cases n with
  | zero => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_zero_mul, K.zero_add]
  | succ n =>
    simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_zero_mul, K.zero_add,
      K.one_mul]
    cases n <;> simp [polyCoeff, k_add_zero]

lemma polyQ_cons (a : K.Carrier) (r : Poly K) :
    Quotient.mk (polySetoid K) (a :: r) =
      Quotient.mk (polySetoid K) [a] +
        Quotient.mk (polySetoid K) [K.zero, K.one] * Quotient.mk (polySetoid K) r := by
  rw [← polyQ_cons_zero, ← polyQ_add, ← polyEq_iff_polyQ]
  intro n
  cases n <;> simp [polyCoeff_add, polyCoeff, k_add_zero, K.zero_add]

lemma polyNonZero_congr {p q : Poly K} (h : PolyEq K p q) (hp : PolyNonZero K p) :
    PolyNonZero K q := by
  rcases hp with ⟨n, hn⟩
  exact ⟨n, by rwa [← h n]⟩

lemma polyNonZero_one : PolyNonZero K [K.one] :=
  ⟨0, K.one_ne_zero⟩

lemma polyNonZero_xSub (p : K.Carrier) : PolyNonZero K (polyXSub K p) :=
  ⟨1, K.one_ne_zero⟩

lemma polyNonZero_cons_of_zero {p : Poly K} (hp : PolyNonZero K p) :
    PolyNonZero K (K.zero :: p) := by
  rcases hp with ⟨n, hn⟩
  exact ⟨n + 1, hn⟩

lemma polyNonZero_tail_of_head_zero {a : K.Carrier} {ps : Poly K} (ha : a = K.zero)
    (hp : PolyNonZero K (a :: ps)) : PolyNonZero K ps := by
  rcases hp with ⟨n, hn⟩
  cases n with
  | zero => exact absurd ha hn
  | succ n => exact ⟨n, hn⟩

lemma polyNonZero_mul {p q : Poly K} (hp : PolyNonZero K p) (hq : PolyNonZero K q) :
    PolyNonZero K (polyMul K p q) := by
  induction p with
  | nil =>
    rcases hp with ⟨n, hn⟩
    exact absurd rfl hn
  | cons a ps ihp =>
    by_cases ha : a = K.zero
    · have hps : PolyNonZero K ps := polyNonZero_tail_of_head_zero K ha hp
      have hm := polyNonZero_cons_of_zero K (ihp hps)
      have heq : PolyEq K (K.zero :: polyMul K ps q) (polyMul K (a :: ps) q) := by
        rw [ha]
        exact polyEq_symm K (polyMul_cons_zero_left K ps q)
      exact polyNonZero_congr K heq hm
    · clear ihp
      induction q with
      | nil =>
        rcases hq with ⟨n, hn⟩
        exact absurd rfl hn
      | cons b qs ihq =>
        by_cases hb : b = K.zero
        · have hqs : PolyNonZero K qs := polyNonZero_tail_of_head_zero K hb hq
          have hm := polyNonZero_cons_of_zero K (ihq hqs)
          have heq : PolyEq K (K.zero :: polyMul K (a :: ps) qs) (polyMul K (a :: ps) (b :: qs)) := by
            rw [hb]
            exact polyEq_symm K (polyMul_cons_zero_right K (a :: ps) qs)
          exact polyNonZero_congr K heq hm
        · refine ⟨0, ?_⟩
          simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_add_zero]
          exact k_mul_ne_zero K ha hb

lemma polyNonZero_pow {p : Poly K} (hp : PolyNonZero K p) :
    ∀ m : Nat, PolyNonZero K (polyPow K p m)
  | 0 => polyNonZero_one K
  | m + 1 => polyNonZero_mul K hp (polyNonZero_pow hp m)

lemma polyMul_eq_zero {p q : Poly K} (h : PolyEq K (polyMul K p q) []) :
    ¬ PolyNonZero K p ∨ ¬ PolyNonZero K q := by
  by_contra hboth
  have hp : PolyNonZero K p := by
    by_contra hnp
    exact hboth (Or.inl hnp)
  have hq : PolyNonZero K q := by
    by_contra hnq
    exact hboth (Or.inr hnq)
  rcases polyNonZero_mul K hp hq with ⟨n, hn⟩
  exact hn (h n)

lemma polyEq_zero_of_not_nonZero {p : Poly K} (h : ¬ PolyNonZero K p) : PolyEq K p [] := by
  intro n
  by_contra hn
  exact h ⟨n, hn⟩

lemma polyMul_cancel_right {p1 p2 q : Poly K} (hq : PolyNonZero K q)
    (h : PolyEq K (polyMul K p1 q) (polyMul K p2 q)) : PolyEq K p1 p2 := by
  have hdiff : PolyEq K (polyMul K (polyAdd K p1 (polyNeg K p2)) q) [] := by
    rw [polyEq_iff_polyQ]
    have hqeq : Quotient.mk (polySetoid K) (polyMul K p1 q) =
        Quotient.mk (polySetoid K) (polyMul K p2 q) := (polyEq_iff_polyQ K _ _).1 h
    simp only [polyQ_mul, polyQ_add, polyQ_neg, polyQ_zero] at hqeq ⊢
    calc
      (Quotient.mk (polySetoid K) p1 + -Quotient.mk (polySetoid K) p2) *
          Quotient.mk (polySetoid K) q
        = Quotient.mk (polySetoid K) p1 * Quotient.mk (polySetoid K) q -
          Quotient.mk (polySetoid K) p2 * Quotient.mk (polySetoid K) q := by ring
      _ = 0 := by rw [hqeq, sub_self]
  rcases polyMul_eq_zero K hdiff with hnp | hnq
  · have hz := polyEq_zero_of_not_nonZero K hnp
    intro n
    have hn := hz n
    simp only [polyCoeff_add, polyCoeff_neg, polyCoeff_nil] at hn
    exact k_eq_of_add_neg_eq_zero K hn
  · exact absurd hq hnq

lemma polyPow_add (p : Poly K) (m n : Nat) :
    PolyEq K (polyPow K p (m + n)) (polyMul K (polyPow K p m) (polyPow K p n)) := by
  induction m with
  | zero =>
    simp only [polyPow, Nat.zero_add]
    exact polyEq_symm K (polyMul_one_left K (polyPow K p n))
  | succ m ih =>
    rw [Nat.succ_add]
    change PolyEq K (polyMul K p (polyPow K p (m + n)))
      (polyMul K (polyMul K p (polyPow K p m)) (polyPow K p n))
    rw [polyEq_iff_polyQ]
    have ihq := (polyEq_iff_polyQ K _ _).1 ih
    simp only [polyQ_mul] at ihq ⊢
    rw [ihq]
    ring

lemma polyCoeff_polyDerivAux (k : Nat) (p : Poly K) (n : Nat) :
    polyCoeff K (polyDerivAux K k p) n = K.mul (fieldOfNat K (k + n)) (polyCoeff K p n) := by
  induction p generalizing k n with
  | nil => simp [polyDerivAux, polyCoeff, k_mul_zero]
  | cons c cs ih =>
    cases n with
    | zero => simp [polyDerivAux, polyCoeff]
    | succ n =>
      simp only [polyDerivAux, polyCoeff]
      rw [ih (k + 1) n]
      congr 2
      omega

lemma polyCoeff_polyDeriv (p : Poly K) (n : Nat) :
    polyCoeff K (polyDeriv K p) n = K.mul (fieldOfNat K (n + 1)) (polyCoeff K p (n + 1)) := by
  cases p with
  | nil => simp [polyDeriv, polyCoeff, k_mul_zero]
  | cons c cs =>
    simp only [polyDeriv, polyCoeff]
    rw [polyCoeff_polyDerivAux, Nat.add_comm 1 n]

lemma polyDeriv_congr {p q : Poly K} (h : PolyEq K p q) :
    PolyEq K (polyDeriv K p) (polyDeriv K q) := by
  intro n
  simp [polyCoeff_polyDeriv, h (n + 1)]

lemma polyDeriv_add (p q : Poly K) :
    PolyEq K (polyDeriv K (polyAdd K p q)) (polyAdd K (polyDeriv K p) (polyDeriv K q)) := by
  intro n
  simp [polyCoeff_polyDeriv, polyCoeff_add, K.left_distrib]

lemma polyDeriv_neg (p : Poly K) :
    PolyEq K (polyDeriv K (polyNeg K p)) (polyNeg K (polyDeriv K p)) := by
  intro n
  simp [polyCoeff_polyDeriv, polyCoeff_neg, k_mul_neg]

lemma polyDeriv_scale (c : K.Carrier) (p : Poly K) :
    PolyEq K (polyDeriv K (polyScale K c p)) (polyScale K c (polyDeriv K p)) := by
  intro n
  simp only [polyCoeff_polyDeriv, polyCoeff_scale]
  rw [← K.mul_assoc, K.mul_comm (fieldOfNat K (n + 1)) c, K.mul_assoc]

lemma polyDeriv_cons_zero (p : Poly K) :
    PolyEq K (polyDeriv K (K.zero :: p)) (polyAdd K p (K.zero :: polyDeriv K p)) := by
  intro n
  cases n with
  | zero =>
    simp [polyCoeff_polyDeriv, polyCoeff_add, polyCoeff, fieldOfNat, K.zero_add, K.one_mul,
      k_add_zero]
  | succ n =>
    simp only [polyCoeff_polyDeriv, polyCoeff_add, polyCoeff, fieldOfNat, k_right_distrib,
      K.one_mul]
    rw [K.add_comm]

lemma polyDeriv_mul (p q : Poly K) :
    PolyEq K (polyDeriv K (polyMul K p q))
      (polyAdd K (polyMul K (polyDeriv K p) q) (polyMul K p (polyDeriv K q))) := by
  induction p with
  | nil =>
    intro n
    simp [polyMul, polyDeriv, polyCoeff_add, polyCoeff_nil, k_add_zero]
  | cons c cs ih =>
    have hL : PolyEq K (polyDeriv K (polyMul K (c :: cs) q))
        (polyAdd K (polyScale K c (polyDeriv K q))
          (polyAdd K (polyMul K cs q) (K.zero :: polyDeriv K (polyMul K cs q)))) := by
      apply polyEq_trans K (polyDeriv_add K _ _)
      apply polyAdd_congr K (polyDeriv_scale K c q)
      exact polyDeriv_cons_zero K (polyMul K cs q)
    have hR1 : PolyEq K (polyDeriv K (c :: cs)) (polyAdd K cs (K.zero :: polyDeriv K cs)) := by
      change PolyEq K (polyDeriv K (K.zero :: cs)) (polyAdd K cs (K.zero :: polyDeriv K cs))
      exact polyDeriv_cons_zero K cs
    rw [polyEq_iff_polyQ]
    have hLq := (polyEq_iff_polyQ K _ _).1 hL
    have ihq := (polyEq_iff_polyQ K _ _).1 ih
    have hR1q := (polyEq_iff_polyQ K _ _).1 hR1
    simp only [polyQ_add, polyQ_mul] at hLq ihq hR1q ⊢
    rw [hLq, polyQ_cons_zero K (polyDeriv K (polyMul K cs q)), ihq, hR1q, polyQ_scale,
      polyQ_cons_zero K (polyDeriv K cs), polyQ_cons K c cs]
    ring

/-! ### Polynomial Evaluation and Roots -/

lemma polyEval_eq_zero_of_eq_nil {p : Poly K} (h : PolyEq K p []) (a : K.Carrier) :
    polyEval K p a = K.zero := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have hc : c = K.zero := h 0
    have hcs : PolyEq K cs [] := fun n => h (n + 1)
    simp [polyEval, hc, ih hcs, k_mul_zero, K.zero_add]

lemma polyEval_congr {p q : Poly K} (h : PolyEq K p q) (a : K.Carrier) :
    polyEval K p a = polyEval K q a := by
  induction p generalizing q with
  | nil => exact (polyEval_eq_zero_of_eq_nil K (polyEq_symm K h) a).symm
  | cons c ps ih =>
    cases q with
    | nil => exact polyEval_eq_zero_of_eq_nil K h a
    | cons d qs =>
      have hcd : c = d := h 0
      have hps : PolyEq K ps qs := fun n => h (n + 1)
      simp [polyEval, hcd, ih hps]

lemma polyEval_add (p q : Poly K) (a : K.Carrier) :
    polyEval K (polyAdd K p q) a = K.add (polyEval K p a) (polyEval K q a) := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval, K.zero_add]
  | cons c ps ih =>
    cases q with
    | nil => simp [polyAdd, polyEval, k_add_zero]
    | cons d qs =>
      simp only [polyAdd, polyEval, ih qs, K.left_distrib]
      rw [K.add_assoc, K.add_assoc]
      congr 1
      rw [← K.add_assoc, K.add_comm d, K.add_assoc]

lemma polyEval_scale (c : K.Carrier) (p : Poly K) (a : K.Carrier) :
    polyEval K (polyScale K c p) a = K.mul c (polyEval K p a) := by
  induction p with
  | nil => simp [polyScale, polyEval, k_mul_zero]
  | cons b ps ih =>
    change K.add (K.mul c b) (K.mul a (polyEval K (polyScale K c ps) a)) =
      K.mul c (K.add b (K.mul a (polyEval K ps a)))
    rw [ih, K.left_distrib]
    congr 1
    rw [← K.mul_assoc, K.mul_comm a c, K.mul_assoc]

lemma polyEval_mul (p q : Poly K) (a : K.Carrier) :
    polyEval K (polyMul K p q) a = K.mul (polyEval K p a) (polyEval K q a) := by
  induction p with
  | nil => simp [polyMul, polyEval, k_zero_mul]
  | cons c cs ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, ih, K.zero_add]
    rw [k_right_distrib, K.mul_assoc]

lemma polyEval_one (a : K.Carrier) : polyEval K [K.one] a = K.one := by
  simp [polyEval, k_mul_zero, k_add_zero]

lemma polyEval_pow (p : Poly K) (m : Nat) (a : K.Carrier) :
    polyEval K (polyPow K p m) a = kPow K (polyEval K p a) m := by
  induction m with
  | zero => exact polyEval_one K a
  | succ m ih => simp [polyPow, polyEval_mul, kPow, ih]

lemma polyEval_xSub_self (p : K.Carrier) : polyEval K (polyXSub K p) p = K.zero := by
  simp [polyXSub, polyEval, k_mul_zero, k_add_zero, k_mul_one, k_neg_add]

lemma polyEval_xSub_ne {p a : K.Carrier} (hne : a ≠ p) :
    polyEval K (polyXSub K p) a ≠ K.zero := by
  intro h
  simp only [polyXSub, polyEval, k_mul_zero, k_add_zero, k_mul_one] at h
  have h1 : K.add a (K.neg p) = K.zero := by rwa [K.add_comm] at h
  exact hne (k_eq_of_add_neg_eq_zero K h1)

def divXSub (a : K.Carrier) : Poly K → Poly K
  | [] => []
  | [_] => []
  | _ :: c1 :: cs => polyEval K (c1 :: cs) a :: divXSub a (c1 :: cs)

lemma divXSub_length (a : K.Carrier) : ∀ p : Poly K, (divXSub K a p).length ≤ p.length - 1
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 0
  | _ :: c1 :: cs => by
    have h := divXSub_length a (c1 :: cs)
    simp only [divXSub, List.length_cons] at h ⊢
    omega

lemma polyEq_add_divXSub (a : K.Carrier) :
    ∀ p : Poly K, PolyEq K p (polyAdd K [polyEval K p a] (polyMul K (polyXSub K a) (divXSub K a p)))
  | [] => by
    rw [polyEq_iff_polyQ]
    have hz : Quotient.mk (polySetoid K) [K.zero] = 0 := by
      rw [polyQ_zero, ← polyEq_iff_polyQ]
      intro n
      cases n <;> rfl
    simp only [divXSub, polyEval, polyQ_add, polyQ_mul, hz, ← polyQ_zero]
    ring
  | [c] => by
    rw [polyEq_iff_polyQ]
    simp only [divXSub, polyEval, k_mul_zero, k_add_zero, polyQ_add, polyQ_mul, ← polyQ_zero]
    ring
  | c :: c1 :: cs => by
    let s := c1 :: cs
    have ih := polyEq_add_divXSub a s
    let r := divXSub K a s
    let v := polyEval K s a
    rw [polyEq_iff_polyQ]
    have ihq := (polyEq_iff_polyQ K _ _).1 ih
    have hxSub : Quotient.mk (polySetoid K) (polyXSub K a) =
        Quotient.mk (polySetoid K) [K.zero, K.one] - Quotient.mk (polySetoid K) [a] := by
      rw [sub_eq_add_neg, ← polyQ_neg, ← polyQ_add, ← polyEq_iff_polyQ]
      intro n
      cases n with
      | zero => simp [polyXSub, polyCoeff_add, polyCoeff_neg, polyCoeff, K.zero_add]
      | succ n =>
        cases n with
        | zero => simp [polyXSub, polyCoeff_add, polyCoeff_neg, polyCoeff, k_neg_zero, k_add_zero]
        | succ n => simp [polyXSub, polyCoeff_add, polyCoeff_neg, polyCoeff, k_neg_zero, k_add_zero]
    have haddC : ∀ x y : K.Carrier,
        Quotient.mk (polySetoid K) [K.add x y] =
          Quotient.mk (polySetoid K) [x] + Quotient.mk (polySetoid K) [y] := by
      intro x y
      rw [← polyQ_add, ← polyEq_iff_polyQ]
      intro n
      cases n <;> simp [polyCoeff_add, polyCoeff, k_add_zero]
    have hmulC : ∀ x y : K.Carrier,
        Quotient.mk (polySetoid K) [K.mul x y] =
          Quotient.mk (polySetoid K) [x] * Quotient.mk (polySetoid K) [y] := by
      intro x y
      rw [← polyQ_mul, ← polyEq_iff_polyQ]
      intro n
      cases n with
      | zero => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_add_zero]
      | succ n =>
        cases n <;> simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, K.zero_add]
    change Quotient.mk (polySetoid K) (c :: s) =
      Quotient.mk (polySetoid K) [K.add c (K.mul a v)] +
        Quotient.mk (polySetoid K) (polyXSub K a) * Quotient.mk (polySetoid K) (v :: r)
    rw [polyQ_cons K c s, polyQ_cons K v r, haddC, hmulC, hxSub]
    simp only [polyQ_add, polyQ_mul] at ihq
    rw [ihq, hxSub]
    ring

lemma polyNonZero_nonroot_in_list :
    ∀ (n : Nat) (p : Poly K) (L : List K.Carrier),
      L.Nodup → p.length ≤ n → n < L.length → PolyNonZero K p →
      ∃ a ∈ L, polyEval K p a ≠ K.zero := by
  intro n
  induction n with
  | zero =>
    intro p L _ hlen _ hnz
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    subst hp0
    rcases hnz with ⟨k, hk⟩
    exact absurd rfl hk
  | succ n ih =>
    intro p L hnodup hlen hLlen hnz
    cases L with
    | nil => simp at hLlen
    | cons a L' =>
      by_cases ha : polyEval K p a = K.zero
      · have hpne : p ≠ [] := by
          intro hnil
          subst hnil
          rcases hnz with ⟨k, hk⟩
          exact absurd rfl hk
        let q := divXSub K a p
        have hqlen : q.length ≤ n := by
          have h1 : q.length ≤ p.length - 1 := divXSub_length K a p
          have h2 : 1 ≤ p.length := by
            cases p with
            | nil => exact absurd rfl hpne
            | cons _ _ => simp
          omega
        have hpeq : PolyEq K p (polyMul K (polyXSub K a) q) := by
          have h0 := polyEq_add_divXSub K a p
          rw [ha] at h0
          intro k
          have hk := h0 k
          simp only [polyCoeff_add, polyCoeff] at hk
          cases k with
          | zero =>
            simp only [polyCoeff] at hk
            rwa [K.zero_add] at hk
          | succ k =>
            simp only [polyCoeff] at hk
            rwa [K.zero_add] at hk
        have hqnz : PolyNonZero K q := by
          by_contra hnq
          have hqz := polyEq_zero_of_not_nonZero K hnq
          have hpz : PolyEq K p [] :=
            polyEq_trans K hpeq (polyEq_trans K (polyMul_congr K (polyEq_refl K (polyXSub K a)) hqz)
              (polyMul_nil_right K (polyXSub K a)))
          rcases hnz with ⟨k, hk⟩
          exact hk (hpz k)
        have hnodup' : L'.Nodup := (List.nodup_cons.1 hnodup).2
        have haL' : a ∉ L' := (List.nodup_cons.1 hnodup).1
        have hL'len : n < L'.length := by
          simp only [List.length_cons] at hLlen
          omega
        rcases ih q L' hnodup' hqlen hL'len hqnz with ⟨b, hbmem, hqb⟩
        have hba : b ≠ a := by
          intro heq
          subst heq
          exact haL' hbmem
        refine ⟨b, List.mem_cons_of_mem a hbmem, ?_⟩
        rw [polyEval_congr K hpeq b, polyEval_mul]
        exact k_mul_ne_zero K (polyEval_xSub_ne K hba) hqb
      · exact ⟨a, List.mem_cons_self, ha⟩

lemma nodup_map_of_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    have hx : x ∉ xs := (List.nodup_cons.1 h).1
    have hxs : xs.Nodup := (List.nodup_cons.1 h).2
    refine List.nodup_cons.2 ⟨fun hmem => ?_, nodup_map_of_inj hf hxs⟩
    rcases List.mem_map.1 hmem with ⟨y, hy, hyx⟩
    exact hx (hf hyx ▸ hy)

lemma polyNonZero_exists_nonroot {p : Poly K} (hp : PolyNonZero K p) :
    ∃ a : K.Carrier, polyEval K p a ≠ K.zero := by
  let L := (List.range (p.length + 1)).map (fieldOfNat K)
  have hnodup : L.Nodup := nodup_map_of_inj (k_fieldOfNat_inj K) List.nodup_range
  have hlen : p.length < L.length := by simp [L]
  rcases polyNonZero_nonroot_in_list K p.length p L hnodup (Nat.le_refl _) hlen hp with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

end PolyAlgebra

/-! ## Section C: Rational Functions RatFun K -/

section RatFunAlgebra

variable (K : FieldChar0)

lemma fracEq_refl (u : Frac K) : fracEq K u u :=
  polyEq_refl K _

lemma fracEq_symm {u v : Frac K} (h : fracEq K u v) : fracEq K v u :=
  polyEq_symm K h

lemma fracEq_trans {u v w : RatFunPair K}
    (h1 : fracEq K u.1 v.1) (h2 : fracEq K v.1 w.1) : fracEq K u.1 w.1 := by
  apply polyMul_cancel_right K v.2
  rw [polyEq_iff_polyQ]
  have h1q := (polyEq_iff_polyQ K _ _).1 h1
  have h2q := (polyEq_iff_polyQ K _ _).1 h2
  simp only [polyQ_mul] at h1q h2q ⊢
  calc
    Quotient.mk (polySetoid K) u.1.1 * Quotient.mk (polySetoid K) w.1.2 *
        Quotient.mk (polySetoid K) v.1.2
      = (Quotient.mk (polySetoid K) u.1.1 * Quotient.mk (polySetoid K) v.1.2) *
          Quotient.mk (polySetoid K) w.1.2 := by ring
    _ = (Quotient.mk (polySetoid K) v.1.1 * Quotient.mk (polySetoid K) u.1.2) *
          Quotient.mk (polySetoid K) w.1.2 := by rw [h1q]
    _ = (Quotient.mk (polySetoid K) v.1.1 * Quotient.mk (polySetoid K) w.1.2) *
          Quotient.mk (polySetoid K) u.1.2 := by ring
    _ = (Quotient.mk (polySetoid K) w.1.1 * Quotient.mk (polySetoid K) v.1.2) *
          Quotient.mk (polySetoid K) u.1.2 := by rw [h2q]
    _ = Quotient.mk (polySetoid K) w.1.1 * Quotient.mk (polySetoid K) u.1.2 *
          Quotient.mk (polySetoid K) v.1.2 := by ring

def fracSetoid : Setoid (RatFunPair K) where
  r u v := fracEq K u.1 v.1
  iseqv := ⟨fun u => fracEq_refl K u.1, fun h => fracEq_symm K h, fun h1 h2 => fracEq_trans K h1 h2⟩

lemma rat_sound {u v : RatFunPair K} (h : fracEq K u.1 v.1) :
    Quotient.mk (fracSetoid K) u = Quotient.mk (fracSetoid K) v :=
  Quotient.sound h

lemma rat_sound_polyQ {u v : RatFunPair K}
    (h : Quotient.mk (polySetoid K) u.1.1 * Quotient.mk (polySetoid K) v.1.2 =
         Quotient.mk (polySetoid K) v.1.1 * Quotient.mk (polySetoid K) u.1.2) :
    Quotient.mk (fracSetoid K) u = Quotient.mk (fracSetoid K) v :=
  Quotient.sound ((polyEq_iff_polyQ K _ _).2 h)

abbrev RatFun (K : FieldChar0) : Type := Quotient (fracSetoid K)

def rfpZero : RatFunPair K := ⟨fracZero K, polyNonZero_one K⟩
def rfpOne : RatFunPair K := ⟨([K.one], [K.one]), polyNonZero_one K⟩

def rfpAdd (u v : RatFunPair K) : RatFunPair K :=
  ⟨fracAdd K u.1 v.1, polyNonZero_mul K u.2 v.2⟩

def rfpNeg (u : RatFunPair K) : RatFunPair K :=
  ⟨fracNeg K u.1, u.2⟩

def rfpSmul (a : K.Carrier) (u : RatFunPair K) : RatFunPair K :=
  ⟨fracSmul K a u.1, u.2⟩

def rfpMul (u v : RatFunPair K) : RatFunPair K :=
  ⟨fracMul K u.1 v.1, polyNonZero_mul K u.2 v.2⟩

def rfpMulX (u : RatFunPair K) : RatFunPair K :=
  ⟨fracMulX K u.1, u.2⟩

def rfpDeriv (u : RatFunPair K) : RatFunPair K :=
  ⟨fracDeriv K u.1, polyNonZero_mul K u.2 u.2⟩

lemma fracAdd_congr {u1 u2 v1 v2 : Frac K}
    (hu : fracEq K u1 u2) (hv : fracEq K v1 v2) :
    fracEq K (fracAdd K u1 v1) (fracAdd K u2 v2) := by
  rw [fracEq, polyEq_iff_polyQ]
  have huq := (polyEq_iff_polyQ K _ _).1 hu
  have hvq := (polyEq_iff_polyQ K _ _).1 hv
  simp only [fracAdd, polyQ_add, polyQ_mul] at huq hvq ⊢
  calc
    (Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) v1.2 +
        Quotient.mk (polySetoid K) v1.1 * Quotient.mk (polySetoid K) u1.2) *
        (Quotient.mk (polySetoid K) u2.2 * Quotient.mk (polySetoid K) v2.2)
      = (Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2) *
          Quotient.mk (polySetoid K) v1.2 * Quotient.mk (polySetoid K) v2.2 +
        (Quotient.mk (polySetoid K) v1.1 * Quotient.mk (polySetoid K) v2.2) *
          Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) u2.2 := by ring
    _ = (Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2) *
          Quotient.mk (polySetoid K) v1.2 * Quotient.mk (polySetoid K) v2.2 +
        (Quotient.mk (polySetoid K) v2.1 * Quotient.mk (polySetoid K) v1.2) *
          Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) u2.2 := by rw [huq, hvq]
    _ = (Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) v2.2 +
          Quotient.mk (polySetoid K) v2.1 * Quotient.mk (polySetoid K) u2.2) *
        (Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) v1.2) := by ring

lemma fracNeg_congr {u1 u2 : Frac K} (hu : fracEq K u1 u2) :
    fracEq K (fracNeg K u1) (fracNeg K u2) := by
  rw [fracEq, polyEq_iff_polyQ]
  have huq := (polyEq_iff_polyQ K _ _).1 hu
  simp only [fracNeg, polyQ_neg, polyQ_mul] at huq ⊢
  calc
    -Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2
      = -(Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2) := by ring
    _ = -(Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2) := by rw [huq]
    _ = -Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2 := by ring

lemma fracSmul_congr (a : K.Carrier) {u1 u2 : Frac K} (hu : fracEq K u1 u2) :
    fracEq K (fracSmul K a u1) (fracSmul K a u2) := by
  rw [fracEq, polyEq_iff_polyQ]
  have huq := (polyEq_iff_polyQ K _ _).1 hu
  simp only [fracSmul, polyQ_mul, polyQ_scale] at huq ⊢
  calc
    Quotient.mk (polySetoid K) [a] * Quotient.mk (polySetoid K) u1.1 *
        Quotient.mk (polySetoid K) u2.2
      = Quotient.mk (polySetoid K) [a] *
          (Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2) := by ring
    _ = Quotient.mk (polySetoid K) [a] *
          (Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2) := by rw [huq]
    _ = Quotient.mk (polySetoid K) [a] * Quotient.mk (polySetoid K) u2.1 *
          Quotient.mk (polySetoid K) u1.2 := by ring

lemma fracMul_congr {u1 u2 v1 v2 : Frac K}
    (hu : fracEq K u1 u2) (hv : fracEq K v1 v2) :
    fracEq K (fracMul K u1 v1) (fracMul K u2 v2) := by
  rw [fracEq, polyEq_iff_polyQ]
  have huq := (polyEq_iff_polyQ K _ _).1 hu
  have hvq := (polyEq_iff_polyQ K _ _).1 hv
  simp only [fracMul, polyQ_mul] at huq hvq ⊢
  calc
    Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) v1.1 *
        (Quotient.mk (polySetoid K) u2.2 * Quotient.mk (polySetoid K) v2.2)
      = (Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2) *
          (Quotient.mk (polySetoid K) v1.1 * Quotient.mk (polySetoid K) v2.2) := by ring
    _ = (Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2) *
          (Quotient.mk (polySetoid K) v2.1 * Quotient.mk (polySetoid K) v1.2) := by rw [huq, hvq]
    _ = Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) v2.1 *
          (Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) v1.2) := by ring

lemma fracMulX_congr {u1 u2 : Frac K} (hu : fracEq K u1 u2) :
    fracEq K (fracMulX K u1) (fracMulX K u2) := by
  rw [fracEq, polyEq_iff_polyQ]
  have huq := (polyEq_iff_polyQ K _ _).1 hu
  simp only [fracMulX, polyQ_mul] at huq ⊢
  rw [polyQ_cons_zero K u1.1, polyQ_cons_zero K u2.1]
  calc
    Quotient.mk (polySetoid K) [K.zero, K.one] * Quotient.mk (polySetoid K) u1.1 *
        Quotient.mk (polySetoid K) u2.2
      = Quotient.mk (polySetoid K) [K.zero, K.one] *
          (Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2) := by ring
    _ = Quotient.mk (polySetoid K) [K.zero, K.one] *
          (Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2) := by rw [huq]
    _ = Quotient.mk (polySetoid K) [K.zero, K.one] * Quotient.mk (polySetoid K) u2.1 *
          Quotient.mk (polySetoid K) u1.2 := by ring

lemma fracDeriv_congr {u1 u2 : Frac K} (hu : fracEq K u1 u2) :
    fracEq K (fracDeriv K u1) (fracDeriv K u2) := by
  have hd : PolyEq K (polyDeriv K (polyMul K u1.1 u2.2)) (polyDeriv K (polyMul K u2.1 u1.2)) :=
    polyDeriv_congr K hu
  have hdq := (polyEq_iff_polyQ K _ _).1 hd
  have hm1 := (polyEq_iff_polyQ K _ _).1 (polyDeriv_mul K u1.1 u2.2)
  have hm2 := (polyEq_iff_polyQ K _ _).1 (polyDeriv_mul K u2.1 u1.2)
  have huq := (polyEq_iff_polyQ K _ _).1 hu
  rw [fracEq, polyEq_iff_polyQ]
  simp only [fracDeriv, polyQ_add, polyQ_neg, polyQ_mul] at hdq hm1 hm2 huq ⊢
  have hrel :
      Quotient.mk (polySetoid K) (polyDeriv K u1.1) * Quotient.mk (polySetoid K) u2.2 +
          Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) (polyDeriv K u2.2) =
        Quotient.mk (polySetoid K) (polyDeriv K u2.1) * Quotient.mk (polySetoid K) u1.2 +
          Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) (polyDeriv K u1.2) := by
    rw [← hm1, ← hm2]
    exact hdq
  calc
    (Quotient.mk (polySetoid K) (polyDeriv K u1.1) * Quotient.mk (polySetoid K) u1.2 +
        -(Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) (polyDeriv K u1.2))) *
        (Quotient.mk (polySetoid K) u2.2 * Quotient.mk (polySetoid K) u2.2)
      = (Quotient.mk (polySetoid K) (polyDeriv K u1.1) * Quotient.mk (polySetoid K) u2.2 +
          Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) (polyDeriv K u2.2)) *
          Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) u2.2 -
        (Quotient.mk (polySetoid K) u1.1 * Quotient.mk (polySetoid K) u2.2) *
          (Quotient.mk (polySetoid K) (polyDeriv K u2.2) * Quotient.mk (polySetoid K) u1.2 +
            Quotient.mk (polySetoid K) (polyDeriv K u1.2) * Quotient.mk (polySetoid K) u2.2) := by ring
    _ = (Quotient.mk (polySetoid K) (polyDeriv K u2.1) * Quotient.mk (polySetoid K) u1.2 +
          Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) (polyDeriv K u1.2)) *
          Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) u2.2 -
        (Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) u1.2) *
          (Quotient.mk (polySetoid K) (polyDeriv K u2.2) * Quotient.mk (polySetoid K) u1.2 +
            Quotient.mk (polySetoid K) (polyDeriv K u1.2) * Quotient.mk (polySetoid K) u2.2) := by
        rw [hrel, huq]
    _ = (Quotient.mk (polySetoid K) (polyDeriv K u2.1) * Quotient.mk (polySetoid K) u2.2 +
          -(Quotient.mk (polySetoid K) u2.1 * Quotient.mk (polySetoid K) (polyDeriv K u2.2))) *
        (Quotient.mk (polySetoid K) u1.2 * Quotient.mk (polySetoid K) u1.2) := by ring

def ratAdd : RatFun K → RatFun K → RatFun K :=
  Quotient.map₂ (rfpAdd K) (fun _ _ hu _ _ hv => fracAdd_congr K hu hv)

def ratNeg : RatFun K → RatFun K :=
  Quotient.map (rfpNeg K) (fun _ _ hu => fracNeg_congr K hu)

def ratMul : RatFun K → RatFun K → RatFun K :=
  Quotient.map₂ (rfpMul K) (fun _ _ hu _ _ hv => fracMul_congr K hu hv)

def ratSmul (a : K.Carrier) : RatFun K → RatFun K :=
  Quotient.map (rfpSmul K a) (fun _ _ hu => fracSmul_congr K a hu)

def ratMulX : RatFun K → RatFun K :=
  Quotient.map (rfpMulX K) (fun _ _ hu => fracMulX_congr K hu)

def ratDeriv : RatFun K → RatFun K :=
  Quotient.map (rfpDeriv K) (fun _ _ hu => fracDeriv_congr K hu)

instance : Zero (RatFun K) := ⟨Quotient.mk (fracSetoid K) (rfpZero K)⟩
instance : One (RatFun K) := ⟨Quotient.mk (fracSetoid K) (rfpOne K)⟩
instance : Add (RatFun K) := ⟨ratAdd K⟩
instance : Neg (RatFun K) := ⟨ratNeg K⟩
instance : Mul (RatFun K) := ⟨ratMul K⟩

instance : CommRing (RatFun K) :=
  CommRing.ofMinimalAxioms
    (fun a b c => Quotient.inductionOn₃ a b c fun u v w => rat_sound_polyQ K (by
      simp only [rfpAdd, fracAdd, polyQ_add, polyQ_mul]
      ring))
    (fun a => Quotient.inductionOn a fun u => rat_sound_polyQ K (by
      simp only [rfpAdd, rfpZero, fracAdd, fracZero, polyQ_add, polyQ_mul, ← polyQ_zero, ← polyQ_one]
      ring))
    (fun a => Quotient.inductionOn a fun u => rat_sound_polyQ K (by
      simp only [rfpAdd, rfpNeg, rfpZero, fracAdd, fracNeg, fracZero, polyQ_add, polyQ_neg,
        polyQ_mul, ← polyQ_zero, ← polyQ_one]
      ring))
    (fun a b c => Quotient.inductionOn₃ a b c fun u v w => rat_sound_polyQ K (by
      simp only [rfpMul, fracMul, polyQ_mul]
      ring))
    (fun a b => Quotient.inductionOn₂ a b fun u v => rat_sound_polyQ K (by
      simp only [rfpMul, fracMul, polyQ_mul]
      ring))
    (fun a => Quotient.inductionOn a fun u => rat_sound_polyQ K (by
      simp only [rfpMul, rfpOne, fracMul, polyQ_mul, ← polyQ_one]
      ring))
    (fun a b c => Quotient.inductionOn₃ a b c fun u v w => rat_sound_polyQ K (by
      simp only [rfpMul, rfpAdd, fracMul, fracAdd, polyQ_add, polyQ_mul]
      ring))

@[simp] lemma rat_zero : (0 : RatFun K) = Quotient.mk (fracSetoid K) (rfpZero K) := rfl
@[simp] lemma rat_add (u v : RatFunPair K) :
    Quotient.mk (fracSetoid K) (rfpAdd K u v) =
      Quotient.mk (fracSetoid K) u + Quotient.mk (fracSetoid K) v := rfl
@[simp] lemma rat_neg (u : RatFunPair K) :
    Quotient.mk (fracSetoid K) (rfpNeg K u) = -Quotient.mk (fracSetoid K) u := rfl
@[simp] lemma rat_mul (u v : RatFunPair K) :
    Quotient.mk (fracSetoid K) (rfpMul K u v) =
      Quotient.mk (fracSetoid K) u * Quotient.mk (fracSetoid K) v := rfl

lemma ratDeriv_weyl_comm (u : RatFun K) :
    ratDeriv K (ratMulX K u) + -ratMulX K (ratDeriv K u) = u := by
  refine Quotient.inductionOn u fun p => rat_sound_polyQ K ?_
  have hcons := (polyEq_iff_polyQ K _ _).1 (polyDeriv_cons_zero K p.1.1)
  simp only [rfpAdd, rfpNeg, rfpDeriv, rfpMulX, fracAdd, fracNeg, fracDeriv, fracMulX,
    polyQ_add, polyQ_neg, polyQ_mul]
  rw [polyQ_cons_zero K p.1.1,
    polyQ_cons_zero K (polyAdd K (polyMul K (polyDeriv K p.1.1) p.1.2)
      (polyNeg K (polyMul K p.1.1 (polyDeriv K p.1.2))))]
  simp only [polyQ_add, polyQ_neg, polyQ_mul] at hcons ⊢
  rw [polyQ_cons_zero K (polyDeriv K p.1.1)] at hcons
  rw [hcons]
  ring

end RatFunAlgebra

/-! ## Section D: Part 1 - Dirac Delta Module M_delta -/

section DiracDelta

variable (K : FieldChar0)

abbrev DiracCarrier : Type :=
  { f : Nat → K.Carrier // ∃ N : Nat, ∀ n : Nat, N ≤ n → f n = K.zero }

def diracZero : DiracCarrier K :=
  ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩

def diracAdd (u v : DiracCarrier K) : DiracCarrier K :=
  ⟨fun n => K.add (u.1 n) (v.1 n), by
    rcases u.2 with ⟨Nu, hu⟩
    rcases v.2 with ⟨Nv, hv⟩
    refine ⟨max Nu Nv, fun n hn => ?_⟩
    dsimp only
    rw [hu n (le_trans (le_max_left Nu Nv) hn), hv n (le_trans (le_max_right Nu Nv) hn), K.zero_add]⟩

def diracNeg (u : DiracCarrier K) : DiracCarrier K :=
  ⟨fun n => K.neg (u.1 n), by
    rcases u.2 with ⟨N, hu⟩
    exact ⟨N, fun n hn => by dsimp only; rw [hu n hn, k_neg_zero]⟩⟩

def diracSmul (a : K.Carrier) (u : DiracCarrier K) : DiracCarrier K :=
  ⟨fun n => K.mul a (u.1 n), by
    rcases u.2 with ⟨N, hu⟩
    exact ⟨N, fun n hn => by dsimp only; rw [hu n hn, k_mul_zero]⟩⟩

def diracActD (u : DiracCarrier K) : DiracCarrier K :=
  ⟨fun n => match n with | 0 => K.zero | n + 1 => u.1 n, by
    rcases u.2 with ⟨N, hu⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact hu n (by omega)⟩

def diracActX (u : DiracCarrier K) : DiracCarrier K :=
  ⟨fun n => K.neg (K.mul (fieldOfNat K (n + 1)) (u.1 (n + 1))), by
    rcases u.2 with ⟨N, hu⟩
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hu (n + 1) (by omega), k_mul_zero, k_neg_zero]⟩

def diracMod : WeylMod K where
  Carrier := DiracCarrier K
  zero := diracZero K
  add := diracAdd K
  neg := diracNeg K
  smul := diracSmul K
  add_assoc u v w := Subtype.ext (funext fun n => K.add_assoc (u.1 n) (v.1 n) (w.1 n))
  add_comm u v := Subtype.ext (funext fun n => K.add_comm (u.1 n) (v.1 n))
  zero_add u := Subtype.ext (funext fun n => K.zero_add (u.1 n))
  add_neg u := Subtype.ext (funext fun n => K.add_neg (u.1 n))
  smul_add a u v := Subtype.ext (funext fun n => K.left_distrib a (u.1 n) (v.1 n))
  add_smul a b u := Subtype.ext (funext fun n => k_right_distrib K a b (u.1 n))
  mul_smul a b u := Subtype.ext (funext fun n => K.mul_assoc a b (u.1 n))
  one_smul u := Subtype.ext (funext fun n => K.one_mul (u.1 n))
  actX := diracActX K
  actX_add u v := Subtype.ext (funext fun n => by
    simp only [diracActX, diracAdd, K.left_distrib]
    exact k_neg_add_distrib K _ _)
  actX_smul a u := Subtype.ext (funext fun n => by
    simp only [diracActX, diracSmul, k_mul_neg]
    congr 1
    rw [← K.mul_assoc, K.mul_comm (fieldOfNat K (n + 1)) a, K.mul_assoc])
  actD := diracActD K
  actD_add u v := Subtype.ext (funext fun n => by
    cases n <;> simp [diracActD, diracAdd, K.zero_add])
  actD_smul a u := Subtype.ext (funext fun n => by
    cases n <;> simp [diracActD, diracSmul, k_mul_zero])
  weyl_comm v := Subtype.ext (funext fun n => by
    cases n with
    | zero =>
      simp [diracAdd, diracNeg, diracActD, diracActX, fieldOfNat, K.zero_add, K.one_mul,
        k_neg_zero, k_neg_neg]
    | succ n =>
      simp only [diracAdd, diracNeg, diracActD, diracActX]
      have hfn : fieldOfNat K (n + 1 + 1) = K.add (fieldOfNat K (n + 1)) K.one := rfl
      rw [hfn, k_right_distrib, K.one_mul, k_neg_neg, ← K.add_assoc, k_neg_add, K.zero_add])

def diracGen : (diracMod K).Carrier :=
  ⟨fun n => match n with | 0 => K.one | _ + 1 => K.zero, ⟨1, fun n hn => by
    cases n with
    | zero => omega
    | succ _ => rfl⟩⟩

lemma diracGen_ne_zero : diracGen K ≠ (diracMod K).zero := by
  intro h
  have h0 := congrArg (fun f => f.1 0) h
  exact K.one_ne_zero h0

def diracBasis : Nat → (diracMod K).Carrier
  | 0 => diracGen K
  | k + 1 => (diracMod K).actD (diracBasis k)

lemma diracBasis_val (k n : Nat) :
    (diracBasis K k).1 n = if n = k then K.one else K.zero := by
  induction k generalizing n with
  | zero => cases n <;> simp [diracBasis, diracGen]
  | succ k ih =>
    cases n with
    | zero => simp [diracBasis, diracMod, diracActD]
    | succ n =>
      dsimp only [diracBasis, diracMod, diracActD]
      rw [ih n]
      simp

lemma diracBasis_inSubmod (k : Nat) :
    InWeylSubmod (diracMod K) (fun x => ∃ _ : Fin 1, diracGen K = x) (diracBasis K k) := by
  induction k with
  | zero => exact InWeylSubmod.gen ⟨0, rfl⟩
  | succ k ih => exact InWeylSubmod.actD ih

lemma dirac_truncate_inSubmod (u : (diracMod K).Carrier) :
    ∀ N : Nat, (∀ n, N ≤ n → u.1 n = K.zero) →
      InWeylSubmod (diracMod K) (fun x => ∃ _ : Fin 1, diracGen K = x) u := by
  intro N
  induction N generalizing u with
  | zero =>
    intro hu
    have heq : u = (diracMod K).zero := Subtype.ext (funext fun n => hu n (Nat.zero_le n))
    rw [heq]
    exact InWeylSubmod.zero
  | succ N ih =>
    intro hu
    let u' : (diracMod K).Carrier :=
      ⟨fun n => if n = N then K.zero else u.1 n, ⟨N, fun n hn => by
        by_cases h : n = N
        · simp [h]
        · simp [h, hu n (by omega)]⟩⟩
    have hu' : ∀ n, N ≤ n → u'.1 n = K.zero := fun n hn => by
      by_cases h : n = N
      · simp [u', h]
      · simp [u', h, hu n (by omega)]
    have hsplit : u = (diracMod K).add u' ((diracMod K).smul (u.1 N) (diracBasis K N)) := by
      refine Subtype.ext (funext fun n => ?_)
      change u.1 n = K.add (if n = N then K.zero else u.1 n) (K.mul (u.1 N) ((diracBasis K N).1 n))
      rw [diracBasis_val]
      by_cases h : n = N
      · subst h
        simp [k_mul_one, K.zero_add]
      · simp [h, k_mul_zero, k_add_zero]
    rw [hsplit]
    exact InWeylSubmod.add (ih u' hu') (InWeylSubmod.smul (u.1 N) (diracBasis_inSubmod K N))

lemma dirac_isFinitelyGenerated : IsFinitelyGenerated (diracMod K) := by
  refine ⟨1, fun _ => diracGen K, fun v => ?_⟩
  rcases v.2 with ⟨N, hN⟩
  exact dirac_truncate_inSubmod K v N hN

def diracSolveFrom (p : K.Carrier) (v : Nat → K.Carrier) : Nat → Nat → K.Carrier
  | 0, _ => K.zero
  | k + 1, n =>
    K.mul (K.inv p)
      (K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (diracSolveFrom p v k (n + 1))))
             (K.neg (v n)))

lemma dirac_H0ZeroAt (p : K.Carrier) : H0ZeroAt (diracMod K) p := by
  intro v
  rcases v.2 with ⟨N, hN⟩
  by_cases hp : p = K.zero
  · let u : (diracMod K).Carrier :=
      ⟨fun n => match n with
        | 0 => K.zero
        | n + 1 => K.neg (K.mul (K.inv (fieldOfNat K (n + 1))) (v.1 n)),
       ⟨N + 1, fun n hn => by
        cases n with
        | zero => omega
        | succ n =>
          simp only
          rw [hN n (by omega), k_mul_zero, k_neg_zero]⟩⟩
    refine ⟨u, Subtype.ext (funext fun n => ?_)⟩
    change K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u.1 (n + 1))))
        (K.neg (K.mul p (u.1 n))) = v.1 n
    rw [hp, k_zero_mul, k_neg_zero, k_add_zero]
    have hnz : fieldOfNat K (n + 1) ≠ K.zero := k_fieldOfNat_ne_zero K (Nat.succ_ne_zero n)
    change K.neg (K.mul (fieldOfNat K (n + 1))
        (K.neg (K.mul (K.inv (fieldOfNat K (n + 1))) (v.1 n)))) = v.1 n
    rw [k_mul_neg, k_neg_neg, ← K.mul_assoc, K.mul_inv _ hnz, K.one_mul]
  · let u : (diracMod K).Carrier :=
      ⟨fun n => diracSolveFrom K p v.1 (N - n) n,
       ⟨N, fun n hn => by
        dsimp only
        have hsub : N - n = 0 := Nat.sub_eq_zero_of_le hn
        rw [hsub]
        rfl⟩⟩
    refine ⟨u, Subtype.ext (funext fun n => ?_)⟩
    change K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u.1 (n + 1))))
        (K.neg (K.mul p (u.1 n))) = v.1 n
    by_cases hn : N ≤ n
    · have h1 : N - n = 0 := Nat.sub_eq_zero_of_le hn
      have h2 : N - (n + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp only [u, h1, h2, diracSolveFrom]
      rw [k_mul_zero, k_neg_zero, k_mul_zero, k_neg_zero, K.zero_add, hN n hn]
    · have hsub : N - n = (N - (n + 1)) + 1 := by omega
      change K.add (K.neg (K.mul (fieldOfNat K (n + 1))
          (diracSolveFrom K p v.1 (N - (n + 1)) (n + 1))))
          (K.neg (K.mul p (diracSolveFrom K p v.1 (N - n) n))) = v.1 n
      rw [hsub, diracSolveFrom, ← K.mul_assoc, K.mul_inv p hp, K.one_mul]
      rw [k_neg_add_distrib, k_neg_neg, k_neg_neg, ← K.add_assoc, k_neg_add, K.zero_add]

lemma dirac_not_HNeg1ZeroAt_zero : ¬ HNeg1ZeroAt (diracMod K) K.zero := by
  intro h
  have hact : actXSub (diracMod K) K.zero (diracGen K) = (diracMod K).zero := by
    refine Subtype.ext (funext fun n => ?_)
    change K.add (K.neg (K.mul (fieldOfNat K (n + 1)) ((diracGen K).1 (n + 1))))
        (K.neg (K.mul K.zero ((diracGen K).1 n))) = K.zero
    simp [diracGen, k_mul_zero, k_zero_mul, k_neg_zero, K.zero_add]
  exact diracGen_ne_zero K (h (diracGen K) hact)

lemma dirac_HNeg1ZeroAt_ne {p : K.Carrier} (hp : p ≠ K.zero) :
    HNeg1ZeroAt (diracMod K) p := by
  intro u hu
  rcases u.2 with ⟨N, hN⟩
  have hzero : ∀ k n : Nat, N ≤ n + k → u.1 n = K.zero := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact hN n hn
    | succ k ih =>
      intro n hn
      have hu1 : u.1 (n + 1) = K.zero := ih (n + 1) (by omega)
      have hn_eq := congrArg (fun f => f.1 n) hu
      change K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u.1 (n + 1))))
          (K.neg (K.mul p (u.1 n))) = K.zero at hn_eq
      rw [hu1, k_mul_zero, k_neg_zero, K.zero_add] at hn_eq
      have hp0 : K.mul p (u.1 n) = K.zero := by
        have h := congrArg K.neg hn_eq
        rwa [k_neg_neg, k_neg_zero] at h
      rcases k_mul_eq_zero K hp0 with h1 | h2
      · exact absurd h1 hp
      · exact h2
  exact Subtype.ext (funext fun n => hzero N n (by omega))

end DiracDelta

/-! ## Section E: Part 3(a) - Holonomic / Finite-Rank Connection Criterion -/

section HolonomicNakayama

variable (K : FieldChar0)

def polyProdFin : ∀ n : Nat, (Fin n → Poly K) → Poly K
  | 0, _ => [K.one]
  | n + 1, f => polyMul K (f 0) (polyProdFin n (fun i => f i.succ))

lemma polyProdFin_nonZero :
    ∀ (n : Nat) (f : Fin n → Poly K), (∀ i, PolyNonZero K (f i)) →
      PolyNonZero K (polyProdFin K n f)
  | 0, _, _ => polyNonZero_one K
  | n + 1, f, hf =>
    polyNonZero_mul K (hf 0) (polyProdFin_nonZero n (fun i => f i.succ) (fun i => hf i.succ))

lemma polyProdFin_dvd :
    ∀ (n : Nat) (f : Fin n → Poly K) (i : Fin n),
      ∃ t : Poly K, PolyEq K (polyProdFin K n f) (polyMul K (f i) t)
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact ⟨polyProdFin K n (fun j => f j.succ), polyEq_refl K _⟩
    · intro j
      rcases polyProdFin_dvd n (fun k => f k.succ) j with ⟨t, ht⟩
      refine ⟨polyMul K (f 0) t, ?_⟩
      rw [polyEq_iff_polyQ]
      have htq := (polyEq_iff_polyQ K _ _).1 ht
      simp only [polyProdFin, polyQ_mul] at htq ⊢
      rw [htq]
      ring

def ratSumFin : ∀ n : Nat, (Fin n → RatFunPair K) → RatFun K
  | 0, _ => 0
  | n + 1, f => Quotient.mk (fracSetoid K) (f 0) + ratSumFin n (fun j => f j.succ)

lemma ratSumFin_eq_fracSum :
    ∀ (n : Nat) (f : Fin n → RatFunPair K),
      ∃ hnz : PolyNonZero K (fracSum K n (fun i => (f i).1)).2,
        ratSumFin K n f = Quotient.mk (fracSetoid K) ⟨fracSum K n (fun i => (f i).1), hnz⟩
  | 0, _ => ⟨polyNonZero_one K, rfl⟩
  | n + 1, f => by
    rcases ratSumFin_eq_fracSum n (fun j => f j.succ) with ⟨hnz, ih⟩
    refine ⟨polyNonZero_mul K (f 0).2 hnz, ?_⟩
    rw [ratSumFin, ih]
    rfl

def mkPowPair (D : Poly K) (hD : PolyNonZero K D) (a : Poly K) (m : Nat) : RatFunPair K :=
  ⟨(a, polyPow K D m), polyNonZero_pow K hD m⟩

lemma rat_mkPow_add (D : Poly K) (hD : PolyNonZero K D) (a b : Poly K) (m n : Nat) :
    Quotient.mk (fracSetoid K) (mkPowPair K D hD a m) +
        Quotient.mk (fracSetoid K) (mkPowPair K D hD b n) =
      Quotient.mk (fracSetoid K)
        (mkPowPair K D hD (polyAdd K (polyMul K a (polyPow K D n)) (polyMul K b (polyPow K D m)))
          (m + n)) := by
  apply rat_sound_polyQ
  have hpow := (polyEq_iff_polyQ K _ _).1 (polyPow_add K D m n)
  simp only [rfpAdd, mkPowPair, fracAdd, polyQ_add, polyQ_mul] at hpow ⊢
  rw [hpow]

lemma rat_mkPow_neg (D : Poly K) (hD : PolyNonZero K D) (a : Poly K) (m : Nat) :
    -Quotient.mk (fracSetoid K) (mkPowPair K D hD a m) =
      Quotient.mk (fracSetoid K) (mkPowPair K D hD (polyNeg K a) m) :=
  rfl

lemma rat_mkPow_smul (D : Poly K) (hD : PolyNonZero K D) (c : K.Carrier) (a : Poly K) (m : Nat) :
    ratSmul K c (Quotient.mk (fracSetoid K) (mkPowPair K D hD a m)) =
      Quotient.mk (fracSetoid K) (mkPowPair K D hD (polyScale K c a) m) :=
  rfl

lemma rat_mkPow_mulX (D : Poly K) (hD : PolyNonZero K D) (a : Poly K) (m : Nat) :
    ratMulX K (Quotient.mk (fracSetoid K) (mkPowPair K D hD a m)) =
      Quotient.mk (fracSetoid K) (mkPowPair K D hD (K.zero :: a) m) :=
  rfl

lemma rat_mkPow_deriv (D : Poly K) (hD : PolyNonZero K D) (a : Poly K) (m : Nat) :
    ratDeriv K (Quotient.mk (fracSetoid K) (mkPowPair K D hD a m)) =
      Quotient.mk (fracSetoid K)
        (mkPowPair K D hD
          (polyAdd K (polyMul K (polyDeriv K a) (polyPow K D m))
            (polyNeg K (polyMul K a (polyDeriv K (polyPow K D m)))))
          (m + m)) := by
  apply rat_sound_polyQ
  have hpow := (polyEq_iff_polyQ K _ _).1 (polyPow_add K D m m)
  simp only [rfpDeriv, mkPowPair, fracDeriv, polyQ_add, polyQ_neg, polyQ_mul] at hpow ⊢
  rw [hpow]

lemma rat_mkPow_mul (D : Poly K) (hD : PolyNonZero K D) (a b : Poly K) (m n : Nat) :
    Quotient.mk (fracSetoid K) (mkPowPair K D hD a m) *
        Quotient.mk (fracSetoid K) (mkPowPair K D hD b n) =
      Quotient.mk (fracSetoid K) (mkPowPair K D hD (polyMul K a b) (m + n)) := by
  apply rat_sound_polyQ
  have hpow := (polyEq_iff_polyQ K _ _).1 (polyPow_add K D m n)
  simp only [rfpMul, mkPowPair, fracMul, polyQ_mul] at hpow ⊢
  rw [hpow]

lemma ratSumFin_mkPow (D : Poly K) (hD : PolyNonZero K D) :
    ∀ (n : Nat) (f : Fin n → RatFunPair K),
      (∀ i, ∃ (a : Poly K) (m : Nat),
        Quotient.mk (fracSetoid K) (f i) = Quotient.mk (fracSetoid K) (mkPowPair K D hD a m)) →
      ∃ (A : Poly K) (M : Nat),
        ratSumFin K n f = Quotient.mk (fracSetoid K) (mkPowPair K D hD A M)
  | 0, _, _ => ⟨[], 0, rfl⟩
  | n + 1, f, hf => by
    rcases hf 0 with ⟨a, m, ha⟩
    rcases ratSumFin_mkPow D hD n (fun j => f j.succ) (fun j => hf j.succ) with ⟨B, N, hB⟩
    rw [ratSumFin, ha, hB, rat_mkPow_add]
    exact ⟨_, _, rfl⟩

lemma holonomic_criterion (M : WeylMod K) (d : Nat)
    (hfg : IsFinitelyGenerated M) (hconn : HasRatFunConnection M d) :
    d = 0 ∧ ∀ v : M.Carrier, v = M.zero := by
  by_cases hd : d = 0
  · refine ⟨hd, fun v => hconn.coord_inj v M.zero fun i => ?_⟩
    exact absurd (hd ▸ i).isLt (Nat.not_lt_zero _)
  · exfalso
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rcases hfg with ⟨r, g, hg⟩
    let D1 : Poly K :=
      polyProdFin K r (fun k => polyProdFin K d (fun i => (hconn.coord (g k) i).1.2))
    let D2 : Poly K :=
      polyProdFin K d (fun i => polyProdFin K d (fun j => (hconn.conn i j).1.2))
    let D : Poly K := polyMul K D1 D2
    have hD1_nz : PolyNonZero K D1 :=
      polyProdFin_nonZero K r _ fun k =>
        polyProdFin_nonZero K d _ fun i => (hconn.coord (g k) i).2
    have hD2_nz : PolyNonZero K D2 :=
      polyProdFin_nonZero K d _ fun i =>
        polyProdFin_nonZero K d _ fun j => (hconn.conn i j).2
    have hD_nz : PolyNonZero K D := polyNonZero_mul K hD1_nz hD2_nz
    have hdvd_gen : ∀ (k : Fin r) (i : Fin d),
        ∃ t : Poly K, PolyEq K D (polyMul K (hconn.coord (g k) i).1.2 t) := by
      intro k i
      rcases polyProdFin_dvd K r
          (fun k' => polyProdFin K d (fun i' => (hconn.coord (g k') i').1.2)) k with ⟨t1, ht1⟩
      rcases polyProdFin_dvd K d (fun i' => (hconn.coord (g k) i').1.2) i with ⟨t2, ht2⟩
      refine ⟨polyMul K (polyMul K t2 t1) D2, ?_⟩
      rw [polyEq_iff_polyQ]
      have ht1q := (polyEq_iff_polyQ K _ _).1 ht1
      have ht2q := (polyEq_iff_polyQ K _ _).1 ht2
      simp only [D, D1, polyQ_mul] at ht1q ht2q ⊢
      rw [ht1q, ht2q]
      ring
    have hdvd_conn : ∀ (i j : Fin d),
        ∃ t : Poly K, PolyEq K D (polyMul K (hconn.conn i j).1.2 t) := by
      intro i j
      rcases polyProdFin_dvd K d
          (fun i' => polyProdFin K d (fun j' => (hconn.conn i' j').1.2)) i with ⟨t1, ht1⟩
      rcases polyProdFin_dvd K d (fun j' => (hconn.conn i j').1.2) j with ⟨t2, ht2⟩
      refine ⟨polyMul K D1 (polyMul K t2 t1), ?_⟩
      rw [polyEq_iff_polyQ]
      have ht1q := (polyEq_iff_polyQ K _ _).1 ht1
      have ht2q := (polyEq_iff_polyQ K _ _).1 ht2
      simp only [D, D2, polyQ_mul] at ht1q ht2q ⊢
      rw [ht1q, ht2q]
      ring
    have hpow1 : PolyEq K (polyPow K D 1) D :=
      polyEq_trans K (polyMul_comm K D [K.one]) (polyMul_one_left K D)
    let InLoc : M.Carrier → Prop := fun v =>
      ∀ i : Fin d, ∃ (a : Poly K) (m : Nat),
        Quotient.mk (fracSetoid K) (hconn.coord v i) =
          Quotient.mk (fracSetoid K) (mkPowPair K D hD_nz a m)
    have hInLoc : ∀ v : M.Carrier, InWeylSubmod M (fun x => ∃ k : Fin r, g k = x) v → InLoc v := by
      intro v hv
      induction hv with
      | gen h =>
        rcases h with ⟨k, rfl⟩
        intro i
        rcases hdvd_gen k i with ⟨t, ht⟩
        refine ⟨polyMul K (hconn.coord (g k) i).1.1 t, 1, ?_⟩
        apply rat_sound_polyQ
        have htq := (polyEq_iff_polyQ K _ _).1 ht
        have hp1q := (polyEq_iff_polyQ K _ _).1 hpow1
        simp only [mkPowPair, polyQ_mul] at htq hp1q ⊢
        rw [hp1q, htq]
        ring
      | zero =>
        intro i
        refine ⟨[], 0, Quotient.sound (hconn.coord_zero i)⟩
      | @add u w _ _ ihu ihw =>
        intro i
        rcases ihu i with ⟨a, m, hu⟩
        rcases ihw i with ⟨b, n, hw⟩
        have hadd_eq : Quotient.mk (fracSetoid K) (hconn.coord (M.add u w) i) =
            Quotient.mk (fracSetoid K) (hconn.coord u i) +
              Quotient.mk (fracSetoid K) (hconn.coord w i) :=
          Quotient.sound (hconn.coord_add u w i)
        rw [hadd_eq, hu, hw, rat_mkPow_add]
        exact ⟨_, _, rfl⟩
      | @neg u _ ih =>
        intro i
        rcases ih i with ⟨a, m, hu⟩
        have hneg_eq : Quotient.mk (fracSetoid K) (hconn.coord (M.neg u) i) =
            -Quotient.mk (fracSetoid K) (hconn.coord u i) :=
          Quotient.sound (hconn.coord_neg u i)
        rw [hneg_eq, hu, rat_mkPow_neg]
        exact ⟨_, _, rfl⟩
      | @smul c u _ ih =>
        intro i
        rcases ih i with ⟨a, m, hu⟩
        have hsmul_eq : Quotient.mk (fracSetoid K) (hconn.coord (M.smul c u) i) =
            ratSmul K c (Quotient.mk (fracSetoid K) (hconn.coord u i)) :=
          Quotient.sound (hconn.coord_smul c u i)
        rw [hsmul_eq, hu, rat_mkPow_smul]
        exact ⟨_, _, rfl⟩
      | @actX u _ ih =>
        intro i
        rcases ih i with ⟨a, m, hu⟩
        have hactX_eq : Quotient.mk (fracSetoid K) (hconn.coord (M.actX u) i) =
            ratMulX K (Quotient.mk (fracSetoid K) (hconn.coord u i)) :=
          Quotient.sound (hconn.coord_actX u i)
        rw [hactX_eq, hu, rat_mkPow_mulX]
        exact ⟨_, _, rfl⟩
      | @actD u _ ih =>
        intro i
        rcases ih i with ⟨a, m, hu⟩
        let prodFn : Fin d → RatFunPair K := fun j => rfpMul K (hconn.conn i j) (hconn.coord u j)
        rcases ratSumFin_eq_fracSum K d prodFn with ⟨hsumnz, hsum_eq⟩
        have hactD_eq : Quotient.mk (fracSetoid K) (hconn.coord (M.actD u) i) =
            ratDeriv K (Quotient.mk (fracSetoid K) (hconn.coord u i)) +
              ratSumFin K d prodFn := by
          rw [hsum_eq]
          exact Quotient.sound (hconn.coord_actD u i)
        have hterm : ∀ j : Fin d, ∃ (b : Poly K) (n : Nat),
            Quotient.mk (fracSetoid K) (prodFn j) =
              Quotient.mk (fracSetoid K) (mkPowPair K D hD_nz b n) := by
          intro j
          rcases hdvd_conn i j with ⟨t, ht⟩
          rcases ih j with ⟨aj, mj, huj⟩
          have hconn_eq : Quotient.mk (fracSetoid K) (hconn.conn i j) =
              Quotient.mk (fracSetoid K) (mkPowPair K D hD_nz (polyMul K (hconn.conn i j).1.1 t) 1) := by
            apply rat_sound_polyQ
            have htq := (polyEq_iff_polyQ K _ _).1 ht
            have hp1q := (polyEq_iff_polyQ K _ _).1 hpow1
            simp only [mkPowPair, polyQ_mul] at htq hp1q ⊢
            rw [hp1q, htq]
            ring
          have hprod_eq : Quotient.mk (fracSetoid K) (prodFn j) =
              Quotient.mk (fracSetoid K) (hconn.conn i j) *
                Quotient.mk (fracSetoid K) (hconn.coord u j) := rfl
          rw [hprod_eq, hconn_eq, huj, rat_mkPow_mul]
          exact ⟨_, _, rfl⟩
        rcases ratSumFin_mkPow K D hD_nz d prodFn hterm with ⟨B, N, hsum_pow⟩
        rw [hactD_eq, hu, rat_mkPow_deriv, hsum_pow, rat_mkPow_add]
        exact ⟨_, _, rfl⟩
    rcases polyNonZero_exists_nonroot K hD_nz with ⟨p, hp⟩
    let target : Fin d → RatFunPair K := fun _ => ⟨([K.one], polyXSub K p), polyNonZero_xSub K p⟩
    rcases hconn.coord_surj target with ⟨v, hv⟩
    have hvLoc : InLoc v := hInLoc v (hg v)
    let i0 : Fin d := ⟨0, hdpos⟩
    rcases hvLoc i0 with ⟨a, m, hvm⟩
    have htv : Quotient.mk (fracSetoid K) (target i0) =
        Quotient.mk (fracSetoid K) (mkPowPair K D hD_nz a m) :=
      (Quotient.sound (hv i0)).symm.trans hvm
    have heq : PolyEq K (polyMul K [K.one] (polyPow K D m)) (polyMul K a (polyXSub K p)) :=
      Quotient.exact htv
    have heval := polyEval_congr K heq p
    rw [polyEval_mul K [K.one], polyEval_one, K.one_mul, polyEval_pow,
      polyEval_mul K a, polyEval_xSub_self, k_mul_zero] at heval
    exact kPow_ne_zero K hp m heval

end HolonomicNakayama

/-! ## Section F: Part 2 - Rational Function Module M_rat -/

section RatFunModule

variable (K : FieldChar0)

lemma polyMul_xSub_eq (p : K.Carrier) (n : Poly K) :
    PolyEq K (polyMul K (polyXSub K p) n) (polyAdd K (K.zero :: n) (polyNeg K (polyScale K p n))) := by
  rw [polyEq_iff_polyQ]
  have hxSub : Quotient.mk (polySetoid K) (polyXSub K p) =
      Quotient.mk (polySetoid K) [K.zero, K.one] - Quotient.mk (polySetoid K) [p] := by
    rw [sub_eq_add_neg, ← polyQ_neg, ← polyQ_add, ← polyEq_iff_polyQ]
    intro k
    cases k with
    | zero => simp [polyXSub, polyCoeff_add, polyCoeff_neg, polyCoeff, K.zero_add]
    | succ k =>
      cases k with
      | zero => simp [polyXSub, polyCoeff_add, polyCoeff_neg, polyCoeff, k_neg_zero, k_add_zero]
      | succ k => simp [polyXSub, polyCoeff_add, polyCoeff_neg, polyCoeff, k_neg_zero, k_add_zero]
  simp only [polyQ_mul, polyQ_add, polyQ_neg]
  rw [hxSub, polyQ_cons_zero K n, polyQ_scale]
  ring

def ratMod : WeylMod K where
  Carrier := RatFun K
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := ratSmul K
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  smul_add a u v := Quotient.inductionOn₂ u v fun p q => rat_sound_polyQ K (by
    simp only [rfpSmul, rfpAdd, fracSmul, fracAdd, polyQ_add, polyQ_mul, polyQ_scale]
    ring)
  add_smul a b u := Quotient.inductionOn u fun p => rat_sound_polyQ K (by
    have hadd : Quotient.mk (polySetoid K) [K.add a b] =
        Quotient.mk (polySetoid K) [a] + Quotient.mk (polySetoid K) [b] := by
      rw [← polyQ_add, ← polyEq_iff_polyQ]
      intro n
      cases n <;> simp [polyCoeff_add, polyCoeff, k_add_zero]
    simp only [rfpSmul, rfpAdd, fracSmul, fracAdd, polyQ_add, polyQ_mul, polyQ_scale, hadd]
    ring)
  mul_smul a b u := Quotient.inductionOn u fun p => rat_sound_polyQ K (by
    have hmul : Quotient.mk (polySetoid K) [K.mul a b] =
        Quotient.mk (polySetoid K) [a] * Quotient.mk (polySetoid K) [b] := by
      rw [← polyQ_mul, ← polyEq_iff_polyQ]
      intro n
      cases n with
      | zero => simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_add_zero]
      | succ n =>
        cases n <;> simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, k_mul_zero, K.zero_add]
    simp only [rfpSmul, fracSmul, polyQ_mul, polyQ_scale, hmul]
    ring)
  one_smul u := Quotient.inductionOn u fun p => rat_sound_polyQ K (by
    simp only [rfpSmul, fracSmul, polyQ_mul, polyQ_scale, ← polyQ_one]
    ring)
  actX := ratMulX K
  actX_add u v := Quotient.inductionOn₂ u v fun p q => rat_sound_polyQ K (by
    simp only [rfpMulX, rfpAdd, fracMulX, fracAdd, polyQ_add, polyQ_mul]
    rw [polyQ_cons_zero K (polyAdd K (polyMul K p.1.1 q.1.2) (polyMul K q.1.1 p.1.2)),
      polyQ_cons_zero K p.1.1, polyQ_cons_zero K q.1.1]
    simp only [polyQ_add, polyQ_mul]
    ring)
  actX_smul a u := Quotient.inductionOn u fun p => rat_sound_polyQ K (by
    simp only [rfpMulX, rfpSmul, fracMulX, fracSmul, polyQ_mul, polyQ_scale]
    rw [polyQ_cons_zero K (polyScale K a p.1.1), polyQ_cons_zero K p.1.1, polyQ_scale]
    ring)
  actD := ratDeriv K
  actD_add u v := Quotient.inductionOn₂ u v fun p q => rat_sound_polyQ K (by
    have hp := (polyEq_iff_polyQ K _ _).1 (polyDeriv_add K (polyMul K p.1.1 q.1.2) (polyMul K q.1.1 p.1.2))
    have hm1 := (polyEq_iff_polyQ K _ _).1 (polyDeriv_mul K p.1.1 q.1.2)
    have hm2 := (polyEq_iff_polyQ K _ _).1 (polyDeriv_mul K q.1.1 p.1.2)
    have hmd := (polyEq_iff_polyQ K _ _).1 (polyDeriv_mul K p.1.2 q.1.2)
    simp only [rfpDeriv, rfpAdd, fracDeriv, fracAdd, polyQ_add, polyQ_neg, polyQ_mul] at hp hm1 hm2 hmd ⊢
    rw [hp, hm1, hm2, hmd]
    ring)
  actD_smul a u := Quotient.inductionOn u fun p => rat_sound_polyQ K (by
    have hs := (polyEq_iff_polyQ K _ _).1 (polyDeriv_scale K a p.1.1)
    simp only [rfpDeriv, rfpSmul, fracDeriv, fracSmul, polyQ_add, polyQ_neg, polyQ_mul, polyQ_scale] at hs ⊢
    rw [hs]
    ring)
  weyl_comm := ratDeriv_weyl_comm K

lemma ratMod_one_ne_zero : (1 : RatFun K) ≠ (ratMod K).zero := by
  intro h
  have h1 : PolyEq K (polyMul K [K.one] [K.one]) (polyMul K [] [K.one]) := Quotient.exact h
  have h0 := h1 0
  simp [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, K.one_mul, k_add_zero] at h0
  exact K.one_ne_zero h0

lemma ratMod_actXSub_eq (p : K.Carrier) (u : RatFunPair K) :
    actXSub (ratMod K) p (Quotient.mk (fracSetoid K) u) =
      Quotient.mk (fracSetoid K) ⟨(polyMul K (polyXSub K p) u.1.1, u.1.2), u.2⟩ := by
  apply rat_sound_polyQ
  have hm := (polyEq_iff_polyQ K _ _).1 (polyMul_xSub_eq K p u.1.1)
  simp only [rfpAdd, rfpNeg, rfpMulX, rfpSmul, fracAdd, fracNeg, fracMulX, fracSmul,
    polyQ_add, polyQ_neg, polyQ_mul, polyQ_scale] at hm ⊢
  rw [polyQ_cons_zero K u.1.1] at hm ⊢
  rw [hm]
  ring

lemma ratMod_derivedFiberZero (p : K.Carrier) : DerivedFiberZeroAt (ratMod K) p := by
  constructor
  · intro u hu
    refine Quotient.inductionOn u (fun q hq => ?_) hu
    rw [ratMod_actXSub_eq] at hq
    have heq : PolyEq K (polyMul K (polyMul K (polyXSub K p) q.1.1) [K.one])
        (polyMul K [] q.1.2) := Quotient.exact hq
    have hleft : PolyEq K (polyMul K (polyXSub K p) q.1.1) [] := by
      have h0 : PolyEq K (polyMul K (polyMul K (polyXSub K p) q.1.1) [K.one])
          (polyMul K [] [K.one]) := heq
      exact polyMul_cancel_right K (polyNonZero_one K) h0
    rcases polyMul_eq_zero K hleft with hnp | hnq
    · exact absurd (polyNonZero_xSub K p) hnp
    · apply rat_sound
      have hqz := polyEq_zero_of_not_nonZero K hnq
      exact polyEq_trans K (polyMul_congr_left K hqz [K.one])
        (polyEq_symm K (polyMul_eq_zero_of_left K (polyEq_refl K [])))
  · intro v
    refine Quotient.inductionOn v (fun q => ?_)
    let u : RatFunPair K := ⟨(q.1.1, polyMul K (polyXSub K p) q.1.2),
      polyNonZero_mul K (polyNonZero_xSub K p) q.2⟩
    refine ⟨Quotient.mk (fracSetoid K) u, ?_⟩
    rw [ratMod_actXSub_eq]
    apply rat_sound_polyQ
    simp only [u, polyQ_mul]
    ring

lemma ratMod_not_fg : ¬ IsFinitelyGenerated (ratMod K) := by
  intro hfg
  let out : (ratMod K).Carrier → RatFunPair K := fun x => Quotient.out (show RatFun K from x)
  have out_mk : ∀ x : (ratMod K).Carrier,
      Quotient.mk (fracSetoid K) (out x) = (show RatFun K from x) :=
    fun x => Quotient.out_eq (show RatFun K from x)
  let hconn : HasRatFunConnection (ratMod K) 1 :=
    { coord := fun u _ => out u
      conn := fun _ _ => rfpZero K
      coord_inj := fun u v h => by
        have hq : Quotient.mk (fracSetoid K) (out u) =
            Quotient.mk (fracSetoid K) (out v) := Quotient.sound (h 0)
        rw [out_mk u, out_mk v] at hq
        exact hq
      coord_surj := fun f => by
        refine ⟨Quotient.mk (fracSetoid K) (f 0), fun i => ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact Quotient.exact (out_mk (Quotient.mk (fracSetoid K) (f 0)))
      coord_zero := fun _ => Quotient.exact (out_mk ((ratMod K).zero))
      coord_add := fun u w _ => by
        have hq : Quotient.mk (fracSetoid K) (out ((ratMod K).add u w)) =
            Quotient.mk (fracSetoid K) (rfpAdd K (out u) (out w)) := by
          rw [out_mk ((ratMod K).add u w)]
          change ratAdd K (show RatFun K from u) (show RatFun K from w) =
            ratAdd K (Quotient.mk (fracSetoid K) (out u)) (Quotient.mk (fracSetoid K) (out w))
          rw [out_mk u, out_mk w]
        exact Quotient.exact hq
      coord_neg := fun u _ => by
        have hq : Quotient.mk (fracSetoid K) (out ((ratMod K).neg u)) =
            Quotient.mk (fracSetoid K) (rfpNeg K (out u)) := by
          rw [out_mk ((ratMod K).neg u)]
          change ratNeg K (show RatFun K from u) =
            ratNeg K (Quotient.mk (fracSetoid K) (out u))
          rw [out_mk u]
        exact Quotient.exact hq
      coord_smul := fun a u _ => by
        have hq : Quotient.mk (fracSetoid K) (out ((ratMod K).smul a u)) =
            Quotient.mk (fracSetoid K) (rfpSmul K a (out u)) := by
          rw [out_mk ((ratMod K).smul a u)]
          change ratSmul K a (show RatFun K from u) =
            ratSmul K a (Quotient.mk (fracSetoid K) (out u))
          rw [out_mk u]
        exact Quotient.exact hq
      coord_actX := fun u _ => by
        have hq : Quotient.mk (fracSetoid K) (out ((ratMod K).actX u)) =
            Quotient.mk (fracSetoid K) (rfpMulX K (out u)) := by
          rw [out_mk ((ratMod K).actX u)]
          change ratMulX K (show RatFun K from u) =
            ratMulX K (Quotient.mk (fracSetoid K) (out u))
          rw [out_mk u]
        exact Quotient.exact hq
      coord_actD := fun u _ => by
        let rhs : RatFunPair K :=
          ⟨fracAdd K (fracDeriv K (out u).1)
             (fracSum K 1 (fun _ => fracMul K (rfpZero K).1 (out u).1)),
           polyNonZero_mul K (polyNonZero_mul K (out u).2 (out u).2)
             (polyNonZero_mul K (polyNonZero_mul K (polyNonZero_one K) (out u).2)
               (polyNonZero_one K))⟩
        have hq : Quotient.mk (fracSetoid K) (out ((ratMod K).actD u)) =
            Quotient.mk (fracSetoid K) rhs := by
          rw [out_mk ((ratMod K).actD u)]
          change ratDeriv K (show RatFun K from u) = Quotient.mk (fracSetoid K) rhs
          rw [← out_mk u]
          apply rat_sound_polyQ
          simp only [rhs, rfpDeriv, fracDeriv, fracAdd, fracSum, fracMul, fracZero, rfpZero,
            polyQ_add, polyQ_neg, polyQ_mul, ← polyQ_zero, ← polyQ_one]
          ring
        exact Quotient.exact hq }
  have h0 := (holonomic_criterion K (ratMod K) 1 hfg hconn).1
  omega

end RatFunModule

/-! ## Section G: Parts 3(b), 3(c), 4, 5 -/

section RemainingParts

lemma split_poly_detection (K : FieldChar0) (M : WeylMod K) (ps : List K.Carrier) (v : M.Carrier)
    (hv : v ≠ M.zero) (hact : actSplitPoly M ps v = M.zero) :
    ∃ p : K.Carrier, p ∈ ps ∧ ¬ HNeg1ZeroAt M p := by
  induction ps with
  | nil =>
    simp only [actSplitPoly] at hact
    exact absurd hact hv
  | cons p ps ih =>
    simp only [actSplitPoly] at hact
    by_cases hw : actSplitPoly M ps v = M.zero
    · rcases ih hw with ⟨q, hqmem, hq⟩
      exact ⟨q, List.mem_cons_of_mem p hqmem, hq⟩
    · exact ⟨p, List.mem_cons_self, fun h => hw (h _ hact)⟩

lemma smooth_point_h0_detection (K : FieldChar0) (D : Poly K) (d : Nat) (p : K.Carrier)
    (hd : 0 < d) (hp : polyEval K D p ≠ K.zero) :
    ∃ target : LocFreeElem K d,
      ∀ u : LocFreeElem K d, ¬ LocFreeEq K D (locFreeMulXSub K p u) target := by
  refine ⟨fun _ => ([K.one], 0), fun u hu => ?_⟩
  have h0 := hu ⟨0, hd⟩
  simp only [locFreeMulXSub, polyPow] at h0
  have heval := polyEval_congr K h0 p
  rw [polyEval_mul, polyEval_mul, polyEval_xSub_self, k_zero_mul, k_zero_mul,
    polyEval_mul, polyEval_one, K.one_mul, polyEval_pow] at heval
  exact kPow_ne_zero K hp (u ⟨0, hd⟩).2 heval.symm

lemma graded_nakayama (K : FieldChar0) (M : WeylMod K) (F : ExhaustiveFilt M) :
    (∀ v : M.Carrier, v = M.zero) ↔ AssocGradedZero F := by
  constructor
  · intro hz
    refine ⟨fun v _ => hz v, fun k v hmem => ?_⟩
    rw [hz v]
    clear hmem
    induction k with
    | zero => exact F.zero_mem
    | succ k ih => exact F.mono k M.zero ih
  · rintro ⟨h0, hstep⟩ v
    have hdown : ∀ k : Nat, ∀ w : M.Carrier, F.mem k w → F.mem 0 w := by
      intro k
      induction k with
      | zero => intro w hw; exact hw
      | succ k ih => intro w hw; exact ih w (hstep k w hw)
    rcases F.exhaustive v with ⟨k, hk⟩
    exact h0 v (hdown k v hk)

def ratFieldChar0 : FieldChar0 where
  Carrier := ℚ
  decEq := inferInstance
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  inv := Inv.inv
  one_ne_zero := one_ne_zero
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := left_distrib
  mul_inv := Rat.mul_inv_cancel
  inv_zero := Rat.inv_zero
  nat_ne_zero n hn := by
    have hrec : ∀ m : Nat, Nat.rec (0 : ℚ) (fun _ acc => acc + 1) m = (m : ℚ) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [ih]
    rw [hrec n]
    exact Nat.cast_ne_zero.mpr hn

end RemainingParts

end OMA.P_mo_324688

theorem OMA.solution : type_of% @OMA.S_mo_324688.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro K
    exact ⟨OMA.P_mo_324688.diracMod K,
      ⟨OMA.P_mo_324688.diracGen K, OMA.P_mo_324688.diracGen_ne_zero K⟩,
      OMA.P_mo_324688.dirac_isFinitelyGenerated K,
      OMA.P_mo_324688.dirac_H0ZeroAt K,
      OMA.P_mo_324688.dirac_not_HNeg1ZeroAt_zero K,
      fun p hp => ⟨OMA.P_mo_324688.dirac_HNeg1ZeroAt_ne K hp, OMA.P_mo_324688.dirac_H0ZeroAt K p⟩⟩
  · intro K
    exact ⟨OMA.P_mo_324688.ratMod K,
      ⟨(1 : OMA.P_mo_324688.RatFun K), OMA.P_mo_324688.ratMod_one_ne_zero K⟩,
      OMA.P_mo_324688.ratMod_derivedFiberZero K,
      OMA.P_mo_324688.ratMod_not_fg K⟩
  · exact OMA.P_mo_324688.holonomic_criterion
  · exact OMA.P_mo_324688.split_poly_detection
  · exact OMA.P_mo_324688.smooth_point_h0_detection
  · exact OMA.P_mo_324688.graded_nakayama
  · exact ⟨OMA.P_mo_324688.ratFieldChar0⟩

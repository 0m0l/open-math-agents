import OMAStatements.S_mo_331236

namespace OMA.P_mo_331236

open OMA.S_mo_331236

/-! ## Section 1: Basic Algebra Helpers for FieldData, KMod, and signN -/

section AlgHelpers

variable {k : FieldData}

theorem f_add_zero (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

theorem f_add_right_neg (a : k.Carrier) : k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

theorem f_add_left_cancel {a b c : k.Carrier} (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

theorem f_neg_eq_of_add_eq_zero {a b : k.Carrier} (h : k.add a b = k.zero) : k.neg a = b := by
  apply f_add_left_cancel (a := a)
  rw [f_add_right_neg, h]

theorem f_neg_zero : k.neg k.zero = k.zero :=
  f_neg_eq_of_add_eq_zero (k.zero_add k.zero)

theorem f_neg_neg (a : k.Carrier) : k.neg (k.neg a) = a :=
  f_neg_eq_of_add_eq_zero (k.add_left_neg a)

theorem f_neg_add (a b : k.Carrier) : k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  apply f_neg_eq_of_add_eq_zero
  rw [k.add_assoc, ← k.add_assoc b (k.neg a) (k.neg b), k.add_comm b (k.neg a),
      k.add_assoc (k.neg a) b (k.neg b), f_add_right_neg, f_add_zero, f_add_right_neg]

theorem f_mul_one (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

theorem f_right_distrib (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

theorem f_mul_zero (a : k.Carrier) : k.mul a k.zero = k.zero := by
  apply f_add_left_cancel (a := k.mul a k.zero)
  rw [← k.left_distrib, k.zero_add, f_add_zero]

theorem f_zero_mul (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, f_mul_zero]

theorem f_mul_neg (a b : k.Carrier) : k.mul a (k.neg b) = k.neg (k.mul a b) := by
  symm
  apply f_neg_eq_of_add_eq_zero
  rw [← k.left_distrib, f_add_right_neg, f_mul_zero]

theorem f_neg_mul (a b : k.Carrier) : k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, f_mul_neg, k.mul_comm]

theorem m_add_zero (M : KMod k) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem m_add_right_neg (M : KMod k) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem m_add_left_cancel (M : KMod k) {x y z : M.Carrier} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

theorem m_neg_eq_of_add_eq_zero (M : KMod k) {x y : M.Carrier} (h : M.add x y = M.zero) :
    M.neg x = y := by
  apply m_add_left_cancel M (x := x)
  rw [m_add_right_neg, h]

theorem m_neg_zero (M : KMod k) : M.neg M.zero = M.zero :=
  m_neg_eq_of_add_eq_zero M (M.zero_add M.zero)

theorem m_neg_neg (M : KMod k) (x : M.Carrier) : M.neg (M.neg x) = x :=
  m_neg_eq_of_add_eq_zero M (M.add_left_neg x)

theorem m_neg_add (M : KMod k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply m_neg_eq_of_add_eq_zero M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
      M.add_assoc (M.neg x) y (M.neg y), m_add_right_neg, m_add_zero, m_add_right_neg]

theorem m_smul_zero (M : KMod k) (c : k.Carrier) : M.smul c M.zero = M.zero := by
  apply m_add_left_cancel M (x := M.smul c M.zero)
  rw [← M.smul_add, M.zero_add, m_add_zero]

theorem m_zero_smul (M : KMod k) (x : M.Carrier) : M.smul k.zero x = M.zero := by
  apply m_add_left_cancel M (x := M.smul k.zero x)
  rw [← M.add_smul, k.zero_add, m_add_zero]

theorem m_smul_neg (M : KMod k) (c : k.Carrier) (x : M.Carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, m_add_right_neg, m_smul_zero]

theorem m_neg_smul (M : KMod k) (c : k.Carrier) (x : M.Carrier) :
    M.smul (k.neg c) x = M.neg (M.smul c x) := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  rw [← M.add_smul, f_add_right_neg, m_zero_smul]

theorem nat_mod2_cases (m : Nat) : m % 2 = 0 ∨ m % 2 = 1 := by
  match h : m % 2 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 =>
    have hlt : m % 2 < 2 := Nat.mod_lt m (Nat.zero_lt_two)
    rw [h] at hlt
    exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

theorem signN_zero (M : KMod k) (x : M.Carrier) : signN M 0 x = x := rfl

theorem signN_succ (M : KMod k) (m : Nat) (x : M.Carrier) :
    signN M (m + 1) x = M.neg (signN M m x) := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · have hs : (m + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
    simp [h0, hs]
  · have hs : (m + 1) % 2 = 0 := by rw [Nat.add_mod, h1]
    simp [h1, hs, m_neg_neg]

theorem signN_add (M : KMod k) (m : Nat) (x y : M.Carrier) :
    signN M m (M.add x y) = M.add (signN M m x) (signN M m y) := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · simp [h0]
  · simp [h1, m_neg_add]

theorem signN_smul (M : KMod k) (m : Nat) (c : k.Carrier) (x : M.Carrier) :
    signN M m (M.smul c x) = M.smul c (signN M m x) := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · simp [h0]
  · simp [h1, m_smul_neg]

theorem signN_neg (M : KMod k) (m : Nat) (x : M.Carrier) :
    signN M m (M.neg x) = M.neg (signN M m x) := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · simp [h0]
  · simp [h1]

theorem signN_zero_vec (M : KMod k) (m : Nat) : signN M m M.zero = M.zero := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · simp [h0]
  · simp [h1, m_neg_zero]

theorem signN_add_nat (M : KMod k) (p q : Nat) (x : M.Carrier) :
    signN M (p + q) x = signN M p (signN M q x) := by
  induction q with
  | zero => rw [Nat.add_zero, signN_zero]
  | succ q ih =>
    rw [← Nat.add_assoc, signN_succ, signN_succ, signN_neg, ih]

theorem signN_congr_nat (M : KMod k) {m₁ m₂ : Nat} (h : m₁ = m₂) (x : M.Carrier) :
    signN M m₁ x = signN M m₂ x := by
  rw [h]

theorem signN_signN (M : KMod k) (m : Nat) (x : M.Carrier) :
    signN M m (signN M m x) = x := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · simp [h0]
  · simp [h1, m_neg_neg]

theorem dga_mul_zero_left {R : DGA k} {p q : Nat} (y : (R.mod q).Carrier) :
    R.mul (R.mod p).zero y = (R.mod (p + q)).zero := by
  apply m_add_left_cancel (R.mod (p + q)) (x := R.mul (R.mod p).zero y)
  rw [← R.mul_add_left, (R.mod p).zero_add, m_add_zero]

theorem dga_mul_zero_right {R : DGA k} {p q : Nat} (x : (R.mod p).Carrier) :
    R.mul x (R.mod q).zero = (R.mod (p + q)).zero := by
  apply m_add_left_cancel (R.mod (p + q)) (x := R.mul x (R.mod q).zero)
  rw [← R.mul_add_right, (R.mod q).zero_add, m_add_zero]

theorem dga_mul_neg_left {R : DGA k} {p q : Nat} (x : (R.mod p).Carrier) (y : (R.mod q).Carrier) :
    R.mul ((R.mod p).neg x) y = (R.mod (p + q)).neg (R.mul x y) := by
  symm
  apply m_neg_eq_of_add_eq_zero (R.mod (p + q))
  rw [← R.mul_add_left, m_add_right_neg, dga_mul_zero_left]

theorem dga_mul_neg_right {R : DGA k} {p q : Nat} (x : (R.mod p).Carrier) (y : (R.mod q).Carrier) :
    R.mul x ((R.mod q).neg y) = (R.mod (p + q)).neg (R.mul x y) := by
  symm
  apply m_neg_eq_of_add_eq_zero (R.mod (p + q))
  rw [← R.mul_add_right, m_add_right_neg, dga_mul_zero_right]

theorem dga_d_zero {R : DGA k} (n : Nat) : R.d n (R.mod (n + 1)).zero = (R.mod n).zero := by
  apply m_add_left_cancel (R.mod n) (x := R.d n (R.mod (n + 1)).zero)
  rw [← R.d_add, (R.mod (n + 1)).zero_add, m_add_zero]

theorem dga_d_neg {R : DGA k} (n : Nat) (x : (R.mod (n + 1)).Carrier) :
    R.d n ((R.mod (n + 1)).neg x) = (R.mod n).neg (R.d n x) := by
  symm
  apply m_neg_eq_of_add_eq_zero (R.mod n)
  rw [← R.d_add, m_add_right_neg, dga_d_zero]

theorem dga_hom_map_zero {R S : DGA k} (f : DgaHom R S) (n : Nat) :
    f.toFun n (R.mod n).zero = (S.mod n).zero := by
  apply m_add_left_cancel (S.mod n) (x := f.toFun n (R.mod n).zero)
  rw [← f.map_add, (R.mod n).zero_add, m_add_zero]

theorem dga_hom_map_neg {R S : DGA k} (f : DgaHom R S) (n : Nat) (x : (R.mod n).Carrier) :
    f.toFun n ((R.mod n).neg x) = (S.mod n).neg (f.toFun n x) := by
  symm
  apply m_neg_eq_of_add_eq_zero (S.mod n)
  rw [← f.map_add, m_add_right_neg, dga_hom_map_zero]

theorem shiftN_rfl {C : Nat → Type} {n : Nat} (x : C n) :
    shiftN (C := C) rfl x = x := rfl

theorem shiftN_trans {C : Nat → Type} {a b c : Nat} (h₁ : a = b) (h₂ : b = c) (x : C a) :
    shiftN (C := C) h₂ (shiftN (C := C) h₁ x) = shiftN (C := C) (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

theorem shiftN_add {R : DGA k} {m n : Nat} (h : m = n) (x y : (R.mod m).Carrier) :
    shiftN (C := fun i => (R.mod i).Carrier) h ((R.mod m).add x y) =
      (R.mod n).add (shiftN (C := fun i => (R.mod i).Carrier) h x)
        (shiftN (C := fun i => (R.mod i).Carrier) h y) := by
  cases h; rfl

theorem shiftN_neg {R : DGA k} {m n : Nat} (h : m = n) (x : (R.mod m).Carrier) :
    shiftN (C := fun i => (R.mod i).Carrier) h ((R.mod m).neg x) =
      (R.mod n).neg (shiftN (C := fun i => (R.mod i).Carrier) h x) := by
  cases h; rfl

theorem shiftN_smul {R : DGA k} {m n : Nat} (h : m = n) (c : k.Carrier) (x : (R.mod m).Carrier) :
    shiftN (C := fun i => (R.mod i).Carrier) h ((R.mod m).smul c x) =
      (R.mod n).smul c (shiftN (C := fun i => (R.mod i).Carrier) h x) := by
  cases h; rfl

theorem dga_hom_map_shiftN {R S : DGA k} (f : DgaHom R S) {m n : Nat} (h : m = n)
    (x : (R.mod m).Carrier) :
    f.toFun n (shiftN (C := fun i => (R.mod i).Carrier) h x) =
      shiftN (C := fun i => (S.mod i).Carrier) h (f.toFun m x) := by
  cases h; rfl

end AlgHelpers

/-! ## Section 2: Constructive Free Vector Space FreeVec k α -/

section FreeVecSection

variable {k : FieldData}

def evalList (k : FieldData) {α : Type} [DecidableEq α] :
    List (α × k.Carrier) → α → k.Carrier
  | [], _ => k.zero
  | (a, c) :: L, x => if a = x then k.add c (evalList k L x) else evalList k L x

theorem evalList_append {α : Type} [DecidableEq α]
    (L₁ L₂ : List (α × k.Carrier)) (x : α) :
    evalList k (L₁ ++ L₂) x = k.add (evalList k L₁ x) (evalList k L₂ x) := by
  induction L₁ with
  | nil => simp [evalList, k.zero_add]
  | cons p L₁ ih =>
    rcases p with ⟨a, c⟩
    simp only [List.cons_append, evalList]
    split
    · rw [ih, k.add_assoc]
    · exact ih

theorem evalList_map_neg {α : Type} [DecidableEq α]
    (L : List (α × k.Carrier)) (x : α) :
    evalList k (L.map (fun p => (p.1, k.neg p.2))) x = k.neg (evalList k L x) := by
  induction L with
  | nil => simp [evalList, f_neg_zero]
  | cons p L ih =>
    rcases p with ⟨a, c⟩
    simp only [List.map_cons, evalList]
    split
    · rw [ih, f_neg_add]
    · exact ih

theorem evalList_map_smul {α : Type} [DecidableEq α]
    (c : k.Carrier) (L : List (α × k.Carrier)) (x : α) :
    evalList k (L.map (fun p => (p.1, k.mul c p.2))) x = k.mul c (evalList k L x) := by
  induction L with
  | nil => simp [evalList, f_mul_zero]
  | cons p L ih =>
    rcases p with ⟨a, d⟩
    simp only [List.map_cons, evalList]
    split
    · rw [ih, k.left_distrib]
    · exact ih

def FreeVecRel (k : FieldData) {α : Type} [DecidableEq α]
    (L₁ L₂ : List (α × k.Carrier)) : Prop :=
  ∀ x, evalList k L₁ x = evalList k L₂ x

abbrev FreeVec (k : FieldData) (α : Type) [DecidableEq α] : Type :=
  Quot (FreeVecRel k (α := α))

namespace FreeVec

def mk {α : Type} [DecidableEq α] (L : List (α × k.Carrier)) : FreeVec k α :=
  Quot.mk _ L

def coeff {α : Type} [DecidableEq α] (u : FreeVec k α) (x : α) : k.Carrier :=
  Quot.lift (fun L => evalList k L x) (fun _ _ h => h x) u

theorem ext {α : Type} [DecidableEq α] {u v : FreeVec k α}
    (h : ∀ x, coeff u x = coeff v x) : u = v := by
  induction u using Quot.ind with
  | _ L₁ =>
    induction v using Quot.ind with
    | _ L₂ =>
      exact Quot.sound h

def zero {α : Type} [DecidableEq α] : FreeVec k α := mk []

def basis {α : Type} [DecidableEq α] (a : α) : FreeVec k α := mk [(a, k.one)]

def add {α : Type} [DecidableEq α] (u v : FreeVec k α) : FreeVec k α :=
  Quot.lift₂ (fun L₁ L₂ => mk (L₁ ++ L₂))
    (fun L₁ L₂ L₃ h => Quot.sound (fun x => by rw [evalList_append, evalList_append, h x]))
    (fun L₁ L₂ L₃ h => Quot.sound (fun x => by rw [evalList_append, evalList_append, h x]))
    u v

def neg {α : Type} [DecidableEq α] (u : FreeVec k α) : FreeVec k α :=
  Quot.lift (fun L => mk (L.map (fun p => (p.1, k.neg p.2))))
    (fun _ _ h => Quot.sound (fun x => by rw [evalList_map_neg, evalList_map_neg, h x]))
    u

def smul {α : Type} [DecidableEq α] (c : k.Carrier) (u : FreeVec k α) : FreeVec k α :=
  Quot.lift (fun L => mk (L.map (fun p => (p.1, k.mul c p.2))))
    (fun _ _ h => Quot.sound (fun x => by rw [evalList_map_smul, evalList_map_smul, h x]))
    u

theorem coeff_zero {α : Type} [DecidableEq α] (x : α) :
    coeff (zero (k := k)) x = k.zero := rfl

theorem coeff_basis {α : Type} [DecidableEq α] (a x : α) :
    coeff (basis (k := k) a) x = if a = x then k.one else k.zero := by
  change evalList k [(a, k.one)] x = _
  simp only [evalList]
  split
  · exact f_add_zero k.one
  · rfl

theorem coeff_add {α : Type} [DecidableEq α] (u v : FreeVec k α) (x : α) :
    coeff (add u v) x = k.add (coeff u x) (coeff v x) := by
  induction u using Quot.ind with
  | _ L₁ =>
    induction v using Quot.ind with
    | _ L₂ =>
      exact evalList_append L₁ L₂ x

theorem coeff_neg {α : Type} [DecidableEq α] (u : FreeVec k α) (x : α) :
    coeff (neg u) x = k.neg (coeff u x) := by
  induction u using Quot.ind with
  | _ L => exact evalList_map_neg L x

theorem coeff_smul {α : Type} [DecidableEq α] (c : k.Carrier) (u : FreeVec k α) (x : α) :
    coeff (smul c u) x = k.mul c (coeff u x) := by
  induction u using Quot.ind with
  | _ L => exact evalList_map_smul c L x

abbrev mod (k : FieldData) (α : Type) [DecidableEq α] : KMod k where
  Carrier := FreeVec k α
  zero := zero
  add := add
  neg := neg
  smul := smul
  add_assoc x y z := ext fun a => by simp only [coeff_add, k.add_assoc]
  add_comm x y := ext fun a => by simp only [coeff_add, k.add_comm]
  zero_add x := ext fun a => by simp only [coeff_add, coeff_zero, k.zero_add]
  add_left_neg x := ext fun a => by simp only [coeff_add, coeff_neg, coeff_zero, k.add_left_neg]
  smul_add c x y := ext fun a => by simp only [coeff_smul, coeff_add, k.left_distrib]
  add_smul c d x := ext fun a => by simp only [coeff_smul, coeff_add, f_right_distrib]
  mul_smul c d x := ext fun a => by simp only [coeff_smul, k.mul_assoc]
  one_smul x := ext fun a => by simp only [coeff_smul, k.one_mul]

theorem add_assoc {α : Type} [DecidableEq α] (x y z : FreeVec k α) :
    add (add x y) z = add x (add y z) := (mod k α).add_assoc x y z
theorem add_comm {α : Type} [DecidableEq α] (x y : FreeVec k α) :
    add x y = add y x := (mod k α).add_comm x y
theorem zero_add {α : Type} [DecidableEq α] (x : FreeVec k α) :
    add zero x = x := (mod k α).zero_add x
theorem add_zero {α : Type} [DecidableEq α] (x : FreeVec k α) :
    add x zero = x := m_add_zero (mod k α) x
theorem add_left_neg {α : Type} [DecidableEq α] (x : FreeVec k α) :
    add (neg x) x = zero := (mod k α).add_left_neg x
theorem add_right_neg {α : Type} [DecidableEq α] (x : FreeVec k α) :
    add x (neg x) = zero := m_add_right_neg (mod k α) x
theorem neg_zero {α : Type} [DecidableEq α] :
    neg (zero (k := k) (α := α)) = zero := m_neg_zero (mod k α)
theorem neg_neg {α : Type} [DecidableEq α] (x : FreeVec k α) :
    neg (neg x) = x := m_neg_neg (mod k α) x
theorem neg_add {α : Type} [DecidableEq α] (x y : FreeVec k α) :
    neg (add x y) = add (neg x) (neg y) := m_neg_add (mod k α) x y
theorem smul_add {α : Type} [DecidableEq α] (c : k.Carrier) (x y : FreeVec k α) :
    smul c (add x y) = add (smul c x) (smul c y) := (mod k α).smul_add c x y
theorem smul_neg {α : Type} [DecidableEq α] (c : k.Carrier) (x : FreeVec k α) :
    smul c (neg x) = neg (smul c x) := m_smul_neg (mod k α) c x
theorem smul_zero {α : Type} [DecidableEq α] (c : k.Carrier) :
    smul c (zero (k := k) (α := α)) = zero := m_smul_zero (mod k α) c
theorem zero_smul {α : Type} [DecidableEq α] (x : FreeVec k α) :
    smul k.zero x = zero := m_zero_smul (mod k α) x
theorem one_smul {α : Type} [DecidableEq α] (x : FreeVec k α) :
    smul k.one x = x := (mod k α).one_smul x

/-- Constructive universal linear extension via key-removal induction. -/
def evalMod {α : Type} (M : KMod k) (f : α → M.Carrier) : List (α × k.Carrier) → M.Carrier
  | [] => M.zero
  | (a, c) :: L => M.add (M.smul c (f a)) (evalMod M f L)

theorem evalMod_append {α : Type} (M : KMod k) (f : α → M.Carrier)
    (L₁ L₂ : List (α × k.Carrier)) :
    evalMod M f (L₁ ++ L₂) = M.add (evalMod M f L₁) (evalMod M f L₂) := by
  induction L₁ with
  | nil => simp [evalMod, M.zero_add]
  | cons p L₁ ih =>
    rcases p with ⟨a, c⟩
    simp only [List.cons_append, evalMod, ih, M.add_assoc]

theorem evalMod_map_neg {α : Type} (M : KMod k) (f : α → M.Carrier)
    (L : List (α × k.Carrier)) :
    evalMod M f (L.map (fun p => (p.1, k.neg p.2))) = M.neg (evalMod M f L) := by
  induction L with
  | nil => simp [evalMod, m_neg_zero]
  | cons p L ih =>
    rcases p with ⟨a, c⟩
    simp only [List.map_cons, evalMod, ih, m_neg_smul, m_neg_add]

theorem evalMod_map_smul {α : Type} (M : KMod k) (f : α → M.Carrier)
    (c : k.Carrier) (L : List (α × k.Carrier)) :
    evalMod M f (L.map (fun p => (p.1, k.mul c p.2))) = M.smul c (evalMod M f L) := by
  induction L with
  | nil => simp [evalMod, m_smul_zero]
  | cons p L ih =>
    rcases p with ⟨a, d⟩
    simp only [List.map_cons, evalMod, ih, M.mul_smul, M.smul_add]

def removeKey {α : Type} [DecidableEq α] (a : α) :
    List (α × k.Carrier) → List (α × k.Carrier)
  | [] => []
  | (b, c) :: L => if b = a then removeKey a L else (b, c) :: removeKey a L

theorem removeKey_length_le {α : Type} [DecidableEq α] (a : α)
    (L : List (α × k.Carrier)) : (removeKey (k := k) a L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons p L ih =>
    rcases p with ⟨b, c⟩
    simp only [removeKey]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem evalList_removeKey {α : Type} [DecidableEq α] (a : α)
    (L : List (α × k.Carrier)) (x : α) :
    evalList k (removeKey a L) x = if a = x then k.zero else evalList k L x := by
  induction L with
  | nil =>
    simp only [removeKey, evalList]
    split <;> rfl
  | cons p L ih =>
    rcases p with ⟨b, c⟩
    simp only [removeKey]
    match (inferInstance : Decidable (b = a)) with
    | isTrue hba =>
      simp only [hba, ↓reduceIte, ih, evalList]
      split <;> rfl
    | isFalse hba =>
      simp only [hba, ↓reduceIte, evalList, ih]
      split
      · rename_i hbx
        have hax : a ≠ x := fun h => hba (hbx.trans h.symm)
        simp [hax]
      · rfl

theorem evalMod_removeKey_split {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier)
    (a : α) (L : List (α × k.Carrier)) :
    evalMod M f L = M.add (M.smul (evalList k L a) (f a)) (evalMod M f (removeKey a L)) := by
  induction L with
  | nil =>
    simp only [evalMod, evalList, removeKey, m_zero_smul, M.zero_add]
  | cons p L ih =>
    rcases p with ⟨b, c⟩
    simp only [evalMod, evalList, removeKey]
    split
    · rename_i hba
      subst hba
      rw [ih, M.add_smul, M.add_assoc]
    · rw [ih]
      simp only [evalMod]
      rw [← M.add_assoc, M.add_comm (M.smul c (f b)) (M.smul (evalList k L a) (f a)), M.add_assoc]

theorem evalMod_eq_zero_of_evalList_eq_zero {α : Type} [DecidableEq α]
    (M : KMod k) (f : α → M.Carrier) :
    ∀ (n : Nat) (L : List (α × k.Carrier)), L.length ≤ n →
      (∀ x, evalList k L x = k.zero) → evalMod M f L = M.zero := by
  intro n
  induction n with
  | zero =>
    intro L hlen _
    cases L with
    | nil => rfl
    | cons _ _ => exact absurd hlen (Nat.not_succ_le_zero _)
  | succ n ih =>
    intro L hlen hzero
    cases L with
    | nil => rfl
    | cons p L' =>
      rcases p with ⟨a, c⟩
      rw [evalMod_removeKey_split M f a ((a, c) :: L')]
      rw [hzero a, m_zero_smul, M.zero_add]
      simp only [removeKey, ↓reduceIte]
      apply ih (removeKey a L')
      · exact Nat.le_trans (removeKey_length_le a L') (Nat.le_of_succ_le_succ hlen)
      · intro x
        have hx : evalList k (removeKey a ((a, c) :: L')) x = k.zero := by
          rw [evalList_removeKey]
          split
          · rfl
          · exact hzero x
        simp only [removeKey, ↓reduceIte] at hx
        exact hx

theorem evalMod_well_defined {α : Type} [DecidableEq α]
    (M : KMod k) (f : α → M.Carrier)
    {L₁ L₂ : List (α × k.Carrier)} (h : FreeVecRel k L₁ L₂) :
    evalMod M f L₁ = evalMod M f L₂ := by
  let Ldiff := L₁ ++ L₂.map (fun p => (p.1, k.neg p.2))
  have hzero : ∀ x, evalList k Ldiff x = k.zero := by
    intro x
    simp only [Ldiff, evalList_append, evalList_map_neg, h x, f_add_right_neg]
  have hmod : evalMod M f Ldiff = M.zero :=
    evalMod_eq_zero_of_evalList_eq_zero M f Ldiff.length Ldiff (Nat.le_refl _) hzero
  simp only [Ldiff, evalMod_append, evalMod_map_neg] at hmod
  have hneg := m_neg_eq_of_add_eq_zero M hmod
  have hneg2 := congrArg M.neg hneg
  rw [m_neg_neg, m_neg_neg] at hneg2
  exact hneg2

def linExt {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier) :
    FreeVec k α → M.Carrier :=
  Quot.lift (evalMod M f) (fun _ _ h => evalMod_well_defined M f h)

theorem linExt_basis {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier) (a : α) :
    linExt M f (basis a) = f a := by
  change M.add (M.smul k.one (f a)) M.zero = f a
  rw [M.one_smul, m_add_zero]

theorem linExt_zero {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier) :
    linExt M f zero = M.zero := rfl

theorem linExt_add {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier)
    (u v : FreeVec k α) :
    linExt M f (add u v) = M.add (linExt M f u) (linExt M f v) := by
  induction u using Quot.ind with
  | _ L₁ =>
    induction v using Quot.ind with
    | _ L₂ =>
      exact evalMod_append M f L₁ L₂

theorem linExt_neg {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier)
    (u : FreeVec k α) :
    linExt M f (neg u) = M.neg (linExt M f u) := by
  induction u using Quot.ind with
  | _ L => exact evalMod_map_neg M f L

theorem linExt_smul {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier)
    (c : k.Carrier) (u : FreeVec k α) :
    linExt M f (smul c u) = M.smul c (linExt M f u) := by
  induction u using Quot.ind with
  | _ L => exact evalMod_map_smul M f c L

theorem linExt_unique {α : Type} [DecidableEq α] (M : KMod k) (f : α → M.Carrier)
    (g : FreeVec k α → M.Carrier)
    (hg_zero : g zero = M.zero)
    (hg_add : ∀ u v, g (add u v) = M.add (g u) (g v))
    (hg_smul : ∀ c u, g (smul c u) = M.smul c (g u))
    (hg_basis : ∀ a, g (basis a) = f a) :
    ∀ u, g u = linExt M f u := by
  refine Quot.ind (fun L => ?_)
  induction L with
  | nil => exact hg_zero
  | cons p L ih =>
    rcases p with ⟨a, c⟩
    have hsplit : Quot.mk (FreeVecRel k) ((a, c) :: L) = add (smul c (basis a)) (Quot.mk (FreeVecRel k) L) := by
      apply ext
      intro x
      change evalList k ((a, c) :: L) x = _
      rw [coeff_add, coeff_smul, coeff_basis]
      simp only [evalList]
      split
      · rw [f_mul_one]; rfl
      · rw [f_mul_zero, k.zero_add]; rfl
    rw [hsplit, hg_add, hg_smul, hg_basis, ih, linExt_add, linExt_smul, linExt_basis]

theorem linExt_congr {α : Type} [DecidableEq α] (M : KMod k) (f₁ f₂ : α → M.Carrier)
    (h : ∀ a, f₁ a = f₂ a) (u : FreeVec k α) :
    linExt M f₁ u = linExt M f₂ u := by
  apply linExt_unique M f₂ (linExt M f₁)
  · rfl
  · exact linExt_add M f₁
  · exact linExt_smul M f₁
  · intro a; rw [linExt_basis, h a]

def bilinExt {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : KMod k) (f : α → β → M.Carrier) (u : FreeVec k α) (v : FreeVec k β) : M.Carrier :=
  linExt M (fun a => linExt M (f a) v) u

theorem bilinExt_basis {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : KMod k) (f : α → β → M.Carrier) (a : α) (b : β) :
    bilinExt M f (basis a) (basis b) = f a b := by
  simp only [bilinExt, linExt_basis]

theorem bilinExt_add_left {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : KMod k) (f : α → β → M.Carrier) (u₁ u₂ : FreeVec k α) (v : FreeVec k β) :
    bilinExt M f (add u₁ u₂) v = M.add (bilinExt M f u₁ v) (bilinExt M f u₂ v) :=
  linExt_add M _ u₁ u₂

theorem bilinExt_smul_left {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : KMod k) (f : α → β → M.Carrier) (c : k.Carrier) (u : FreeVec k α) (v : FreeVec k β) :
    bilinExt M f (smul c u) v = M.smul c (bilinExt M f u v) :=
  linExt_smul M _ c u

theorem bilinExt_add_right {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : KMod k) (f : α → β → M.Carrier) (u : FreeVec k α) (v₁ v₂ : FreeVec k β) :
    bilinExt M f u (add v₁ v₂) = M.add (bilinExt M f u v₁) (bilinExt M f u v₂) := by
  unfold bilinExt
  have h1 : ∀ a, linExt M (f a) (add v₁ v₂) =
      M.add (linExt M (f a) v₁) (linExt M (f a) v₂) := fun a => linExt_add M (f a) v₁ v₂
  rw [linExt_congr M _ _ h1 u]
  symm
  apply linExt_unique M _ (fun x => M.add (linExt M (fun a => linExt M (f a) v₁) x)
      (linExt M (fun a => linExt M (f a) v₂) x))
  · rw [linExt_zero, linExt_zero, M.zero_add]
  · intro x y
    rw [linExt_add, linExt_add]
    rw [M.add_assoc, ← M.add_assoc (linExt M (fun a => linExt M (f a) v₁) y),
        M.add_comm (linExt M (fun a => linExt M (f a) v₁) y),
        M.add_assoc (linExt M (fun a => linExt M (f a) v₂) x), ← M.add_assoc]
  · intro c x
    rw [linExt_smul, linExt_smul, M.smul_add]
  · intro a
    rw [linExt_basis, linExt_basis]

theorem bilinExt_smul_right {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : KMod k) (f : α → β → M.Carrier) (c : k.Carrier) (u : FreeVec k α) (v : FreeVec k β) :
    bilinExt M f u (smul c v) = M.smul c (bilinExt M f u v) := by
  unfold bilinExt
  have h1 : ∀ a, linExt M (f a) (smul c v) = M.smul c (linExt M (f a) v) :=
    fun a => linExt_smul M (f a) c v
  rw [linExt_congr M _ _ h1 u]
  symm
  apply linExt_unique M _ (fun x => M.smul c (linExt M (fun a => linExt M (f a) v) x))
  · rw [linExt_zero, m_smul_zero]
  · intro x y; rw [linExt_add, M.smul_add]
  · intro d x; rw [linExt_smul, ← M.mul_smul, k.mul_comm c d, M.mul_smul]
  · intro a; rw [linExt_basis]

end FreeVec

end FreeVecSection

/-! ## Section 3: Ground Field DGA and Group Algebra DGAs -/

section ConcreteDGAs

variable (k : FieldData)

abbrev TrivMod : KMod k where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

abbrev FieldMod : KMod k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  smul_add := k.left_distrib
  add_smul := f_right_distrib
  mul_smul := k.mul_assoc
  one_smul := k.one_mul

def mkGroundFieldDga : DGA k where
  mod
    | 0 => FieldMod k
    | _ + 1 => TrivMod k
  one := k.one
  mul {p q} x y :=
    match p, q, x, y with
    | 0, 0, a, b => k.mul a b
    | 0, _ + 1, _, _ => PUnit.unit
    | _ + 1, 0, _, _ => PUnit.unit
    | _ + 1, _ + 1, _, _ => PUnit.unit
  d n _ := match n with | 0 => k.zero | _ + 1 => PUnit.unit
  mul_add_left {p q} x₁ x₂ y := by
    cases p <;> cases q
    · exact f_right_distrib x₁ x₂ y
    · rfl
    · rfl
    · rfl
  mul_add_right {p q} x y₁ y₂ := by
    cases p <;> cases q
    · exact k.left_distrib x y₁ y₂
    · rfl
    · rfl
    · rfl
  mul_smul_left {p q} c x y := by
    cases p <;> cases q
    · exact k.mul_assoc c x y
    · rfl
    · rfl
    · rfl
  mul_smul_right {p q} c x y := by
    cases p <;> cases q
    · change k.mul x (k.mul c y) = k.mul c (k.mul x y)
      rw [← k.mul_assoc, k.mul_comm x c, k.mul_assoc]
    · rfl
    · rfl
    · rfl
  one_mul {n} x := by
    cases n with
    | zero => exact k.one_mul x
    | succ m => rfl
  mul_one {n} x := by
    cases n with
    | zero => exact f_mul_one x
    | succ m => rfl
  mul_assoc {p q r} x y z := by
    cases p <;> cases q <;> cases r
    · exact k.mul_assoc x y z
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  d_add n _ _ := by
    cases n with
    | zero => exact (k.zero_add k.zero).symm
    | succ _ => rfl
  d_smul n c _ := by
    cases n with
    | zero => exact (f_mul_zero c).symm
    | succ _ => rfl
  d_sq n _ := by
    cases n <;> rfl
  d_mul_0_r {q} x _ := by
    cases q with
    | zero => exact (f_mul_zero x).symm
    | succ _ => rfl
  d_mul_l_0 {p} _ y := by
    cases p with
    | zero => exact (f_zero_mul y).symm
    | succ _ => rfl
  d_mul_pos {p q} _ _ := rfl

def mkIsGroundFieldDga : IsGroundFieldDga k (mkGroundFieldDga k) where
  deg0Equiv := Equiv.refl k.Carrier
  deg0_zero := rfl
  deg0_one := rfl
  deg0_add _ _ := rfl
  deg0_smul _ _ := rfl
  deg0_mul _ _ := rfl
  higher_trivial _ _ := rfl

structure GroupData where
  G : Type
  dec : DecidableEq G
  one : G
  mul : G → G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

instance {gd : GroupData} : DecidableEq gd.G := gd.dec

abbrev gdZ : GroupData where
  G := Int
  dec := inferInstance
  one := 0
  mul := Int.add
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero

abbrev gdZ2 : GroupData where
  G := Int × Int
  dec := inferInstance
  one := (0, 0)
  mul p q := (p.1 + q.1, p.2 + q.2)
  mul_assoc a b c := by
    cases a; cases b; cases c
    exact Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  one_mul a := by
    cases a
    exact Prod.ext (Int.zero_add _) (Int.zero_add _)
  mul_one a := by
    cases a
    exact Prod.ext (Int.add_zero _) (Int.add_zero _)

def mkGroupAlgDga (gd : GroupData) : DGA k where
  mod
    | 0 => FreeVec.mod k gd.G
    | _ + 1 => TrivMod k
  one := FreeVec.basis gd.one
  mul {p q} x y :=
    match p, q, x, y with
    | 0, 0, u, v => FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) u v
    | 0, _ + 1, _, _ => PUnit.unit
    | _ + 1, 0, _, _ => PUnit.unit
    | _ + 1, _ + 1, _, _ => PUnit.unit
  d n _ := match n with | 0 => FreeVec.zero | _ + 1 => PUnit.unit
  mul_add_left {p q} x₁ x₂ y := by
    cases p <;> cases q
    · exact FreeVec.bilinExt_add_left (FreeVec.mod k gd.G) _ x₁ x₂ y
    · rfl
    · rfl
    · rfl
  mul_add_right {p q} x y₁ y₂ := by
    cases p <;> cases q
    · exact FreeVec.bilinExt_add_right (FreeVec.mod k gd.G) _ x y₁ y₂
    · rfl
    · rfl
    · rfl
  mul_smul_left {p q} c x y := by
    cases p <;> cases q
    · exact FreeVec.bilinExt_smul_left (FreeVec.mod k gd.G) _ c x y
    · rfl
    · rfl
    · rfl
  mul_smul_right {p q} c x y := by
    cases p <;> cases q
    · exact FreeVec.bilinExt_smul_right (FreeVec.mod k gd.G) _ c x y
    · rfl
    · rfl
    · rfl
  one_mul {n} x := by
    cases n with
    | zero =>
      change FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
        (FreeVec.basis gd.one) x = x
      unfold FreeVec.bilinExt
      rw [FreeVec.linExt_basis]
      symm
      apply FreeVec.linExt_unique (FreeVec.mod k gd.G) _ id rfl
      · intro _ _; rfl
      · intro _ _; rfl
      · intro a; simp only [id, gd.one_mul]
    | succ _ => rfl
  mul_one {n} x := by
    cases n with
    | zero =>
      change FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
        x (FreeVec.basis gd.one) = x
      unfold FreeVec.bilinExt
      symm
      apply FreeVec.linExt_unique (FreeVec.mod k gd.G) _ id rfl
      · intro _ _; rfl
      · intro _ _; rfl
      · intro a; dsimp only [id]; rw [FreeVec.linExt_basis, gd.mul_one]
    | succ _ => rfl
  mul_assoc {p q r} x y z := by
    cases p <;> cases q <;> cases r
    · let M := FreeVec.mod k gd.G
      let mu := FreeVec.bilinExt M (fun a b => FreeVec.basis (gd.mul a b))
      have mu_add_l : ∀ u₁ u₂ v, mu (FreeVec.add u₁ u₂) v = M.add (mu u₁ v) (mu u₂ v) :=
        FreeVec.bilinExt_add_left M _
      have mu_add_r : ∀ u v₁ v₂, mu u (FreeVec.add v₁ v₂) = M.add (mu u v₁) (mu u v₂) :=
        FreeVec.bilinExt_add_right M _
      have mu_smul_l : ∀ c u v, mu (FreeVec.smul c u) v = M.smul c (mu u v) :=
        FreeVec.bilinExt_smul_left M _
      have mu_smul_r : ∀ c u v, mu u (FreeVec.smul c v) = M.smul c (mu u v) :=
        FreeVec.bilinExt_smul_right M _
      change mu (mu x y) z = mu x (mu y z)
      have h_on_x : ∀ u, mu (mu u y) z = mu u (mu y z) := by
        have h_yz : ∀ a, mu (mu (FreeVec.basis a) y) z = mu (FreeVec.basis a) (mu y z) := by
          intro a
          have h_y : ∀ v, mu (mu (FreeVec.basis a) v) z = mu (FreeVec.basis a) (mu v z) := by
            have h_b : ∀ b, mu (mu (FreeVec.basis a) (FreeVec.basis b)) z =
                mu (FreeVec.basis a) (mu (FreeVec.basis b) z) := by
              intro b
              have h_c : ∀ c, mu (mu (FreeVec.basis a) (FreeVec.basis b)) (FreeVec.basis c) =
                  mu (FreeVec.basis a) (mu (FreeVec.basis b) (FreeVec.basis c)) := by
                intro c
                simp only [mu, FreeVec.bilinExt_basis, gd.mul_assoc]
              have eq1 := FreeVec.linExt_unique M
                (fun c => mu (mu (FreeVec.basis a) (FreeVec.basis b)) (FreeVec.basis c))
                (fun w => mu (mu (FreeVec.basis a) (FreeVec.basis b)) w)
                (by
                  change FreeVec.bilinExt M _ _ FreeVec.zero = M.zero
                  unfold FreeVec.bilinExt
                  have hz : ∀ g, FreeVec.linExt M (fun b' => FreeVec.basis (gd.mul g b')) FreeVec.zero = M.zero :=
                    fun _ => rfl
                  rw [FreeVec.linExt_congr M _ (fun _ => M.zero) hz]
                  symm
                  apply FreeVec.linExt_unique M (fun _ => M.zero) (fun _ => M.zero) rfl
                  · intro _ _; exact (M.zero_add M.zero).symm
                  · intro c _; exact (m_smul_zero M c).symm
                  · intro _; rfl)
                (fun w₁ w₂ => FreeVec.bilinExt_add_right M _ _ w₁ w₂)
                (fun c w => FreeVec.bilinExt_smul_right M _ c _ w)
                (fun _ => rfl) z
              have eq2 := FreeVec.linExt_unique M
                (fun c => mu (FreeVec.basis a) (mu (FreeVec.basis b) (FreeVec.basis c)))
                (fun w => mu (FreeVec.basis a) (mu (FreeVec.basis b) w))
                (by
                  have h0 : mu (FreeVec.basis b) FreeVec.zero = FreeVec.zero := by
                    change FreeVec.linExt M _ (FreeVec.basis b) = FreeVec.zero
                    rw [FreeVec.linExt_basis]; rfl
                  rw [h0]
                  change FreeVec.linExt M _ (FreeVec.basis a) = FreeVec.zero
                  rw [FreeVec.linExt_basis]; rfl)
                (fun w₁ w₂ => by
                  rw [mu_add_r, mu_add_r])
                (fun c w => by
                  rw [mu_smul_r, mu_smul_r])
                (fun _ => rfl) z
              rw [eq1, eq2]
              exact FreeVec.linExt_congr M _ _ h_c z
            intro v
            have eq1 := FreeVec.linExt_unique M
              (fun b => mu (mu (FreeVec.basis a) (FreeVec.basis b)) z)
              (fun w => mu (mu (FreeVec.basis a) w) z)
              (by
                have h0 : mu (FreeVec.basis a) FreeVec.zero = FreeVec.zero := by
                  change FreeVec.linExt M _ (FreeVec.basis a) = FreeVec.zero
                  rw [FreeVec.linExt_basis]; rfl
                rw [h0]; rfl)
              (fun w₁ w₂ => by
                rw [mu_add_r, mu_add_l])
              (fun c w => by
                rw [mu_smul_r, mu_smul_l])
              (fun _ => rfl) v
            have eq2 := FreeVec.linExt_unique M
              (fun b => mu (FreeVec.basis a) (mu (FreeVec.basis b) z))
              (fun w => mu (FreeVec.basis a) (mu w z))
              (by
                have h0 : mu FreeVec.zero z = FreeVec.zero := rfl
                rw [h0]
                change FreeVec.linExt M _ (FreeVec.basis a) = FreeVec.zero
                rw [FreeVec.linExt_basis]; rfl)
              (fun w₁ w₂ => by
                rw [mu_add_l, mu_add_r])
              (fun c w => by
                rw [mu_smul_l, mu_smul_r])
              (fun _ => rfl) v
            rw [eq1, eq2]
            exact FreeVec.linExt_congr M _ _ h_b v
          exact h_y y
        intro u
        have eq1 := FreeVec.linExt_unique M
          (fun a => mu (mu (FreeVec.basis a) y) z)
          (fun w => mu (mu w y) z)
          rfl
          (fun w₁ w₂ => by
            rw [mu_add_l, mu_add_l])
          (fun c w => by
            rw [mu_smul_l, mu_smul_l])
          (fun _ => rfl) u
        have eq2 := FreeVec.linExt_unique M
          (fun a => mu (FreeVec.basis a) (mu y z))
          (fun w => mu w (mu y z))
          rfl
          (fun w₁ w₂ => FreeVec.bilinExt_add_left M _ w₁ w₂ (mu y z))
          (fun c w => FreeVec.bilinExt_smul_left M _ c w (mu y z))
          (fun _ => rfl) u
        rw [eq1, eq2]
        exact FreeVec.linExt_congr M _ _ h_yz u
      exact h_on_x x
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  d_add n _ _ := by
    cases n with
    | zero => exact ((FreeVec.mod k gd.G).zero_add FreeVec.zero).symm
    | succ _ => rfl
  d_smul n c _ := by
    cases n with
    | zero => exact (m_smul_zero (FreeVec.mod k gd.G) c).symm
    | succ _ => rfl
  d_sq n _ := by
    cases n <;> rfl
  d_mul_0_r {q} x _ := by
    cases q with
    | zero =>
      change FreeVec.zero = FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) x FreeVec.zero
      unfold FreeVec.bilinExt
      have h0 : ∀ a : gd.G, FreeVec.linExt (FreeVec.mod k gd.G) (fun b => FreeVec.basis (gd.mul a b)) FreeVec.zero = FreeVec.zero :=
        fun _ => rfl
      rw [FreeVec.linExt_congr (FreeVec.mod k gd.G) _ (fun _ => FreeVec.zero) h0 x]
      exact (FreeVec.linExt_unique (FreeVec.mod k gd.G) (fun _ => FreeVec.zero) (fun _ => FreeVec.zero) rfl
        (fun _ _ => ((FreeVec.mod k gd.G).zero_add FreeVec.zero).symm)
        (fun c _ => (m_smul_zero (FreeVec.mod k gd.G) c).symm)
        (fun _ => rfl) x)
    | succ _ => rfl
  d_mul_l_0 {p} _ y := by
    cases p with
    | zero => rfl
    | succ _ => rfl
  d_mul_pos {p q} _ _ := rfl

def mkIsGroupAlgZ : IsGroupAlgZ k (mkGroupAlgDga k gdZ) where
  basis := FreeVec.basis
  coeff := FreeVec.coeff
  basis_zero := rfl
  basis_mul m n := FreeVec.bilinExt_basis (FreeVec.mod k Int) (fun a b => FreeVec.basis (gdZ.mul a b)) m n
  coeff_add := FreeVec.coeff_add
  coeff_smul := FreeVec.coeff_smul
  coeff_basis := FreeVec.coeff_basis
  coeff_inj _ _ h := FreeVec.ext h
  higher_trivial _ _ := rfl

def mkIsGroupAlgZ2 : IsGroupAlgZ2 k (mkGroupAlgDga k gdZ2) where
  basis := FreeVec.basis
  coeff := FreeVec.coeff
  basis_zero := rfl
  basis_mul p q := FreeVec.bilinExt_basis (FreeVec.mod k (Int × Int)) (fun a b => FreeVec.basis (gdZ2.mul a b)) p q
  coeff_add := FreeVec.coeff_add
  coeff_smul := FreeVec.coeff_smul
  coeff_basis := FreeVec.coeff_basis
  coeff_inj _ _ h := FreeVec.ext h
  higher_trivial _ _ := rfl

end ConcreteDGAs

/-! ## Section 4: Universal Free-Attachment DGA Q(k[G], a₀ - 1) -/

section FreeAttachSection

inductive Word (G : Type) : Nat → Type where
  | single : G → Word G 0
  | snoc : ∀ {n : Nat}, Word G n → G → Word G (n + 1)

def Word.decEq {G : Type} [DecidableEq G] : ∀ {n : Nat} (w₁ w₂ : Word G n), Decidable (w₁ = w₂)
  | 0, Word.single a, Word.single b =>
    match (inferInstance : Decidable (a = b)) with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | _ + 1, Word.snoc u a, Word.snoc v b =>
    match Word.decEq u v, (inferInstance : Decidable (a = b)) with
    | isTrue hu, isTrue ha => isTrue (by rw [hu, ha])
    | isFalse hu, _ => isFalse (fun heq => hu (by cases heq; rfl))
    | _, isFalse ha => isFalse (fun heq => ha (by cases heq; rfl))

instance {G : Type} [DecidableEq G] {n : Nat} : DecidableEq (Word G n) := Word.decEq

def wordMulRight (gd : GroupData) : ∀ {p : Nat}, Word gd.G p → gd.G → Word gd.G p
  | 0, Word.single g₀, g => Word.single (gd.mul g₀ g)
  | _ + 1, Word.snoc w g₁, g => Word.snoc w (gd.mul g₁ g)

def wordMul (gd : GroupData) : ∀ {p q : Nat}, Word gd.G p → Word gd.G q → Word gd.G (p + q)
  | _, 0, w, Word.single g => wordMulRight gd w g
  | _, _ + 1, w, Word.snoc v g => Word.snoc (wordMul gd w v) g

theorem wordMulRight_one (gd : GroupData) {p : Nat} (w : Word gd.G p) :
    wordMulRight gd w gd.one = w := by
  cases w with
  | single g₀ => simp only [wordMulRight, gd.mul_one]
  | snoc v g₁ => simp only [wordMulRight, gd.mul_one]

theorem wordMulRight_mul (gd : GroupData) {p : Nat} (w : Word gd.G p) (g₁ g₂ : gd.G) :
    wordMulRight gd (wordMulRight gd w g₁) g₂ = wordMulRight gd w (gd.mul g₁ g₂) := by
  cases w with
  | single g₀ => simp only [wordMulRight, gd.mul_assoc]
  | snoc v g₀ => simp only [wordMulRight, gd.mul_assoc]

theorem wordMul_single_one_left (gd : GroupData) {n : Nat} (w : Word gd.G n) :
    shiftN (C := Word gd.G) (Nat.zero_add n) (wordMul gd (Word.single gd.one) w) = w := by
  induction w with
  | single g =>
    change Word.single (gd.mul gd.one g) = Word.single g
    rw [gd.one_mul]
  | @snoc m v g ih =>
    have hshift : ∀ {a b : Nat} (h : a = b) (u : Word gd.G a),
        shiftN (C := Word gd.G) (congrArg (· + 1) h) (Word.snoc u g) =
          Word.snoc (shiftN (C := Word gd.G) h u) g := by
      intro a b h u; cases h; rfl
    have heq : Nat.zero_add (m + 1) = congrArg (· + 1) (Nat.zero_add m) := Subsingleton.elim _ _
    rw [heq]
    exact (hshift (Nat.zero_add m) (wordMul gd (Word.single gd.one) v)).trans (congrArg (fun x => Word.snoc x g) ih)

theorem wordMul_single_one_right (gd : GroupData) {n : Nat} (w : Word gd.G n) :
    wordMul gd w (Word.single gd.one) = w :=
  wordMulRight_one gd w

theorem wordMul_assoc_right (gd : GroupData) {p q : Nat}
    (u : Word gd.G p) (v : Word gd.G q) (g : gd.G) :
    wordMulRight gd (wordMul gd u v) g = wordMul gd u (wordMulRight gd v g) := by
  cases v with
  | single g₀ => exact wordMulRight_mul gd u g₀ g
  | snoc v' g₀ => rfl

theorem wordMul_assoc (gd : GroupData) {p q r : Nat}
    (u : Word gd.G p) (v : Word gd.G q) (w : Word gd.G r) :
    shiftN (C := Word gd.G) (Nat.add_assoc p q r) (wordMul gd (wordMul gd u v) w) =
      wordMul gd u (wordMul gd v w) := by
  induction w with
  | single g =>
    exact wordMul_assoc_right gd u v g
  | @snoc m w' g ih =>
    have hshift : ∀ {a b : Nat} (h : a = b) (x : Word gd.G a),
        shiftN (C := Word gd.G) (congrArg (· + 1) h) (Word.snoc x g) =
          Word.snoc (shiftN (C := Word gd.G) h x) g := by
      intro a b h x; cases h; rfl
    have heq : Nat.add_assoc p q (m + 1) = congrArg (· + 1) (Nat.add_assoc p q m) := Subsingleton.elim _ _
    rw [heq]
    exact (hshift (Nat.add_assoc p q m) (wordMul gd (wordMul gd u v) w')).trans (congrArg (fun x => Word.snoc x g) ih)

variable (k : FieldData)

def mapSnoc {gd : GroupData} {n : Nat} (g : gd.G) :
    FreeVec k (Word gd.G n) → FreeVec k (Word gd.G (n + 1)) :=
  FreeVec.linExt (FreeVec.mod k (Word gd.G (n + 1))) (fun w => FreeVec.basis (Word.snoc w g))

theorem mapSnoc_basis {gd : GroupData} {n : Nat} (g : gd.G) (w : Word gd.G n) :
    mapSnoc k g (FreeVec.basis w) = FreeVec.basis (Word.snoc w g) :=
  FreeVec.linExt_basis _ _ w

theorem mapSnoc_add {gd : GroupData} {n : Nat} (g : gd.G) (u v : FreeVec k (Word gd.G n)) :
    mapSnoc k g (FreeVec.add u v) = FreeVec.add (mapSnoc k g u) (mapSnoc k g v) :=
  FreeVec.linExt_add _ _ u v

theorem mapSnoc_neg {gd : GroupData} {n : Nat} (g : gd.G) (u : FreeVec k (Word gd.G n)) :
    mapSnoc k g (FreeVec.neg u) = FreeVec.neg (mapSnoc k g u) :=
  FreeVec.linExt_neg _ _ u

theorem mapSnoc_smul {gd : GroupData} {n : Nat} (g : gd.G) (c : k.Carrier)
    (u : FreeVec k (Word gd.G n)) :
    mapSnoc k g (FreeVec.smul c u) = FreeVec.smul c (mapSnoc k g u) :=
  FreeVec.linExt_smul _ _ c u

theorem mapSnoc_zero {gd : GroupData} {n : Nat} (g : gd.G) :
    mapSnoc k g (FreeVec.zero (k := k) (α := Word gd.G n)) = FreeVec.zero := rfl

theorem mapSnoc_signN {gd : GroupData} {n : Nat} (g : gd.G) (m : Nat)
    (u : FreeVec k (Word gd.G n)) :
    mapSnoc k g (signN (FreeVec.mod k (Word gd.G n)) m u) =
      signN (FreeVec.mod k (Word gd.G (n + 1))) m (mapSnoc k g u) := by
  unfold signN
  rcases nat_mod2_cases m with h0 | h1
  · simp [h0]
  · simp [h1, mapSnoc_neg]

abbrev mapMulRight {gd : GroupData} {n : Nat} (g : gd.G) :
    FreeVec k (Word gd.G n) → FreeVec k (Word gd.G n) :=
  FreeVec.linExt (FreeVec.mod k (Word gd.G n)) (fun w => FreeVec.basis (wordMulRight gd w g))

abbrev mapMulLeft {gd : GroupData} {p q : Nat} (u : Word gd.G p) :
    FreeVec k (Word gd.G q) → FreeVec k (Word gd.G (p + q)) :=
  FreeVec.linExt (FreeVec.mod k (Word gd.G (p + q))) (fun v => FreeVec.basis (wordMul gd u v))

abbrev freeAttachMul {gd : GroupData} {p q : Nat} :
    FreeVec k (Word gd.G p) → FreeVec k (Word gd.G q) → FreeVec k (Word gd.G (p + q)) :=
  FreeVec.bilinExt (FreeVec.mod k (Word gd.G (p + q))) (fun u v => FreeVec.basis (wordMul gd u v))

def wordD (gd : GroupData) (a₀ : gd.G) : ∀ (n : Nat), Word gd.G (n + 1) → FreeVec k (Word gd.G n)
  | 0, Word.snoc (Word.single g₀) g =>
    FreeVec.add
      (FreeVec.basis (Word.single (gd.mul (gd.mul g₀ a₀) g)))
      (FreeVec.neg (FreeVec.basis (Word.single (gd.mul g₀ g))))
  | n + 1, Word.snoc w g =>
    FreeVec.add
      (mapSnoc k g (wordD gd a₀ n w))
      (signN (FreeVec.mod k (Word gd.G (n + 1))) (n + 1)
        (FreeVec.add
          (FreeVec.basis (wordMulRight gd w (gd.mul a₀ g)))
          (FreeVec.neg (FreeVec.basis (wordMulRight gd w g)))))

abbrev freeAttachD (gd : GroupData) (a₀ : gd.G) (n : Nat) :
    FreeVec k (Word gd.G (n + 1)) → FreeVec k (Word gd.G n) :=
  FreeVec.linExt (FreeVec.mod k (Word gd.G n)) (wordD k gd a₀ n)

theorem mapMulRight_add {gd : GroupData} {n : Nat} (g : gd.G) (u v : FreeVec k (Word gd.G n)) :
    mapMulRight k g (FreeVec.add u v) = FreeVec.add (mapMulRight k g u) (mapMulRight k g v) :=
  FreeVec.linExt_add _ _ u v

theorem mapMulRight_smul {gd : GroupData} {n : Nat} (g : gd.G) (c : k.Carrier) (u : FreeVec k (Word gd.G n)) :
    mapMulRight k g (FreeVec.smul c u) = FreeVec.smul c (mapMulRight k g u) :=
  FreeVec.linExt_smul _ _ c u

theorem mapMulRight_basis {gd : GroupData} {n : Nat} (g : gd.G) (w : Word gd.G n) :
    mapMulRight k g (FreeVec.basis w) = FreeVec.basis (wordMulRight gd w g) :=
  FreeVec.linExt_basis _ _ w

theorem freeAttachD_add {gd : GroupData} {a₀ : gd.G} {n : Nat}
    (u v : FreeVec k (Word gd.G (n + 1))) :
    freeAttachD k gd a₀ n (FreeVec.add u v) =
      FreeVec.add (freeAttachD k gd a₀ n u) (freeAttachD k gd a₀ n v) :=
  FreeVec.linExt_add _ _ u v

theorem freeAttachD_smul {gd : GroupData} {a₀ : gd.G} {n : Nat}
    (c : k.Carrier) (u : FreeVec k (Word gd.G (n + 1))) :
    freeAttachD k gd a₀ n (FreeVec.smul c u) =
      FreeVec.smul c (freeAttachD k gd a₀ n u) :=
  FreeVec.linExt_smul _ _ c u

theorem freeAttachD_neg {gd : GroupData} {a₀ : gd.G} {n : Nat}
    (u : FreeVec k (Word gd.G (n + 1))) :
    freeAttachD k gd a₀ n (FreeVec.neg u) =
      FreeVec.neg (freeAttachD k gd a₀ n u) :=
  FreeVec.linExt_neg _ _ u

theorem freeAttachD_basis {gd : GroupData} {a₀ : gd.G} {n : Nat}
    (w : Word gd.G (n + 1)) :
    freeAttachD k gd a₀ n (FreeVec.basis w) = wordD k gd a₀ n w :=
  FreeVec.linExt_basis _ _ w

theorem mapMulRight_neg {gd : GroupData} {n : Nat} (g : gd.G) (u : FreeVec k (Word gd.G n)) :
    mapMulRight k g (FreeVec.neg u) = FreeVec.neg (mapMulRight k g u) :=
  FreeVec.linExt_neg _ _ u

theorem mapMulLeft_add {gd : GroupData} {p q : Nat} (u : Word gd.G p)
    (v₁ v₂ : FreeVec k (Word gd.G q)) :
    mapMulLeft k u (FreeVec.add v₁ v₂) = FreeVec.add (mapMulLeft k u v₁) (mapMulLeft k u v₂) :=
  FreeVec.linExt_add _ _ v₁ v₂

theorem mapMulLeft_smul {gd : GroupData} {p q : Nat} (u : Word gd.G p) (c : k.Carrier)
    (v : FreeVec k (Word gd.G q)) :
    mapMulLeft k u (FreeVec.smul c v) = FreeVec.smul c (mapMulLeft k u v) :=
  FreeVec.linExt_smul _ _ c v

theorem mapMulLeft_neg {gd : GroupData} {p q : Nat} (u : Word gd.G p)
    (v : FreeVec k (Word gd.G q)) :
    mapMulLeft k u (FreeVec.neg v) = FreeVec.neg (mapMulLeft k u v) :=
  FreeVec.linExt_neg _ _ v

theorem mapMulLeft_basis {gd : GroupData} {p q : Nat} (u : Word gd.G p) (v : Word gd.G q) :
    mapMulLeft k u (FreeVec.basis v) = FreeVec.basis (wordMul gd u v) :=
  FreeVec.linExt_basis _ _ v

theorem freeAttachMul_add_left {gd : GroupData} {p q : Nat}
    (u₁ u₂ : FreeVec k (Word gd.G p)) (v : FreeVec k (Word gd.G q)) :
    freeAttachMul k (FreeVec.add u₁ u₂) v =
      FreeVec.add (freeAttachMul k u₁ v) (freeAttachMul k u₂ v) :=
  FreeVec.bilinExt_add_left _ _ u₁ u₂ v

theorem freeAttachMul_add_right {gd : GroupData} {p q : Nat}
    (u : FreeVec k (Word gd.G p)) (v₁ v₂ : FreeVec k (Word gd.G q)) :
    freeAttachMul k u (FreeVec.add v₁ v₂) =
      FreeVec.add (freeAttachMul k u v₁) (freeAttachMul k u v₂) :=
  FreeVec.bilinExt_add_right _ _ u v₁ v₂

theorem freeAttachMul_smul_left {gd : GroupData} {p q : Nat} (c : k.Carrier)
    (u : FreeVec k (Word gd.G p)) (v : FreeVec k (Word gd.G q)) :
    freeAttachMul k (FreeVec.smul c u) v = FreeVec.smul c (freeAttachMul k u v) :=
  FreeVec.bilinExt_smul_left _ _ c u v

theorem freeAttachMul_smul_right {gd : GroupData} {p q : Nat} (c : k.Carrier)
    (u : FreeVec k (Word gd.G p)) (v : FreeVec k (Word gd.G q)) :
    freeAttachMul k u (FreeVec.smul c v) = FreeVec.smul c (freeAttachMul k u v) :=
  FreeVec.bilinExt_smul_right _ _ c u v

theorem shiftN_freeVec_zero {gd : GroupData} {m n : Nat} (h : m = n) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h
      (FreeVec.zero (k := k) (α := Word gd.G m)) = FreeVec.zero := by
  cases h; rfl

theorem freeAttachMul_basis {gd : GroupData} {p q : Nat} (u : Word gd.G p) (v : Word gd.G q) :
    freeAttachMul k (FreeVec.basis u) (FreeVec.basis v) = FreeVec.basis (wordMul gd u v) :=
  FreeVec.bilinExt_basis _ _ u v

theorem freeAttachMul_single_right {gd : GroupData} {p : Nat}
    (x : FreeVec k (Word gd.G p)) (g : gd.G) :
    freeAttachMul k x (FreeVec.basis (Word.single g)) = mapMulRight k g x := by
  unfold freeAttachMul mapMulRight FreeVec.bilinExt
  apply FreeVec.linExt_congr
  intro w
  rw [FreeVec.linExt_basis]
  rfl

theorem freeAttachMul_snoc_right {gd : GroupData} {p q : Nat}
    (x : FreeVec k (Word gd.G p)) (v : Word gd.G q) (g : gd.G) :
    freeAttachMul k x (FreeVec.basis (Word.snoc v g)) =
      mapSnoc k g (freeAttachMul k x (FreeVec.basis v)) := by
  symm
  apply FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (p + (q + 1)))) _
    (fun u => mapSnoc k g (freeAttachMul k u (FreeVec.basis v)))
  · change mapSnoc k g FreeVec.zero = FreeVec.zero; rfl
  · intro u₁ u₂
    rw [freeAttachMul_add_left, mapSnoc_add]
  · intro c u
    rw [freeAttachMul_smul_left, mapSnoc_smul]
  · intro w
    rw [freeAttachMul_basis, mapSnoc_basis, FreeVec.linExt_basis]
    rfl

theorem freeAttachMul_basis_left {gd : GroupData} {p q : Nat}
    (u : Word gd.G p) (y : FreeVec k (Word gd.G q)) :
    freeAttachMul k (FreeVec.basis u) y = mapMulLeft k u y :=
  FreeVec.linExt_basis _ _ u

theorem mapMulRight_mapSnoc {gd : GroupData} {n : Nat} (g₁ g₂ : gd.G)
    (x : FreeVec k (Word gd.G n)) :
    mapMulRight k g₂ (mapSnoc k g₁ x) = mapSnoc k (gd.mul g₁ g₂) x := by
  apply FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (n + 1))) _
    (fun u => mapMulRight k g₂ (mapSnoc k g₁ u))
  · rfl
  · intro u₁ u₂; rw [mapSnoc_add]; exact FreeVec.linExt_add _ _ _ _
  · intro c u; rw [mapSnoc_smul]; exact FreeVec.linExt_smul _ _ _ _
  · intro w
    rw [mapSnoc_basis]
    exact FreeVec.linExt_basis _ _ (Word.snoc w g₁)

theorem mapMulLeft_mapSnoc {gd : GroupData} {p q : Nat} (u : Word gd.G p) (g : gd.G)
    (y : FreeVec k (Word gd.G q)) :
    mapMulLeft k u (mapSnoc k g y) = mapSnoc k g (mapMulLeft k u y) := by
  symm
  have h1 : ∀ y', mapSnoc k g (mapMulLeft k u y') =
      FreeVec.linExt (FreeVec.mod k (Word gd.G (p + (q + 1))))
        (fun v => FreeVec.basis (Word.snoc (wordMul gd u v) g)) y' :=
    FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (p + (q + 1))))
      (fun v => FreeVec.basis (Word.snoc (wordMul gd u v) g))
      (fun y' => mapSnoc k g (mapMulLeft k u y'))
      rfl
      (fun a b => by rw [mapMulLeft_add, mapSnoc_add])
      (fun c a => by rw [mapMulLeft_smul, mapSnoc_smul])
      (fun v => by rw [mapMulLeft_basis, mapSnoc_basis])
  have h2 : ∀ y', mapMulLeft k u (mapSnoc k g y') =
      FreeVec.linExt (FreeVec.mod k (Word gd.G (p + (q + 1))))
        (fun v => FreeVec.basis (Word.snoc (wordMul gd u v) g)) y' :=
    FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (p + (q + 1))))
      (fun v => FreeVec.basis (Word.snoc (wordMul gd u v) g))
      (fun y' => mapMulLeft k u (mapSnoc k g y'))
      rfl
      (fun a b => by rw [mapSnoc_add, mapMulLeft_add])
      (fun c a => by rw [mapSnoc_smul, mapMulLeft_smul])
      (fun v => by rw [mapSnoc_basis, mapMulLeft_basis]; rfl)
  rw [h1 y, h2 y]

theorem wordD_mulRight (gd : GroupData) (a₀ : gd.G) {p : Nat}
    (w : Word gd.G (p + 1)) (g : gd.G) :
    wordD k gd a₀ p (wordMulRight gd w g) = mapMulRight k g (wordD k gd a₀ p w) := by
  induction p with
  | zero =>
    cases w with
    | snoc v g₁ =>
      cases v with
      | single g₀ =>
        simp only [wordMulRight, wordD]
        rw [mapMulRight_add, mapMulRight_neg, mapMulRight_basis, mapMulRight_basis]
        simp only [wordMulRight, gd.mul_assoc]
  | succ p _ =>
    cases w with
    | snoc v g₁ =>
      change wordD k gd a₀ (p + 1) (Word.snoc v (gd.mul g₁ g)) =
        mapMulRight k g (wordD k gd a₀ (p + 1) (Word.snoc v g₁))
      simp only [wordD]
      rw [mapMulRight_add, mapMulRight_mapSnoc]
      congr 1
      unfold signN
      rcases nat_mod2_cases (p + 1) with h0 | h1
      · simp only [h0, ↓reduceIte]
        rw [mapMulRight_add, mapMulRight_neg, mapMulRight_basis, mapMulRight_basis,
            wordMulRight_mul, wordMulRight_mul, gd.mul_assoc]
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
        rw [mapMulRight_neg, mapMulRight_add, mapMulRight_neg,
            mapMulRight_basis, mapMulRight_basis,
            wordMulRight_mul, wordMulRight_mul, gd.mul_assoc]

theorem freeAttachD_mul_l_0 (gd : GroupData) (a₀ : gd.G) {p : Nat}
    (x : FreeVec k (Word gd.G (p + 1))) (y : FreeVec k (Word gd.G 0)) :
    freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) x y) = freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p x) y := by
  have h_on_y : ∀ (w : Word gd.G (p + 1)) (v : Word gd.G 0),
      freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) (FreeVec.basis w) (FreeVec.basis v)) =
        freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p (FreeVec.basis w)) (FreeVec.basis v) := by
    intro w v
    cases v with
    | single g =>
      rw [freeAttachMul_basis, freeAttachD, FreeVec.linExt_basis, FreeVec.linExt_basis,
          freeAttachMul_single_right]
      exact wordD_mulRight k gd a₀ w g
  have h_x : ∀ (w : Word gd.G (p + 1)),
      freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) (FreeVec.basis w) y) =
        freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p (FreeVec.basis w)) y := by
    intro w
    have eq1 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G p))
      (fun v => freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) (FreeVec.basis w) (FreeVec.basis v)))
      (fun u => freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) (FreeVec.basis w) u))
      (by
        have h0 : freeAttachMul k (p := p + 1) (q := 0) (FreeVec.basis w) FreeVec.zero = FreeVec.zero := by
          rw [freeAttachMul_basis_left]; rfl
        rw [h0]; rfl)
      (fun u₁ u₂ => by rw [freeAttachMul_add_right]; exact FreeVec.linExt_add _ _ _ _)
      (fun c u => by rw [freeAttachMul_smul_right]; exact FreeVec.linExt_smul _ _ _ _)
      (fun _ => rfl) y
    have eq2 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G p))
      (fun v => freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p (FreeVec.basis w)) (FreeVec.basis v))
      (fun u => freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p (FreeVec.basis w)) u)
      (by
        change FreeVec.bilinExt (FreeVec.mod k (Word gd.G p)) _ _ FreeVec.zero = FreeVec.zero
        unfold FreeVec.bilinExt
        symm
        apply FreeVec.linExt_unique (FreeVec.mod k (Word gd.G p)) _ (fun _ => FreeVec.zero) rfl
        · intro _ _; exact ((FreeVec.mod k (Word gd.G p)).zero_add FreeVec.zero).symm
        · intro c _; exact (m_smul_zero (FreeVec.mod k (Word gd.G p)) c).symm
        · intro _; rfl)
      (fun u₁ u₂ => freeAttachMul_add_right k _ u₁ u₂)
      (fun c u => freeAttachMul_smul_right k c _ u)
      (fun _ => rfl) y
    rw [eq1, eq2]
    exact FreeVec.linExt_congr _ _ _ (h_on_y w) y
  have eq1 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G p))
    (fun w => freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) (FreeVec.basis w) y))
    (fun u => freeAttachD k gd a₀ p (freeAttachMul k (p := p + 1) (q := 0) u y))
    rfl
    (fun u₁ u₂ => by rw [freeAttachMul_add_left]; exact FreeVec.linExt_add _ _ _ _)
    (fun c u => by rw [freeAttachMul_smul_left]; exact FreeVec.linExt_smul _ _ _ _)
    (fun _ => rfl) x
  have eq2 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G p))
    (fun w => freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p (FreeVec.basis w)) y)
    (fun u => freeAttachMul k (p := p) (q := 0) (freeAttachD k gd a₀ p u) y)
    rfl
    (fun u₁ u₂ => by rw [freeAttachD_add]; exact freeAttachMul_add_left k _ _ y)
    (fun c u => by rw [freeAttachD_smul]; exact freeAttachMul_smul_left k c _ y)
    (fun _ => rfl) x
  rw [eq1, eq2]
  exact FreeVec.linExt_congr _ _ _ h_x x

theorem wordD_mul_0_r (gd : GroupData) (a₀ : gd.G) {q : Nat}
    (g : gd.G) (w : Word gd.G (q + 1)) :
    wordD k gd a₀ (0 + q) (wordMul gd (p := 0) (q := q + 1) (Word.single g) w) =
      mapMulLeft k (Word.single g) (wordD k gd a₀ q w) := by
  induction q with
  | zero =>
    cases w with
    | snoc v g₁ =>
      cases v with
      | single g₀ =>
        change wordD k gd a₀ 0 (Word.snoc (Word.single (gd.mul g g₀)) g₁) =
          mapMulLeft k (Word.single g) (wordD k gd a₀ 0 (Word.snoc (Word.single g₀) g₁))
        simp only [wordD]
        rw [mapMulLeft_add, mapMulLeft_neg, mapMulLeft_basis, mapMulLeft_basis]
        simp only [wordMul, wordMulRight, gd.mul_assoc]
  | succ q ih =>
    cases w with
    | snoc v g₁ =>
      have h0 : 0 + (q + 1) = (0 + q) + 1 := rfl
      change wordD k gd a₀ ((0 + q) + 1) (Word.snoc (wordMul gd (p := 0) (q := q + 1) (Word.single g) v) g₁) =
        mapMulLeft k (Word.single g) (wordD k gd a₀ (q + 1) (Word.snoc v g₁))
      simp only [wordD]
      rw [ih v, mapMulLeft_add, ← mapMulLeft_mapSnoc]
      congr 1
      have h0q : (0 + q + 1) % 2 = (q + 1) % 2 := by rw [Nat.zero_add]
      unfold signN
      rw [h0q]
      rcases nat_mod2_cases (q + 1) with h0' | h1'
      · simp only [h0', ↓reduceIte]
        rw [mapMulLeft_add, mapMulLeft_neg, mapMulLeft_basis, mapMulLeft_basis]
        simp only [wordMul_assoc_right]
      · simp only [h1', Nat.one_ne_zero, ↓reduceIte]
        rw [mapMulLeft_neg, mapMulLeft_add, mapMulLeft_neg,
            mapMulLeft_basis, mapMulLeft_basis]
        simp only [wordMul_assoc_right]

theorem freeAttachD_mul_0_r (gd : GroupData) (a₀ : gd.G) {q : Nat}
    (x : FreeVec k (Word gd.G 0)) (y : FreeVec k (Word gd.G (q + 1))) :
    freeAttachD k gd a₀ (0 + q) (freeAttachMul k (p := 0) (q := q + 1) x y) =
      freeAttachMul k (p := 0) (q := q) x (freeAttachD k gd a₀ q y) := by
  have h_on_x : ∀ (u : Word gd.G 0) (v : Word gd.G (q + 1)),
      freeAttachD k gd a₀ (0 + q)
        (freeAttachMul k (p := 0) (q := q + 1) (FreeVec.basis u) (FreeVec.basis v)) =
        freeAttachMul k (p := 0) (q := q) (FreeVec.basis u)
          (freeAttachD k gd a₀ q (FreeVec.basis v)) := by
    intro u v
    cases u with
    | single g =>
      rw [freeAttachMul_basis, freeAttachD, FreeVec.linExt_basis,
          freeAttachD, FreeVec.linExt_basis, freeAttachMul_basis_left]
      exact wordD_mul_0_r k gd a₀ g v
  have h_y : ∀ (u : Word gd.G 0),
      freeAttachD k gd a₀ (0 + q) (freeAttachMul k (p := 0) (q := q + 1) (FreeVec.basis u) y) =
        freeAttachMul k (p := 0) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q y) := by
    intro u
    have eq1 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (0 + q)))
      (fun v => freeAttachD k gd a₀ (0 + q)
        (freeAttachMul k (p := 0) (q := q + 1) (FreeVec.basis u) (FreeVec.basis v)))
      (fun w => freeAttachD k gd a₀ (0 + q)
        (freeAttachMul k (p := 0) (q := q + 1) (FreeVec.basis u) w))
      (by
        have h0 : freeAttachMul k (p := 0) (q := q + 1) (FreeVec.basis u) FreeVec.zero =
            FreeVec.zero := by
          rw [freeAttachMul_basis_left]; rfl
        rw [h0]; rfl)
      (fun w₁ w₂ => by rw [freeAttachMul_add_right]; exact FreeVec.linExt_add _ _ _ _)
      (fun c w => by rw [freeAttachMul_smul_right]; exact FreeVec.linExt_smul _ _ _ _)
      (fun _ => rfl) y
    have eq2 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (0 + q)))
      (fun v => freeAttachMul k (p := 0) (q := q) (FreeVec.basis u)
        (freeAttachD k gd a₀ q (FreeVec.basis v)))
      (fun w => freeAttachMul k (p := 0) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q w))
      (by
        change freeAttachMul k (p := 0) (q := q) (FreeVec.basis u) FreeVec.zero = FreeVec.zero
        rw [freeAttachMul_basis_left]; rfl)
      (fun w₁ w₂ => by rw [freeAttachD_add]; exact freeAttachMul_add_right k _ _ _)
      (fun c w => by rw [freeAttachD_smul]; exact freeAttachMul_smul_right k c _ _)
      (fun _ => rfl) y
    rw [eq1, eq2]
    exact FreeVec.linExt_congr _ _ _ (h_on_x u) y
  have eq1 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (0 + q)))
    (fun u => freeAttachD k gd a₀ (0 + q)
      (freeAttachMul k (p := 0) (q := q + 1) (FreeVec.basis u) y))
    (fun w => freeAttachD k gd a₀ (0 + q) (freeAttachMul k (p := 0) (q := q + 1) w y))
    rfl
    (fun w₁ w₂ => by rw [freeAttachMul_add_left]; exact FreeVec.linExt_add _ _ _ _)
    (fun c w => by rw [freeAttachMul_smul_left]; exact FreeVec.linExt_smul _ _ _ _)
    (fun _ => rfl) x
  have eq2 := FreeVec.linExt_unique (FreeVec.mod k (Word gd.G (0 + q)))
    (fun u => freeAttachMul k (p := 0) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q y))
    (fun w => freeAttachMul k (p := 0) (q := q) w (freeAttachD k gd a₀ q y))
    rfl
    (fun w₁ w₂ => freeAttachMul_add_left k w₁ w₂ _)
    (fun c w => freeAttachMul_smul_left k c w _)
    (fun _ => rfl) x
  rw [eq1, eq2]
  exact FreeVec.linExt_congr _ _ _ h_y x

theorem shiftN_freeVec_basis {gd : GroupData} {m n : Nat} (h : m = n) (w : Word gd.G m) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h (FreeVec.basis w) =
      FreeVec.basis (shiftN (C := Word gd.G) h w) := by
  cases h; rfl

theorem shiftN_mapSnoc {gd : GroupData} {m n : Nat} (h : m = n) (g : gd.G)
    (u : FreeVec k (Word gd.G m)) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) (congrArg (· + 1) h) (mapSnoc k g u) =
      mapSnoc k g (shiftN (C := fun i => FreeVec k (Word gd.G i)) h u) := by
  cases h; rfl

theorem shiftN_freeAttachD {gd : GroupData} (a₀ : gd.G) {m n : Nat} (h : m = n)
    (u : FreeVec k (Word gd.G (m + 1))) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h (freeAttachD k gd a₀ m u) =
      freeAttachD k gd a₀ n
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) (congrArg (· + 1) h) u) := by
  cases h; rfl

theorem shiftN_freeVec_add {gd : GroupData} {m n : Nat} (h : m = n)
    (u v : FreeVec k (Word gd.G m)) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h (FreeVec.add u v) =
      FreeVec.add
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h u)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h v) := by
  cases h; rfl

theorem shiftN_freeVec_neg {gd : GroupData} {m n : Nat} (h : m = n)
    (u : FreeVec k (Word gd.G m)) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h (FreeVec.neg u) =
      FreeVec.neg (shiftN (C := fun i => FreeVec k (Word gd.G i)) h u) := by
  cases h; rfl

theorem shiftN_freeVec_smul {gd : GroupData} {m n : Nat} (h : m = n) (c : k.Carrier)
    (u : FreeVec k (Word gd.G m)) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h (FreeVec.smul c u) =
      FreeVec.smul c (shiftN (C := fun i => FreeVec k (Word gd.G i)) h u) := by
  cases h; rfl

theorem shiftN_freeVec_signN {gd : GroupData} {m n : Nat} (h : m = n) (r : Nat)
    (u : FreeVec k (Word gd.G m)) :
    shiftN (C := fun i => FreeVec k (Word gd.G i)) h
      (signN (FreeVec.mod k (Word gd.G m)) r u) =
      signN (FreeVec.mod k (Word gd.G n)) r
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h u) := by
  cases h; rfl

theorem wordD_mul_pos (gd : GroupData) (a₀ : gd.G) {p q : Nat}
    (u : Word gd.G (p + 1)) (v : Word gd.G (q + 1)) :
    freeAttachD k gd a₀ (p + q + 1)
      (shiftN (C := fun i => FreeVec k (Word gd.G i))
        (congrArg (· + 1) (Nat.add_right_comm p 1 q))
        (FreeVec.basis (wordMul gd (p := p + 1) (q := q + 1) u v))) =
      FreeVec.add
        (freeAttachMul k (p := p) (q := q + 1) (wordD k gd a₀ p u) (FreeVec.basis v))
        (signN (FreeVec.mod k (Word gd.G (p + q + 1))) (p + 1)
          (shiftN (C := fun i => FreeVec k (Word gd.G i))
            (Nat.add_right_comm p 1 q)
            (mapMulLeft k u (wordD k gd a₀ q v)))) := by
  induction q with
  | zero =>
    cases v with
    | snoc v₀ g₁ =>
      cases v₀ with
      | single g₀ =>
        change freeAttachD k gd a₀ (p + 1) (FreeVec.basis (Word.snoc (wordMulRight gd u g₀) g₁)) =
          FreeVec.add
            (freeAttachMul k (p := p) (q := 1) (wordD k gd a₀ p u)
              (FreeVec.basis (Word.snoc (Word.single g₀) g₁)))
            (signN (FreeVec.mod k (Word gd.G (p + 1))) (p + 1)
              (mapMulLeft k (p := p + 1) (q := 0) u (wordD k gd a₀ 0 (Word.snoc (Word.single g₀) g₁))))
        rw [freeAttachD, FreeVec.linExt_basis]
        simp only [wordD]
        rw [wordD_mulRight, freeAttachMul_snoc_right, freeAttachMul_single_right]
        congr 1
        congr 1
        rw [mapMulLeft_add, mapMulLeft_neg, mapMulLeft_basis, mapMulLeft_basis]
        simp only [wordMul, wordMulRight_mul, gd.mul_assoc]
  | succ q ih =>
    cases v with
    | snoc v' g =>
      have hcomm : (p + 1) + (q + 1) = (p + q + 1) + 1 :=
        congrArg (· + 1) (Nat.add_right_comm p 1 q)
      have hsnoc : shiftN (C := fun i => FreeVec k (Word gd.G i)) (congrArg (· + 1) hcomm)
          (FreeVec.basis (Word.snoc (wordMul gd u v') g)) =
          mapSnoc k g (shiftN (C := fun i => FreeVec k (Word gd.G i)) hcomm
            (FreeVec.basis (wordMul gd u v'))) := by
        rw [← mapSnoc_basis k g (wordMul gd u v'), shiftN_mapSnoc]
      change freeAttachD k gd a₀ (p + (q + 1) + 1)
          (shiftN (C := fun i => FreeVec k (Word gd.G i)) (congrArg (· + 1) hcomm)
            (FreeVec.basis (Word.snoc (wordMul gd u v') g))) = _
      rw [shiftN_freeVec_basis]
      have hword : shiftN (C := Word gd.G) (congrArg (· + 1) hcomm)
          (Word.snoc (wordMul gd (p := p + 1) (q := q + 1) u v') g) =
          Word.snoc (shiftN (C := Word gd.G) hcomm (wordMul gd (p := p + 1) (q := q + 1) u v')) g := by
        have aux : ∀ {a b : Nat} (h' : a = b) (x : Word gd.G a),
            shiftN (C := Word gd.G) (congrArg (· + 1) h') (Word.snoc x g) =
              Word.snoc (shiftN (C := Word gd.G) h' x) g := by
          intro a b h' x; cases h'; rfl
        exact aux hcomm (wordMul gd (p := p + 1) (q := q + 1) u v')
      rw [hword, freeAttachD, FreeVec.linExt_basis]
      simp only [wordD]
      have hih := ih v'
      rw [shiftN_freeVec_basis, freeAttachD_basis] at hih
      change FreeVec.add
          (mapSnoc k g (wordD k gd a₀ (p + q + 1)
            (shiftN (C := Word gd.G) hcomm (wordMul gd (p := p + 1) (q := q + 1) u v')))) _ = _
      rw [hih, mapSnoc_add, mapSnoc_signN]
      rw [← freeAttachMul_snoc_right]
      rw [mapMulLeft_add, mapMulLeft_mapSnoc, shiftN_freeVec_add,
          signN_add (FreeVec.mod k (Word gd.G (p + (q + 1) + 1))) (p + 1), FreeVec.add_assoc]
      congr 1
      rw [shiftN_mapSnoc (h := Nat.add_right_comm p 1 q)]
      congr 1
      have hmr : ∀ (x : gd.G),
          FreeVec.basis (wordMulRight gd (shiftN (C := Word gd.G) hcomm (wordMul gd u v')) x) =
            shiftN (C := fun i => FreeVec k (Word gd.G i)) hcomm
              (FreeVec.basis (wordMul gd u (wordMulRight gd v' x))) := by
        intro x
        rw [shiftN_freeVec_basis]
        congr 1
        rw [← wordMul_assoc_right]
        have aux : ∀ {a b : Nat} (h' : a = b) (y : Word gd.G a),
            wordMulRight gd (shiftN (C := Word gd.G) h' y) x =
              shiftN (C := Word gd.G) h' (wordMulRight gd y x) := by
          intro a b h' y; cases h'; rfl
        exact aux hcomm (wordMul gd (p := p + 1) (q := q + 1) u v')
      rw [hmr (gd.mul a₀ g), hmr g, ← shiftN_freeVec_neg, ← shiftN_freeVec_add]
      have hsign_eq : p + (q + 1) + 1 = (p + 1) + (q + 1) := hcomm.symm
      rw [signN_congr_nat (FreeVec.mod k (Word gd.G (p + (q + 1) + 1))) hsign_eq, signN_add_nat]
      congr 1
      rw [← shiftN_freeVec_signN]
      congr 1
      unfold signN
      rcases nat_mod2_cases (q + 1) with h0 | h1
      · simp only [h0, ↓reduceIte]
        rw [mapMulLeft_add, mapMulLeft_neg, mapMulLeft_basis, mapMulLeft_basis]
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
        rw [mapMulLeft_neg, mapMulLeft_add, mapMulLeft_neg,
            mapMulLeft_basis, mapMulLeft_basis]

theorem freeAttachD_mul_pos (gd : GroupData) (a₀ : gd.G) {p q : Nat}
    (x : FreeVec k (Word gd.G (p + 1))) (y : FreeVec k (Word gd.G (q + 1))) :
    freeAttachD k gd a₀ (p + q + 1)
      (shiftN (C := fun i => FreeVec k (Word gd.G i))
        (congrArg (· + 1) (Nat.add_right_comm p 1 q))
        (freeAttachMul k (p := p + 1) (q := q + 1) x y)) =
      FreeVec.add
        (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p x) y)
        (signN (FreeVec.mod k (Word gd.G (p + q + 1))) (p + 1)
          (shiftN (C := fun i => FreeVec k (Word gd.G i))
            (Nat.add_right_comm p 1 q)
            (freeAttachMul k (p := p + 1) (q := q) x (freeAttachD k gd a₀ q y)))) := by
  let M := FreeVec.mod k (Word gd.G (p + q + 1))
  let h1 := congrArg (· + 1) (Nat.add_right_comm p 1 q)
  let h2 := Nat.add_right_comm p 1 q
  have h_basis : ∀ (u : Word gd.G (p + 1)) (v : Word gd.G (q + 1)),
      freeAttachD k gd a₀ (p + q + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1
          (freeAttachMul k (p := p + 1) (q := q + 1) (FreeVec.basis u) (FreeVec.basis v))) =
        FreeVec.add
          (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p (FreeVec.basis u)) (FreeVec.basis v))
          (signN M (p + 1)
            (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2
              (freeAttachMul k (p := p + 1) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q (FreeVec.basis v))))) := by
    intro u v
    rw [freeAttachMul_basis, freeAttachD_basis, freeAttachD_basis, freeAttachMul_basis_left]
    exact wordD_mul_pos k gd a₀ u v
  have h_u : ∀ (u : Word gd.G (p + 1)),
      freeAttachD k gd a₀ (p + q + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1
          (freeAttachMul k (p := p + 1) (q := q + 1) (FreeVec.basis u) y)) =
        FreeVec.add
          (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p (FreeVec.basis u)) y)
          (signN M (p + 1)
            (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2
              (freeAttachMul k (p := p + 1) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q y)))) := by
    intro u
    have eq1 := FreeVec.linExt_unique M
      (fun v => freeAttachD k gd a₀ (p + q + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1
          (freeAttachMul k (p := p + 1) (q := q + 1) (FreeVec.basis u) (FreeVec.basis v))))
      (fun w => freeAttachD k gd a₀ (p + q + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1
          (freeAttachMul k (p := p + 1) (q := q + 1) (FreeVec.basis u) w)))
      (by
        have hz : freeAttachMul k (p := p + 1) (q := q + 1) (FreeVec.basis u) FreeVec.zero = FreeVec.zero := by
          rw [freeAttachMul_basis_left]; rfl
        rw [hz, shiftN_freeVec_zero]; rfl)
      (fun w₁ w₂ => by rw [freeAttachMul_add_right, shiftN_freeVec_add, freeAttachD_add])
      (fun c w => by rw [freeAttachMul_smul_right, shiftN_freeVec_smul, freeAttachD_smul])
      (fun _ => rfl) y
    have eq2 := FreeVec.linExt_unique M
      (fun v => FreeVec.add
        (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p (FreeVec.basis u)) (FreeVec.basis v))
        (signN M (p + 1)
          (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2
            (freeAttachMul k (p := p + 1) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q (FreeVec.basis v))))))
      (fun w => FreeVec.add
        (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p (FreeVec.basis u)) w)
        (signN M (p + 1)
          (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2
            (freeAttachMul k (p := p + 1) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q w)))))
      (by
        have hz1 : freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p (FreeVec.basis u)) FreeVec.zero =
            FreeVec.zero := by
          unfold freeAttachMul FreeVec.bilinExt
          have h0 : ∀ w' : Word gd.G p,
              FreeVec.linExt M (fun v => FreeVec.basis (wordMul gd (p := p) (q := q + 1) w' v)) FreeVec.zero = FreeVec.zero :=
            fun _ => rfl
          rw [FreeVec.linExt_congr M _ (fun _ => FreeVec.zero) h0]
          symm
          exact FreeVec.linExt_unique M (fun _ => FreeVec.zero) (fun _ => FreeVec.zero) rfl
            (fun _ _ => (M.zero_add FreeVec.zero).symm)
            (fun c _ => (m_smul_zero M c).symm)
            (fun _ => rfl) _
        have hz2 : freeAttachMul k (p := p + 1) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q FreeVec.zero) =
            FreeVec.zero := by
          rw [freeAttachMul_basis_left]; rfl
        rw [hz1, hz2, shiftN_freeVec_zero, signN_zero_vec, FreeVec.zero_add])
      (fun w₁ w₂ => by
        rw [freeAttachMul_add_right, freeAttachD_add, freeAttachMul_add_right,
            shiftN_freeVec_add, signN_add]
        change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
        rw [M.add_assoc, ← M.add_assoc (freeAttachMul k (p := p) (q := q + 1) _ w₂),
            M.add_comm (freeAttachMul k (p := p) (q := q + 1) _ w₂), M.add_assoc, ← M.add_assoc])
      (fun c w => by
        rw [freeAttachMul_smul_right, freeAttachD_smul, freeAttachMul_smul_right,
            shiftN_freeVec_smul, signN_smul, M.smul_add])
      (fun _ => rfl) y
    rw [eq1, eq2]
    exact FreeVec.linExt_congr M _ _ (h_basis u) y
  have eq1 := FreeVec.linExt_unique M
    (fun u => freeAttachD k gd a₀ (p + q + 1)
      (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1
        (freeAttachMul k (p := p + 1) (q := q + 1) (FreeVec.basis u) y)))
    (fun w => freeAttachD k gd a₀ (p + q + 1)
      (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1
        (freeAttachMul k (p := p + 1) (q := q + 1) w y)))
    (by
      change freeAttachD k gd a₀ (p + q + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h1 FreeVec.zero) = FreeVec.zero
      rw [shiftN_freeVec_zero]; rfl)
    (fun w₁ w₂ => by rw [freeAttachMul_add_left, shiftN_freeVec_add, freeAttachD_add])
    (fun c w => by rw [freeAttachMul_smul_left, shiftN_freeVec_smul, freeAttachD_smul])
    (fun _ => rfl) x
  have eq2 := FreeVec.linExt_unique M
    (fun u => FreeVec.add
      (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p (FreeVec.basis u)) y)
      (signN M (p + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2
          (freeAttachMul k (p := p + 1) (q := q) (FreeVec.basis u) (freeAttachD k gd a₀ q y)))))
    (fun w => FreeVec.add
      (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p w) y)
      (signN M (p + 1)
        (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2
          (freeAttachMul k (p := p + 1) (q := q) w (freeAttachD k gd a₀ q y)))))
    (by
      change FreeVec.add FreeVec.zero
        (signN M (p + 1) (shiftN (C := fun i => FreeVec k (Word gd.G i)) h2 FreeVec.zero)) =
        FreeVec.zero
      rw [shiftN_freeVec_zero, signN_zero_vec, FreeVec.zero_add])
    (fun w₁ w₂ => by
      rw [freeAttachD_add, freeAttachMul_add_left, freeAttachMul_add_left,
          shiftN_freeVec_add, signN_add]
      change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
      rw [M.add_assoc, ← M.add_assoc (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p w₂) y),
          M.add_comm (freeAttachMul k (p := p) (q := q + 1) (freeAttachD k gd a₀ p w₂) y),
          M.add_assoc, ← M.add_assoc])
    (fun c w => by
      rw [freeAttachD_smul, freeAttachMul_smul_left, freeAttachMul_smul_left,
          shiftN_freeVec_smul, signN_smul, M.smul_add])
    (fun _ => rfl) x
  rw [eq1, eq2]
  exact FreeVec.linExt_congr M _ _ h_u x

theorem freeAttachD_mapSnoc (gd : GroupData) (a₀ : gd.G) :
    ∀ (n : Nat) (g : gd.G) (x : FreeVec k (Word gd.G n)),
      freeAttachD k gd a₀ n (mapSnoc k g x) =
        match n, x with
        | 0, x =>
          FreeVec.add (mapMulRight k (gd.mul a₀ g) x) (FreeVec.neg (mapMulRight k g x))
        | m + 1, x =>
          FreeVec.add
            (mapSnoc k g (freeAttachD k gd a₀ m x))
            (signN (FreeVec.mod k (Word gd.G (m + 1))) (m + 1)
              (FreeVec.add (mapMulRight k (gd.mul a₀ g) x) (FreeVec.neg (mapMulRight k g x)))) := by
  intro n g x
  cases n with
  | zero =>
    let M := FreeVec.mod k (Word gd.G 0)
    have eq1 := FreeVec.linExt_unique M
      (fun w => wordD k gd a₀ 0 (Word.snoc w g))
      (fun u => freeAttachD k gd a₀ 0 (mapSnoc k g u))
      rfl
      (fun u₁ u₂ => by rw [mapSnoc_add]; exact FreeVec.linExt_add _ _ _ _)
      (fun c u => by rw [mapSnoc_smul]; exact FreeVec.linExt_smul _ _ _ _)
      (fun w => by rw [mapSnoc_basis]; exact FreeVec.linExt_basis _ _ _) x
    have eq2 := FreeVec.linExt_unique M
      (fun w => FreeVec.add (FreeVec.basis (wordMulRight gd w (gd.mul a₀ g)))
        (FreeVec.neg (FreeVec.basis (wordMulRight gd w g))))
      (fun u => FreeVec.add (mapMulRight k (gd.mul a₀ g) u) (FreeVec.neg (mapMulRight k g u)))
      (by
        change M.add M.zero (M.neg M.zero) = M.zero
        rw [m_neg_zero, M.zero_add])
      (fun u₁ u₂ => by
        rw [mapMulRight_add, mapMulRight_add, FreeVec.neg_add]
        change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
        rw [M.add_assoc, ← M.add_assoc (mapMulRight k (gd.mul a₀ g) u₂),
            M.add_comm (mapMulRight k (gd.mul a₀ g) u₂), M.add_assoc, ← M.add_assoc])
      (fun c u => by
        rw [mapMulRight_smul, mapMulRight_smul, ← FreeVec.smul_neg, ← FreeVec.smul_add])
      (fun w => by rw [mapMulRight_basis, mapMulRight_basis]) x
    dsimp only
    rw [eq1, eq2]
    apply FreeVec.linExt_congr
    intro w
    cases w with
    | single g₀ => simp only [wordD, wordMulRight, gd.mul_assoc]
  | succ m =>
    let M := FreeVec.mod k (Word gd.G (m + 1))
    have eq1 := FreeVec.linExt_unique M
      (fun w => wordD k gd a₀ (m + 1) (Word.snoc w g))
      (fun u => freeAttachD k gd a₀ (m + 1) (mapSnoc k g u))
      rfl
      (fun u₁ u₂ => by rw [mapSnoc_add]; exact FreeVec.linExt_add _ _ _ _)
      (fun c u => by rw [mapSnoc_smul]; exact FreeVec.linExt_smul _ _ _ _)
      (fun w => by rw [mapSnoc_basis]; exact FreeVec.linExt_basis _ _ _) x
    have eq2 := FreeVec.linExt_unique M
      (fun w => FreeVec.add
        (mapSnoc k g (wordD k gd a₀ m w))
        (signN M (m + 1)
          (FreeVec.add (FreeVec.basis (wordMulRight gd w (gd.mul a₀ g)))
            (FreeVec.neg (FreeVec.basis (wordMulRight gd w g))))))
      (fun u => FreeVec.add
        (mapSnoc k g (freeAttachD k gd a₀ m u))
        (signN M (m + 1)
          (FreeVec.add (mapMulRight k (gd.mul a₀ g) u) (FreeVec.neg (mapMulRight k g u)))))
      (by
        change FreeVec.add FreeVec.zero (signN M (m + 1) (FreeVec.add FreeVec.zero (FreeVec.neg FreeVec.zero))) = FreeVec.zero
        rw [FreeVec.neg_zero, FreeVec.zero_add, FreeVec.zero_add]
        exact signN_zero_vec M (m + 1))
      (fun u₁ u₂ => by
        rw [freeAttachD_add, mapSnoc_add, mapMulRight_add, mapMulRight_add, FreeVec.neg_add]
        have hinner : FreeVec.add (FreeVec.add (mapMulRight k (gd.mul a₀ g) u₁) (mapMulRight k (gd.mul a₀ g) u₂))
            (FreeVec.add (FreeVec.neg (mapMulRight k g u₁)) (FreeVec.neg (mapMulRight k g u₂))) =
            FreeVec.add (FreeVec.add (mapMulRight k (gd.mul a₀ g) u₁) (FreeVec.neg (mapMulRight k g u₁)))
              (FreeVec.add (mapMulRight k (gd.mul a₀ g) u₂) (FreeVec.neg (mapMulRight k g u₂))) := by
          rw [FreeVec.add_assoc, ← FreeVec.add_assoc (mapMulRight k (gd.mul a₀ g) u₂),
              FreeVec.add_comm (mapMulRight k (gd.mul a₀ g) u₂), FreeVec.add_assoc, ← FreeVec.add_assoc]
        rw [hinner, signN_add]
        change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
        rw [M.add_assoc, ← M.add_assoc (mapSnoc k g (freeAttachD k gd a₀ m u₂)),
            M.add_comm (mapSnoc k g (freeAttachD k gd a₀ m u₂)), M.add_assoc, ← M.add_assoc])
      (fun c u => by
        rw [freeAttachD_smul, mapSnoc_smul, mapMulRight_smul, mapMulRight_smul,
            ← FreeVec.smul_neg, ← FreeVec.smul_add, signN_smul, ← FreeVec.smul_add])
      (fun w => by
        rw [freeAttachD_basis, mapMulRight_basis, mapMulRight_basis]) x
    dsimp only
    rw [eq1, eq2]
    rfl

theorem freeAttachD_sq (gd : GroupData) (a₀ : gd.G) :
    ∀ (n : Nat) (x : FreeVec k (Word gd.G (n + 2))),
      freeAttachD k gd a₀ n (freeAttachD k gd a₀ (n + 1) x) = FreeVec.zero := by
  intro n
  induction n with
  | zero =>
    intro x
    let M := FreeVec.mod k (Word gd.G 0)
    have h_basis : ∀ (w : Word gd.G 2),
        freeAttachD k gd a₀ 0 (wordD k gd a₀ 1 w) = FreeVec.zero := by
      intro w
      cases w with
      | snoc v g =>
        simp only [wordD]
        rw [freeAttachD_add, freeAttachD_mapSnoc]; dsimp only
        have hs1 : signN (FreeVec.mod k (Word gd.G 1)) 1
            (FreeVec.add (FreeVec.basis (wordMulRight gd v (gd.mul a₀ g)))
              (FreeVec.neg (FreeVec.basis (wordMulRight gd v g)))) =
            FreeVec.neg (FreeVec.add (FreeVec.basis (wordMulRight gd v (gd.mul a₀ g)))
              (FreeVec.neg (FreeVec.basis (wordMulRight gd v g)))) := rfl
        rw [hs1, freeAttachD_neg, freeAttachD_add, freeAttachD_neg,
            freeAttachD_basis, freeAttachD_basis,
            wordD_mulRight, wordD_mulRight]
        exact m_add_right_neg M _
    have eq1 := FreeVec.linExt_unique M
      (fun w => freeAttachD k gd a₀ 0 (wordD k gd a₀ 1 w))
      (fun u => freeAttachD k gd a₀ 0 (freeAttachD k gd a₀ 1 u))
      rfl
      (fun u₁ u₂ => by rw [freeAttachD_add, freeAttachD_add])
      (fun c u => by rw [freeAttachD_smul, freeAttachD_smul])
      (fun w => by rw [freeAttachD_basis]) x
    rw [eq1, FreeVec.linExt_congr M _ (fun _ => FreeVec.zero) h_basis]
    symm
    apply FreeVec.linExt_unique M (fun _ => FreeVec.zero) (fun _ => FreeVec.zero) rfl
    · intro _ _; exact (M.zero_add FreeVec.zero).symm
    · intro c _; exact (m_smul_zero M c).symm
    · intro _; rfl
  | succ m ih =>
    intro x
    let M := FreeVec.mod k (Word gd.G (m + 1))
    have h_basis : ∀ (w : Word gd.G (m + 3)),
        freeAttachD k gd a₀ (m + 1) (wordD k gd a₀ (m + 2) w) = FreeVec.zero := by
      intro w
      cases w with
      | snoc v g =>
        simp only [wordD]
        rw [freeAttachD_add, freeAttachD_mapSnoc]; dsimp only
        have hih : freeAttachD k gd a₀ m (wordD k gd a₀ (m + 1) v) = FreeVec.zero := by
          have := ih (FreeVec.basis v)
          rw [freeAttachD_basis] at this
          exact this
        rw [hih, mapSnoc_zero, FreeVec.zero_add]
        have hd_sign : freeAttachD k gd a₀ (m + 1)
            (signN (FreeVec.mod k (Word gd.G (m + 2))) (m + 2)
              (FreeVec.add (FreeVec.basis (wordMulRight gd v (gd.mul a₀ g)))
                (FreeVec.neg (FreeVec.basis (wordMulRight gd v g))))) =
            signN M (m + 2)
              (FreeVec.add (mapMulRight k (gd.mul a₀ g) (wordD k gd a₀ (m + 1) v))
                (FreeVec.neg (mapMulRight k g (wordD k gd a₀ (m + 1) v)))) := by
          unfold signN
          rcases nat_mod2_cases (m + 2) with h0 | h1
          · simp only [h0, ↓reduceIte]
            rw [freeAttachD_add, freeAttachD_neg, freeAttachD_basis,
                freeAttachD_basis, wordD_mulRight, wordD_mulRight]
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
            rw [freeAttachD_neg, freeAttachD_add, freeAttachD_neg, freeAttachD_basis,
                freeAttachD_basis, wordD_mulRight, wordD_mulRight]
        rw [hd_sign, signN_succ (m := m + 1)]
        exact FreeVec.add_right_neg (α := Word gd.G (m + 1)) _
    have eq1 := FreeVec.linExt_unique M
      (fun w => freeAttachD k gd a₀ (m + 1) (wordD k gd a₀ (m + 2) w))
      (fun u => freeAttachD k gd a₀ (m + 1) (freeAttachD k gd a₀ (m + 2) u))
      rfl
      (fun u₁ u₂ => by rw [freeAttachD_add, freeAttachD_add])
      (fun c u => by rw [freeAttachD_smul, freeAttachD_smul])
      (fun w => by rw [freeAttachD_basis]) x
    rw [eq1, FreeVec.linExt_congr M _ (fun _ => FreeVec.zero) h_basis]
    symm
    apply FreeVec.linExt_unique M (fun _ => FreeVec.zero) (fun _ => FreeVec.zero) rfl
    · intro _ _; exact (M.zero_add FreeVec.zero).symm
    · intro c _; exact (m_smul_zero M c).symm
    · intro _; rfl

def mkFreeAttachDga (gd : GroupData) (a₀ : gd.G) : DGA k where
  mod n := FreeVec.mod k (Word gd.G n)
  one := FreeVec.basis (Word.single gd.one)
  mul := freeAttachMul k
  d := freeAttachD k gd a₀
  mul_add_left := freeAttachMul_add_left k
  mul_add_right := freeAttachMul_add_right k
  mul_smul_left := freeAttachMul_smul_left k
  mul_smul_right := freeAttachMul_smul_right k
  one_mul {n} x := by
    let M := FreeVec.mod k (Word gd.G n)
    have h0 : freeAttachMul k (p := 0) (q := n) (FreeVec.basis (Word.single gd.one)) FreeVec.zero = FreeVec.zero := by
      rw [freeAttachMul_basis_left]; rfl
    have hsh0 : shiftN (C := fun i => FreeVec k (Word gd.G i)) (Nat.zero_add n) FreeVec.zero =
        FreeVec.zero := shiftN_freeVec_zero k (Nat.zero_add n)
    have eq1 := FreeVec.linExt_unique M
      (fun w => shiftN (C := fun i => FreeVec k (Word gd.G i)) (Nat.zero_add n)
        (FreeVec.basis (wordMul gd (Word.single gd.one) w)))
      (fun u => shiftN (C := fun i => FreeVec k (Word gd.G i)) (Nat.zero_add n)
        (freeAttachMul k (FreeVec.basis (Word.single gd.one)) u))
      (by rw [h0, hsh0])
      (fun u₁ u₂ => by rw [freeAttachMul_add_right, shiftN_freeVec_add])
      (fun c u => by rw [freeAttachMul_smul_right, shiftN_freeVec_smul])
      (fun w => by rw [freeAttachMul_basis]) x
    have eq2 := FreeVec.linExt_unique M FreeVec.basis id rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) x
    have hcongr : ∀ w, shiftN (C := fun i => FreeVec k (Word gd.G i)) (Nat.zero_add n)
        (FreeVec.basis (wordMul gd (Word.single gd.one) w)) = FreeVec.basis w := by
      intro w
      rw [shiftN_freeVec_basis, wordMul_single_one_left]
    exact (eq1.trans (FreeVec.linExt_congr M _ _ hcongr x)).trans eq2.symm
  mul_one {n} x := by
    let M := FreeVec.mod k (Word gd.G n)
    have eq1 := FreeVec.linExt_unique M
      (fun w => FreeVec.basis (wordMulRight gd w gd.one))
      (fun u => freeAttachMul k u (FreeVec.basis (Word.single gd.one)))
      rfl
      (fun u₁ u₂ => freeAttachMul_add_left k u₁ u₂ _)
      (fun c u => freeAttachMul_smul_left k c u _)
      (fun w => by rw [freeAttachMul_basis]; rfl) x
    have eq2 := FreeVec.linExt_unique M FreeVec.basis id rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) x
    have hcongr : ∀ w : Word gd.G n, FreeVec.basis (k := k) (wordMulRight gd w gd.one) = FreeVec.basis w := by
      intro w; rw [wordMulRight_one]
    exact (eq1.trans (FreeVec.linExt_congr M _ _ hcongr x)).trans eq2.symm
  mul_assoc {p q r} x y z := by
    let M := FreeVec.mod k (Word gd.G (p + (q + r)))
    let h := Nat.add_assoc p q r
    have h_abc : ∀ (u : Word gd.G p) (v : Word gd.G q) (w : Word gd.G r),
        shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)) (FreeVec.basis w)) =
          freeAttachMul k (FreeVec.basis u) (freeAttachMul k (FreeVec.basis v) (FreeVec.basis w)) := by
      intro u v w
      simp only [freeAttachMul_basis, shiftN_freeVec_basis, wordMul_assoc]
    have h_ab : ∀ (u : Word gd.G p) (v : Word gd.G q),
        shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)) z) =
          freeAttachMul k (FreeVec.basis u) (freeAttachMul k (FreeVec.basis v) z) := by
      intro u v
      have eq1 := FreeVec.linExt_unique M
        (fun w => shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)) (FreeVec.basis w)))
        (fun t => shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)) t))
        (by
          rw [freeAttachMul_basis, freeAttachMul_basis_left]
          exact shiftN_freeVec_zero k h)
        (fun t₁ t₂ => by rw [freeAttachMul_add_right, shiftN_freeVec_add])
        (fun c t => by rw [freeAttachMul_smul_right, shiftN_freeVec_smul])
        (fun _ => rfl) z
      have eq2 := FreeVec.linExt_unique M
        (fun w => freeAttachMul k (FreeVec.basis u) (freeAttachMul k (FreeVec.basis v) (FreeVec.basis w)))
        (fun t => freeAttachMul k (FreeVec.basis u) (freeAttachMul k (FreeVec.basis v) t))
        (by
          rw [freeAttachMul_basis_left]
          change freeAttachMul k (FreeVec.basis u) FreeVec.zero = FreeVec.zero
          rw [freeAttachMul_basis_left]; rfl)
        (fun t₁ t₂ => by rw [freeAttachMul_add_right, freeAttachMul_add_right])
        (fun c t => by rw [freeAttachMul_smul_right, freeAttachMul_smul_right])
        (fun _ => rfl) z
      rw [eq1, eq2]
      exact FreeVec.linExt_congr M _ _ (h_abc u v) z
    have h_a : ∀ (u : Word gd.G p),
        shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) y) z) =
          freeAttachMul k (FreeVec.basis u) (freeAttachMul k y z) := by
      intro u
      have eq1 := FreeVec.linExt_unique M
        (fun v => shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)) z))
        (fun t => shiftN (C := fun i => FreeVec k (Word gd.G i)) h
          (freeAttachMul k (freeAttachMul k (FreeVec.basis u) t) z))
        (by
          rw [freeAttachMul_basis_left]
          exact shiftN_freeVec_zero k h)
        (fun t₁ t₂ => by
          rw [freeAttachMul_add_right, freeAttachMul_add_left, shiftN_freeVec_add])
        (fun c t => by
          rw [freeAttachMul_smul_right, freeAttachMul_smul_left, shiftN_freeVec_smul])
        (fun _ => rfl) y
      have eq2 := FreeVec.linExt_unique M
        (fun v => freeAttachMul k (FreeVec.basis u) (freeAttachMul k (FreeVec.basis v) z))
        (fun t => freeAttachMul k (FreeVec.basis u) (freeAttachMul k t z))
        (by
          change freeAttachMul k (FreeVec.basis u) FreeVec.zero = FreeVec.zero
          rw [freeAttachMul_basis_left]; rfl)
        (fun t₁ t₂ => by rw [freeAttachMul_add_left, freeAttachMul_add_right])
        (fun c t => by rw [freeAttachMul_smul_left, freeAttachMul_smul_right])
        (fun _ => rfl) y
      rw [eq1, eq2]
      exact FreeVec.linExt_congr M _ _ (h_ab u) y
    have eq1 := FreeVec.linExt_unique M
      (fun u => shiftN (C := fun i => FreeVec k (Word gd.G i)) h
        (freeAttachMul k (freeAttachMul k (FreeVec.basis u) y) z))
      (fun t => shiftN (C := fun i => FreeVec k (Word gd.G i)) h
        (freeAttachMul k (freeAttachMul k t y) z))
      (by
        exact shiftN_freeVec_zero k h)
      (fun t₁ t₂ => by
        rw [freeAttachMul_add_left, freeAttachMul_add_left, shiftN_freeVec_add])
      (fun c t => by
        rw [freeAttachMul_smul_left, freeAttachMul_smul_left, shiftN_freeVec_smul])
      (fun _ => rfl) x
    have eq2 := FreeVec.linExt_unique M
      (fun u => freeAttachMul k (FreeVec.basis u) (freeAttachMul k y z))
      (fun t => freeAttachMul k t (freeAttachMul k y z))
      rfl
      (fun t₁ t₂ => freeAttachMul_add_left k t₁ t₂ _)
      (fun c t => freeAttachMul_smul_left k c t _)
      (fun _ => rfl) x
    rw [eq1, eq2]
    exact FreeVec.linExt_congr M _ _ h_a x
  d_add n := FreeVec.linExt_add _ _
  d_smul n := FreeVec.linExt_smul _ _
  d_sq := freeAttachD_sq k gd a₀
  d_mul_0_r := freeAttachD_mul_0_r k gd a₀
  d_mul_l_0 := freeAttachD_mul_l_0 k gd a₀
  d_mul_pos := freeAttachD_mul_pos k gd a₀

def freeAttachIncl (gd : GroupData) (a₀ : gd.G) :
    DgaHom (mkGroupAlgDga k gd) (mkFreeAttachDga k gd a₀) where
  toFun n :=
    match n with
    | 0 => FreeVec.linExt (FreeVec.mod k (Word gd.G 0)) (fun g => FreeVec.basis (Word.single g))
    | m + 1 => fun _ => FreeVec.zero
  map_add n x y := by
    cases n with
    | zero => exact FreeVec.linExt_add _ _ x y
    | succ m => exact ((FreeVec.mod k (Word gd.G (m + 1))).zero_add FreeVec.zero).symm
  map_smul n c x := by
    cases n with
    | zero => exact FreeVec.linExt_smul _ _ c x
    | succ m => exact (m_smul_zero (FreeVec.mod k (Word gd.G (m + 1))) c).symm
  map_one := FreeVec.linExt_basis _ _ gd.one
  map_mul {p q} x y := by
    cases p <;> cases q
    · dsimp only [mkGroupAlgDga] at x y
      let M := FreeVec.mod k (Word gd.G 0)
      let f := FreeVec.linExt M (fun g => FreeVec.basis (Word.single g))
      have f_add : ∀ u₁ u₂, f (FreeVec.add u₁ u₂) = FreeVec.add (f u₁) (f u₂) := FreeVec.linExt_add M _
      have f_smul : ∀ c u, f (FreeVec.smul c u) = FreeVec.smul c (f u) := FreeVec.linExt_smul M _
      change f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) x y) =
        freeAttachMul k (f x) (f y)
      have h_ab : ∀ a b,
          f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
            (FreeVec.basis a) (FreeVec.basis b)) =
          freeAttachMul k (f (FreeVec.basis a)) (f (FreeVec.basis b)) := by
        intro a b
        simp only [f, FreeVec.bilinExt_basis, FreeVec.linExt_basis]
        rfl
      have h_a : ∀ a,
          f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
            (FreeVec.basis a) y) =
          freeAttachMul k (f (FreeVec.basis a)) (f y) := by
        intro a
        have eq1 := FreeVec.linExt_unique M
          (fun b => f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
            (FreeVec.basis a) (FreeVec.basis b)))
          (fun w => f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
            (FreeVec.basis a) w))
          (by
            have h0 : FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
                (FreeVec.basis a) FreeVec.zero = FreeVec.zero := by
              unfold FreeVec.bilinExt; rw [FreeVec.linExt_basis]; rfl
            rw [h0]; rfl)
          (fun w₁ w₂ => by rw [FreeVec.bilinExt_add_right, f_add])
          (fun c w => by rw [FreeVec.bilinExt_smul_right, f_smul])
          (fun _ => rfl) y
        have eq2 := FreeVec.linExt_unique M
          (fun b => freeAttachMul k (f (FreeVec.basis a)) (f (FreeVec.basis b)))
          (fun w => freeAttachMul k (f (FreeVec.basis a)) (f w))
          (by
            change freeAttachMul k (f (FreeVec.basis a)) FreeVec.zero = FreeVec.zero
            simp only [f, FreeVec.linExt_basis]; rw [freeAttachMul_basis_left]; rfl)
          (fun w₁ w₂ => by rw [f_add]; exact freeAttachMul_add_right k _ _ _)
          (fun c w => by rw [f_smul]; exact freeAttachMul_smul_right k c _ _)
          (fun _ => rfl) y
        rw [eq1, eq2]
        exact FreeVec.linExt_congr M _ _ (h_ab a) y
      have eq1 := FreeVec.linExt_unique M
        (fun a => f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
          (FreeVec.basis a) y))
        (fun w => f (FreeVec.bilinExt (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b))
          w y))
        rfl
        (fun w₁ w₂ => by rw [FreeVec.bilinExt_add_left, f_add])
        (fun c w => by rw [FreeVec.bilinExt_smul_left, f_smul])
        (fun _ => rfl) x
      have eq2 := FreeVec.linExt_unique M
        (fun a => freeAttachMul k (f (FreeVec.basis a)) (f y))
        (fun w => freeAttachMul k (f w) (f y))
        rfl
        (fun w₁ w₂ => by rw [f_add]; exact freeAttachMul_add_left k _ _ _)
        (fun c w => by rw [f_smul]; exact freeAttachMul_smul_left k c _ _)
        (fun _ => rfl) x
      rw [eq1, eq2]
      exact FreeVec.linExt_congr M _ _ h_a x
    · exact (dga_mul_zero_right (R := mkFreeAttachDga k gd a₀) (p := 0) (q := _ + 1) _).symm
    · exact (dga_mul_zero_left (R := mkFreeAttachDga k gd a₀) (p := _ + 1) (q := 0) _).symm
    · exact (dga_mul_zero_left (R := mkFreeAttachDga k gd a₀) (p := _ + 1) (q := _ + 1) _).symm
  map_d n _ := by
    cases n <;> rfl

/-- Evaluation of words in a target DGA `T` given `φ : k[G] → T` and `t₁ ∈ T_1`. -/
def evalWord {gd : GroupData} {T : DGA k}
    (φ : DgaHom (mkGroupAlgDga k gd) T) (t₁ : (T.mod 1).Carrier) :
    ∀ (n : Nat), Word gd.G n → (T.mod n).Carrier
  | 0, Word.single g => φ.toFun 0 (FreeVec.basis g)
  | n + 1, Word.snoc w g =>
    T.mul (p := n + 1) (q := 0) (T.mul (p := n) (q := 1) (evalWord φ t₁ n w) t₁) (φ.toFun 0 (FreeVec.basis g))

theorem evalWord_mulRight {gd : GroupData} {T : DGA k}
    (φ : DgaHom (mkGroupAlgDga k gd) T) (t₁ : (T.mod 1).Carrier)
    {p : Nat} (w : Word gd.G p) (g : gd.G) :
    evalWord k φ t₁ p (wordMulRight gd w g) =
      T.mul (evalWord k φ t₁ p w) (φ.toFun 0 (FreeVec.basis g)) := by
  cases w with
  | single g₀ =>
    simp only [wordMulRight, evalWord]
    have hmul := φ.map_mul (p := 0) (q := 0) (FreeVec.basis g₀) (FreeVec.basis g)
    have hbm : (mkGroupAlgDga k gd).mul (p := 0) (q := 0) (FreeVec.basis g₀) (FreeVec.basis g) =
        FreeVec.basis (gd.mul g₀ g) :=
      FreeVec.bilinExt_basis (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) g₀ g
    rw [hbm] at hmul
    exact hmul
  | snoc v g₁ =>
    simp only [wordMulRight, evalWord]
    have hmul := φ.map_mul (p := 0) (q := 0) (FreeVec.basis g₁) (FreeVec.basis g)
    have hbm : (mkGroupAlgDga k gd).mul (p := 0) (q := 0) (FreeVec.basis g₁) (FreeVec.basis g) =
        FreeVec.basis (gd.mul g₁ g) :=
      FreeVec.bilinExt_basis (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) g₁ g
    rw [hbm] at hmul
    rw [hmul, ← T.mul_assoc]
    rfl

theorem evalWord_mul {gd : GroupData} {T : DGA k}
    (φ : DgaHom (mkGroupAlgDga k gd) T) (t₁ : (T.mod 1).Carrier)
    {p q : Nat} (u : Word gd.G p) (v : Word gd.G q) :
    evalWord k φ t₁ (p + q) (wordMul gd u v) =
      T.mul (evalWord k φ t₁ p u) (evalWord k φ t₁ q v) := by
  induction v with
  | single g => exact evalWord_mulRight k φ t₁ u g
  | @snoc m v' g ih =>
    change T.mul (p := (p + m) + 1) (q := 0)
        (T.mul (p := p + m) (q := 1) (evalWord k φ t₁ (p + m) (wordMul gd u v')) t₁)
        (φ.toFun 0 (FreeVec.basis g)) =
      T.mul (p := p) (q := m + 1) (evalWord k φ t₁ p u)
        (T.mul (p := m + 1) (q := 0)
          (T.mul (p := m) (q := 1) (evalWord k φ t₁ m v') t₁)
          (φ.toFun 0 (FreeVec.basis g)))
    rw [ih]
    have h1 : T.mul (p := p + m) (q := 1)
        (T.mul (p := p) (q := m) (evalWord k φ t₁ p u) (evalWord k φ t₁ m v')) t₁ =
        T.mul (p := p) (q := m + 1) (evalWord k φ t₁ p u)
          (T.mul (p := m) (q := 1) (evalWord k φ t₁ m v') t₁) :=
      T.mul_assoc (p := p) (q := m) (r := 1) (evalWord k φ t₁ p u) (evalWord k φ t₁ m v') t₁
    have h2 : T.mul (p := p + (m + 1)) (q := 0)
        (T.mul (p := p) (q := m + 1) (evalWord k φ t₁ p u)
          (T.mul (p := m) (q := 1) (evalWord k φ t₁ m v') t₁))
        (φ.toFun 0 (FreeVec.basis g)) =
        T.mul (p := p) (q := (m + 1) + 0) (evalWord k φ t₁ p u)
          (T.mul (p := m + 1) (q := 0)
            (T.mul (p := m) (q := 1) (evalWord k φ t₁ m v') t₁)
            (φ.toFun 0 (FreeVec.basis g))) :=
      T.mul_assoc (p := p) (q := m + 1) (r := 0) (evalWord k φ t₁ p u)
        (T.mul (p := m) (q := 1) (evalWord k φ t₁ m v') t₁) (φ.toFun 0 (FreeVec.basis g))
    rw [h1]
    exact h2

theorem evalWord_d {gd : GroupData} {a₀ : gd.G} {T : DGA k}
    (φ : DgaHom (mkGroupAlgDga k gd) T) (t₁ : (T.mod 1).Carrier)
    (ht₁ : T.d 0 t₁ =
      φ.toFun 0 (FreeVec.add (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one)))) :
    ∀ (n : Nat) (w : Word gd.G (n + 1)),
      FreeVec.linExt (T.mod n) (evalWord k φ t₁ n) (wordD k gd a₀ n w) =
        T.d n (evalWord k φ t₁ (n + 1) w) := by
  intro n
  induction n with
  | zero =>
    intro w
    cases w with
    | snoc v g =>
      cases v with
      | single g₀ =>
        simp only [wordD, evalWord]
        rw [FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_basis, FreeVec.linExt_basis]
        simp only [evalWord]
        rw [T.d_mul_l_0 (p := 0), T.d_mul_0_r (q := 0), ht₁]
        have hφ_sub : φ.toFun 0 (FreeVec.add (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one))) =
            (T.mod 0).add (φ.toFun 0 (FreeVec.basis a₀)) ((T.mod 0).neg T.one) := by
          have h1 := φ.map_add 0 (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one))
          have h2 := dga_hom_map_neg φ 0 (FreeVec.basis gd.one)
          have h3 : φ.toFun 0 (FreeVec.basis gd.one) = T.one := φ.map_one
          exact h1.trans (congrArg _ (h2.trans (congrArg _ h3)))
        rw [hφ_sub]
        rw [T.mul_add_right, dga_mul_neg_right, T.mul_one]
        rw [T.mul_add_left, dga_mul_neg_left]
        have h1 : φ.toFun 0 (FreeVec.basis (gd.mul (gd.mul g₀ a₀) g)) =
            T.mul (T.mul (φ.toFun 0 (FreeVec.basis g₀)) (φ.toFun 0 (FreeVec.basis a₀)))
              (φ.toFun 0 (FreeVec.basis g)) := by
          have ha := φ.map_mul (p := 0) (q := 0) (FreeVec.basis g₀) (FreeVec.basis a₀)
          have hba : (mkGroupAlgDga k gd).mul (p := 0) (q := 0) (FreeVec.basis g₀) (FreeVec.basis a₀) =
              FreeVec.basis (gd.mul g₀ a₀) :=
            FreeVec.bilinExt_basis (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) g₀ a₀
          rw [hba] at ha
          have hb := φ.map_mul (p := 0) (q := 0) (FreeVec.basis (gd.mul g₀ a₀)) (FreeVec.basis g)
          have hbb : (mkGroupAlgDga k gd).mul (p := 0) (q := 0)
              (FreeVec.basis (gd.mul g₀ a₀)) (FreeVec.basis g) =
              FreeVec.basis (gd.mul (gd.mul g₀ a₀) g) :=
            FreeVec.bilinExt_basis (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) (gd.mul g₀ a₀) g
          rw [hbb] at hb
          rw [hb, ha]
        have h2 : φ.toFun 0 (FreeVec.basis (gd.mul g₀ g)) =
            T.mul (φ.toFun 0 (FreeVec.basis g₀)) (φ.toFun 0 (FreeVec.basis g)) := by
          have hb := φ.map_mul (p := 0) (q := 0) (FreeVec.basis g₀) (FreeVec.basis g)
          have hbb : (mkGroupAlgDga k gd).mul (p := 0) (q := 0) (FreeVec.basis g₀) (FreeVec.basis g) =
              FreeVec.basis (gd.mul g₀ g) :=
            FreeVec.bilinExt_basis (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) g₀ g
          rw [hbb] at hb
          exact hb
        rw [h1, h2]
  | succ m ih =>
    intro w
    cases w with
    | snoc v g =>
      simp only [wordD, evalWord]
      rw [FreeVec.linExt_add]
      have hsnoc : ∀ u : FreeVec k (Word gd.G m),
          FreeVec.linExt (T.mod (m + 1)) (evalWord k φ t₁ (m + 1)) (mapSnoc k g u) =
            T.mul (p := m + 1) (q := 0)
              (T.mul (p := m) (q := 1) (FreeVec.linExt (T.mod m) (evalWord k φ t₁ m) u) t₁)
              (φ.toFun 0 (FreeVec.basis g)) := by
        intro u
        have eq1 := FreeVec.linExt_unique (T.mod (m + 1))
          (fun w' => evalWord k φ t₁ (m + 1) (Word.snoc w' g))
          (fun x => FreeVec.linExt (T.mod (m + 1)) (evalWord k φ t₁ (m + 1)) (mapSnoc k g x))
          rfl
          (fun x₁ x₂ => by rw [mapSnoc_add]; exact FreeVec.linExt_add _ _ _ _)
          (fun c x => by rw [mapSnoc_smul]; exact FreeVec.linExt_smul _ _ _ _)
          (fun w' => by rw [mapSnoc_basis, FreeVec.linExt_basis]) u
        have eq2 := FreeVec.linExt_unique (T.mod (m + 1))
          (fun w' => T.mul (p := m + 1) (q := 0) (T.mul (p := m) (q := 1) (evalWord k φ t₁ m w') t₁) (φ.toFun 0 (FreeVec.basis g)))
          (fun x => T.mul (p := m + 1) (q := 0) (T.mul (p := m) (q := 1) (FreeVec.linExt (T.mod m) (evalWord k φ t₁ m) x) t₁)
            (φ.toFun 0 (FreeVec.basis g)))
          (by rw [FreeVec.linExt_zero, dga_mul_zero_left, dga_mul_zero_left])
          (fun x₁ x₂ => by rw [FreeVec.linExt_add, T.mul_add_left, T.mul_add_left])
          (fun c x => by rw [FreeVec.linExt_smul, T.mul_smul_left, T.mul_smul_left])
          (fun w' => by rw [FreeVec.linExt_basis]) u
        rw [eq1, eq2]; rfl
      rw [hsnoc, ih v]
      rw [T.d_mul_l_0]
      have hdp := T.d_mul_pos (p := m) (q := 0) (evalWord k φ t₁ (m + 1) v) t₁
      have hdp_clean : T.d (m + 1) (T.mul (p := m + 1) (q := 1) (evalWord k φ t₁ (m + 1) v) t₁) =
          (T.mod (m + 1)).add
            (T.mul (p := m) (q := 1) (T.d m (evalWord k φ t₁ (m + 1) v)) t₁)
            (signN (T.mod (m + 1)) (m + 1) (T.mul (p := m + 1) (q := 0) (evalWord k φ t₁ (m + 1) v) (T.d 0 t₁))) := by
        exact hdp
      rw [hdp_clean, T.mul_add_left]
      congr 1
      have hsign_lin : FreeVec.linExt (T.mod (m + 1)) (evalWord k φ t₁ (m + 1))
          (signN (FreeVec.mod k (Word gd.G (m + 1))) (m + 1)
            (FreeVec.add (FreeVec.basis (wordMulRight gd v (gd.mul a₀ g)))
              (FreeVec.neg (FreeVec.basis (wordMulRight gd v g))))) =
          signN (T.mod (m + 1)) (m + 1)
            ((T.mod (m + 1)).add
              (evalWord k φ t₁ (m + 1) (wordMulRight gd v (gd.mul a₀ g)))
              ((T.mod (m + 1)).neg (evalWord k φ t₁ (m + 1) (wordMulRight gd v g)))) := by
        unfold signN
        rcases nat_mod2_cases (m + 1) with h0 | h1
        · simp only [h0, ↓reduceIte]
          rw [FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_basis, FreeVec.linExt_basis]
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
          rw [FreeVec.linExt_neg, FreeVec.linExt_add, FreeVec.linExt_neg,
              FreeVec.linExt_basis, FreeVec.linExt_basis]
      rw [hsign_lin]
      have hsign_mul : T.mul (p := m + 1) (q := 0) (signN (T.mod (m + 1)) (m + 1)
            (T.mul (p := m + 1) (q := 0) (evalWord k φ t₁ (m + 1) v) (T.d 0 t₁))) (φ.toFun 0 (FreeVec.basis g)) =
          signN (T.mod (m + 1)) (m + 1)
            (T.mul (p := m + 1) (q := 0) (T.mul (p := m + 1) (q := 0) (evalWord k φ t₁ (m + 1) v) (T.d 0 t₁)) (φ.toFun 0 (FreeVec.basis g))) := by
        unfold signN
        rcases nat_mod2_cases (m + 1) with h0 | h1
        · simp only [h0, ↓reduceIte]
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte, dga_mul_neg_left]
      rw [hsign_mul]
      congr 1
      rw [evalWord_mulRight, evalWord_mulRight, ht₁]
      have hφ_sub : φ.toFun 0 (FreeVec.add (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one))) =
          (T.mod 0).add (φ.toFun 0 (FreeVec.basis a₀)) ((T.mod 0).neg T.one) := by
        have h1 := φ.map_add 0 (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one))
        have h2 := dga_hom_map_neg φ 0 (FreeVec.basis gd.one)
        have h3 : φ.toFun 0 (FreeVec.basis gd.one) = T.one := φ.map_one
        exact h1.trans (congrArg _ (h2.trans (congrArg _ h3)))
      rw [hφ_sub]
      rw [T.mul_add_right, dga_mul_neg_right, T.mul_one, T.mul_add_left, dga_mul_neg_left]
      congr 1
      have hmul := φ.map_mul (p := 0) (q := 0) (FreeVec.basis a₀) (FreeVec.basis g)
      have hbm : (mkGroupAlgDga k gd).mul (p := 0) (q := 0) (FreeVec.basis a₀) (FreeVec.basis g) =
          FreeVec.basis (gd.mul a₀ g) :=
        FreeVec.bilinExt_basis (FreeVec.mod k gd.G) (fun a b => FreeVec.basis (gd.mul a b)) a₀ g
      rw [hbm] at hmul
      rw [hmul, ← T.mul_assoc]
      rfl

def mkIsFreeAttach (gd : GroupData) (a₀ : gd.G) :
    IsFreeAttach (mkGroupAlgDga k gd)
      (FreeVec.add (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one)))
      (mkFreeAttachDga k gd a₀) where
  incl := freeAttachIncl k gd a₀
  genH := FreeVec.basis (Word.snoc (Word.single gd.one) gd.one)
  d_genH := by
    change freeAttachD k gd a₀ 0 (FreeVec.basis (Word.snoc (Word.single gd.one) gd.one)) = _
    rw [freeAttachD_basis]
    simp only [wordD, gd.one_mul, gd.mul_one]
    change FreeVec.add (FreeVec.basis (Word.single a₀)) (FreeVec.neg (FreeVec.basis (Word.single gd.one))) =
      FreeVec.linExt (FreeVec.mod k (Word gd.G 0)) (fun g => FreeVec.basis (Word.single g))
        (FreeVec.add (FreeVec.basis a₀) (FreeVec.neg (FreeVec.basis gd.one)))
    rw [FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_basis, FreeVec.linExt_basis]
  universal T φ t₁ ht₁ := by
    let Φ : DgaHom (mkFreeAttachDga k gd a₀) T := {
      toFun := fun n => FreeVec.linExt (T.mod n) (evalWord k φ t₁ n)
      map_add := fun n => FreeVec.linExt_add (T.mod n) _
      map_smul := fun n => FreeVec.linExt_smul (T.mod n) _
      map_one := by
        change FreeVec.linExt (T.mod 0) (evalWord k φ t₁ 0) (FreeVec.basis (Word.single gd.one)) = T.one
        rw [FreeVec.linExt_basis]
        exact φ.map_one
      map_mul := fun {p q} x y => by
        dsimp only [mkFreeAttachDga] at x y
        let M := T.mod (p + q)
        have h_uv : ∀ (u : Word gd.G p) (v : Word gd.G q),
            FreeVec.linExt M (evalWord k φ t₁ (p + q))
              (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)) =
              T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) (FreeVec.basis u))
                (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) (FreeVec.basis v)) := by
          intro u v
          rw [freeAttachMul_basis, FreeVec.linExt_basis, FreeVec.linExt_basis, FreeVec.linExt_basis]
          exact evalWord_mul k φ t₁ u v
        have h_u : ∀ (u : Word gd.G p),
            FreeVec.linExt M (evalWord k φ t₁ (p + q))
              (freeAttachMul k (FreeVec.basis u) y) =
              T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) (FreeVec.basis u))
                (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) y) := by
          intro u
          have eq1 := FreeVec.linExt_unique M
            (fun v => FreeVec.linExt M (evalWord k φ t₁ (p + q))
              (freeAttachMul k (FreeVec.basis u) (FreeVec.basis v)))
            (fun w => FreeVec.linExt M (evalWord k φ t₁ (p + q))
              (freeAttachMul k (FreeVec.basis u) w))
            (by rw [freeAttachMul_basis_left]; rfl)
            (fun w₁ w₂ => by rw [freeAttachMul_add_right]; exact FreeVec.linExt_add _ _ _ _)
            (fun c w => by rw [freeAttachMul_smul_right]; exact FreeVec.linExt_smul _ _ _ _)
            (fun _ => rfl) y
          have eq2 := FreeVec.linExt_unique M
            (fun v => T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) (FreeVec.basis u))
              (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) (FreeVec.basis v)))
            (fun w => T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) (FreeVec.basis u))
              (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) w))
            (by rw [FreeVec.linExt_zero, dga_mul_zero_right])
            (fun w₁ w₂ => by rw [FreeVec.linExt_add, T.mul_add_right])
            (fun c w => by rw [FreeVec.linExt_smul, T.mul_smul_right])
            (fun _ => rfl) y
          rw [eq1, eq2]
          exact FreeVec.linExt_congr M _ _ (h_uv u) y
        have eq1 := FreeVec.linExt_unique M
          (fun u => FreeVec.linExt M (evalWord k φ t₁ (p + q))
            (freeAttachMul k (FreeVec.basis u) y))
          (fun w => FreeVec.linExt M (evalWord k φ t₁ (p + q)) (freeAttachMul k w y))
          rfl
          (fun w₁ w₂ => by rw [freeAttachMul_add_left]; exact FreeVec.linExt_add _ _ _ _)
          (fun c w => by rw [freeAttachMul_smul_left]; exact FreeVec.linExt_smul _ _ _ _)
          (fun _ => rfl) x
        have eq2 := FreeVec.linExt_unique M
          (fun u => T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) (FreeVec.basis u))
            (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) y))
          (fun w => T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) w)
            (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) y))
          (by rw [FreeVec.linExt_zero, dga_mul_zero_left])
          (fun w₁ w₂ => by rw [FreeVec.linExt_add, T.mul_add_left])
          (fun c w => by rw [FreeVec.linExt_smul, T.mul_smul_left])
          (fun _ => rfl) x
        change FreeVec.linExt M (evalWord k φ t₁ (p + q)) (freeAttachMul k x y) =
          T.mul (FreeVec.linExt (T.mod p) (evalWord k φ t₁ p) x)
            (FreeVec.linExt (T.mod q) (evalWord k φ t₁ q) y)
        rw [eq1, eq2]
        exact FreeVec.linExt_congr M _ _ h_u x
      map_d := fun n x => by
        dsimp only [mkFreeAttachDga] at x
        let M := T.mod n
        have eq1 := FreeVec.linExt_unique M
          (fun w => FreeVec.linExt M (evalWord k φ t₁ n) (wordD k gd a₀ n w))
          (fun u => FreeVec.linExt M (evalWord k φ t₁ n) (freeAttachD k gd a₀ n u))
          rfl
          (fun u₁ u₂ => by rw [freeAttachD_add]; exact FreeVec.linExt_add _ _ _ _)
          (fun c u => by rw [freeAttachD_smul]; exact FreeVec.linExt_smul _ _ _ _)
          (fun w => by rw [freeAttachD_basis]) x
        have eq2 := FreeVec.linExt_unique M
          (fun w => T.d n (evalWord k φ t₁ (n + 1) w))
          (fun u => T.d n (FreeVec.linExt (T.mod (n + 1)) (evalWord k φ t₁ (n + 1)) u))
          (by rw [FreeVec.linExt_zero, dga_d_zero])
          (fun u₁ u₂ => by rw [FreeVec.linExt_add, T.d_add])
          (fun c u => by rw [FreeVec.linExt_smul, T.d_smul])
          (fun w => by rw [FreeVec.linExt_basis]) x
        change FreeVec.linExt M (evalWord k φ t₁ n) (freeAttachD k gd a₀ n x) =
          T.d n (FreeVec.linExt (T.mod (n + 1)) (evalWord k φ t₁ (n + 1)) x)
        rw [eq1, eq2]
        exact FreeVec.linExt_congr M _ _ (evalWord_d k φ t₁ ht₁ n) x
    }
    refine ⟨Φ, ?_, ?_, ?_⟩
    · intro n x
      cases n with
      | zero =>
        dsimp only [mkGroupAlgDga] at x
        have eq1 := FreeVec.linExt_unique (T.mod 0)
          (fun g => φ.toFun 0 (FreeVec.basis g))
          (fun u => Φ.toFun 0 ((freeAttachIncl k gd a₀).toFun 0 u))
          (by change Φ.toFun 0 FreeVec.zero = (T.mod 0).zero; rfl)
          (fun u₁ u₂ => (congrArg (Φ.toFun 0) ((freeAttachIncl k gd a₀).map_add 0 u₁ u₂)).trans (Φ.map_add 0 _ _))
          (fun c u => (congrArg (Φ.toFun 0) ((freeAttachIncl k gd a₀).map_smul 0 c u)).trans (Φ.map_smul 0 c _))
          (fun g => by
            change FreeVec.linExt (T.mod 0) (evalWord k φ t₁ 0)
              (FreeVec.linExt (FreeVec.mod k (Word gd.G 0)) (fun g => FreeVec.basis (Word.single g))
                (FreeVec.basis g)) = _
            rw [FreeVec.linExt_basis, FreeVec.linExt_basis]; rfl) x
        have eq2 := FreeVec.linExt_unique (T.mod 0)
          (fun g => φ.toFun 0 (FreeVec.basis g))
          (fun u => φ.toFun 0 u)
          (dga_hom_map_zero φ 0)
          (fun u₁ u₂ => φ.map_add 0 u₁ u₂)
          (fun c u => φ.map_smul 0 c u)
          (fun _ => rfl) x
        rw [eq1, eq2]
      | succ m =>
        have hx : x = ((mkGroupAlgDga k gd).mod (m + 1)).zero := rfl
        rw [hx, dga_hom_map_zero, dga_hom_map_zero, dga_hom_map_zero]
    · change FreeVec.linExt (T.mod 1) (evalWord k φ t₁ 1)
        (FreeVec.basis (Word.snoc (Word.single gd.one) gd.one)) = t₁
      rw [FreeVec.linExt_basis]
      change T.mul (p := 1) (q := 0) (T.mul (p := 0) (q := 1) (φ.toFun 0 (FreeVec.basis gd.one)) t₁)
        (φ.toFun 0 (FreeVec.basis gd.one)) = t₁
      have h1' : φ.toFun 0 (FreeVec.basis gd.one) = T.one := φ.map_one
      rw [h1', T.mul_one]
      exact T.one_mul t₁
    · intro Ψ hΨ_incl hΨ_genH n y
      have h_word : ∀ m (w : Word gd.G m), Ψ.toFun m (FreeVec.basis w) = evalWord k φ t₁ m w := by
        intro m
        induction m with
        | zero =>
          intro w
          cases w with
          | single g =>
            have hinc : (freeAttachIncl k gd a₀).toFun 0 (FreeVec.basis g) =
                FreeVec.basis (Word.single g) :=
              FreeVec.linExt_basis (FreeVec.mod k (Word gd.G 0)) (fun g' => FreeVec.basis (Word.single g')) g
            rw [← hinc, hΨ_incl 0 (FreeVec.basis g)]
            rfl
        | succ m ih =>
          intro w
          cases w with
          | snoc v g =>
            let xv : ((mkFreeAttachDga k gd a₀).mod m).Carrier := FreeVec.basis v
            let xh : ((mkFreeAttachDga k gd a₀).mod 1).Carrier :=
              FreeVec.basis (Word.snoc (Word.single gd.one) gd.one)
            let xg : ((mkFreeAttachDga k gd a₀).mod 0).Carrier :=
              (freeAttachIncl k gd a₀).toFun 0 (FreeVec.basis g)
            have hdecomp : (FreeVec.basis (k := k) (Word.snoc v g) : ((mkFreeAttachDga k gd a₀).mod (m + 1)).Carrier) =
                (mkFreeAttachDga k gd a₀).mul (p := m + 1) (q := 0)
                  ((mkFreeAttachDga k gd a₀).mul (p := m) (q := 1) xv xh) xg := by
              change _ = freeAttachMul k (p := m + 1) (q := 0)
                (freeAttachMul k (p := m) (q := 1) (FreeVec.basis v)
                  (FreeVec.basis (Word.snoc (Word.single gd.one) gd.one)))
                (FreeVec.linExt (FreeVec.mod k (Word gd.G 0)) (fun g' => FreeVec.basis (Word.single g')) (FreeVec.basis g))
              rw [FreeVec.linExt_basis, freeAttachMul_basis, freeAttachMul_basis]
              have h1 : wordMul gd (wordMul gd v (Word.snoc (Word.single gd.one) gd.one)) (Word.single g) =
                  Word.snoc v g := by
                simp only [wordMul]
                rw [wordMulRight_one]
                simp only [wordMulRight, gd.one_mul]
              rw [h1]
            rw [hdecomp]
            have hm1 := Ψ.map_mul (p := m + 1) (q := 0)
              ((mkFreeAttachDga k gd a₀).mul (p := m) (q := 1) xv xh) xg
            have hm2 := Ψ.map_mul (p := m) (q := 1) xv xh
            rw [hm1, hm2, ih v, hΨ_incl 0 (FreeVec.basis g)]
            exact congrArg (fun a => T.mul (p := m + 1) (q := 0) (T.mul (p := m) (q := 1) (evalWord k φ t₁ m v) a)
              (φ.toFun 0 (FreeVec.basis g))) hΨ_genH
      dsimp only [mkFreeAttachDga] at y
      exact FreeVec.linExt_unique (T.mod n) (evalWord k φ t₁ n) (Ψ.toFun n)
        (dga_hom_map_zero Ψ n) (Ψ.map_add n) (Ψ.map_smul n) (h_word n) y

end FreeAttachSection

/-! ## Section 5: Part 1 — Affirmative Case (Q_Z ≃ K) via Contracting Homotopy -/

section Part1

variable (k : FieldData)

def qNat : Nat → FreeVec k Int
  | 0 => FreeVec.zero
  | n + 1 => FreeVec.add (FreeVec.basis (Int.ofNat n)) (qNat n)

def qNegSucc : Nat → FreeVec k Int
  | 0 => FreeVec.neg (FreeVec.basis (Int.negSucc 0))
  | n + 1 => FreeVec.add (FreeVec.neg (FreeVec.basis (Int.negSucc (n + 1)))) (qNegSucc n)

def qPoly : Int → FreeVec k Int
  | Int.ofNat n => qNat k n
  | Int.negSucc n => qNegSucc k n

/-- Shift an element of `FreeVec k Int` by `+1` on basis elements. -/
def shiftInt1 : FreeVec k Int → FreeVec k Int :=
  FreeVec.linExt (FreeVec.mod k Int) (fun j => FreeVec.basis (j + 1))

theorem shiftInt1_zero : shiftInt1 k FreeVec.zero = FreeVec.zero := rfl

theorem shiftInt1_add (u v : FreeVec k Int) :
    shiftInt1 k (FreeVec.add u v) = FreeVec.add (shiftInt1 k u) (shiftInt1 k v) :=
  FreeVec.linExt_add (FreeVec.mod k Int) _ u v

theorem shiftInt1_smul (c : k.Carrier) (u : FreeVec k Int) :
    shiftInt1 k (FreeVec.smul c u) = FreeVec.smul c (shiftInt1 k u) :=
  FreeVec.linExt_smul (FreeVec.mod k Int) _ c u

theorem shiftInt1_neg (u : FreeVec k Int) :
    shiftInt1 k (FreeVec.neg u) = FreeVec.neg (shiftInt1 k u) :=
  FreeVec.linExt_neg (FreeVec.mod k Int) _ u

theorem shiftInt1_basis (j : Int) :
    shiftInt1 k (FreeVec.basis j) = FreeVec.basis (j + 1) :=
  FreeVec.linExt_basis (FreeVec.mod k Int) _ j

theorem qPoly_telescope (m : Int) :
    FreeVec.add (shiftInt1 k (qPoly k m)) (FreeVec.neg (qPoly k m)) =
      FreeVec.add (FreeVec.basis m) (FreeVec.neg (FreeVec.basis 0)) := by
  let M := FreeVec.mod k Int
  cases m with
  | ofNat n =>
    induction n with
    | zero =>
      change M.add M.zero (M.neg M.zero) = M.add (FreeVec.basis 0) (M.neg (FreeVec.basis 0))
      rw [m_neg_zero, M.zero_add, m_add_right_neg]
    | succ n ih =>
      simp only [qPoly, qNat]
      rw [shiftInt1_add, shiftInt1_basis]
      have hna : ∀ a b : FreeVec k Int, FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) := m_neg_add M
      rw [hna]
      have hsucc : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
      rw [hsucc]
      change M.add (M.add (FreeVec.basis (Int.ofNat (n + 1))) (shiftInt1 k (qNat k n)))
          (M.add (M.neg (FreeVec.basis (Int.ofNat n))) (M.neg (qNat k n))) =
        M.add (FreeVec.basis (Int.ofNat (n + 1))) (M.neg (FreeVec.basis 0))
      rw [M.add_assoc, ← M.add_assoc (shiftInt1 k (qNat k n)),
          M.add_comm (shiftInt1 k (qNat k n)) (M.neg (FreeVec.basis (Int.ofNat n))),
          M.add_assoc (M.neg (FreeVec.basis (Int.ofNat n)))]
      have ih' : M.add (shiftInt1 k (qNat k n)) (M.neg (qNat k n)) =
          M.add (FreeVec.basis (Int.ofNat n)) (M.neg (FreeVec.basis 0)) := ih
      rw [ih', ← M.add_assoc (M.neg (FreeVec.basis (Int.ofNat n))), M.add_left_neg, M.zero_add]
  | negSucc n =>
    induction n with
    | zero =>
      simp only [qPoly, qNegSucc]
      rw [shiftInt1_neg, shiftInt1_basis]
      have hnn : ∀ a : FreeVec k Int, FreeVec.neg (FreeVec.neg a) = a := m_neg_neg M
      rw [hnn]
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0]
      exact M.add_comm (FreeVec.neg (FreeVec.basis 0)) (FreeVec.basis (Int.negSucc 0))
    | succ n ih =>
      simp only [qPoly, qNegSucc]
      rw [shiftInt1_add, shiftInt1_neg, shiftInt1_basis]
      have hna : ∀ a b : FreeVec k Int, FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) := m_neg_add M
      have hnn : ∀ a : FreeVec k Int, FreeVec.neg (FreeVec.neg a) = a := m_neg_neg M
      rw [hna, hnn]
      have hstep : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [hstep]
      change M.add (M.add (M.neg (FreeVec.basis (Int.negSucc n))) (shiftInt1 k (qNegSucc k n)))
          (M.add (FreeVec.basis (Int.negSucc (n + 1))) (M.neg (qNegSucc k n))) =
        M.add (FreeVec.basis (Int.negSucc (n + 1))) (M.neg (FreeVec.basis 0))
      rw [M.add_assoc, ← M.add_assoc (shiftInt1 k (qNegSucc k n)),
          M.add_comm (shiftInt1 k (qNegSucc k n)) (FreeVec.basis (Int.negSucc (n + 1))),
          M.add_assoc (FreeVec.basis (Int.negSucc (n + 1)))]
      have ih' : M.add (shiftInt1 k (qNegSucc k n)) (M.neg (qNegSucc k n)) =
          M.add (FreeVec.basis (Int.negSucc n)) (M.neg (FreeVec.basis 0)) := ih
      rw [ih', ← M.add_assoc (M.neg (FreeVec.basis (Int.negSucc n))),
          M.add_comm (M.neg (FreeVec.basis (Int.negSucc n))) (FreeVec.basis (Int.negSucc (n + 1))),
          M.add_assoc (FreeVec.basis (Int.negSucc (n + 1))),
          ← M.add_assoc (M.neg (FreeVec.basis (Int.negSucc n))), M.add_left_neg, M.zero_add]

theorem qPoly_step (m : Int) :
    FreeVec.add (qPoly k (m + 1)) (FreeVec.neg (qPoly k m)) = FreeVec.basis m := by
  let M := FreeVec.mod k Int
  cases m with
  | ofNat n =>
    change M.add (M.add (FreeVec.basis (Int.ofNat n)) (qNat k n)) (M.neg (qNat k n)) =
      FreeVec.basis (Int.ofNat n)
    rw [M.add_assoc, m_add_right_neg, m_add_zero]
  | negSucc n =>
    cases n with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0]
      change M.add M.zero (M.neg (M.neg (FreeVec.basis (Int.negSucc 0)))) =
        FreeVec.basis (Int.negSucc 0)
      rw [M.zero_add, m_neg_neg]
    | succ n =>
      have hstep : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [hstep]
      change M.add (qNegSucc k n)
          (M.neg (M.add (M.neg (FreeVec.basis (Int.negSucc (n + 1)))) (qNegSucc k n))) =
        FreeVec.basis (Int.negSucc (n + 1))
      rw [m_neg_add M, m_neg_neg M, M.add_comm (FreeVec.basis (Int.negSucc (n + 1))),
          ← M.add_assoc, m_add_right_neg, M.zero_add]

/-- Augmentation `ε : Q_Z → K` sending `t^m ↦ 1` and `h ↦ 0`. -/
def augZ : DgaHom (mkFreeAttachDga k gdZ 1) (mkGroundFieldDga k) where
  toFun n :=
    match n with
    | 0 => FreeVec.linExt (FieldMod k) (fun _ => k.one)
    | _ + 1 => fun _ => PUnit.unit
  map_add n x y := by
    cases n with
    | zero => exact FreeVec.linExt_add (FieldMod k) _ x y
    | succ _ => rfl
  map_smul n c x := by
    cases n with
    | zero => exact FreeVec.linExt_smul (FieldMod k) _ c x
    | succ _ => rfl
  map_one := FreeVec.linExt_basis (FieldMod k) _ _
  map_mul {p q} x y := by
    cases p <;> cases q
    · dsimp only [mkFreeAttachDga] at x y
      let f := FreeVec.linExt (FieldMod k) (fun _ : Word Int 0 => k.one)
      have f_add : ∀ a b, f (FreeVec.add a b) = k.add (f a) (f b) := FreeVec.linExt_add _ _
      have f_smul : ∀ c a, f (FreeVec.smul c a) = k.mul c (f a) := FreeVec.linExt_smul _ _
      change f (freeAttachMul k (gd := gdZ) x y) = k.mul (f x) (f y)
      have h_u : ∀ u : Word Int 0, f (freeAttachMul k (gd := gdZ) (FreeVec.basis u) y) =
          k.mul (f (FreeVec.basis u)) (f y) := by
        intro u
        have eq1 := FreeVec.linExt_unique (FieldMod k)
          (fun v => f (freeAttachMul k (gd := gdZ) (FreeVec.basis u) (FreeVec.basis v)))
          (fun w => f (freeAttachMul k (gd := gdZ) (FreeVec.basis u) w))
          (by
            change f (FreeVec.bilinExt (FreeVec.mod k (Word Int 0))
              (fun (a b : Word Int 0) => FreeVec.basis (wordMul gdZ a b)) (FreeVec.basis u) FreeVec.zero) = k.zero
            unfold FreeVec.bilinExt
            rw [FreeVec.linExt_basis]; rfl)
          (fun w₁ w₂ => by rw [freeAttachMul_add_right, f_add])
          (fun c w => by rw [freeAttachMul_smul_right, f_smul])
          (fun _ => rfl) y
        have eq2 := FreeVec.linExt_unique (FieldMod k)
          (fun v => k.mul (f (FreeVec.basis u)) (f (FreeVec.basis v)))
          (fun w => k.mul (f (FreeVec.basis u)) (f w))
          (f_mul_zero _)
          (fun w₁ w₂ => by rw [f_add]; exact k.left_distrib _ _ _)
          (fun c w => by
            rw [f_smul]
            change k.mul (f (FreeVec.basis u)) (k.mul c (f w)) =
              k.mul c (k.mul (f (FreeVec.basis u)) (f w))
            rw [← k.mul_assoc, k.mul_comm (f (FreeVec.basis u)) c, k.mul_assoc])
          (fun _ => rfl) y
        rw [eq1, eq2]
        apply FreeVec.linExt_congr
        intro v
        rw [freeAttachMul_basis]
        simp only [f, FreeVec.linExt_basis, k.one_mul]
      have eq1 := FreeVec.linExt_unique (FieldMod k)
        (fun u => f (freeAttachMul k (gd := gdZ) (FreeVec.basis u) y))
        (fun w => f (freeAttachMul k (gd := gdZ) w y))
        rfl
        (fun w₁ w₂ => by rw [freeAttachMul_add_left, f_add])
        (fun c w => by rw [freeAttachMul_smul_left, f_smul])
        (fun _ => rfl) x
      have eq2 := FreeVec.linExt_unique (FieldMod k)
        (fun u => k.mul (f (FreeVec.basis u)) (f y))
        (fun w => k.mul (f w) (f y))
        (f_zero_mul _)
        (fun w₁ w₂ => by rw [f_add]; exact f_right_distrib _ _ _)
        (fun c w => by rw [f_smul]; exact k.mul_assoc c (f w) (f y))
        (fun _ => rfl) x
      rw [eq1, eq2]
      exact FreeVec.linExt_congr (FieldMod k) _ _ h_u x
    · rfl
    · rfl
    · rfl
  map_d n x := by
    cases n with
    | zero =>
      dsimp only [mkFreeAttachDga] at x
      let f := FreeVec.linExt (FieldMod k) (fun _ : Word Int 0 => k.one)
      have f_add : ∀ a b, f (FreeVec.add a b) = k.add (f a) (f b) := FreeVec.linExt_add _ _
      have f_smul : ∀ c a, f (FreeVec.smul c a) = k.mul c (f a) := FreeVec.linExt_smul _ _
      have f_neg : ∀ a, f (FreeVec.neg a) = k.neg (f a) := FreeVec.linExt_neg _ _
      have f_basis : ∀ w, f (FreeVec.basis w) = k.one := FreeVec.linExt_basis _ _
      change f (freeAttachD k gdZ 1 0 x) = k.zero
      have h_w : ∀ w : Word Int 1, f (wordD k gdZ 1 0 w) = k.zero := by
        intro w
        cases w with
        | snoc v g =>
          cases v with
          | single g₀ =>
            change f (FreeVec.add (FreeVec.basis (Word.single ((g₀ + 1) + g)))
              (FreeVec.neg (FreeVec.basis (Word.single (g₀ + g))))) = k.zero
            rw [f_add, f_neg, f_basis, f_basis]
            exact f_add_right_neg k.one
      have eq1 := FreeVec.linExt_unique (FieldMod k)
        (fun w => f (wordD k gdZ 1 0 w))
        (fun u => f (freeAttachD k gdZ 1 0 u))
        rfl
        (fun u₁ u₂ => by rw [freeAttachD_add, f_add])
        (fun c u => by rw [freeAttachD_smul, f_smul])
        (fun w => by rw [freeAttachD_basis]) x
      rw [eq1, FreeVec.linExt_congr (FieldMod k) _ (fun _ => k.zero) h_w x]
      symm
      apply FreeVec.linExt_unique (FieldMod k) (fun _ => k.zero) (fun _ => k.zero) rfl
      · intro _ _; exact (k.zero_add k.zero).symm
      · intro c _; exact (f_mul_zero c).symm
      · intro _; rfl
    | succ _ => rfl

/-- Contracting homotopy `s_n : (Q_Z)_n → (Q_Z)_{n+1}`. -/
def homS : ∀ (n : Nat), FreeVec k (Word Int n) → FreeVec k (Word Int (n + 1))
  | 0 =>
    FreeVec.linExt (FreeVec.mod k (Word Int 1)) (fun w =>
      match w with
      | Word.single m =>
        FreeVec.linExt (FreeVec.mod k (Word Int 1))
          (fun j => FreeVec.basis (Word.snoc (Word.single j) 0)) (qPoly k m))
  | n + 1 =>
    FreeVec.linExt (FreeVec.mod k (Word Int (n + 2))) (fun w =>
      match w with
      | Word.snoc v m =>
        signN (FreeVec.mod k (Word Int (n + 2))) (n + 1)
          (FreeVec.linExt (FreeVec.mod k (Word Int (n + 2)))
            (fun j => FreeVec.basis (Word.snoc (Word.snoc v j) 0)) (qPoly k m)))

theorem homS_zero_contract (x : FreeVec k (Word Int 0)) :
    freeAttachD k gdZ 1 0 (homS k 0 x) =
      FreeVec.add x
        (FreeVec.neg (FreeVec.smul ((augZ k).toFun 0 x) (FreeVec.basis (Word.single 0)))) := by
  let M := FreeVec.mod k (Word Int 0)
  have h_w : ∀ (w : Word Int 0),
      freeAttachD k gdZ 1 0 (homS k 0 (FreeVec.basis w)) =
        FreeVec.add (FreeVec.basis w)
          (FreeVec.neg (FreeVec.smul ((augZ k).toFun 0 (FreeVec.basis w))
            (FreeVec.basis (Word.single 0)))) := by
    intro w
    cases w with
    | single m =>
      simp only [homS, augZ, FreeVec.linExt_basis]
      have h1s : FreeVec.smul k.one (FreeVec.basis (Word.single (0 : Int))) =
          FreeVec.basis (Word.single (0 : Int)) :=
        (FreeVec.mod k (Word Int 0)).one_smul (FreeVec.basis (Word.single (0 : Int)))
      rw [h1s]
      have hd_lin : ∀ p : FreeVec k Int,
          freeAttachD k gdZ 1 0
            (FreeVec.linExt (FreeVec.mod k (Word Int 1))
              (fun j => FreeVec.basis (Word.snoc (Word.single j) 0)) p) =
            FreeVec.linExt M (fun j => FreeVec.basis (Word.single j))
              (FreeVec.add (shiftInt1 k p) (FreeVec.neg p)) := by
        intro p
        have eq1 := FreeVec.linExt_unique M
          (fun j => wordD k gdZ 1 0 (Word.snoc (Word.single j) 0))
          (fun q => freeAttachD k gdZ 1 0
            (FreeVec.linExt (FreeVec.mod k (Word Int 1))
              (fun j => FreeVec.basis (Word.snoc (Word.single j) 0)) q))
          rfl
          (fun q₁ q₂ => by rw [FreeVec.linExt_add, freeAttachD_add])
          (fun c q => by rw [FreeVec.linExt_smul, freeAttachD_smul])
          (fun j => by rw [FreeVec.linExt_basis, freeAttachD_basis]) p
        have eq2 := FreeVec.linExt_unique M
          (fun j => FreeVec.add (FreeVec.basis (Word.single (j + 1)))
            (FreeVec.neg (FreeVec.basis (Word.single j))))
          (fun q => FreeVec.linExt M (fun j => FreeVec.basis (Word.single j))
            (FreeVec.add (shiftInt1 k q) (FreeVec.neg q)))
          (by
            change FreeVec.linExt M _ (FreeVec.add FreeVec.zero (FreeVec.neg FreeVec.zero)) = FreeVec.zero
            rw [FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_zero, m_neg_zero, M.zero_add])
          (fun q₁ q₂ => by
            have hna : ∀ a b : FreeVec k Int,
                FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) :=
              m_neg_add (FreeVec.mod k Int)
            rw [shiftInt1_add, hna]
            have hrw : FreeVec.add (FreeVec.add (shiftInt1 k q₁) (shiftInt1 k q₂))
                (FreeVec.add (FreeVec.neg q₁) (FreeVec.neg q₂)) =
                FreeVec.add (FreeVec.add (shiftInt1 k q₁) (FreeVec.neg q₁))
                  (FreeVec.add (shiftInt1 k q₂) (FreeVec.neg q₂)) := by
              let M' := FreeVec.mod k Int
              change M'.add (M'.add _ _) (M'.add _ _) = M'.add (M'.add _ _) (M'.add _ _)
              rw [M'.add_assoc, ← M'.add_assoc (shiftInt1 k q₂),
                  M'.add_comm (shiftInt1 k q₂), M'.add_assoc, ← M'.add_assoc]
            rw [hrw, FreeVec.linExt_add])
          (fun c q => by
            have hsn : ∀ c₁ (v : FreeVec k Int),
                FreeVec.smul c₁ (FreeVec.neg v) = FreeVec.neg (FreeVec.smul c₁ v) :=
              m_smul_neg (FreeVec.mod k Int)
            have hsa : ∀ c₁ (a b : FreeVec k Int),
                FreeVec.smul c₁ (FreeVec.add a b) = FreeVec.add (FreeVec.smul c₁ a) (FreeVec.smul c₁ b) :=
              (FreeVec.mod k Int).smul_add
            rw [shiftInt1_smul, ← hsn, ← hsa, FreeVec.linExt_smul])
          (fun j => by
            rw [FreeVec.linExt_add, FreeVec.linExt_neg, shiftInt1_basis,
                FreeVec.linExt_basis, FreeVec.linExt_basis]) p
        rw [eq1, eq2]
        apply FreeVec.linExt_congr
        intro j
        change FreeVec.add (FreeVec.basis (Word.single ((j + 1) + 0)))
          (FreeVec.neg (FreeVec.basis (Word.single (j + 0)))) = _
        have h1 : (j + 1) + 0 = j + 1 := Int.add_zero (j + 1)
        have h2 : j + 0 = j := Int.add_zero j
        rw [h1, h2]
      rw [hd_lin, qPoly_telescope, FreeVec.linExt_add, FreeVec.linExt_neg,
          FreeVec.linExt_basis, FreeVec.linExt_basis]
  have eq1 := FreeVec.linExt_unique M
    (fun w => freeAttachD k gdZ 1 0 (homS k 0 (FreeVec.basis w)))
    (fun u => freeAttachD k gdZ 1 0 (homS k 0 u))
    rfl
    (fun u₁ u₂ => by rw [homS, FreeVec.linExt_add]; exact FreeVec.linExt_add _ _ _ _)
    (fun c u => by rw [homS, FreeVec.linExt_smul]; exact FreeVec.linExt_smul _ _ _ _)
    (fun _ => rfl) x
  have eq2 := FreeVec.linExt_unique M
    (fun w => FreeVec.add (FreeVec.basis w)
      (FreeVec.neg (FreeVec.smul ((augZ k).toFun 0 (FreeVec.basis w))
        (FreeVec.basis (Word.single 0)))))
    (fun u => FreeVec.add u
      (FreeVec.neg (FreeVec.smul ((augZ k).toFun 0 u) (FreeVec.basis (Word.single 0)))))
    (by
      have h0 : (augZ k).toFun 0 FreeVec.zero = k.zero := rfl
      rw [h0]
      have hz : FreeVec.smul k.zero (FreeVec.basis (Word.single (0 : Int))) = FreeVec.zero :=
        m_zero_smul (FreeVec.mod k (Word Int 0)) (FreeVec.basis (Word.single (0 : Int)))
      have hn : FreeVec.neg (FreeVec.zero : FreeVec k (Word Int 0)) = FreeVec.zero :=
        m_neg_zero (FreeVec.mod k (Word Int 0))
      rw [hz, hn]
      exact M.zero_add M.zero)
    (fun u₁ u₂ => by
      let a0 : FreeVec k (Word Int 0) → k.Carrier := (augZ k).toFun 0
      have ha : a0 (FreeVec.add u₁ u₂) = k.add (a0 u₁) (a0 u₂) := FreeVec.linExt_add _ _ u₁ u₂
      have hsm : ∀ c₁ c₂ (v : FreeVec k (Word Int 0)),
          FreeVec.smul (k.add c₁ c₂) v = FreeVec.add (FreeVec.smul c₁ v) (FreeVec.smul c₂ v) :=
        (FreeVec.mod k (Word Int 0)).add_smul
      have hna : ∀ a b : FreeVec k (Word Int 0),
          FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) :=
        m_neg_add (FreeVec.mod k (Word Int 0))
      change FreeVec.add (FreeVec.add u₁ u₂)
        (FreeVec.neg (FreeVec.smul (a0 (FreeVec.add u₁ u₂)) (FreeVec.basis (Word.single (0 : Int))))) =
        FreeVec.add (FreeVec.add u₁ (FreeVec.neg (FreeVec.smul (a0 u₁) (FreeVec.basis (Word.single (0 : Int))))))
          (FreeVec.add u₂ (FreeVec.neg (FreeVec.smul (a0 u₂) (FreeVec.basis (Word.single (0 : Int))))))
      rw [ha, hsm, hna]
      have ha4 : ∀ a b c d : FreeVec k (Word Int 0),
          FreeVec.add (FreeVec.add a b) (FreeVec.add c d) =
            FreeVec.add (FreeVec.add a c) (FreeVec.add b d) := fun a b c d => by
        change M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)
        rw [M.add_assoc, ← M.add_assoc b, M.add_comm b, M.add_assoc, ← M.add_assoc]
      exact ha4 u₁ u₂ _ _)
    (fun c u => by
      let a0 : FreeVec k (Word Int 0) → k.Carrier := (augZ k).toFun 0
      have hs : a0 (FreeVec.smul c u) = k.mul c (a0 u) := FreeVec.linExt_smul _ _ c u
      have hms : ∀ c₁ c₂ (v : FreeVec k (Word Int 0)),
          FreeVec.smul (k.mul c₁ c₂) v = FreeVec.smul c₁ (FreeVec.smul c₂ v) :=
        (FreeVec.mod k (Word Int 0)).mul_smul
      have hsn : ∀ c₁ (v : FreeVec k (Word Int 0)),
          FreeVec.smul c₁ (FreeVec.neg v) = FreeVec.neg (FreeVec.smul c₁ v) :=
        m_smul_neg (FreeVec.mod k (Word Int 0))
      change FreeVec.add (FreeVec.smul c u)
        (FreeVec.neg (FreeVec.smul (a0 (FreeVec.smul c u)) (FreeVec.basis (Word.single (0 : Int))))) =
        M.smul c (FreeVec.add u (FreeVec.neg (FreeVec.smul (a0 u) (FreeVec.basis (Word.single (0 : Int))))))
      rw [hs, hms, ← hsn]
      exact (M.smul_add c u (FreeVec.neg (FreeVec.smul (a0 u) (FreeVec.basis (Word.single (0 : Int)))))).symm)
    (fun _ => rfl) x
  rw [eq1, eq2]
  exact FreeVec.linExt_congr M _ _ h_w x

theorem homS_pos_contract (n : Nat) (x : FreeVec k (Word Int (n + 1))) :
    FreeVec.add (freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) x))
      (homS k n (freeAttachD k gdZ 1 n x)) = x := by
  let M := FreeVec.mod k (Word Int (n + 1))
  have h_w : ∀ (w : Word Int (n + 1)),
      FreeVec.add (freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) (FreeVec.basis w)))
        (homS k n (freeAttachD k gdZ 1 n (FreeVec.basis w))) = FreeVec.basis w := by
    intro w
    cases w with
    | snoc v m =>
      rw [homS, FreeVec.linExt_basis, freeAttachD_basis]
      dsimp only
      have hd_s : freeAttachD k gdZ 1 (n + 1)
          (signN (FreeVec.mod k (Word Int (n + 2))) (n + 1)
            (FreeVec.linExt (FreeVec.mod k (Word Int (n + 2)))
              (fun j => FreeVec.basis (Word.snoc (Word.snoc v j) 0)) (qPoly k m))) =
          FreeVec.add
            (signN M (n + 1)
              (mapSnoc k (gd := gdZ) (0 : Int)
                (FreeVec.linExt (FreeVec.mod k (Word Int n))
                  (fun j => wordD k gdZ 1 n (Word.snoc v j)) (qPoly k m))))
            (FreeVec.add (FreeVec.basis (Word.snoc v m))
              (FreeVec.neg (FreeVec.basis (Word.snoc v 0)))) := by
        have hlin_snoc : FreeVec.linExt (FreeVec.mod k (Word Int (n + 2)))
            (fun j => FreeVec.basis (Word.snoc (Word.snoc v j) 0)) (qPoly k m) =
            mapSnoc k (gd := gdZ) (0 : Int)
              (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (qPoly k m)) := by
          symm
          apply FreeVec.linExt_unique (FreeVec.mod k (Word Int (n + 2))) _
            (fun q => mapSnoc k (gd := gdZ) (0 : Int)
              (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) q))
          · rfl
          · intro q₁ q₂; rw [FreeVec.linExt_add, mapSnoc_add]
          · intro c q; rw [FreeVec.linExt_smul, mapSnoc_smul]
          · intro j; rw [FreeVec.linExt_basis, mapSnoc_basis]
        rw [hlin_snoc]
        have hd_sign : freeAttachD k gdZ 1 (n + 1)
            (signN (FreeVec.mod k (Word Int (n + 2))) (n + 1)
              (mapSnoc k (gd := gdZ) (0 : Int)
                (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (qPoly k m)))) =
            signN M (n + 1)
              (freeAttachD k gdZ 1 (n + 1)
                (mapSnoc k (gd := gdZ) (0 : Int)
                  (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (qPoly k m)))) := by
          unfold signN
          rcases nat_mod2_cases (n + 1) with h0 | h1
          · simp only [h0, ↓reduceIte]
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
            exact freeAttachD_neg k _
        rw [hd_sign, freeAttachD_mapSnoc, signN_add, signN_signN]
        congr 1
        · congr 1
          congr 1
          apply FreeVec.linExt_unique (FreeVec.mod k (Word Int n)) _
            (fun q => freeAttachD k gdZ 1 n
              (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) q))
          · rfl
          · intro q₁ q₂; rw [FreeVec.linExt_add, freeAttachD_add]
          · intro c q; rw [FreeVec.linExt_smul, freeAttachD_smul]
          · intro j; rw [FreeVec.linExt_basis, freeAttachD_basis]
        · have hmr : ∀ (a : Int) (q : FreeVec k Int),
              mapMulRight k (gd := gdZ) a (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) q) =
                FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v (j + a))) q := by
            intro a q
            apply FreeVec.linExt_unique M _
              (fun p => mapMulRight k (gd := gdZ) a
                (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) p))
            · rfl
            · intro p₁ p₂; rw [FreeVec.linExt_add, mapMulRight_add]
            · intro c p; rw [FreeVec.linExt_smul, mapMulRight_smul]
            · intro j; rw [FreeVec.linExt_basis, mapMulRight_basis]; rfl
          have ha1 : gdZ.mul 1 0 = 1 := rfl
          rw [ha1, hmr 1, hmr 0]
          have h0_eq : (fun j : Int => FreeVec.basis (k := k) (Word.snoc v (j + 0))) =
              (fun j : Int => FreeVec.basis (k := k) (Word.snoc v j)) := by
            funext j; rw [Int.add_zero]
          rw [h0_eq]
          have hshift_eq : FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v (j + 1))) (qPoly k m) =
              FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (shiftInt1 k (qPoly k m)) := by
            symm
            apply FreeVec.linExt_unique M _
              (fun p => FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (shiftInt1 k p))
            · rfl
            · intro p₁ p₂; rw [shiftInt1_add, FreeVec.linExt_add]
            · intro c p; rw [shiftInt1_smul, FreeVec.linExt_smul]
            · intro j; rw [shiftInt1_basis, FreeVec.linExt_basis]
          have hlin_neg : ∀ u : FreeVec k Int,
              FreeVec.neg (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) u) =
                FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (FreeVec.neg u) :=
            fun u => (FreeVec.linExt_neg M (fun j => FreeVec.basis (Word.snoc v j)) u).symm
          have hlin_add : ∀ u₁ u₂ : FreeVec k Int,
              FreeVec.add (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) u₁)
                (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) u₂) =
                FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc v j)) (FreeVec.add u₁ u₂) :=
            fun u₁ u₂ => (FreeVec.linExt_add M (fun j => FreeVec.basis (Word.snoc v j)) u₁ u₂).symm
          rw [hshift_eq, hlin_neg, hlin_add, qPoly_telescope,
              FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_basis, FreeVec.linExt_basis]
      change FreeVec.add
        (freeAttachD k gdZ 1 (n + 1)
          (signN (FreeVec.mod k (Word Int (n + 2))) (n + 1)
            (FreeVec.linExt (FreeVec.mod k (Word Int (n + 2)))
              (fun j => FreeVec.basis (Word.snoc (Word.snoc v j) 0)) (qPoly k m))))
        (homS k n (wordD k gdZ 1 n (Word.snoc v m))) = FreeVec.basis (Word.snoc v m)
      rw [hd_s]
      cases n with
      | zero =>
        cases v with
        | single m₀ =>
          have hterm1 : FreeVec.linExt (FreeVec.mod k (Word Int 0))
              (fun j => wordD k gdZ 1 0 (Word.snoc (Word.single m₀) j)) (qPoly k m) =
              FreeVec.add (FreeVec.basis (Word.single (m₀ + m)))
                (FreeVec.neg (FreeVec.basis (Word.single m₀))) := by
            have hstep_lin : ∀ p : FreeVec k Int,
                FreeVec.linExt (FreeVec.mod k (Word Int 0))
                  (fun j => wordD k gdZ 1 0 (Word.snoc (Word.single m₀) j)) p =
                  FreeVec.linExt (FreeVec.mod k (Word Int 0))
                    (fun j => FreeVec.basis (Word.single (m₀ + j)))
                    (FreeVec.add (shiftInt1 k p) (FreeVec.neg p)) := by
              intro p
              have eq2 := FreeVec.linExt_unique (FreeVec.mod k (Word Int 0))
                (fun j => FreeVec.add (FreeVec.basis (Word.single (m₀ + (j + 1))))
                  (FreeVec.neg (FreeVec.basis (Word.single (m₀ + j)))))
                (fun q => FreeVec.linExt (FreeVec.mod k (Word Int 0))
                  (fun j => FreeVec.basis (Word.single (m₀ + j)))
                  (FreeVec.add (shiftInt1 k q) (FreeVec.neg q)))
                (by
                  rw [shiftInt1_zero, FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_zero,
                      m_neg_zero, (FreeVec.mod k (Word Int 0)).zero_add])
                (fun q₁ q₂ => by
                  have hna : ∀ a b : FreeVec k Int,
                      FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) :=
                    m_neg_add (FreeVec.mod k Int)
                  rw [shiftInt1_add, hna]
                  have hrw : FreeVec.add (FreeVec.add (shiftInt1 k q₁) (shiftInt1 k q₂))
                      (FreeVec.add (FreeVec.neg q₁) (FreeVec.neg q₂)) =
                      FreeVec.add (FreeVec.add (shiftInt1 k q₁) (FreeVec.neg q₁))
                        (FreeVec.add (shiftInt1 k q₂) (FreeVec.neg q₂)) := by
                    let M' := FreeVec.mod k Int
                    change M'.add (M'.add _ _) (M'.add _ _) = M'.add (M'.add _ _) (M'.add _ _)
                    rw [M'.add_assoc, ← M'.add_assoc (shiftInt1 k q₂),
                        M'.add_comm (shiftInt1 k q₂), M'.add_assoc, ← M'.add_assoc]
                  rw [hrw, FreeVec.linExt_add])
                (fun c q => by
                  have hsn : ∀ c₁ (v : FreeVec k Int),
                      FreeVec.smul c₁ (FreeVec.neg v) = FreeVec.neg (FreeVec.smul c₁ v) :=
                    m_smul_neg (FreeVec.mod k Int)
                  have hsa : ∀ c₁ (a b : FreeVec k Int),
                      FreeVec.smul c₁ (FreeVec.add a b) = FreeVec.add (FreeVec.smul c₁ a) (FreeVec.smul c₁ b) :=
                    (FreeVec.mod k Int).smul_add
                  rw [shiftInt1_smul, ← hsn, ← hsa, FreeVec.linExt_smul])
                (fun j => by
                  rw [FreeVec.linExt_add, FreeVec.linExt_neg, shiftInt1_basis,
                      FreeVec.linExt_basis, FreeVec.linExt_basis]) p
              rw [eq2]
              apply FreeVec.linExt_congr
              intro j
              change FreeVec.add (FreeVec.basis (Word.single ((m₀ + 1) + j)))
                (FreeVec.neg (FreeVec.basis (Word.single (m₀ + j)))) = _
              have hcomm : m₀ + 1 + j = m₀ + (j + 1) := by
                rw [Int.add_assoc, Int.add_comm 1 j]
              rw [hcomm]
            rw [hstep_lin, qPoly_telescope, FreeVec.linExt_add, FreeVec.linExt_neg,
                FreeVec.linExt_basis, FreeVec.linExt_basis, Int.add_zero]
          rw [hterm1, mapSnoc_add, mapSnoc_neg, mapSnoc_basis, mapSnoc_basis]
          have hs1_neg : signN M 1
              (FreeVec.add (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0))
                (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single m₀) 0)))) =
              FreeVec.add (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0)))
                (FreeVec.basis (Word.snoc (Word.single m₀) 0)) := by
            unfold signN
            have h10 : 1 % 2 ≠ 0 := Nat.one_ne_zero
            simp only [h10, ↓reduceIte]
            exact (m_neg_add M (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0))
              (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single m₀) 0)))).trans
              (congrArg (M.add (M.neg (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0))))
                (m_neg_neg M (FreeVec.basis (Word.snoc (Word.single m₀) 0))))
          rw [hs1_neg]
          have hwd0 : wordD k gdZ 1 0 (Word.snoc (Word.single m₀) m) =
              FreeVec.add (FreeVec.basis (Word.single ((m₀ + 1) + m)))
                (FreeVec.neg (FreeVec.basis (Word.single (m₀ + m)))) := rfl
          rw [hwd0, homS, FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_basis, FreeVec.linExt_basis]
          have hcomm : m₀ + 1 + m = (m₀ + m) + 1 := by
            rw [Int.add_assoc, Int.add_comm 1 m, ← Int.add_assoc]
          rw [hcomm, ← FreeVec.linExt_neg, ← FreeVec.linExt_add, qPoly_step, FreeVec.linExt_basis]
          change M.add
              (M.add
                (M.add (M.neg (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0)))
                  (FreeVec.basis (Word.snoc (Word.single m₀) 0)))
                (M.add (FreeVec.basis (Word.snoc (Word.single m₀) m))
                  (M.neg (FreeVec.basis (Word.snoc (Word.single m₀) 0)))))
              (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0)) =
            FreeVec.basis (Word.snoc (Word.single m₀) m)
          rw [M.add_comm (FreeVec.basis (Word.snoc (Word.single m₀) m)),
              M.add_assoc (M.neg (FreeVec.basis (Word.snoc (Word.single (m₀ + m)) 0))),
              ← M.add_assoc (FreeVec.basis (Word.snoc (Word.single m₀) 0)),
              m_add_right_neg, M.zero_add,
              M.add_assoc, M.add_comm (FreeVec.basis (Word.snoc (Word.single m₀) m)),
              ← M.add_assoc, M.add_left_neg, M.zero_add]
      | succ r =>
        have hterm1 : FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
            (fun j => wordD k gdZ 1 (r + 1) (Word.snoc v j)) (qPoly k m) =
            FreeVec.add
              (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                (fun j => mapSnoc k j (wordD k gdZ 1 r v)) (qPoly k m))
              (signN (FreeVec.mod k (Word Int (r + 1))) (r + 1)
                (FreeVec.add (FreeVec.basis (wordMulRight gdZ v m))
                  (FreeVec.neg (FreeVec.basis v)))) := by
          let Mr := FreeVec.mod k (Word Int (r + 1))
          have hsplit : ∀ p : FreeVec k Int,
              FreeVec.linExt Mr (fun j => wordD k gdZ 1 (r + 1) (Word.snoc v j)) p =
                FreeVec.add
                  (FreeVec.linExt Mr (fun j => mapSnoc k j (wordD k gdZ 1 r v)) p)
                  (signN Mr (r + 1)
                    (FreeVec.linExt Mr (fun j => FreeVec.basis (wordMulRight gdZ v j))
                      (FreeVec.add (shiftInt1 k p) (FreeVec.neg p)))) := by
            intro p
            symm
            apply FreeVec.linExt_unique Mr _
              (fun q => FreeVec.add
                (FreeVec.linExt Mr (fun j => mapSnoc k j (wordD k gdZ 1 r v)) q)
                (signN Mr (r + 1)
                  (FreeVec.linExt Mr (fun j => FreeVec.basis (wordMulRight gdZ v j))
                    (FreeVec.add (shiftInt1 k q) (FreeVec.neg q)))))
            · rw [shiftInt1_zero, FreeVec.linExt_zero, FreeVec.linExt_add, FreeVec.linExt_neg,
                  FreeVec.linExt_zero, m_neg_zero, Mr.zero_add, signN_zero_vec]
              exact Mr.zero_add Mr.zero
            · intro q₁ q₂
              have hna : ∀ a b : FreeVec k Int,
                  FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) :=
                m_neg_add (FreeVec.mod k Int)
              rw [FreeVec.linExt_add, shiftInt1_add, hna]
              have hrw : FreeVec.add (FreeVec.add (shiftInt1 k q₁) (shiftInt1 k q₂))
                  (FreeVec.add (FreeVec.neg q₁) (FreeVec.neg q₂)) =
                  FreeVec.add (FreeVec.add (shiftInt1 k q₁) (FreeVec.neg q₁))
                    (FreeVec.add (shiftInt1 k q₂) (FreeVec.neg q₂)) := by
                let M' := FreeVec.mod k Int
                change M'.add (M'.add _ _) (M'.add _ _) = M'.add (M'.add _ _) (M'.add _ _)
                rw [M'.add_assoc, ← M'.add_assoc (shiftInt1 k q₂),
                    M'.add_comm (shiftInt1 k q₂), M'.add_assoc, ← M'.add_assoc]
              rw [hrw, FreeVec.linExt_add, signN_add]
              change Mr.add (Mr.add _ _) (Mr.add _ _) = Mr.add (Mr.add _ _) (Mr.add _ _)
              rw [Mr.add_assoc, ← Mr.add_assoc (FreeVec.linExt Mr (fun j => mapSnoc k j (wordD k gdZ 1 r v)) q₂),
                  Mr.add_comm (FreeVec.linExt Mr (fun j => mapSnoc k j (wordD k gdZ 1 r v)) q₂),
                  Mr.add_assoc, ← Mr.add_assoc]
            · intro c q
              have hsn : ∀ c₁ (u : FreeVec k Int),
                  FreeVec.smul c₁ (FreeVec.neg u) = FreeVec.neg (FreeVec.smul c₁ u) :=
                m_smul_neg (FreeVec.mod k Int)
              have hsa : ∀ c₁ (a b : FreeVec k Int),
                  FreeVec.smul c₁ (FreeVec.add a b) = FreeVec.add (FreeVec.smul c₁ a) (FreeVec.smul c₁ b) :=
                (FreeVec.mod k Int).smul_add
              rw [FreeVec.linExt_smul, shiftInt1_smul, ← hsn, ← hsa, FreeVec.linExt_smul, signN_smul, Mr.smul_add]
            · intro j
              rw [FreeVec.linExt_basis, FreeVec.linExt_add, FreeVec.linExt_neg,
                  shiftInt1_basis, FreeVec.linExt_basis, FreeVec.linExt_basis]
              have hcj : j + 1 = 1 + j := Int.add_comm j 1
              rw [hcj]
              rfl
          rw [hsplit, qPoly_telescope, FreeVec.linExt_add, FreeVec.linExt_neg,
              FreeVec.linExt_basis, FreeVec.linExt_basis, wordMulRight_one]
        rw [hterm1, mapSnoc_add, mapSnoc_signN, signN_add, signN_succ (m := r + 1)]
        have hss : signN M (r + 1 + 1)
            (signN (FreeVec.mod k (Word gdZ.G (r + 1 + 1))) (r + 1)
              (mapSnoc k (gd := gdZ) (0 : Int) ((FreeVec.basis (wordMulRight gdZ v m)).add (FreeVec.basis v).neg))) =
            FreeVec.neg (mapSnoc k (gd := gdZ) (0 : Int) ((FreeVec.basis (wordMulRight gdZ v m)).add (FreeVec.basis v).neg)) := by
          change signN M (r + 1 + 1) (signN M (r + 1) _) = _
          rw [signN_succ (m := r + 1), signN_signN]
        rw [hss]
        have hna : ∀ a b : FreeVec k (Word Int (r + 1 + 1)),
            FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) := m_neg_add M
        have hnn : ∀ a : FreeVec k (Word Int (r + 1 + 1)),
            FreeVec.neg (FreeVec.neg a) = a := m_neg_neg M
        rw [mapSnoc_add, mapSnoc_neg, mapSnoc_basis, mapSnoc_basis, hna, hnn]
        have hwd1 : wordD k gdZ 1 (r + 1) (Word.snoc v m) =
            FreeVec.add (mapSnoc k (gd := gdZ) m (wordD k gdZ 1 r v))
              (signN (FreeVec.mod k (Word Int (r + 1))) (r + 1)
                (FreeVec.add (FreeVec.basis (wordMulRight gdZ v (1 + m)))
                  (FreeVec.neg (FreeVec.basis (wordMulRight gdZ v m))))) := rfl
        rw [hwd1, homS, FreeVec.linExt_add]
        have hs_snoc : ∀ u : FreeVec k (Word Int r),
            homS k (r + 1) (mapSnoc k (gd := gdZ) m u) =
              signN M (r + 1)
                (mapSnoc k (gd := gdZ) (0 : Int)
                  (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                    (fun j => mapSnoc k (gd := gdZ) j u) (qPoly k m))) := by
          intro u
          have eq1 := FreeVec.linExt_unique M
            (fun w' => signN M (r + 1)
              (FreeVec.linExt M (fun j => FreeVec.basis (Word.snoc (Word.snoc w' j) 0)) (qPoly k m)))
            (fun x => homS k (r + 1) (mapSnoc k (gd := gdZ) m x))
            rfl
            (fun x₁ x₂ => by rw [mapSnoc_add]; exact FreeVec.linExt_add _ _ _ _)
            (fun c x => by rw [mapSnoc_smul]; exact FreeVec.linExt_smul _ _ _ _)
            (fun w' => by rw [mapSnoc_basis, homS, FreeVec.linExt_basis]; rfl) u
          have eq2 := FreeVec.linExt_unique M
            (fun w' => signN M (r + 1)
              (mapSnoc k (gd := gdZ) (0 : Int)
                (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                  (fun j => FreeVec.basis (Word.snoc w' j)) (qPoly k m))))
            (fun x => signN M (r + 1)
              (mapSnoc k (gd := gdZ) (0 : Int)
                (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                  (fun j => mapSnoc k (gd := gdZ) j x) (qPoly k m))))
            (by
              have hz : FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                  (fun j => mapSnoc k (gd := gdZ) j (FreeVec.zero (k := k))) (qPoly k m) = FreeVec.zero := by
                symm
                apply FreeVec.linExt_unique (FreeVec.mod k (Word Int (r + 1))) _ (fun _ => FreeVec.zero) rfl
                · intro _ _; exact ((FreeVec.mod k (Word Int (r + 1))).zero_add FreeVec.zero).symm
                · intro c _; exact (m_smul_zero (FreeVec.mod k (Word Int (r + 1))) c).symm
                · intro _; rfl
              rw [hz, mapSnoc_zero, signN_zero_vec])
            (fun x₁ x₂ => by
              have ha : FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                  (fun j => mapSnoc k (gd := gdZ) j (FreeVec.add x₁ x₂)) (qPoly k m) =
                  FreeVec.add
                    (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1))) (fun j => mapSnoc k (gd := gdZ) j x₁) (qPoly k m))
                    (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1))) (fun j => mapSnoc k (gd := gdZ) j x₂) (qPoly k m)) := by
                have hc : ∀ j : Int, mapSnoc k (gd := gdZ) j (FreeVec.add x₁ x₂) =
                    FreeVec.add (mapSnoc k (gd := gdZ) j x₁) (mapSnoc k (gd := gdZ) j x₂) := fun j => mapSnoc_add k (gd := gdZ) j x₁ x₂
                apply (FreeVec.linExt_congr (FreeVec.mod k (Word Int (r + 1))) _ _ hc (qPoly k m)).trans
                symm
                apply FreeVec.linExt_unique (FreeVec.mod k (Word Int (r + 1))) _
                  (fun p => FreeVec.add
                    (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1))) (fun j => mapSnoc k (gd := gdZ) j x₁) p)
                    (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1))) (fun j => mapSnoc k (gd := gdZ) j x₂) p))
                · exact ((FreeVec.mod k (Word Int (r + 1))).zero_add FreeVec.zero).symm
                · intro p₁ p₂
                  rw [FreeVec.linExt_add, FreeVec.linExt_add]
                  let Mr := FreeVec.mod k (Word Int (r + 1))
                  change Mr.add (Mr.add _ _) (Mr.add _ _) = Mr.add (Mr.add _ _) (Mr.add _ _)
                  rw [Mr.add_assoc, ← Mr.add_assoc (FreeVec.linExt Mr (fun j => mapSnoc k (gd := gdZ) j x₁) p₂),
                      Mr.add_comm (FreeVec.linExt Mr (fun j => mapSnoc k (gd := gdZ) j x₁) p₂),
                      Mr.add_assoc, ← Mr.add_assoc]
                · intro c p
                  rw [FreeVec.linExt_smul, FreeVec.linExt_smul,
                      (FreeVec.mod k (Word Int (r + 1))).smul_add]
                · intro j; rw [FreeVec.linExt_basis, FreeVec.linExt_basis]
              rw [ha, mapSnoc_add, signN_add])
            (fun c x => by
              have hs : FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                  (fun j => mapSnoc k (gd := gdZ) j (FreeVec.smul c x)) (qPoly k m) =
                  FreeVec.smul c
                    (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1))) (fun j => mapSnoc k (gd := gdZ) j x) (qPoly k m)) := by
                have hc : ∀ j : Int, mapSnoc k (gd := gdZ) j (FreeVec.smul c x) =
                    FreeVec.smul c (mapSnoc k (gd := gdZ) j x) := fun j => mapSnoc_smul k (gd := gdZ) j c x
                apply (FreeVec.linExt_congr (FreeVec.mod k (Word Int (r + 1))) _ _ hc (qPoly k m)).trans
                symm
                apply FreeVec.linExt_unique (FreeVec.mod k (Word Int (r + 1))) _
                  (fun p => FreeVec.smul c
                    (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1))) (fun j => mapSnoc k (gd := gdZ) j x) p))
                · exact (m_smul_zero (FreeVec.mod k (Word Int (r + 1))) c).symm
                · intro p₁ p₂
                  rw [FreeVec.linExt_add]
                  exact (FreeVec.mod k (Word Int (r + 1))).smul_add c _ _
                · intro d p
                  rw [FreeVec.linExt_smul]
                  let Mr := FreeVec.mod k (Word Int (r + 1))
                  change Mr.smul c (Mr.smul d _) = Mr.smul d (Mr.smul c _)
                  rw [← Mr.mul_smul, k.mul_comm c d, Mr.mul_smul]
                · intro j; rw [FreeVec.linExt_basis]
              rw [hs, mapSnoc_smul, signN_smul])
            (fun w' => by
              congr 1; congr 1
              apply FreeVec.linExt_congr
              intro j; exact mapSnoc_basis k j w') u
          rw [eq1, eq2]
          apply FreeVec.linExt_congr
          intro w'
          congr 1
          symm
          apply FreeVec.linExt_unique M _
            (fun q => mapSnoc k (gd := gdZ) (0 : Int)
              (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
                (fun j => FreeVec.basis (Word.snoc w' j)) q))
          · rfl
          · intro q₁ q₂; rw [FreeVec.linExt_add, mapSnoc_add]
          · intro c q; rw [FreeVec.linExt_smul, mapSnoc_smul]
          · intro j; rw [FreeVec.linExt_basis, mapSnoc_basis]
        have hs_snoc' := hs_snoc (wordD k gdZ 1 r v)
        rw [homS] at hs_snoc'
        rw [hs_snoc']
        have hs_tail : FreeVec.linExt (FreeVec.mod k (Word Int (r + 2)))
            (fun w => match w with
              | Word.snoc v' m' =>
                signN (FreeVec.mod k (Word Int (r + 2))) (r + 1)
                  (FreeVec.linExt (FreeVec.mod k (Word Int (r + 2))) (fun j => FreeVec.basis (Word.snoc (Word.snoc v' j) 0))
                    (qPoly k m')))
            (signN (FreeVec.mod k (Word Int (r + 1))) (r + 1)
              (FreeVec.add (FreeVec.basis (wordMulRight gdZ v (1 + m)))
                (FreeVec.neg (FreeVec.basis (wordMulRight gdZ v m))))) =
            FreeVec.basis (Word.snoc (wordMulRight gdZ v m) 0) := by
          cases v with
          | snoc v₀ a =>
            have hsign_out : ∀ y,
                FreeVec.linExt (FreeVec.mod k (Word Int (r + 2)))
                  (fun w => match w with
                    | Word.snoc v' m' =>
                      signN (FreeVec.mod k (Word Int (r + 2))) (r + 1)
                        (FreeVec.linExt (FreeVec.mod k (Word Int (r + 2))) (fun j => FreeVec.basis (Word.snoc (Word.snoc v' j) 0))
                          (qPoly k m')))
                  (signN (FreeVec.mod k (Word Int (r + 1))) (r + 1) y) =
                signN (FreeVec.mod k (Word Int (r + 2))) (r + 1)
                  (FreeVec.linExt (FreeVec.mod k (Word Int (r + 2)))
                    (fun w => match w with
                      | Word.snoc v' m' =>
                        signN (FreeVec.mod k (Word Int (r + 2))) (r + 1)
                          (FreeVec.linExt (FreeVec.mod k (Word Int (r + 2))) (fun j => FreeVec.basis (Word.snoc (Word.snoc v' j) 0))
                            (qPoly k m'))) y) := by
              intro y
              unfold signN
              rcases nat_mod2_cases (r + 1) with h0 | h1
              · simp [h0]
              · simp [h1, FreeVec.linExt_neg]
            rw [hsign_out, FreeVec.linExt_add, FreeVec.linExt_neg,
                FreeVec.linExt_basis, FreeVec.linExt_basis]
            simp only [wordMulRight]
            change signN M (r + 1) (M.add (signN M (r + 1) _) (M.neg (signN M (r + 1) _))) = _
            rw [← signN_neg, ← signN_add, signN_signN]
            have hcomm : Int.add a (1 + m) = (Int.add a m) + 1 := by
              change a + (1 + m) = (a + m) + 1
              rw [Int.add_comm 1 m, ← Int.add_assoc]
            rw [hcomm, ← FreeVec.linExt_neg, ← FreeVec.linExt_add, qPoly_step, FreeVec.linExt_basis]
        rw [hs_tail]
        let A := signN M (r + 1)
          (mapSnoc k (gd := gdZ) (0 : Int)
            (FreeVec.linExt (FreeVec.mod k (Word Int (r + 1)))
              (fun j => mapSnoc k (gd := gdZ) j (wordD k gdZ 1 r v)) (qPoly k m)))
        let B := FreeVec.basis (k := k) (Word.snoc (wordMulRight gdZ v m) 0)
        let C := FreeVec.basis (k := k) (Word.snoc v 0)
        let D := FreeVec.basis (k := k) (Word.snoc v m)
        change M.add
            (M.add
              (M.add (M.neg A) (M.add (M.neg B) C))
              (M.add D (M.neg C)))
            (M.add A B) = D
        rw [M.add_comm D (M.neg C), M.add_assoc (M.neg A) (M.add (M.neg B) C),
            ← M.add_assoc (M.add (M.neg B) C) (M.neg C) D,
            M.add_assoc (M.neg B) C (M.neg C), m_add_right_neg M C, m_add_zero M]
        rw [M.add_assoc (M.neg A), M.add_assoc (M.neg B) D (M.add A B),
            M.add_comm D (M.add A B), ← M.add_assoc (M.neg B) (M.add A B) D,
            M.add_comm A B, ← M.add_assoc (M.neg B) B A, M.add_left_neg, M.zero_add,
            ← M.add_assoc (M.neg A) A D, M.add_left_neg, M.zero_add]
  have eq1 := FreeVec.linExt_unique M
    (fun w => FreeVec.add (freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) (FreeVec.basis w)))
      (homS k n (freeAttachD k gdZ 1 n (FreeVec.basis w))))
    (fun u => FreeVec.add (freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) u))
      (homS k n (freeAttachD k gdZ 1 n u)))
    (by
      have h1 : freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) FreeVec.zero) = FreeVec.zero := rfl
      have h2 : homS k n (freeAttachD k gdZ 1 n FreeVec.zero) = FreeVec.zero := by cases n <;> rfl
      rw [h1, h2]
      exact M.zero_add M.zero)
    (fun u₁ u₂ => by
      have hs1 : homS k (n + 1) (FreeVec.add u₁ u₂) =
          FreeVec.add (homS k (n + 1) u₁) (homS k (n + 1) u₂) := FreeVec.linExt_add _ _ u₁ u₂
      have hs2 : ∀ y₁ y₂, homS k n (FreeVec.add y₁ y₂) =
          FreeVec.add (homS k n y₁) (homS k n y₂) := by
        cases n <;> exact FreeVec.linExt_add _ _
      rw [hs1, freeAttachD_add, freeAttachD_add, hs2]
      change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
      rw [M.add_assoc, ← M.add_assoc (freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) u₂)),
          M.add_comm (freeAttachD k gdZ 1 (n + 1) (homS k (n + 1) u₂)), M.add_assoc, ← M.add_assoc])
    (fun c u => by
      have hs1 : homS k (n + 1) (FreeVec.smul c u) = FreeVec.smul c (homS k (n + 1) u) :=
        FreeVec.linExt_smul _ _ c u
      have hs2 : ∀ y, homS k n (FreeVec.smul c y) = FreeVec.smul c (homS k n y) := by
        cases n <;> exact FreeVec.linExt_smul _ _ c
      rw [hs1, freeAttachD_smul, freeAttachD_smul, hs2, M.smul_add])
    (fun _ => rfl) x
  have eq2 := FreeVec.linExt_unique M FreeVec.basis id rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) x
  rw [eq1, FreeVec.linExt_congr M _ _ h_w x, ← eq2]
  rfl

theorem augZ_isQuasiIso : IsQuasiIso (augZ k) where
  surj n y _ := by
    cases n with
    | zero =>
      dsimp only [mkGroundFieldDga] at y
      refine ⟨FreeVec.smul y (FreeVec.basis (Word.single 0)), trivial, PUnit.unit, ?_⟩
      change k.zero = k.add (FreeVec.linExt (FieldMod k) (fun _ => k.one)
        (FreeVec.smul y (FreeVec.basis (Word.single 0)))) (k.neg y)
      rw [FreeVec.linExt_smul, FreeVec.linExt_basis]
      change k.zero = k.add (k.mul y k.one) (k.neg y)
      rw [f_mul_one, f_add_right_neg]
    | succ m =>
      refine ⟨FreeVec.zero, rfl, PUnit.unit, rfl⟩
  inj n x hcyc hbd := by
    cases n with
    | zero =>
      dsimp only [mkFreeAttachDga] at x
      rcases hbd with ⟨_, hdy⟩
      have haug0 : (augZ k).toFun 0 x = k.zero := hdy.symm
      refine ⟨homS k 0 x, ?_⟩
      change freeAttachD k gdZ 1 0 (homS k 0 x) = x
      rw [homS_zero_contract, haug0]
      have hz : FreeVec.smul k.zero (FreeVec.basis (Word.single (0 : Int))) = FreeVec.zero :=
        m_zero_smul (FreeVec.mod k (Word Int 0)) (FreeVec.basis (Word.single (0 : Int)))
      have hn : FreeVec.neg (FreeVec.zero : FreeVec k (Word Int 0)) = FreeVec.zero :=
        m_neg_zero (FreeVec.mod k (Word Int 0))
      rw [hz, hn]
      exact m_add_zero (FreeVec.mod k (Word Int 0)) x
    | succ m =>
      refine ⟨homS k (m + 1) x, ?_⟩
      have hcon := homS_pos_contract k m x
      have hd0 : freeAttachD k gdZ 1 m x = FreeVec.zero := hcyc
      have hs0 : homS k m FreeVec.zero = FreeVec.zero := by
        cases m <;> rfl
      rw [hd0, hs0] at hcon
      let M := FreeVec.mod k (Word Int (m + 1))
      change M.add (freeAttachD k gdZ 1 (m + 1) (homS k (m + 1) x)) M.zero = x at hcon
      rw [m_add_zero M] at hcon
      exact hcon

end Part1

/-! ## Section 6: Part 2 — Split Exact Obstruction (Q_{Z^2} ≄ k[Z]) -/

section Part2

variable (k : FieldData)

/-- Canonical projection `π : Q_{Z^2} → k[Z]` sending `(m, n) ↦ n` and `h ↦ 0`. -/
def projZ2 : DgaHom (mkFreeAttachDga k gdZ2 (1, 0)) (mkGroupAlgDga k gdZ) where
  toFun n :=
    match n with
    | 0 => FreeVec.linExt (FreeVec.mod k Int) (fun w =>
        match w with | Word.single p => FreeVec.basis p.2)
    | _ + 1 => fun _ => PUnit.unit
  map_add n x y := by
    cases n with
    | zero => exact FreeVec.linExt_add _ _ x y
    | succ _ => rfl
  map_smul n c x := by
    cases n with
    | zero => exact FreeVec.linExt_smul _ _ c x
    | succ _ => rfl
  map_one := FreeVec.linExt_basis _ _ (Word.single (0, 0))
  map_mul {p q} x y := by
    cases p <;> cases q
    · dsimp only [mkFreeAttachDga] at x y
      let M := FreeVec.mod k Int
      let f := FreeVec.linExt M (fun w : Word (Int × Int) 0 =>
        match w with | Word.single p => FreeVec.basis p.2)
      have f_add : ∀ a b, f (FreeVec.add a b) = FreeVec.add (f a) (f b) := FreeVec.linExt_add _ _
      have f_smul : ∀ c a, f (FreeVec.smul c a) = FreeVec.smul c (f a) := FreeVec.linExt_smul _ _
      let mu := FreeVec.bilinExt M (fun a b : Int => FreeVec.basis (a + b))
      change f (freeAttachMul k (gd := gdZ2) x y) = mu (f x) (f y)
      have h_u : ∀ u : Word (Int × Int) 0,
          f (freeAttachMul k (gd := gdZ2) (FreeVec.basis u) y) = mu (f (FreeVec.basis u)) (f y) := by
        intro u
        have eq1 := FreeVec.linExt_unique M
          (fun v => f (freeAttachMul k (gd := gdZ2) (FreeVec.basis u) (FreeVec.basis v)))
          (fun w => f (freeAttachMul k (gd := gdZ2) (FreeVec.basis u) w))
          (by
            change f (FreeVec.bilinExt (FreeVec.mod k (Word (Int × Int) 0))
              (fun (a b : Word (Int × Int) 0) => FreeVec.basis (wordMul gdZ2 a b)) (FreeVec.basis u) FreeVec.zero) = FreeVec.zero
            unfold FreeVec.bilinExt
            rw [FreeVec.linExt_basis]; rfl)
          (fun w₁ w₂ => by rw [freeAttachMul_add_right, f_add])
          (fun c w => by rw [freeAttachMul_smul_right, f_smul])
          (fun _ => rfl) y
        have eq2 := FreeVec.linExt_unique M
          (fun v => mu (f (FreeVec.basis u)) (f (FreeVec.basis v)))
          (fun w => mu (f (FreeVec.basis u)) (f w))
          (by
            cases u with
            | single p₀ =>
              simp only [f, FreeVec.linExt_basis, mu]
              unfold FreeVec.bilinExt
              rw [FreeVec.linExt_basis]; rfl)
          (fun w₁ w₂ => by rw [f_add]; exact FreeVec.bilinExt_add_right M _ _ _ _)
          (fun c w => by rw [f_smul]; exact FreeVec.bilinExt_smul_right M _ c _ _)
          (fun _ => rfl) y
        rw [eq1, eq2]
        apply FreeVec.linExt_congr
        intro v
        cases u with
        | single p₀ =>
          cases v with
          | single q₀ =>
            rw [freeAttachMul_basis]
            simp only [f, mu, FreeVec.linExt_basis]
            exact (FreeVec.bilinExt_basis M (fun a b : Int => FreeVec.basis (a + b)) p₀.2 q₀.2).symm
      have eq1 := FreeVec.linExt_unique M
        (fun u => f (freeAttachMul k (gd := gdZ2) (FreeVec.basis u) y))
        (fun w => f (freeAttachMul k (gd := gdZ2) w y))
        rfl
        (fun w₁ w₂ => by rw [freeAttachMul_add_left, f_add])
        (fun c w => by rw [freeAttachMul_smul_left, f_smul])
        (fun _ => rfl) x
      have eq2 := FreeVec.linExt_unique M
        (fun u => mu (f (FreeVec.basis u)) (f y))
        (fun w => mu (f w) (f y))
        rfl
        (fun w₁ w₂ => by rw [f_add]; exact FreeVec.bilinExt_add_left M _ _ _ _)
        (fun c w => by rw [f_smul]; exact FreeVec.bilinExt_smul_left M _ c _ _)
        (fun _ => rfl) x
      rw [eq1, eq2]
      exact FreeVec.linExt_congr M _ _ h_u x
    · rfl
    · rfl
    · rfl
  map_d n x := by
    cases n with
    | zero =>
      dsimp only [mkFreeAttachDga] at x
      let M := FreeVec.mod k Int
      let f := FreeVec.linExt M (fun w : Word (Int × Int) 0 =>
        match w with | Word.single p => FreeVec.basis p.2)
      have f_add : ∀ a b, f (FreeVec.add a b) = FreeVec.add (f a) (f b) := FreeVec.linExt_add _ _
      have f_smul : ∀ c a, f (FreeVec.smul c a) = FreeVec.smul c (f a) := FreeVec.linExt_smul _ _
      have f_neg : ∀ a, f (FreeVec.neg a) = FreeVec.neg (f a) := FreeVec.linExt_neg _ _
      have f_basis : ∀ p, f (FreeVec.basis (Word.single p)) = FreeVec.basis p.2 :=
        fun p => FreeVec.linExt_basis M (fun w => match w with | Word.single q => FreeVec.basis q.2) (Word.single p)
      change f (freeAttachD k gdZ2 (1, 0) 0 x) = FreeVec.zero
      have h_w : ∀ w : Word (Int × Int) 1, f (wordD k gdZ2 (1, 0) 0 w) = FreeVec.zero := by
        intro w
        cases w with
        | snoc v p₁ =>
          cases v with
          | single p₀ =>
            change f (FreeVec.add (FreeVec.basis (Word.single ((p₀.1 + 1) + p₁.1, (p₀.2 + 0) + p₁.2)))
              (FreeVec.neg (FreeVec.basis (Word.single (p₀.1 + p₁.1, p₀.2 + p₁.2))))) = FreeVec.zero
            rw [f_add, f_neg, f_basis, f_basis]
            simp only [Int.add_zero]
            exact m_add_right_neg M (FreeVec.basis (p₀.2 + p₁.2))
      have eq1 := FreeVec.linExt_unique M
        (fun w => f (wordD k gdZ2 (1, 0) 0 w))
        (fun u => f (freeAttachD k gdZ2 (1, 0) 0 u))
        rfl
        (fun u₁ u₂ => by rw [freeAttachD_add, f_add])
        (fun c u => by rw [freeAttachD_smul, f_smul])
        (fun w => by rw [freeAttachD_basis]) x
      rw [eq1, FreeVec.linExt_congr M _ (fun _ => FreeVec.zero) h_w x]
      symm
      apply FreeVec.linExt_unique M (fun _ => FreeVec.zero) (fun _ => FreeVec.zero) rfl
      · intro _ _; exact (M.zero_add FreeVec.zero).symm
      · intro c _; exact (m_smul_zero M c).symm
      · intro _; rfl
    | succ _ => rfl

/-- Section `ι_0 : k[Z] → (Q_{Z^2})_0` sending `t^n ↦ (0, n)`. -/
def secZ2 : FreeVec k Int → FreeVec k (Word (Int × Int) 0) :=
  FreeVec.linExt (FreeVec.mod k (Word (Int × Int) 0)) (fun n => FreeVec.basis (Word.single (0, n)))

/-- Degree-0 contracting homotopy `s_0 : (Q_{Z^2})_0 → (Q_{Z^2})_1` for `π`. -/
def homS0Z2 : FreeVec k (Word (Int × Int) 0) → FreeVec k (Word (Int × Int) 1) :=
  FreeVec.linExt (FreeVec.mod k (Word (Int × Int) 1)) (fun w =>
    match w with
    | Word.single p =>
      FreeVec.linExt (FreeVec.mod k (Word (Int × Int) 1))
        (fun j => FreeVec.basis (Word.snoc (Word.single (j, 0)) (0, p.2))) (qPoly k p.1))

theorem projZ2_secZ2 (y : FreeVec k Int) : (projZ2 k).toFun 0 (secZ2 k y) = y := by
  let M := FreeVec.mod k Int
  have eq1 := FreeVec.linExt_unique M FreeVec.basis (fun u => (projZ2 k).toFun 0 (secZ2 k u))
    rfl
    (fun u₁ u₂ => by rw [secZ2, FreeVec.linExt_add]; exact (projZ2 k).map_add 0 _ _)
    (fun c u => by rw [secZ2, FreeVec.linExt_smul]; exact (projZ2 k).map_smul 0 c _)
    (fun n => by rw [secZ2, FreeVec.linExt_basis]; exact FreeVec.linExt_basis M (fun w => match w with | Word.single p => FreeVec.basis p.2) (Word.single (0, n))) y
  have eq2 := FreeVec.linExt_unique M FreeVec.basis id rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) y
  rw [eq1, ← eq2]
  rfl

theorem homS0Z2_contract (x : FreeVec k (Word (Int × Int) 0)) :
    freeAttachD k gdZ2 (1, 0) 0 (homS0Z2 k x) =
      FreeVec.add x (FreeVec.neg (secZ2 k ((projZ2 k).toFun 0 x))) := by
  let M := FreeVec.mod k (Word (Int × Int) 0)
  have h_w : ∀ w : Word (Int × Int) 0,
      freeAttachD k gdZ2 (1, 0) 0 (homS0Z2 k (FreeVec.basis w)) =
        FreeVec.add (FreeVec.basis w)
          (FreeVec.neg (secZ2 k ((projZ2 k).toFun 0 (FreeVec.basis w)))) := by
    intro w
    cases w with
    | single p =>
      rcases p with ⟨m, n⟩
      simp only [homS0Z2, projZ2, secZ2, FreeVec.linExt_basis]
      have hd_lin : ∀ q : FreeVec k Int,
          freeAttachD k gdZ2 (1, 0) 0
            (FreeVec.linExt (FreeVec.mod k (Word (Int × Int) 1))
              (fun j => FreeVec.basis (Word.snoc (Word.single (j, 0)) (0, n))) q) =
            FreeVec.linExt M (fun j => FreeVec.basis (Word.single (j, n)))
              (FreeVec.add (shiftInt1 k q) (FreeVec.neg q)) := by
        intro q
        have eq1 := FreeVec.linExt_unique M
          (fun j => wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (j, 0)) (0, n)))
          (fun p' => freeAttachD k gdZ2 (1, 0) 0
            (FreeVec.linExt (FreeVec.mod k (Word (Int × Int) 1))
              (fun j => FreeVec.basis (Word.snoc (Word.single (j, 0)) (0, n))) p'))
          rfl
          (fun p₁ p₂ => by rw [FreeVec.linExt_add]; exact FreeVec.linExt_add _ _ _ _)
          (fun c p' => by rw [FreeVec.linExt_smul]; exact FreeVec.linExt_smul _ _ _ _)
          (fun j => by rw [FreeVec.linExt_basis, freeAttachD, FreeVec.linExt_basis]) q
        have eq2 := FreeVec.linExt_unique M
          (fun j => FreeVec.add (FreeVec.basis (Word.single (j + 1, n)))
            (FreeVec.neg (FreeVec.basis (Word.single (j, n)))))
          (fun p' => FreeVec.linExt M (fun j => FreeVec.basis (Word.single (j, n)))
            (FreeVec.add (shiftInt1 k p') (FreeVec.neg p')))
          (by
            change FreeVec.linExt M _ (FreeVec.add FreeVec.zero (FreeVec.neg FreeVec.zero)) = FreeVec.zero
            rw [FreeVec.linExt_add, FreeVec.linExt_neg, FreeVec.linExt_zero,
                m_neg_zero M, M.zero_add])
          (fun p₁ p₂ => by
            have hna : ∀ a b : FreeVec k Int,
                FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) :=
              m_neg_add (FreeVec.mod k Int)
            rw [shiftInt1_add, hna]
            have hrw : FreeVec.add (FreeVec.add (shiftInt1 k p₁) (shiftInt1 k p₂))
                (FreeVec.add (FreeVec.neg p₁) (FreeVec.neg p₂)) =
                FreeVec.add (FreeVec.add (shiftInt1 k p₁) (FreeVec.neg p₁))
                  (FreeVec.add (shiftInt1 k p₂) (FreeVec.neg p₂)) := by
              let M' := FreeVec.mod k Int
              change M'.add (M'.add _ _) (M'.add _ _) = M'.add (M'.add _ _) (M'.add _ _)
              rw [M'.add_assoc, ← M'.add_assoc (shiftInt1 k p₂),
                  M'.add_comm (shiftInt1 k p₂), M'.add_assoc, ← M'.add_assoc]
            rw [hrw, FreeVec.linExt_add])
          (fun c p' => by
            have hsn : ∀ c₁ (v : FreeVec k Int),
                FreeVec.smul c₁ (FreeVec.neg v) = FreeVec.neg (FreeVec.smul c₁ v) :=
              m_smul_neg (FreeVec.mod k Int)
            have hsa : ∀ c₁ (a b : FreeVec k Int),
                FreeVec.smul c₁ (FreeVec.add a b) = FreeVec.add (FreeVec.smul c₁ a) (FreeVec.smul c₁ b) :=
              (FreeVec.mod k Int).smul_add
            rw [shiftInt1_smul, ← hsn, ← hsa, FreeVec.linExt_smul])
          (fun j => by
            rw [FreeVec.linExt_add, FreeVec.linExt_neg, shiftInt1_basis,
                FreeVec.linExt_basis, FreeVec.linExt_basis]) q
        rw [eq1, eq2]
        apply FreeVec.linExt_congr
        intro j
        change FreeVec.add (FreeVec.basis (Word.single ((j + 1) + 0, (0 + 0) + n)))
          (FreeVec.neg (FreeVec.basis (Word.single (j + 0, 0 + n)))) = _
        have h1 : (j + 1) + 0 = j + 1 := Int.add_zero (j + 1)
        have h2 : (0 + 0) + n = n := by simp only [Int.zero_add]
        have h3 : j + 0 = j := Int.add_zero j
        have h4 : 0 + n = n := Int.zero_add n
        rw [h1, h2, h3, h4]
      rw [hd_lin, qPoly_telescope, FreeVec.linExt_add, FreeVec.linExt_neg,
          FreeVec.linExt_basis, FreeVec.linExt_basis]
  have eq1 := FreeVec.linExt_unique M
    (fun w => freeAttachD k gdZ2 (1, 0) 0 (homS0Z2 k (FreeVec.basis w)))
    (fun u => freeAttachD k gdZ2 (1, 0) 0 (homS0Z2 k u))
    rfl
    (fun u₁ u₂ => by rw [homS0Z2, FreeVec.linExt_add]; exact FreeVec.linExt_add _ _ _ _)
    (fun c u => by rw [homS0Z2, FreeVec.linExt_smul]; exact FreeVec.linExt_smul _ _ _ _)
    (fun _ => rfl) x
  have eq2 := FreeVec.linExt_unique M
    (fun w => FreeVec.add (FreeVec.basis w)
      (FreeVec.neg (secZ2 k ((projZ2 k).toFun 0 (FreeVec.basis w)))))
    (fun u => FreeVec.add u (FreeVec.neg (secZ2 k ((projZ2 k).toFun 0 u))))
    (by
      have h0 : secZ2 k ((projZ2 k).toFun 0 FreeVec.zero) = FreeVec.zero := rfl
      rw [h0]
      change M.add M.zero (M.neg M.zero) = M.zero
      rw [m_neg_zero M, M.zero_add])
    (fun u₁ u₂ => by
      let p0 : FreeVec k (Word (Int × Int) 0) → FreeVec k Int := (projZ2 k).toFun 0
      have ha : p0 (FreeVec.add u₁ u₂) = FreeVec.add (p0 u₁) (p0 u₂) := FreeVec.linExt_add _ _ u₁ u₂
      have hsec : ∀ a b, secZ2 k (FreeVec.add a b) = FreeVec.add (secZ2 k a) (secZ2 k b) := FreeVec.linExt_add _ _
      have hna : ∀ a b : FreeVec k (Word (Int × Int) 0),
          FreeVec.neg (FreeVec.add a b) = FreeVec.add (FreeVec.neg a) (FreeVec.neg b) := m_neg_add M
      change FreeVec.add (FreeVec.add u₁ u₂) (FreeVec.neg (secZ2 k (p0 (FreeVec.add u₁ u₂)))) = _
      rw [ha, hsec, hna]
      change M.add (M.add u₁ u₂) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
      rw [M.add_assoc, ← M.add_assoc u₂, M.add_comm u₂, M.add_assoc, ← M.add_assoc])
    (fun c u => by
      let p0 : FreeVec k (Word (Int × Int) 0) → FreeVec k Int := (projZ2 k).toFun 0
      have hs : p0 (FreeVec.smul c u) = FreeVec.smul c (p0 u) := FreeVec.linExt_smul _ _ c u
      have hsec : ∀ c₁ a, secZ2 k (FreeVec.smul c₁ a) = FreeVec.smul c₁ (secZ2 k a) := FreeVec.linExt_smul _ _
      have hsn : ∀ c₁ (v : FreeVec k (Word (Int × Int) 0)),
          FreeVec.smul c₁ (FreeVec.neg v) = FreeVec.neg (FreeVec.smul c₁ v) := m_smul_neg M
      change FreeVec.add (FreeVec.smul c u) (FreeVec.neg (secZ2 k (p0 (FreeVec.smul c u)))) = _
      rw [hs, hsec, ← hsn]
      exact (M.smul_add c _ _).symm)
    (fun _ => rfl) x
  rw [eq1, eq2]
  exact FreeVec.linExt_congr M _ _ h_w x

theorem projZ2_isH0Iso : IsH0Iso (projZ2 k) where
  surj y := by
    dsimp only [mkGroupAlgDga] at y
    refine ⟨secZ2 k y, PUnit.unit, ?_⟩
    change FreeVec.zero = FreeVec.add ((projZ2 k).toFun 0 (secZ2 k y)) (FreeVec.neg y)
    rw [projZ2_secZ2]
    exact (m_add_right_neg (FreeVec.mod k Int) y).symm
  inj x hbd := by
    dsimp only [mkFreeAttachDga] at x
    rcases hbd with ⟨_, hdy⟩
    have hp0 : (projZ2 k).toFun 0 x = FreeVec.zero := hdy.symm
    refine ⟨homS0Z2 k x, ?_⟩
    change freeAttachD k gdZ2 (1, 0) 0 (homS0Z2 k x) = x
    rw [homS0Z2_contract, hp0]
    have hs0 : secZ2 k FreeVec.zero = FreeVec.zero := rfl
    rw [hs0]
    let M := FreeVec.mod k (Word (Int × Int) 0)
    change M.add x (M.neg M.zero) = x
    rw [m_neg_zero M, m_add_zero M]

/-- Obstruction invariant `ψ : (Q_{Z^2})_1 → FreeVec k (Int × Int)` forgetting the `a`-coordinate. -/
def psiInv : FreeVec k (Word (Int × Int) 1) → FreeVec k (Int × Int) :=
  FreeVec.linExt (FreeVec.mod k (Int × Int)) (fun w =>
    match w with
    | Word.snoc (Word.single p₀) p₁ => FreeVec.basis (p₀.2, p₁.2))

theorem psiInv_d1_eq_zero (y : FreeVec k (Word (Int × Int) 2)) :
    psiInv k (freeAttachD k gdZ2 (1, 0) 1 y) = FreeVec.zero := by
  let M := FreeVec.mod k (Int × Int)
  have h_w : ∀ w : Word (Int × Int) 2, psiInv k (wordD k gdZ2 (1, 0) 1 w) = FreeVec.zero := by
    intro w
    cases w with
    | snoc v p₂ =>
      cases v with
      | snoc v₀ p₁ =>
        cases v₀ with
        | single p₀ =>
          change psiInv k (FreeVec.add
            (mapSnoc k (gd := gdZ2) p₂
              (FreeVec.add (FreeVec.basis (Word.single ((p₀.1 + 1) + p₁.1, (p₀.2 + 0) + p₁.2)))
                (FreeVec.neg (FreeVec.basis (Word.single (p₀.1 + p₁.1, p₀.2 + p₁.2))))))
            (signN (FreeVec.mod k (Word (Int × Int) 1)) 1
              (FreeVec.add
                (FreeVec.basis (Word.snoc (Word.single p₀) (p₁.1 + (1 + p₂.1), p₁.2 + (0 + p₂.2))))
                (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single p₀) (p₁.1 + p₂.1, p₁.2 + p₂.2))))))) =
            FreeVec.zero
          rw [mapSnoc_add, mapSnoc_neg, mapSnoc_basis, mapSnoc_basis]
          have hneg1 : signN (FreeVec.mod k (Word (Int × Int) 1)) 1
              (FreeVec.add
                (FreeVec.basis (Word.snoc (Word.single p₀) (p₁.1 + (1 + p₂.1), p₁.2 + (0 + p₂.2))))
                (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single p₀) (p₁.1 + p₂.1, p₁.2 + p₂.2))))) =
              FreeVec.neg
                (FreeVec.add
                  (FreeVec.basis (Word.snoc (Word.single p₀) (p₁.1 + (1 + p₂.1), p₁.2 + (0 + p₂.2))))
                  (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single p₀) (p₁.1 + p₂.1, p₁.2 + p₂.2))))) := rfl
          rw [hneg1]
          rw [psiInv, FreeVec.linExt_add, FreeVec.linExt_add, FreeVec.linExt_neg,
              FreeVec.linExt_neg, FreeVec.linExt_add, FreeVec.linExt_neg,
              FreeVec.linExt_basis, FreeVec.linExt_basis, FreeVec.linExt_basis, FreeVec.linExt_basis]
          simp only [Int.add_zero, Int.zero_add]
          have harn : ∀ u : FreeVec k (Int × Int), FreeVec.add u (FreeVec.neg u) = FreeVec.zero :=
            m_add_right_neg M
          have hnz : FreeVec.neg (FreeVec.zero : FreeVec k (Int × Int)) = FreeVec.zero := m_neg_zero M
          rw [harn, harn, hnz]
          exact M.zero_add M.zero
  have eq1 := FreeVec.linExt_unique M
    (fun w => psiInv k (wordD k gdZ2 (1, 0) 1 w))
    (fun u => psiInv k (freeAttachD k gdZ2 (1, 0) 1 u))
    rfl
    (fun u₁ u₂ => by rw [freeAttachD_add]; exact FreeVec.linExt_add _ _ _ _)
    (fun c u => by rw [freeAttachD_smul]; exact FreeVec.linExt_smul _ _ _ _)
    (fun w => by rw [freeAttachD_basis]) y
  rw [eq1, FreeVec.linExt_congr M _ (fun _ => FreeVec.zero) h_w]
  symm
  apply FreeVec.linExt_unique M (fun _ => FreeVec.zero) (fun _ => FreeVec.zero) rfl
  · intro _ _; exact (M.zero_add FreeVec.zero).symm
  · intro c _; exact (m_smul_zero M c).symm
  · intro _; rfl

/-- Non-vanishing of `H_1` is invariant under DGA quasi-isomorphisms and zig-zags. -/
def HasNonTrivialH1 {k : FieldData} (R : DGA k) : Prop :=
  ∃ z : (R.mod 1).Carrier, IsCycle R 1 z ∧ ¬ IsBoundary R 1 z

theorem qiso_preserves_H1 {k : FieldData} {R S : DGA k} (f : DgaHom R S) (hf : IsQuasiIso f) :
    HasNonTrivialH1 R ↔ HasNonTrivialH1 S := by
  constructor
  · rintro ⟨z, hcyc, hnbd⟩
    refine ⟨f.toFun 1 z, ?_, ?_⟩
    · change S.d 0 (f.toFun 1 z) = (S.mod 0).zero
      rw [← f.map_d 0 z, hcyc, dga_hom_map_zero]
    · intro hbd
      exact hnbd (hf.inj 1 z hcyc hbd)
  · rintro ⟨w, hcyc, hnbd⟩
    rcases hf.surj 1 w hcyc with ⟨z, hzcyc, u, hu⟩
    refine ⟨z, hzcyc, ?_⟩
    rintro ⟨v, hv⟩
    apply hnbd
    refine ⟨(S.mod 2).add (f.toFun 2 v) ((S.mod 2).neg u), ?_⟩
    rw [S.d_add, dga_d_neg, ← f.map_d 1 v, hv, hu]
    let M := S.mod 1
    change M.add (f.toFun 1 z) (M.neg (M.add (f.toFun 1 z) (M.neg w))) = w
    rw [m_neg_add M, m_neg_neg M, ← M.add_assoc, m_add_right_neg, M.zero_add]

theorem dgaEquiv_preserves_H1 {k : FieldData} {R T : DGA k} (heq : DgaEquiv R T) :
    HasNonTrivialH1 R ↔ HasNonTrivialH1 T := by
  induction heq with
  | refl _ => exact Iff.rfl
  | fwd f hf _ ih => exact (qiso_preserves_H1 f hf).trans ih
  | bwd f hf _ ih => exact (qiso_preserves_H1 f hf).symm.trans ih

end Part2

/-! ## Section 7: Final Assembly of Main Theorem -/

theorem main_proof :
    ∀ (k : FieldData),
      (∃ (R_Z K Q_Z : DGA k)
         (hR_Z : IsGroupAlgZ k R_Z)
         (hK : IsGroundFieldDga k K)
         (hQ_Z : IsFreeAttach R_Z ((R_Z.mod 0).add (hR_Z.basis 1) ((R_Z.mod 0).neg R_Z.one)) Q_Z)
         (ε : DgaHom Q_Z K),
         (∀ m, hK.deg0Equiv (ε.toFun 0 (hQ_Z.incl.toFun 0 (hR_Z.basis m))) = k.one) ∧
         ε.toFun 1 hQ_Z.genH = (K.mod 1).zero ∧
         IsQuasiIso ε ∧
         DgaEquiv Q_Z K) ∧
      (∃ (R_Z2 R_Z Q_Z2 : DGA k)
         (hR_Z2 : IsGroupAlgZ2 k R_Z2)
         (hR_Z : IsGroupAlgZ k R_Z)
         (hQ_Z2 : IsFreeAttach R_Z2
           ((R_Z2.mod 0).add (hR_Z2.basis (1, 0)) ((R_Z2.mod 0).neg R_Z2.one)) Q_Z2)
         (π : DgaHom Q_Z2 R_Z),
         (∀ m n, π.toFun 0 (hQ_Z2.incl.toFun 0 (hR_Z2.basis (m, n))) = hR_Z.basis n) ∧
         π.toFun 1 hQ_Z2.genH = (R_Z.mod 1).zero ∧
         IsH0Iso π ∧
         (let b := hQ_Z2.incl.toFun 0 (hR_Z2.basis (0, 1))
          let h := hQ_Z2.genH
          let z : (Q_Z2.mod 1).Carrier :=
            (Q_Z2.mod 1).add
              (shiftN (C := fun m => (Q_Z2.mod m).Carrier) (Nat.zero_add 1) (Q_Z2.mul b h))
              ((Q_Z2.mod 1).neg (Q_Z2.mul h b))
          Q_Z2.d 0 z = (Q_Z2.mod 0).zero ∧
          (∀ y : (Q_Z2.mod 2).Carrier, Q_Z2.d 1 y ≠ z)) ∧
         (DgaEquiv Q_Z2 R_Z → False)) := by
  intro k
  constructor
  · refine ⟨mkGroupAlgDga k gdZ, mkGroundFieldDga k, mkFreeAttachDga k gdZ 1,
            mkIsGroupAlgZ k, mkIsGroundFieldDga k, mkIsFreeAttach k gdZ 1, augZ k,
            ?_, rfl, augZ_isQuasiIso k,
            DgaEquiv.fwd (augZ k) (augZ_isQuasiIso k) (DgaEquiv.refl _)⟩
    intro m
    change FreeVec.linExt (FieldMod k) (fun _ => k.one)
      (FreeVec.linExt (FreeVec.mod k (Word Int 0)) (fun g => FreeVec.basis (Word.single g))
        (FreeVec.basis m)) = k.one
    rw [FreeVec.linExt_basis, FreeVec.linExt_basis]
  · refine ⟨mkGroupAlgDga k gdZ2, mkGroupAlgDga k gdZ, mkFreeAttachDga k gdZ2 (1, 0),
            mkIsGroupAlgZ2 k, mkIsGroupAlgZ k, mkIsFreeAttach k gdZ2 (1, 0), projZ2 k,
            ?_, rfl, projZ2_isH0Iso k, ?_, ?_⟩
    · intro m n
      change FreeVec.linExt (FreeVec.mod k Int)
        (fun w => match w with | Word.single p => FreeVec.basis p.2)
        (FreeVec.linExt (FreeVec.mod k (Word (Int × Int) 0)) (fun g => FreeVec.basis (Word.single g))
          (FreeVec.basis (m, n))) = FreeVec.basis n
      rw [FreeVec.linExt_basis, FreeVec.linExt_basis]
    · dsimp only
      have hb : (freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1)) =
          FreeVec.basis (Word.single (0, 1)) :=
        FreeVec.linExt_basis (FreeVec.mod k (Word (Int × Int) 0)) (fun g => FreeVec.basis (Word.single g)) (0, 1)
      have hbh : freeAttachMul k (p := 0) (q := 1)
          ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1)))
          (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0))) =
          FreeVec.basis (Word.snoc (Word.single (0, 1)) (0, 0)) := by
        rw [hb, freeAttachMul_basis]; rfl
      have hhb : freeAttachMul k (p := 1) (q := 0)
          (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))
          ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1))) =
          FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 1)) := by
        rw [hb, freeAttachMul_basis]; rfl
      have hz_eq :
          FreeVec.add
            (shiftN (C := fun m => FreeVec k (Word (Int × Int) m)) (Nat.zero_add 1)
              (freeAttachMul k (p := 0) (q := 1)
                ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1)))
                (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))))
            (FreeVec.neg (freeAttachMul k (p := 1) (q := 0)
              (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))
              ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1))))) =
          FreeVec.add
            (FreeVec.basis (Word.snoc (Word.single (0, 1)) (0, 0)))
            (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 1)))) := by
        rw [hbh, hhb]; rfl
      constructor
      · change freeAttachD k gdZ2 (1, 0) 0
          (FreeVec.add
            (shiftN (C := fun m => FreeVec k (Word (Int × Int) m)) (Nat.zero_add 1)
              (freeAttachMul k (p := 0) (q := 1)
                ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1)))
                (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))))
            (FreeVec.neg (freeAttachMul k (p := 1) (q := 0)
              (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))
              ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1)))))) = FreeVec.zero
        rw [hz_eq, freeAttachD_add, freeAttachD_neg,
            freeAttachD_basis, freeAttachD_basis]
        have hd_eq : wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (0, 1)) (0, 0)) =
            wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (0, 0)) (0, 1)) := rfl
        rw [hd_eq]
        exact m_add_right_neg (FreeVec.mod k (Word (Int × Int) 0))
          (wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (0, 0)) (0, 1)))
      · intro y hdy
        have hpsi : psiInv k (freeAttachD k gdZ2 (1, 0) 1 y) = FreeVec.zero :=
          psiInv_d1_eq_zero k y
        change freeAttachD k gdZ2 (1, 0) 1 y =
          FreeVec.add
            (shiftN (C := fun m => FreeVec k (Word (Int × Int) m)) (Nat.zero_add 1)
              (freeAttachMul k (p := 0) (q := 1)
                ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1)))
                (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))))
            (FreeVec.neg (freeAttachMul k (p := 1) (q := 0)
              (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 0)))
              ((freeAttachIncl k gdZ2 (1, 0)).toFun 0 (FreeVec.basis (0, 1))))) at hdy
        rw [hdy, hz_eq] at hpsi
        rw [psiInv, FreeVec.linExt_add, FreeVec.linExt_neg,
            FreeVec.linExt_basis, FreeVec.linExt_basis] at hpsi
        change FreeVec.add (FreeVec.basis ((1 : Int), (0 : Int)))
          (FreeVec.neg (FreeVec.basis ((0 : Int), (1 : Int)))) = FreeVec.zero at hpsi
        have hc := congrArg (fun u => FreeVec.coeff u ((1 : Int), (0 : Int))) hpsi
        rw [FreeVec.coeff_add, FreeVec.coeff_neg, FreeVec.coeff_basis, FreeVec.coeff_basis,
            FreeVec.coeff_zero] at hc
        have hne : ((0 : Int), (1 : Int)) ≠ ((1 : Int), (0 : Int)) := by
          intro h
          have h1 := congrArg Prod.fst h
          exact Int.zero_ne_one h1
        simp only [↓reduceIte, hne, f_neg_zero, f_add_zero] at hc
        exact k.zero_ne_one hc.symm
    · intro heq
      have h1 : HasNonTrivialH1 (mkFreeAttachDga k gdZ2 (1, 0)) := by
        let z : FreeVec k (Word (Int × Int) 1) :=
          FreeVec.add
            (FreeVec.basis (Word.snoc (Word.single (0, 1)) (0, 0)))
            (FreeVec.neg (FreeVec.basis (Word.snoc (Word.single (0, 0)) (0, 1))))
        refine ⟨z, ?_, ?_⟩
        · change freeAttachD k gdZ2 (1, 0) 0 z = FreeVec.zero
          rw [freeAttachD_add, freeAttachD_neg, freeAttachD_basis, freeAttachD_basis]
          have hd_eq : wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (0, 1)) (0, 0)) =
              wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (0, 0)) (0, 1)) := rfl
          rw [hd_eq]
          exact m_add_right_neg (FreeVec.mod k (Word (Int × Int) 0))
            (wordD k gdZ2 (1, 0) 0 (Word.snoc (Word.single (0, 0)) (0, 1)))
        · rintro ⟨y, hdy⟩
          have hpsi : psiInv k (freeAttachD k gdZ2 (1, 0) 1 y) = FreeVec.zero :=
            psiInv_d1_eq_zero k y
          change freeAttachD k gdZ2 (1, 0) 1 y = z at hdy
          rw [hdy] at hpsi
          rw [psiInv, FreeVec.linExt_add, FreeVec.linExt_neg,
              FreeVec.linExt_basis, FreeVec.linExt_basis] at hpsi
          change FreeVec.add (FreeVec.basis ((1 : Int), (0 : Int)))
            (FreeVec.neg (FreeVec.basis ((0 : Int), (1 : Int)))) = FreeVec.zero at hpsi
          have hc := congrArg (fun u => FreeVec.coeff u ((1 : Int), (0 : Int))) hpsi
          rw [FreeVec.coeff_add, FreeVec.coeff_neg, FreeVec.coeff_basis, FreeVec.coeff_basis,
              FreeVec.coeff_zero] at hc
          have hne : ((0 : Int), (1 : Int)) ≠ ((1 : Int), (0 : Int)) := by
            intro h
            have h1 := congrArg Prod.fst h
            exact Int.zero_ne_one h1
          simp only [↓reduceIte, hne, f_neg_zero, f_add_zero] at hc
          exact k.zero_ne_one hc.symm
      have h2 : HasNonTrivialH1 (mkGroupAlgDga k gdZ) := (dgaEquiv_preserves_H1 heq).mp h1
      rcases h2 with ⟨w, _, hnbd⟩
      exact hnbd ⟨PUnit.unit, rfl⟩

end OMA.P_mo_331236

theorem OMA.solution : type_of% @OMA.S_mo_331236.main :=
  OMA.P_mo_331236.main_proof

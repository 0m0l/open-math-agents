import OMAStatements.S_mo_241628
import Mathlib.Tactic

open OMA.S_mo_241628

namespace OMA.P_mo_241628

/-! ### Basic SuperCommRing algebra -/

section RingLemmas

variable (R : SuperCommRing)

lemma add0_zero (a : R.E0) : R.add0 a R.zero0 = a := by
  rw [R.add0_comm, R.zero0_add]

lemma add0_right_neg (a : R.E0) : R.add0 a (R.neg0 a) = R.zero0 := by
  rw [R.add0_comm, R.add0_left_neg]

lemma add0_left_cancel {a b c : R.E0} (h : R.add0 a b = R.add0 a c) : b = c := by
  have h1 := congrArg (R.add0 (R.neg0 a)) h
  rw [← R.add0_assoc, ← R.add0_assoc, R.add0_left_neg, R.zero0_add, R.zero0_add] at h1
  exact h1

lemma neg0_eq_of_add0 {a b : R.E0} (h : R.add0 a b = R.zero0) : R.neg0 a = b := by
  apply add0_left_cancel R (a := a)
  rw [add0_right_neg, h]

lemma neg0_zero0 : R.neg0 R.zero0 = R.zero0 :=
  neg0_eq_of_add0 R (R.zero0_add R.zero0)

lemma neg0_add0 (a b : R.E0) : R.neg0 (R.add0 a b) = R.add0 (R.neg0 a) (R.neg0 b) := by
  apply neg0_eq_of_add0 R
  rw [R.add0_assoc, ← R.add0_assoc b (R.neg0 a) (R.neg0 b), R.add0_comm b (R.neg0 a),
    R.add0_assoc (R.neg0 a) b (R.neg0 b), add0_right_neg, add0_zero, add0_right_neg]

lemma add0_swap (a b c d : R.E0) :
    R.add0 (R.add0 a b) (R.add0 c d) = R.add0 (R.add0 a c) (R.add0 b d) := by
  rw [R.add0_assoc, ← R.add0_assoc b c d, R.add0_comm b c, R.add0_assoc c b d, ← R.add0_assoc]

lemma eq_add0_of_sub0 {a b c : R.E0} (h : R.add0 a (R.neg0 b) = c) : a = R.add0 c b := by
  rw [← h, R.add0_assoc, R.add0_left_neg, add0_zero]

lemma add0_neg_add_cancel_right (a b : R.E0) :
    R.add0 (R.add0 a b) (R.neg0 b) = a := by
  rw [R.add0_assoc, add0_right_neg, add0_zero]

lemma add0_neg_left_add_swap (a b : R.E0) :
    R.add0 (R.neg0 a) (R.add0 b a) = b := by
  rw [R.add0_comm b a, ← R.add0_assoc, R.add0_left_neg, R.zero0_add]

lemma add1_zero (x : R.E1) : R.add1 x R.zero1 = x := by
  rw [R.add1_comm, R.zero1_add]

lemma add1_right_neg (x : R.E1) : R.add1 x (R.neg1 x) = R.zero1 := by
  rw [R.add1_comm, R.add1_left_neg]

lemma add1_left_cancel {x y z : R.E1} (h : R.add1 x y = R.add1 x z) : y = z := by
  have h1 := congrArg (R.add1 (R.neg1 x)) h
  rw [← R.add1_assoc, ← R.add1_assoc, R.add1_left_neg, R.zero1_add, R.zero1_add] at h1
  exact h1

lemma neg1_eq_of_add1 {x y : R.E1} (h : R.add1 x y = R.zero1) : R.neg1 x = y := by
  apply add1_left_cancel R (x := x)
  rw [add1_right_neg, h]

lemma neg1_zero1 : R.neg1 R.zero1 = R.zero1 :=
  neg1_eq_of_add1 R (R.zero1_add R.zero1)

lemma neg1_add1 (x y : R.E1) : R.neg1 (R.add1 x y) = R.add1 (R.neg1 x) (R.neg1 y) := by
  apply neg1_eq_of_add1 R
  rw [R.add1_assoc, ← R.add1_assoc y (R.neg1 x) (R.neg1 y), R.add1_comm y (R.neg1 x),
    R.add1_assoc (R.neg1 x) y (R.neg1 y), add1_right_neg, add1_zero, add1_right_neg]

lemma add1_swap (a b c d : R.E1) :
    R.add1 (R.add1 a b) (R.add1 c d) = R.add1 (R.add1 a c) (R.add1 b d) := by
  rw [R.add1_assoc, ← R.add1_assoc b c d, R.add1_comm b c, R.add1_assoc c b d, ← R.add1_assoc]

lemma mul00_add_right (a b c : R.E0) :
    R.mul00 (R.add0 a b) c = R.add0 (R.mul00 a c) (R.mul00 b c) := by
  rw [R.mul00_comm, R.mul00_add, R.mul00_comm c a, R.mul00_comm c b]

lemma mul00_zero (a : R.E0) : R.mul00 a R.zero0 = R.zero0 := by
  apply add0_left_cancel R (a := R.mul00 a R.zero0)
  rw [← R.mul00_add, R.zero0_add, add0_zero]

lemma zero0_mul00 (a : R.E0) : R.mul00 R.zero0 a = R.zero0 := by
  rw [R.mul00_comm, mul00_zero]

lemma mul00_one0 (a : R.E0) : R.mul00 a R.one0 = a := by
  rw [R.mul00_comm, R.one0_mul00]

lemma mul00_neg_right (a b : R.E0) : R.mul00 a (R.neg0 b) = R.neg0 (R.mul00 a b) := by
  refine (neg0_eq_of_add0 R ?_).symm
  rw [← R.mul00_add, add0_right_neg, mul00_zero]

lemma mul00_neg_left (a b : R.E0) : R.mul00 (R.neg0 a) b = R.neg0 (R.mul00 a b) := by
  rw [R.mul00_comm, mul00_neg_right, R.mul00_comm]

lemma mul01_zero0 (x : R.E1) : R.mul01 R.zero0 x = R.zero1 := by
  apply add1_left_cancel R (x := R.mul01 R.zero0 x)
  rw [← R.mul01_add0, R.zero0_add, add1_zero]

lemma mul01_zero1 (a : R.E0) : R.mul01 a R.zero1 = R.zero1 := by
  apply add1_left_cancel R (x := R.mul01 a R.zero1)
  rw [← R.mul01_add1, R.zero1_add, add1_zero]

lemma mul01_neg0 (a : R.E0) (x : R.E1) : R.mul01 (R.neg0 a) x = R.neg1 (R.mul01 a x) := by
  refine (neg1_eq_of_add1 R ?_).symm
  rw [← R.mul01_add0, add0_right_neg, mul01_zero0]

lemma mul01_neg1 (a : R.E0) (x : R.E1) : R.mul01 a (R.neg1 x) = R.neg1 (R.mul01 a x) := by
  refine (neg1_eq_of_add1 R ?_).symm
  rw [← R.mul01_add1, add1_right_neg, mul01_zero1]

lemma mul10_zero0 (x : R.E1) : R.mul10 x R.zero0 = R.zero1 := by
  rw [R.mul10_eq, mul01_zero0]

lemma mul10_zero1 (a : R.E0) : R.mul10 R.zero1 a = R.zero1 := by
  rw [R.mul10_eq, mul01_zero1]

lemma mul10_one0 (x : R.E1) : R.mul10 x R.one0 = x := by
  rw [R.mul10_eq, R.one0_mul01]

lemma mul10_add0 (x : R.E1) (a b : R.E0) :
    R.mul10 x (R.add0 a b) = R.add1 (R.mul10 x a) (R.mul10 x b) := by
  rw [R.mul10_eq, R.mul01_add0, R.mul10_eq, R.mul10_eq]

lemma mul10_add1 (x y : R.E1) (a : R.E0) :
    R.mul10 (R.add1 x y) a = R.add1 (R.mul10 x a) (R.mul10 y a) := by
  rw [R.mul10_eq, R.mul01_add1, R.mul10_eq, R.mul10_eq]

lemma mul10_neg0 (x : R.E1) (a : R.E0) : R.mul10 x (R.neg0 a) = R.neg1 (R.mul10 x a) := by
  rw [R.mul10_eq, mul01_neg0, R.mul10_eq]

lemma mul10_neg1 (x : R.E1) (a : R.E0) : R.mul10 (R.neg1 x) a = R.neg1 (R.mul10 x a) := by
  rw [R.mul10_eq, mul01_neg1, R.mul10_eq]

lemma mul11_zero_left (y : R.E1) : R.mul11 R.zero1 y = R.zero0 := by
  apply add0_left_cancel R (a := R.mul11 R.zero1 y)
  rw [← R.mul11_add_left, R.zero1_add, add0_zero]

lemma mul11_zero_right (x : R.E1) : R.mul11 x R.zero1 = R.zero0 := by
  apply add0_left_cancel R (a := R.mul11 x R.zero1)
  rw [← R.mul11_add_right, R.zero1_add, add0_zero]

lemma mul11_neg_left (x y : R.E1) : R.mul11 (R.neg1 x) y = R.neg0 (R.mul11 x y) := by
  refine (neg0_eq_of_add0 R ?_).symm
  rw [← R.mul11_add_left, add1_right_neg, mul11_zero_left]

lemma mul11_neg_right (x y : R.E1) : R.mul11 x (R.neg1 y) = R.neg0 (R.mul11 x y) := by
  refine (neg0_eq_of_add0 R ?_).symm
  rw [← R.mul11_add_right, add1_right_neg, mul11_zero_right]

lemma mul01_mul10 (a : R.E0) (x : R.E1) (b : R.E0) :
    R.mul10 (R.mul01 a x) b = R.mul01 a (R.mul10 x b) := by
  rw [R.mul10_eq, R.mul10_eq, ← R.mul01_assoc, R.mul00_comm b a, R.mul01_assoc]

lemma mul10_mul10 (x : R.E1) (a b : R.E0) :
    R.mul10 (R.mul10 x a) b = R.mul10 x (R.mul00 a b) := by
  rw [R.mul10_eq, R.mul10_eq, R.mul10_eq, ← R.mul01_assoc, R.mul00_comm b a]

lemma mul11_mul01 (x : R.E1) (a : R.E0) (y : R.E1) :
    R.mul11 (R.mul10 x a) y = R.mul11 x (R.mul01 a y) := by
  rw [R.mul10_eq, ← R.mul00_mul11]
  conv_rhs => rw [R.mul11_anticomm, ← R.mul00_mul11, ← mul00_neg_right, ← R.mul11_anticomm]

lemma mul11_mul00 (x y : R.E1) (a : R.E0) :
    R.mul00 (R.mul11 x y) a = R.mul11 x (R.mul10 y a) := by
  rw [R.mul10_eq, R.mul00_comm, ← mul11_mul01, R.mul10_eq, ← R.mul00_mul11]

end RingLemmas

/-! ### General sumFin lemmas -/

section SumFinLemmas

lemma sumFin_zero {α : Type} (z : α) (add : α → α → α) (hz : add z z = z) :
    ∀ n : Nat, sumFin z add n (fun _ => z) = z
  | 0 => rfl
  | n + 1 => by
      simp only [sumFin]
      rw [sumFin_zero z add hz n, hz]

lemma sumFin_add {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ (n : Nat) (f g : Fin n → α),
      sumFin z add n (fun i => add (f i) (g i)) = add (sumFin z add n f) (sumFin z add n g)
  | 0, _, _ => by simp only [sumFin]; exact (hz z).symm
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add z add hassoc hcomm hz n]
      rw [hassoc, hassoc]
      congr 1
      rw [← hassoc, hcomm (sumFin z add n (fun i => g i.castSucc)), hassoc]

lemma sumFin_map {α β : Type} (za : α) (adda : α → α → α) (zb : β) (addb : β → β → β)
    (φ : α → β) (hφ0 : φ za = zb) (hφadd : ∀ x y, φ (adda x y) = addb (φ x) (φ y)) :
    ∀ (n : Nat) (f : Fin n → α),
      φ (sumFin za adda n f) = sumFin zb addb n (fun i => φ (f i))
  | 0, _ => hφ0
  | n + 1, f => by
      simp only [sumFin]
      rw [hφadd, sumFin_map za adda zb addb φ hφ0 hφadd n]

lemma sumFin_swap {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ (m n : Nat) (f : Fin m → Fin n → α),
      sumFin z add m (fun i => sumFin z add n (fun j => f i j)) =
      sumFin z add n (fun j => sumFin z add m (fun i => f i j))
  | 0, n, _ => by
      simp only [sumFin]
      exact (sumFin_zero z add (hz z) n).symm
  | m + 1, n, f => by
      simp only [sumFin]
      rw [sumFin_swap z add hassoc hcomm hz m n (fun i j => f i.castSucc j)]
      rw [← sumFin_add z add hassoc hcomm hz n]

lemma sumFin_single {α : Type} (z : α) (add : α → α → α)
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ (n : Nat) (k : Fin n) (f : Fin n → α),
      (∀ i, i ≠ k → f i = z) → sumFin z add n f = f k
  | 0, k, _, _ => k.elim0
  | n + 1, k, f, hf => by
      simp only [sumFin]
      by_cases hk : k.val = n
      · have hkeq : k = Fin.last n := Fin.ext hk
        subst hkeq
        have hsum : sumFin z add n (fun i => f i.castSucc) = sumFin z add n (fun _ => z) := by
          congr 1; funext i
          apply hf i.castSucc
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        rw [hsum, sumFin_zero z add (hz z) n, hz]
      · have hklt : k.val < n := by omega
        let k0 : Fin n := ⟨k.val, hklt⟩
        have hkeq : k = k0.castSucc := Fin.ext rfl
        have hlast : f (Fin.last n) = z := by
          apply hf (Fin.last n)
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        rw [hlast, hcomm, hz]
        have hsub : sumFin z add n (fun i => f i.castSucc) = f k0.castSucc := by
          apply sumFin_single z add hcomm hz n k0 (fun i => f i.castSucc)
          intro i hi
          apply hf i.castSucc
          intro h
          apply hi
          have hv : i.castSucc.val = k.val := congrArg Fin.val h
          exact Fin.ext (by simpa [k0] using hv)
        rw [hsub, ← hkeq]

end SumFinLemmas

/-! ### Matrix algebra lemmas -/

section MatrixLemmas

variable (R : SuperCommRing)

def mat0Zero (m n : Nat) : Mat0 R m n := fun _ _ => R.zero0
def mat1Neg {m n : Nat} (A : Mat1 R m n) : Mat1 R m n := fun i j => R.neg1 (A i j)

lemma mat0Add_assoc {m n : Nat} (A B C : Mat0 R m n) :
    mat0Add R (mat0Add R A B) C = mat0Add R A (mat0Add R B C) := by
  funext i j; exact R.add0_assoc _ _ _

lemma mat0Add_comm {m n : Nat} (A B : Mat0 R m n) :
    mat0Add R A B = mat0Add R B A := by
  funext i j; exact R.add0_comm _ _

lemma mat0Add_zero {m n : Nat} (A : Mat0 R m n) :
    mat0Add R A (mat0Zero R m n) = A := by
  funext i j; exact add0_zero R _

lemma mat0Zero_add {m n : Nat} (A : Mat0 R m n) :
    mat0Add R (mat0Zero R m n) A = A := by
  funext i j; exact R.zero0_add _

lemma mat0Add_left_neg {m n : Nat} (A : Mat0 R m n) :
    mat0Add R (mat0Neg R A) A = mat0Zero R m n := by
  funext i j; exact R.add0_left_neg _

lemma mat0Add_right_neg {m n : Nat} (A : Mat0 R m n) :
    mat0Add R A (mat0Neg R A) = mat0Zero R m n := by
  funext i j; exact add0_right_neg R _

lemma mat0Neg_add {m n : Nat} (A B : Mat0 R m n) :
    mat0Neg R (mat0Add R A B) = mat0Add R (mat0Neg R A) (mat0Neg R B) := by
  funext i j; exact neg0_add0 R _ _

lemma mat0Neg_zero (m n : Nat) : mat0Neg R (mat0Zero R m n) = mat0Zero R m n := by
  funext i j; exact neg0_zero0 R

lemma mat0_eq_add_of_sub {m n : Nat} {A B C : Mat0 R m n}
    (h : mat0Add R A (mat0Neg R B) = C) : A = mat0Add R C B := by
  funext i j
  exact eq_add0_of_sub0 R (congrArg (fun M => M i j) h)

lemma mat0Add_neg_add_cancel_right {m n : Nat} (A B : Mat0 R m n) :
    mat0Add R (mat0Add R A B) (mat0Neg R B) = A := by
  funext i j; exact add0_neg_add_cancel_right R _ _

lemma mat0Add_neg_left_add_swap {m n : Nat} (A B : Mat0 R m n) :
    mat0Add R (mat0Neg R A) (mat0Add R B A) = B := by
  funext i j; exact add0_neg_left_add_swap R _ _

lemma mat1Add_assoc {m n : Nat} (A B C : Mat1 R m n) :
    mat1Add R (mat1Add R A B) C = mat1Add R A (mat1Add R B C) := by
  funext i j; exact R.add1_assoc _ _ _

lemma mat1Add_comm {m n : Nat} (A B : Mat1 R m n) :
    mat1Add R A B = mat1Add R B A := by
  funext i j; exact R.add1_comm _ _

lemma mat1Add_zero {m n : Nat} (A : Mat1 R m n) :
    mat1Add R A (mat1Zero R m n) = A := by
  funext i j; exact add1_zero R _

lemma mat1Zero_add {m n : Nat} (A : Mat1 R m n) :
    mat1Add R (mat1Zero R m n) A = A := by
  funext i j; exact R.zero1_add _

lemma mat1Add_left_neg {m n : Nat} (A : Mat1 R m n) :
    mat1Add R (mat1Neg R A) A = mat1Zero R m n := by
  funext i j; exact R.add1_left_neg _

lemma mat1Add_right_neg {m n : Nat} (A : Mat1 R m n) :
    mat1Add R A (mat1Neg R A) = mat1Zero R m n := by
  funext i j; exact add1_right_neg R _

lemma mat1Neg_add {m n : Nat} (A B : Mat1 R m n) :
    mat1Neg R (mat1Add R A B) = mat1Add R (mat1Neg R A) (mat1Neg R B) := by
  funext i j; exact neg1_add1 R _ _

lemma mat1Neg_zero (m n : Nat) : mat1Neg R (mat1Zero R m n) = mat1Zero R m n := by
  funext i j; exact neg1_zero1 R

lemma mat00Mul_id_left {m n : Nat} (A : Mat0 R m n) :
    mat00Mul R (mat0Id R m) A = A := by
  funext i j
  dsimp [mat00Mul, mat0Id]
  rw [sumFin_single R.zero0 R.add0 R.add0_comm R.zero0_add m i]
  · simp [R.one0_mul00]
  · intro t ht
    have hne : i ≠ t := fun h => ht h.symm
    simp [hne, zero0_mul00]

lemma mat00Mul_id_right {m n : Nat} (A : Mat0 R m n) :
    mat00Mul R A (mat0Id R n) = A := by
  funext i j
  dsimp [mat00Mul, mat0Id]
  rw [sumFin_single R.zero0 R.add0 R.add0_comm R.zero0_add n j]
  · simp [mul00_one0]
  · intro t ht
    simp [ht, mul00_zero]

lemma mat01Mul_id_left {m n : Nat} (A : Mat1 R m n) :
    mat01Mul R (mat0Id R m) A = A := by
  funext i j
  dsimp [mat01Mul, mat0Id]
  rw [sumFin_single R.zero1 R.add1 R.add1_comm R.zero1_add m i]
  · simp [R.one0_mul01]
  · intro t ht
    have hne : i ≠ t := fun h => ht h.symm
    simp [hne, mul01_zero0]

lemma mat10Mul_id_right {m n : Nat} (A : Mat1 R m n) :
    mat10Mul R A (mat0Id R n) = A := by
  funext i j
  dsimp [mat10Mul, mat0Id]
  rw [sumFin_single R.zero1 R.add1 R.add1_comm R.zero1_add n j]
  · simp [mul10_one0]
  · intro t ht
    simp [ht, mul10_zero0]

lemma mat00Mul_zero_left (m k n : Nat) (B : Mat0 R k n) :
    mat00Mul R (mat0Zero R m k) B = mat0Zero R m n := by
  funext i j
  dsimp [mat00Mul, mat0Zero]
  simp only [zero0_mul00]
  exact sumFin_zero R.zero0 R.add0 (R.zero0_add R.zero0) k

lemma mat00Mul_zero_right (m k n : Nat) (A : Mat0 R m k) :
    mat00Mul R A (mat0Zero R k n) = mat0Zero R m n := by
  funext i j
  dsimp [mat00Mul, mat0Zero]
  simp only [mul00_zero]
  exact sumFin_zero R.zero0 R.add0 (R.zero0_add R.zero0) k

lemma mat01Mul_zero_left (m k n : Nat) (B : Mat1 R k n) :
    mat01Mul R (mat0Zero R m k) B = mat1Zero R m n := by
  funext i j
  dsimp [mat01Mul, mat0Zero, mat1Zero]
  simp only [mul01_zero0]
  exact sumFin_zero R.zero1 R.add1 (R.zero1_add R.zero1) k

lemma mat01Mul_zero_right (m k n : Nat) (A : Mat0 R m k) :
    mat01Mul R A (mat1Zero R k n) = mat1Zero R m n := by
  funext i j
  dsimp [mat01Mul, mat1Zero]
  simp only [mul01_zero1]
  exact sumFin_zero R.zero1 R.add1 (R.zero1_add R.zero1) k

lemma mat10Mul_zero_left (m k n : Nat) (B : Mat0 R k n) :
    mat10Mul R (mat1Zero R m k) B = mat1Zero R m n := by
  funext i j
  dsimp [mat10Mul, mat1Zero]
  simp only [mul10_zero1]
  exact sumFin_zero R.zero1 R.add1 (R.zero1_add R.zero1) k

lemma mat10Mul_zero_right (m k n : Nat) (A : Mat1 R m k) :
    mat10Mul R A (mat0Zero R k n) = mat1Zero R m n := by
  funext i j
  dsimp [mat10Mul, mat0Zero, mat1Zero]
  simp only [mul10_zero0]
  exact sumFin_zero R.zero1 R.add1 (R.zero1_add R.zero1) k

lemma mat11Mul_zero_left (m k n : Nat) (B : Mat1 R k n) :
    mat11Mul R (mat1Zero R m k) B = mat0Zero R m n := by
  funext i j
  dsimp [mat11Mul, mat1Zero, mat0Zero]
  simp only [mul11_zero_left]
  exact sumFin_zero R.zero0 R.add0 (R.zero0_add R.zero0) k

lemma mat11Mul_zero_right (m k n : Nat) (A : Mat1 R m k) :
    mat11Mul R A (mat1Zero R k n) = mat0Zero R m n := by
  funext i j
  dsimp [mat11Mul, mat1Zero, mat0Zero]
  simp only [mul11_zero_right]
  exact sumFin_zero R.zero0 R.add0 (R.zero0_add R.zero0) k

lemma mat00Mul_add_left {m k n : Nat} (A B : Mat0 R m k) (C : Mat0 R k n) :
    mat00Mul R (mat0Add R A B) C = mat0Add R (mat00Mul R A C) (mat00Mul R B C) := by
  funext i j
  dsimp [mat00Mul, mat0Add]
  simp only [mul00_add_right]
  exact sumFin_add R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add k _ _

lemma mat00Mul_add_right {m k n : Nat} (A : Mat0 R m k) (B C : Mat0 R k n) :
    mat00Mul R A (mat0Add R B C) = mat0Add R (mat00Mul R A B) (mat00Mul R A C) := by
  funext i j
  dsimp [mat00Mul, mat0Add]
  simp only [R.mul00_add]
  exact sumFin_add R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add k _ _

lemma mat00Mul_neg_left {m k n : Nat} (A : Mat0 R m k) (B : Mat0 R k n) :
    mat00Mul R (mat0Neg R A) B = mat0Neg R (mat00Mul R A B) := by
  funext i j
  dsimp [mat00Mul, mat0Neg]
  simp only [mul00_neg_left]
  exact (sumFin_map R.zero0 R.add0 R.zero0 R.add0 R.neg0 (neg0_zero0 R) (neg0_add0 R) k _).symm

lemma mat00Mul_neg_right {m k n : Nat} (A : Mat0 R m k) (B : Mat0 R k n) :
    mat00Mul R A (mat0Neg R B) = mat0Neg R (mat00Mul R A B) := by
  funext i j
  dsimp [mat00Mul, mat0Neg]
  simp only [mul00_neg_right]
  exact (sumFin_map R.zero0 R.add0 R.zero0 R.add0 R.neg0 (neg0_zero0 R) (neg0_add0 R) k _).symm

lemma mat01Mul_add_left {m k n : Nat} (A B : Mat0 R m k) (C : Mat1 R k n) :
    mat01Mul R (mat0Add R A B) C = mat1Add R (mat01Mul R A C) (mat01Mul R B C) := by
  funext i j
  dsimp [mat01Mul, mat0Add, mat1Add]
  simp only [R.mul01_add0]
  exact sumFin_add R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add k _ _

lemma mat01Mul_add_right {m k n : Nat} (A : Mat0 R m k) (B C : Mat1 R k n) :
    mat01Mul R A (mat1Add R B C) = mat1Add R (mat01Mul R A B) (mat01Mul R A C) := by
  funext i j
  dsimp [mat01Mul, mat1Add]
  simp only [R.mul01_add1]
  exact sumFin_add R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add k _ _

lemma mat01Mul_neg_left {m k n : Nat} (A : Mat0 R m k) (B : Mat1 R k n) :
    mat01Mul R (mat0Neg R A) B = mat1Neg R (mat01Mul R A B) := by
  funext i j
  dsimp [mat01Mul, mat0Neg, mat1Neg]
  simp only [mul01_neg0]
  exact (sumFin_map R.zero1 R.add1 R.zero1 R.add1 R.neg1 (neg1_zero1 R) (neg1_add1 R) k _).symm

lemma mat01Mul_neg_right {m k n : Nat} (A : Mat0 R m k) (B : Mat1 R k n) :
    mat01Mul R A (mat1Neg R B) = mat1Neg R (mat01Mul R A B) := by
  funext i j
  dsimp [mat01Mul, mat1Neg]
  simp only [mul01_neg1]
  exact (sumFin_map R.zero1 R.add1 R.zero1 R.add1 R.neg1 (neg1_zero1 R) (neg1_add1 R) k _).symm

lemma mat10Mul_add_left {m k n : Nat} (A B : Mat1 R m k) (C : Mat0 R k n) :
    mat10Mul R (mat1Add R A B) C = mat1Add R (mat10Mul R A C) (mat10Mul R B C) := by
  funext i j
  dsimp [mat10Mul, mat1Add]
  simp only [mul10_add1]
  exact sumFin_add R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add k _ _

lemma mat10Mul_add_right {m k n : Nat} (A : Mat1 R m k) (B C : Mat0 R k n) :
    mat10Mul R A (mat0Add R B C) = mat1Add R (mat10Mul R A B) (mat10Mul R A C) := by
  funext i j
  dsimp [mat10Mul, mat0Add, mat1Add]
  simp only [mul10_add0]
  exact sumFin_add R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add k _ _

lemma mat10Mul_neg_left {m k n : Nat} (A : Mat1 R m k) (B : Mat0 R k n) :
    mat10Mul R (mat1Neg R A) B = mat1Neg R (mat10Mul R A B) := by
  funext i j
  dsimp [mat10Mul, mat1Neg]
  simp only [mul10_neg1]
  exact (sumFin_map R.zero1 R.add1 R.zero1 R.add1 R.neg1 (neg1_zero1 R) (neg1_add1 R) k _).symm

lemma mat10Mul_neg_right {m k n : Nat} (A : Mat1 R m k) (B : Mat0 R k n) :
    mat10Mul R A (mat0Neg R B) = mat1Neg R (mat10Mul R A B) := by
  funext i j
  dsimp [mat10Mul, mat0Neg, mat1Neg]
  simp only [mul10_neg0]
  exact (sumFin_map R.zero1 R.add1 R.zero1 R.add1 R.neg1 (neg1_zero1 R) (neg1_add1 R) k _).symm

lemma mat11Mul_add_left {m k n : Nat} (A B : Mat1 R m k) (C : Mat1 R k n) :
    mat11Mul R (mat1Add R A B) C = mat0Add R (mat11Mul R A C) (mat11Mul R B C) := by
  funext i j
  dsimp [mat11Mul, mat1Add, mat0Add]
  simp only [R.mul11_add_left]
  exact sumFin_add R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add k _ _

lemma mat11Mul_add_right {m k n : Nat} (A : Mat1 R m k) (B C : Mat1 R k n) :
    mat11Mul R A (mat1Add R B C) = mat0Add R (mat11Mul R A B) (mat11Mul R A C) := by
  funext i j
  dsimp [mat11Mul, mat1Add, mat0Add]
  simp only [R.mul11_add_right]
  exact sumFin_add R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add k _ _

lemma mat11Mul_neg_left {m k n : Nat} (A : Mat1 R m k) (B : Mat1 R k n) :
    mat11Mul R (mat1Neg R A) B = mat0Neg R (mat11Mul R A B) := by
  funext i j
  dsimp [mat11Mul, mat1Neg, mat0Neg]
  simp only [mul11_neg_left]
  exact (sumFin_map R.zero0 R.add0 R.zero0 R.add0 R.neg0 (neg0_zero0 R) (neg0_add0 R) k _).symm

lemma mat11Mul_neg_right {m k n : Nat} (A : Mat1 R m k) (B : Mat1 R k n) :
    mat11Mul R A (mat1Neg R B) = mat0Neg R (mat11Mul R A B) := by
  funext i j
  dsimp [mat11Mul, mat1Neg, mat0Neg]
  simp only [mul11_neg_right]
  exact (sumFin_map R.zero0 R.add0 R.zero0 R.add0 R.neg0 (neg0_zero0 R) (neg0_add0 R) k _).symm

/-! ### Matrix multiplication associativity (all 8 parity combinations) -/

lemma mat00Mul_assoc {m k l n : Nat} (A : Mat0 R m k) (B : Mat0 R k l) (C : Mat0 R l n) :
    mat00Mul R (mat00Mul R A B) C = mat00Mul R A (mat00Mul R B C) := by
  funext i j
  dsimp [mat00Mul]
  have hL : ∀ t, R.mul00 (sumFin R.zero0 R.add0 k (fun s => R.mul00 (A i s) (B s t))) (C t j) =
      sumFin R.zero0 R.add0 k (fun s => R.mul00 (R.mul00 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero0 R.add0 R.zero0 R.add0 (fun x => R.mul00 x (C t j))
      (zero0_mul00 R _) (fun x y => mul00_add_right R x y _) k _
  have hR : ∀ s, R.mul00 (A i s) (sumFin R.zero0 R.add0 l (fun t => R.mul00 (B s t) (C t j))) =
      sumFin R.zero0 R.add0 l (fun t => R.mul00 (A i s) (R.mul00 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero0 R.add0 R.zero0 R.add0 (R.mul00 (A i s))
      (mul00_zero R _) (R.mul00_add _) l _
  simp_rw [hL, hR, R.mul00_assoc]
  exact sumFin_swap R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add l k _

lemma mat001Mul_assoc {m k l n : Nat} (A : Mat0 R m k) (B : Mat0 R k l) (C : Mat1 R l n) :
    mat01Mul R (mat00Mul R A B) C = mat01Mul R A (mat01Mul R B C) := by
  funext i j
  dsimp [mat00Mul, mat01Mul]
  have hL : ∀ t, R.mul01 (sumFin R.zero0 R.add0 k (fun s => R.mul00 (A i s) (B s t))) (C t j) =
      sumFin R.zero1 R.add1 k (fun s => R.mul01 (R.mul00 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero0 R.add0 R.zero1 R.add1 (fun x => R.mul01 x (C t j))
      (mul01_zero0 R _) (fun x y => R.mul01_add0 x y _) k _
  have hR : ∀ s, R.mul01 (A i s) (sumFin R.zero1 R.add1 l (fun t => R.mul01 (B s t) (C t j))) =
      sumFin R.zero1 R.add1 l (fun t => R.mul01 (A i s) (R.mul01 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero1 R.add1 R.zero1 R.add1 (R.mul01 (A i s))
      (mul01_zero1 R _) (R.mul01_add1 _) l _
  simp_rw [hL, hR, R.mul01_assoc]
  exact sumFin_swap R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add l k _

lemma mat010Mul_assoc {m k l n : Nat} (A : Mat0 R m k) (B : Mat1 R k l) (C : Mat0 R l n) :
    mat10Mul R (mat01Mul R A B) C = mat01Mul R A (mat10Mul R B C) := by
  funext i j
  dsimp [mat01Mul, mat10Mul]
  have hL : ∀ t, R.mul10 (sumFin R.zero1 R.add1 k (fun s => R.mul01 (A i s) (B s t))) (C t j) =
      sumFin R.zero1 R.add1 k (fun s => R.mul10 (R.mul01 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero1 R.add1 R.zero1 R.add1 (fun x => R.mul10 x (C t j))
      (mul10_zero1 R _) (fun x y => mul10_add1 R x y _) k _
  have hR : ∀ s, R.mul01 (A i s) (sumFin R.zero1 R.add1 l (fun t => R.mul10 (B s t) (C t j))) =
      sumFin R.zero1 R.add1 l (fun t => R.mul01 (A i s) (R.mul10 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero1 R.add1 R.zero1 R.add1 (R.mul01 (A i s))
      (mul01_zero1 R _) (R.mul01_add1 _) l _
  simp_rw [hL, hR, mul01_mul10]
  exact sumFin_swap R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add l k _

lemma mat100Mul_assoc {m k l n : Nat} (A : Mat1 R m k) (B : Mat0 R k l) (C : Mat0 R l n) :
    mat10Mul R (mat10Mul R A B) C = mat10Mul R A (mat00Mul R B C) := by
  funext i j
  dsimp [mat10Mul, mat00Mul]
  have hL : ∀ t, R.mul10 (sumFin R.zero1 R.add1 k (fun s => R.mul10 (A i s) (B s t))) (C t j) =
      sumFin R.zero1 R.add1 k (fun s => R.mul10 (R.mul10 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero1 R.add1 R.zero1 R.add1 (fun x => R.mul10 x (C t j))
      (mul10_zero1 R _) (fun x y => mul10_add1 R x y _) k _
  have hR : ∀ s, R.mul10 (A i s) (sumFin R.zero0 R.add0 l (fun t => R.mul00 (B s t) (C t j))) =
      sumFin R.zero1 R.add1 l (fun t => R.mul10 (A i s) (R.mul00 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero0 R.add0 R.zero1 R.add1 (R.mul10 (A i s))
      (mul10_zero0 R _) (mul10_add0 R _) l _
  simp_rw [hL, hR, mul10_mul10]
  exact sumFin_swap R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add l k _

lemma mat011Mul_assoc {m k l n : Nat} (A : Mat0 R m k) (B : Mat1 R k l) (C : Mat1 R l n) :
    mat00Mul R A (mat11Mul R B C) = mat11Mul R (mat01Mul R A B) C := by
  funext i j
  dsimp [mat00Mul, mat01Mul, mat11Mul]
  have hL : ∀ s, R.mul00 (A i s) (sumFin R.zero0 R.add0 l (fun t => R.mul11 (B s t) (C t j))) =
      sumFin R.zero0 R.add0 l (fun t => R.mul00 (A i s) (R.mul11 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero0 R.add0 R.zero0 R.add0 (R.mul00 (A i s))
      (mul00_zero R _) (R.mul00_add _) l _
  have hR : ∀ t, R.mul11 (sumFin R.zero1 R.add1 k (fun s => R.mul01 (A i s) (B s t))) (C t j) =
      sumFin R.zero0 R.add0 k (fun s => R.mul11 (R.mul01 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero1 R.add1 R.zero0 R.add0 (fun x => R.mul11 x (C t j))
      (mul11_zero_left R _) (fun x y => R.mul11_add_left x y _) k _
  simp_rw [hL, hR, R.mul00_mul11]
  exact sumFin_swap R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add k l _

lemma mat101Mul_assoc {m k l n : Nat} (A : Mat1 R m k) (B : Mat0 R k l) (C : Mat1 R l n) :
    mat11Mul R (mat10Mul R A B) C = mat11Mul R A (mat01Mul R B C) := by
  funext i j
  dsimp [mat10Mul, mat01Mul, mat11Mul]
  have hL : ∀ t, R.mul11 (sumFin R.zero1 R.add1 k (fun s => R.mul10 (A i s) (B s t))) (C t j) =
      sumFin R.zero0 R.add0 k (fun s => R.mul11 (R.mul10 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero1 R.add1 R.zero0 R.add0 (fun x => R.mul11 x (C t j))
      (mul11_zero_left R _) (fun x y => R.mul11_add_left x y _) k _
  have hR : ∀ s, R.mul11 (A i s) (sumFin R.zero1 R.add1 l (fun t => R.mul01 (B s t) (C t j))) =
      sumFin R.zero0 R.add0 l (fun t => R.mul11 (A i s) (R.mul01 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero1 R.add1 R.zero0 R.add0 (R.mul11 (A i s))
      (mul11_zero_right R _) (R.mul11_add_right _) l _
  simp_rw [hL, hR, mul11_mul01]
  exact sumFin_swap R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add l k _

lemma mat110Mul_assoc {m k l n : Nat} (A : Mat1 R m k) (B : Mat1 R k l) (C : Mat0 R l n) :
    mat00Mul R (mat11Mul R A B) C = mat11Mul R A (mat10Mul R B C) := by
  funext i j
  dsimp [mat11Mul, mat00Mul, mat10Mul]
  have hL : ∀ t, R.mul00 (sumFin R.zero0 R.add0 k (fun s => R.mul11 (A i s) (B s t))) (C t j) =
      sumFin R.zero0 R.add0 k (fun s => R.mul00 (R.mul11 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero0 R.add0 R.zero0 R.add0 (fun x => R.mul00 x (C t j))
      (zero0_mul00 R _) (fun x y => mul00_add_right R x y _) k _
  have hR : ∀ s, R.mul11 (A i s) (sumFin R.zero1 R.add1 l (fun t => R.mul10 (B s t) (C t j))) =
      sumFin R.zero0 R.add0 l (fun t => R.mul11 (A i s) (R.mul10 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero1 R.add1 R.zero0 R.add0 (R.mul11 (A i s))
      (mul11_zero_right R _) (R.mul11_add_right _) l _
  simp_rw [hL, hR, mul11_mul00]
  exact sumFin_swap R.zero0 R.add0 R.add0_assoc R.add0_comm R.zero0_add l k _

lemma mat111Mul_assoc {m k l n : Nat} (A : Mat1 R m k) (B : Mat1 R k l) (C : Mat1 R l n) :
    mat01Mul R (mat11Mul R A B) C = mat10Mul R A (mat11Mul R B C) := by
  funext i j
  dsimp [mat11Mul, mat01Mul, mat10Mul]
  have hL : ∀ t, R.mul01 (sumFin R.zero0 R.add0 k (fun s => R.mul11 (A i s) (B s t))) (C t j) =
      sumFin R.zero1 R.add1 k (fun s => R.mul01 (R.mul11 (A i s) (B s t)) (C t j)) := fun t =>
    sumFin_map R.zero0 R.add0 R.zero1 R.add1 (fun x => R.mul01 x (C t j))
      (mul01_zero0 R _) (fun x y => R.mul01_add0 x y _) k _
  have hR : ∀ s, R.mul10 (A i s) (sumFin R.zero0 R.add0 l (fun t => R.mul11 (B s t) (C t j))) =
      sumFin R.zero1 R.add1 l (fun t => R.mul10 (A i s) (R.mul11 (B s t) (C t j))) := fun s =>
    sumFin_map R.zero0 R.add0 R.zero1 R.add1 (R.mul10 (A i s))
      (mul10_zero0 R _) (mul10_add0 R _) l _
  simp_rw [hL, hR, R.mul10_mul11]
  exact sumFin_swap R.zero1 R.add1 R.add1_assoc R.add1_comm R.zero1_add l k _

end MatrixLemmas

/-! ### Supermatrix algebra lemmas -/

section SuperMatLemmas

lemma evenSuperMat_ext {R : SuperCommRing} {m n k l : Nat}
    {M N : EvenSuperMat R m n k l}
    (hP : M.P = N.P) (hXi : M.Xi = N.Xi) (hTheta : M.Theta = N.Theta) (hQ : M.Q = N.Q) :
    M = N := by
  cases M; cases N; congr

lemma smatMul_id_left {R : SuperCommRing} {m n k l : Nat} (M : EvenSuperMat R m n k l) :
    smatMul (smatId R m n) M = M := by
  apply evenSuperMat_ext <;> dsimp [smatMul, smatId]
  · rw [mat00Mul_id_left, mat11Mul_zero_left, mat0Add_zero]
  · rw [mat01Mul_id_left, mat10Mul_zero_left, mat1Add_zero]
  · rw [mat10Mul_zero_left, mat01Mul_id_left, mat1Zero_add]
  · rw [mat11Mul_zero_left, mat00Mul_id_left, mat0Zero_add]

lemma smatMul_id_right {R : SuperCommRing} {m n k l : Nat} (M : EvenSuperMat R m n k l) :
    smatMul M (smatId R k l) = M := by
  apply evenSuperMat_ext <;> dsimp [smatMul, smatId]
  · rw [mat00Mul_id_right, mat11Mul_zero_right, mat0Add_zero]
  · rw [mat01Mul_zero_right, mat10Mul_id_right, mat1Zero_add]
  · rw [mat10Mul_id_right, mat01Mul_zero_right, mat1Add_zero]
  · rw [mat11Mul_zero_right, mat00Mul_id_right, mat0Zero_add]

lemma smatMul_assoc {R : SuperCommRing} {m n k l r s u v : Nat}
    (M : EvenSuperMat R m n k l) (N : EvenSuperMat R k l r s) (K : EvenSuperMat R r s u v) :
    smatMul (smatMul M N) K = smatMul M (smatMul N K) := by
  apply evenSuperMat_ext <;> dsimp [smatMul]
  · rw [mat00Mul_add_left, mat11Mul_add_left,
      mat00Mul_add_right, mat11Mul_add_right,
      mat00Mul_assoc, mat110Mul_assoc, ← mat011Mul_assoc, mat101Mul_assoc]
    funext i j; exact add0_swap R _ _ _ _
  · rw [mat01Mul_add_left, mat10Mul_add_left,
      mat01Mul_add_right, mat10Mul_add_right,
      mat001Mul_assoc, mat111Mul_assoc, mat010Mul_assoc, mat100Mul_assoc]
    funext i j; exact add1_swap R _ _ _ _
  · rw [mat10Mul_add_left, mat01Mul_add_left,
      mat10Mul_add_right, mat01Mul_add_right,
      mat100Mul_assoc, mat010Mul_assoc, mat111Mul_assoc, mat001Mul_assoc]
    funext i j; exact add1_swap R _ _ _ _
  · rw [mat11Mul_add_left, mat00Mul_add_left,
      mat11Mul_add_right, mat00Mul_add_right,
      mat101Mul_assoc, ← mat011Mul_assoc, mat110Mul_assoc, mat00Mul_assoc]
    funext i j; exact add0_swap R _ _ _ _

def glSuperId (R : SuperCommRing) (k l : Nat) : GLSuper R k l where
  mat := smatId R k l
  inv := smatId R k l
  mul_inv := smatMul_id_left (smatId R k l)
  inv_mul := smatMul_id_left (smatId R k l)

lemma topBlock_smatMul {R : SuperCommRing} {k l p q : Nat}
    (M : EvenSuperMat R (k + p) (l + q) k l) (N : EvenSuperMat R k l k l) :
    topBlock (smatMul M N) = smatMul (topBlock M) N := by
  apply evenSuperMat_ext <;> rfl

lemma topBlock_canonicalBigCell {R : SuperCommRing} {k l p q : Nat}
    (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l) (Theta : Mat1 R q k) :
    topBlock (canonicalBigCell X Y Xi Theta) = smatId R k l := by
  apply evenSuperMat_ext <;> funext i j
  · simp [topBlock, canonicalBigCell, smatId, i.isLt]
  · simp [topBlock, canonicalBigCell, smatId, i.isLt]; rfl
  · simp [topBlock, canonicalBigCell, smatId, i.isLt]; rfl
  · simp [topBlock, canonicalBigCell, smatId, i.isLt]

lemma canonicalBigCell_inj {R : SuperCommRing} {k l p q : Nat}
    {X₁ X₂ : Mat0 R p k} {Y₁ Y₂ : Mat0 R q l}
    {Xi₁ Xi₂ : Mat1 R p l} {Theta₁ Theta₂ : Mat1 R q k}
    (h : canonicalBigCell X₁ Y₁ Xi₁ Theta₁ = canonicalBigCell X₂ Y₂ Xi₂ Theta₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ ∧ Xi₁ = Xi₂ ∧ Theta₁ = Theta₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    have hP := congrArg (fun M => M.P ⟨k + i.val, by omega⟩ j) h
    simp [canonicalBigCell] at hP
    exact hP
  · funext i j
    have hQ := congrArg (fun M => M.Q ⟨l + i.val, by omega⟩ j) h
    simp [canonicalBigCell] at hQ
    exact hQ
  · funext i j
    have hXi := congrArg (fun M => M.Xi ⟨k + i.val, by omega⟩ j) h
    simp [canonicalBigCell] at hXi
    exact hXi
  · funext i j
    have hTheta := congrArg (fun M => M.Theta ⟨l + i.val, by omega⟩ j) h
    simp [canonicalBigCell] at hTheta
    exact hTheta

lemma eq_canonicalBigCell_of_topBlock {R : SuperCommRing} {k l p q : Nat}
    (N : EvenSuperMat R (k + p) (l + q) k l) (hN : topBlock N = smatId R k l) :
    N = canonicalBigCell
      (fun i j => N.P ⟨k + i.val, by omega⟩ j)
      (fun i j => N.Q ⟨l + i.val, by omega⟩ j)
      (fun i j => N.Xi ⟨k + i.val, by omega⟩ j)
      (fun i j => N.Theta ⟨l + i.val, by omega⟩ j) := by
  apply evenSuperMat_ext <;> funext i j
  · dsimp [canonicalBigCell]
    by_cases hi : i.val < k
    · simp only [dif_pos hi]
      have hP := congrArg (fun M => M.P ⟨i.val, hi⟩ j) hN
      dsimp [topBlock, smatId] at hP
      exact hP
    · simp only [dif_neg hi]
      congr 1
      apply Fin.ext
      dsimp
      omega
  · dsimp [canonicalBigCell]
    by_cases hi : i.val < k
    · simp only [dif_pos hi]
      have hXi := congrArg (fun M => M.Xi ⟨i.val, hi⟩ j) hN
      dsimp [topBlock, smatId, mat1Zero] at hXi
      exact hXi
    · simp only [dif_neg hi]
      congr 1
      apply Fin.ext
      dsimp
      omega
  · dsimp [canonicalBigCell]
    by_cases hi : i.val < l
    · simp only [dif_pos hi]
      have hTheta := congrArg (fun M => M.Theta ⟨i.val, hi⟩ j) hN
      dsimp [topBlock, smatId, mat1Zero] at hTheta
      exact hTheta
    · simp only [dif_neg hi]
      congr 1
      apply Fin.ext
      dsimp
      omega
  · dsimp [canonicalBigCell]
    by_cases hi : i.val < l
    · simp only [dif_pos hi]
      have hQ := congrArg (fun M => M.Q ⟨i.val, hi⟩ j) hN
      dsimp [topBlock, smatId] at hQ
      exact hQ
    · simp only [dif_neg hi]
      congr 1
      apply Fin.ext
      dsimp
      omega

end SuperMatLemmas

/-! ### Part 1: Schur complement invertibility criterion -/

lemma part1_schur :
    ∀ (R : SuperCommRing) (k l : Nat) (M : EvenSuperMat R k l k l) (Dinv : GL0 R l),
      Dinv.mat = M.Q →
      (∃ Sinv : GL0 R k, Sinv.mat = mat0Add R M.P (mat0Neg R (mat11Mul R M.Xi (mat01Mul R Dinv.inv M.Theta)))) →
      ∃ g : GLSuper R k l, g.mat = M := by
  intro R k l M Dinv hD ⟨Sinv, hS⟩
  let A := M.P
  let B := M.Xi
  let C := M.Theta
  let D := M.Q
  let U := mat01Mul R Dinv.inv C
  let V := mat10Mul R B Dinv.inv
  let S := mat0Add R A (mat0Neg R (mat11Mul R B U))
  have hSmat : Sinv.mat = S := hS
  have hDmat : Dinv.mat = D := hD
  have hDDinv : mat00Mul R D Dinv.inv = mat0Id R l := by rw [← hDmat]; exact Dinv.mul_inv
  have hDinvD : mat00Mul R Dinv.inv D = mat0Id R l := by rw [← hDmat]; exact Dinv.inv_mul
  have hSSinv : mat00Mul R S Sinv.inv = mat0Id R k := by rw [← hSmat]; exact Sinv.mul_inv
  have hSinvS : mat00Mul R Sinv.inv S = mat0Id R k := by rw [← hSmat]; exact Sinv.inv_mul
  let Minv : EvenSuperMat R k l k l :=
    { P := Sinv.inv
      Xi := mat1Neg R (mat01Mul R Sinv.inv V)
      Theta := mat1Neg R (mat10Mul R U Sinv.inv)
      Q := mat0Add R Dinv.inv (mat11Mul R U (mat01Mul R Sinv.inv V)) }
  have hDU : mat01Mul R D U = C := by
    dsimp [U]
    rw [← mat001Mul_assoc, hDDinv, mat01Mul_id_left]
  have hVD : mat10Mul R V D = B := by
    dsimp [V]
    rw [mat100Mul_assoc, hDinvD, mat10Mul_id_right]
  have hVC : mat11Mul R V C = mat11Mul R B U := by
    dsimp [U, V]
    rw [mat101Mul_assoc]
  have hAS_eq : mat00Mul R A Sinv.inv = mat0Add R (mat0Id R k) (mat00Mul R (mat11Mul R B U) Sinv.inv) := by
    apply mat0_eq_add_of_sub R
    rw [← mat00Mul_neg_left, ← mat00Mul_add_left]
    exact hSSinv
  have hSA_eq : mat00Mul R Sinv.inv A = mat0Add R (mat0Id R k) (mat00Mul R Sinv.inv (mat11Mul R B U)) := by
    apply mat0_eq_add_of_sub R
    rw [← mat00Mul_neg_right, ← mat00Mul_add_right]
    exact hSinvS
  have hmul_inv : smatMul M Minv = smatId R k l := by
    apply evenSuperMat_ext <;> dsimp [smatMul, Minv, smatId]
    · change mat0Add R (mat00Mul R A Sinv.inv) (mat11Mul R B (mat1Neg R (mat10Mul R U Sinv.inv))) = mat0Id R k
      rw [mat11Mul_neg_right, ← mat110Mul_assoc, hAS_eq]
      exact mat0Add_neg_add_cancel_right R _ _
    · change mat1Add R (mat01Mul R A (mat1Neg R (mat01Mul R Sinv.inv V)))
        (mat10Mul R B (mat0Add R Dinv.inv (mat11Mul R U (mat01Mul R Sinv.inv V)))) = mat1Zero R k l
      rw [mat01Mul_neg_right, ← mat001Mul_assoc, hAS_eq, mat01Mul_add_left, mat01Mul_id_left,
        mat10Mul_add_right]
      change mat1Add R (mat1Neg R (mat1Add R V (mat01Mul R (mat00Mul R (mat11Mul R B U) Sinv.inv) V)))
        (mat1Add R V (mat10Mul R B (mat11Mul R U (mat01Mul R Sinv.inv V)))) = mat1Zero R k l
      rw [← mat111Mul_assoc, ← mat001Mul_assoc]
      exact mat1Add_left_neg R _
    · change mat1Add R (mat10Mul R C Sinv.inv) (mat01Mul R D (mat1Neg R (mat10Mul R U Sinv.inv))) = mat1Zero R l k
      rw [mat01Mul_neg_right, ← mat010Mul_assoc, hDU]
      exact mat1Add_right_neg R _
    · change mat0Add R (mat11Mul R C (mat1Neg R (mat01Mul R Sinv.inv V)))
        (mat00Mul R D (mat0Add R Dinv.inv (mat11Mul R U (mat01Mul R Sinv.inv V)))) = mat0Id R l
      rw [mat11Mul_neg_right, mat00Mul_add_right, hDDinv, mat011Mul_assoc, hDU]
      exact mat0Add_neg_left_add_swap R _ _
  have hinv_mul : smatMul Minv M = smatId R k l := by
    apply evenSuperMat_ext <;> dsimp [smatMul, Minv, smatId]
    · change mat0Add R (mat00Mul R Sinv.inv A) (mat11Mul R (mat1Neg R (mat01Mul R Sinv.inv V)) C) = mat0Id R k
      rw [mat11Mul_neg_left, ← mat011Mul_assoc, hVC, hSA_eq]
      exact mat0Add_neg_add_cancel_right R _ _
    · change mat1Add R (mat01Mul R Sinv.inv B) (mat10Mul R (mat1Neg R (mat01Mul R Sinv.inv V)) D) = mat1Zero R k l
      rw [mat10Mul_neg_left, mat010Mul_assoc, hVD]
      exact mat1Add_right_neg R _
    · change mat1Add R (mat10Mul R (mat1Neg R (mat10Mul R U Sinv.inv)) A)
        (mat01Mul R (mat0Add R Dinv.inv (mat11Mul R U (mat01Mul R Sinv.inv V))) C) = mat1Zero R l k
      rw [mat10Mul_neg_left, mat100Mul_assoc, hSA_eq, mat10Mul_add_right, mat10Mul_id_right,
        mat01Mul_add_left]
      change mat1Add R (mat1Neg R (mat1Add R U (mat10Mul R U (mat00Mul R Sinv.inv (mat11Mul R B U)))))
        (mat1Add R U (mat01Mul R (mat11Mul R U (mat01Mul R Sinv.inv V)) C)) = mat1Zero R l k
      rw [mat111Mul_assoc, ← mat011Mul_assoc, hVC]
      exact mat1Add_left_neg R _
    · change mat0Add R (mat11Mul R (mat1Neg R (mat10Mul R U Sinv.inv)) B)
        (mat00Mul R (mat0Add R Dinv.inv (mat11Mul R U (mat01Mul R Sinv.inv V))) D) = mat0Id R l
      rw [mat11Mul_neg_left, mat101Mul_assoc, mat00Mul_add_left, hDinvD, mat110Mul_assoc,
        mat010Mul_assoc, hVD]
      exact mat0Add_neg_left_add_swap R _ _
  exact ⟨⟨M, Minv, hmul_inv, hinv_mul⟩, rfl⟩

/-! ### Part 2: Big-cell classification -/

lemma part2_bigCell :
    ∀ (R : SuperCommRing) (k l p q : Nat) (M : EvenSuperMat R (k + p) (l + q) k l),
      InBigCell M →
      ∃ X Y Xi Theta,
        SuperFrameEquiv M (canonicalBigCell X Y Xi Theta) ∧
        ∀ X' Y' Xi' Theta',
          SuperFrameEquiv M (canonicalBigCell X' Y' Xi' Theta') →
          X' = X ∧ Y' = Y ∧ Xi' = Xi ∧ Theta' = Theta := by
  intro R k l p q M ⟨g, hg⟩
  let N := smatMul M g.inv
  let X : Mat0 R p k := fun i j => N.P ⟨k + i.val, by omega⟩ j
  let Y : Mat0 R q l := fun i j => N.Q ⟨l + i.val, by omega⟩ j
  let Xi : Mat1 R p l := fun i j => N.Xi ⟨k + i.val, by omega⟩ j
  let Theta : Mat1 R q k := fun i j => N.Theta ⟨l + i.val, by omega⟩ j
  have hNtop : topBlock N = smatId R k l := by
    dsimp [N]
    rw [topBlock_smatMul, ← hg, g.mul_inv]
  have hNcanon : N = canonicalBigCell X Y Xi Theta :=
    eq_canonicalBigCell_of_topBlock N hNtop
  let ginv : GLSuper R k l :=
    { mat := g.inv
      inv := g.mat
      mul_inv := g.inv_mul
      inv_mul := g.mul_inv }
  refine ⟨X, Y, Xi, Theta, ⟨ginv, hNcanon⟩, ?_⟩
  intro X' Y' Xi' Theta' ⟨h, hh⟩
  have hgh : smatMul g.mat h.mat = smatId R k l := by
    have htop := congrArg topBlock hh
    rw [topBlock_smatMul, ← hg, topBlock_canonicalBigCell] at htop
    exact htop
  have hN_eq : N = canonicalBigCell X' Y' Xi' Theta' := by
    calc N = smatMul N (smatId R k l) := (smatMul_id_right N).symm
      _ = smatMul (smatMul M g.inv) (smatMul g.mat h.mat) := by rw [hgh]
      _ = smatMul M (smatMul g.inv (smatMul g.mat h.mat)) := by rw [smatMul_assoc]
      _ = smatMul M (smatMul (smatMul g.inv g.mat) h.mat) := by rw [smatMul_assoc]
      _ = smatMul M h.mat := by rw [g.inv_mul, smatMul_id_left]
      _ = canonicalBigCell X' Y' Xi' Theta' := hh
  have hcanon : canonicalBigCell X' Y' Xi' Theta' = canonicalBigCell X Y Xi Theta :=
    hN_eq.symm.trans hNcanon
  exact canonicalBigCell_inj hcanon

/-! ### Part 3: Pair-of-matrices reduction and canonical pair faithfulness -/

lemma part3a_pureEven :
    ∀ (R : SuperCommRing) (m n k l : Nat),
      (∀ x : R.E1, x = R.zero1) →
      (∀ M : EvenSuperMat R m n k l, M = embedPair M.P M.Q) ∧
      (∀ M₁ M₂ : EvenSuperMat R m n k l,
        SuperFrameEquiv M₁ M₂ ↔ PairFrameEquiv M₁.P M₁.Q M₂.P M₂.Q) := by
  intro R m n k l hE1
  have h11_zero : ∀ x y : R.E1, R.mul11 x y = R.zero0 := by
    intro x y
    rw [hE1 x, hE1 y]
    exact mul11_zero_left R R.zero1
  have hmat11_zero : ∀ {a b c : Nat} (A : Mat1 R a b) (B : Mat1 R b c),
      mat11Mul R A B = mat0Zero R a c := by
    intro a b c A B
    have hA : A = mat1Zero R a b := by funext i j; exact hE1 (A i j)
    rw [hA]
    exact mat11Mul_zero_left R a b c B
  refine ⟨?_, ?_⟩
  · intro M
    apply evenSuperMat_ext <;> try rfl
    · funext i j; exact hE1 (M.Xi i j)
    · funext i j; exact hE1 (M.Theta i j)
  · intro M₁ M₂
    constructor
    · rintro ⟨g, hg⟩
      have hPmul : mat00Mul R g.mat.P g.inv.P = mat0Id R k := by
        have h := congrArg EvenSuperMat.P g.mul_inv
        dsimp [smatMul, smatId] at h
        rw [hmat11_zero, mat0Add_zero] at h
        exact h
      have hPinv : mat00Mul R g.inv.P g.mat.P = mat0Id R k := by
        have h := congrArg EvenSuperMat.P g.inv_mul
        dsimp [smatMul, smatId] at h
        rw [hmat11_zero, mat0Add_zero] at h
        exact h
      have hQmul : mat00Mul R g.mat.Q g.inv.Q = mat0Id R l := by
        have h := congrArg EvenSuperMat.Q g.mul_inv
        dsimp [smatMul, smatId] at h
        rw [hmat11_zero, mat0Zero_add] at h
        exact h
      have hQinv : mat00Mul R g.inv.Q g.mat.Q = mat0Id R l := by
        have h := congrArg EvenSuperMat.Q g.inv_mul
        dsimp [smatMul, smatId] at h
        rw [hmat11_zero, mat0Zero_add] at h
        exact h
      refine ⟨⟨g.mat.P, g.inv.P, hPmul, hPinv⟩, ⟨g.mat.Q, g.inv.Q, hQmul, hQinv⟩, ?_, ?_⟩
      · have h := congrArg EvenSuperMat.P hg
        dsimp [smatMul] at h
        rw [hmat11_zero, mat0Add_zero] at h
        exact h
      · have h := congrArg EvenSuperMat.Q hg
        dsimp [smatMul] at h
        rw [hmat11_zero, mat0Zero_add] at h
        exact h
    · rintro ⟨g0, g1, hP, hQ⟩
      let g : GLSuper R k l :=
        { mat := embedPair g0.mat g1.mat
          inv := embedPair g0.inv g1.inv
          mul_inv := by
            apply evenSuperMat_ext <;> dsimp [smatMul, embedPair, smatId]
            · rw [g0.mul_inv, mat11Mul_zero_left, mat0Add_zero]
            · funext i j; exact hE1 _
            · funext i j; exact hE1 _
            · rw [mat11Mul_zero_left, mat0Zero_add, g1.mul_inv]
          inv_mul := by
            apply evenSuperMat_ext <;> dsimp [smatMul, embedPair, smatId]
            · rw [g0.inv_mul, mat11Mul_zero_left, mat0Add_zero]
            · funext i j; exact hE1 _
            · funext i j; exact hE1 _
            · rw [mat11Mul_zero_left, mat0Zero_add, g1.inv_mul] }
      refine ⟨g, ?_⟩
      apply evenSuperMat_ext <;> dsimp [smatMul, g, embedPair]
      · rw [hmat11_zero, mat0Add_zero, hP]
      · funext i j; exact (hE1 _).trans (hE1 _).symm
      · funext i j; exact (hE1 _).trans (hE1 _).symm
      · rw [hmat11_zero, mat0Zero_add, hQ]

lemma part3b_canonicalFaithful :
    ∀ (R : SuperCommRing) (k l p q : Nat) (X₁ X₂ : Mat0 R p k) (Y₁ Y₂ : Mat0 R q l),
      SuperFrameEquiv
        (canonicalBigCell X₁ Y₁ (mat1Zero R p l) (mat1Zero R q k))
        (canonicalBigCell X₂ Y₂ (mat1Zero R p l) (mat1Zero R q k)) ↔
      X₁ = X₂ ∧ Y₁ = Y₂ := by
  intro R k l p q X₁ X₂ Y₁ Y₂
  constructor
  · rintro ⟨g, hg⟩
    have hgId : g.mat = smatId R k l := by
      have htop := congrArg topBlock hg
      rw [topBlock_smatMul, topBlock_canonicalBigCell, topBlock_canonicalBigCell,
        smatMul_id_left] at htop
      exact htop
    rw [hgId, smatMul_id_right] at hg
    have hinj := canonicalBigCell_inj hg
    exact ⟨hinj.1, hinj.2.1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨glSuperId R k l, smatMul_id_right _⟩

/-! ### Part 4: Obstruction when R_1 ≠ 0 -/

lemma part4_obstruction :
    ∀ (R : SuperCommRing) (k l p q : Nat),
      (∃ θ : R.E1, θ ≠ R.zero1) →
      (0 < p * l + q * k) →
      ∃ M : EvenSuperMat R (k + p) (l + q) k l,
        InBigCell M ∧
        ∀ (P : Mat0 R (k + p) k) (Q : Mat0 R (l + q) l),
          ¬ SuperFrameEquiv M (embedPair P Q) := by
  intro R k l p q ⟨θ, hθ⟩ hpql
  by_cases hpl : 0 < p * l
  · have hp : 0 < p := Nat.pos_of_mul_pos_right hpl
    have hl : 0 < l := Nat.pos_of_mul_pos_left hpl
    let i₀ : Fin p := ⟨0, hp⟩
    let j₀ : Fin l := ⟨0, hl⟩
    let Xi₀ : Mat1 R p l := fun i j => if i = i₀ ∧ j = j₀ then θ else R.zero1
    let M := canonicalBigCell (mat0Zero R p k) (mat0Zero R q l) Xi₀ (mat1Zero R q k)
    refine ⟨M, ⟨glSuperId R k l, (topBlock_canonicalBigCell _ _ _ _).symm⟩, ?_⟩
    intro P Q ⟨g, hg⟩
    have hgtop : g.mat = topBlock (embedPair P Q) := by
      have htop := congrArg topBlock hg
      rw [topBlock_smatMul, topBlock_canonicalBigCell, smatMul_id_left] at htop
      exact htop
    have hgXi : g.mat.Xi = mat1Zero R k l := by
      rw [hgtop]; rfl
    have hgTheta : g.mat.Theta = mat1Zero R l k := by
      rw [hgtop]; rfl
    have hQQinv : (mat00Mul R g.mat.Q g.inv.Q) j₀ j₀ = R.one0 := by
      have hQ := congrArg (fun X => X.Q j₀ j₀) g.mul_inv
      dsimp [smatMul, smatId, mat0Id] at hQ
      rw [hgTheta, mat11Mul_zero_left] at hQ
      dsimp [mat0Add, mat0Zero] at hQ
      rw [R.zero0_add] at hQ
      simpa using hQ
    have hrow : ∀ j : Fin l, R.mul10 θ (g.mat.Q j₀ j) = R.zero1 := by
      intro j
      have hXi := congrArg (fun X => X.Xi ⟨k, by omega⟩ j) hg
      dsimp [smatMul, embedPair, mat1Add, mat1Zero] at hXi
      rw [hgXi, mat01Mul_zero_right] at hXi
      dsimp [mat1Zero] at hXi
      rw [R.zero1_add] at hXi
      dsimp [mat10Mul] at hXi
      have hMxi : ∀ t : Fin l, M.Xi ⟨k, by omega⟩ t = if t = j₀ then θ else R.zero1 := by
        intro t
        dsimp [M, canonicalBigCell, Xi₀]
        have hnot : ¬ (k < k) := Nat.lt_irrefl k
        simp only [dif_neg hnot]
        have hksub : (⟨k - k, by omega⟩ : Fin p) = i₀ := Fin.ext (Nat.sub_self k)
        rw [hksub]
        by_cases ht : t = j₀ <;> simp [ht]
      simp_rw [hMxi] at hXi
      rw [sumFin_single R.zero1 R.add1 R.add1_comm R.zero1_add l j₀] at hXi
      · simp at hXi
        exact hXi
      · intro t ht
        simp [ht, mul10_zero1]
    have hsum0 : sumFin R.zero1 R.add1 l (fun j => R.mul10 (R.mul10 θ (g.mat.Q j₀ j)) (g.inv.Q j j₀)) = R.zero1 := by
      have hfun : (fun j : Fin l => R.mul10 (R.mul10 θ (g.mat.Q j₀ j)) (g.inv.Q j j₀)) = fun _ => R.zero1 := by
        funext j
        rw [hrow j, mul10_zero1]
      rw [hfun]
      exact sumFin_zero R.zero1 R.add1 (R.zero1_add R.zero1) l
    have hsum_eq : sumFin R.zero1 R.add1 l (fun j => R.mul10 (R.mul10 θ (g.mat.Q j₀ j)) (g.inv.Q j j₀)) = θ := by
      simp_rw [mul10_mul10]
      rw [← sumFin_map R.zero0 R.add0 R.zero1 R.add1 (R.mul10 θ)
        (mul10_zero0 R θ) (mul10_add0 R θ) l (fun j => R.mul00 (g.mat.Q j₀ j) (g.inv.Q j j₀))]
      change R.mul10 θ ((mat00Mul R g.mat.Q g.inv.Q) j₀ j₀) = θ
      rw [hQQinv, mul10_one0]
    exact hθ (hsum_eq.symm.trans hsum0)
  · have hqk : 0 < q * k := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hqk
    have hk : 0 < k := Nat.pos_of_mul_pos_left hqk
    let i₀ : Fin q := ⟨0, hq⟩
    let j₀ : Fin k := ⟨0, hk⟩
    let Theta₀ : Mat1 R q k := fun i j => if i = i₀ ∧ j = j₀ then θ else R.zero1
    let M := canonicalBigCell (mat0Zero R p k) (mat0Zero R q l) (mat1Zero R p l) Theta₀
    refine ⟨M, ⟨glSuperId R k l, (topBlock_canonicalBigCell _ _ _ _).symm⟩, ?_⟩
    intro P Q ⟨g, hg⟩
    have hgtop : g.mat = topBlock (embedPair P Q) := by
      have htop := congrArg topBlock hg
      rw [topBlock_smatMul, topBlock_canonicalBigCell, smatMul_id_left] at htop
      exact htop
    have hgXi : g.mat.Xi = mat1Zero R k l := by
      rw [hgtop]; rfl
    have hgTheta : g.mat.Theta = mat1Zero R l k := by
      rw [hgtop]; rfl
    have hPPinv : (mat00Mul R g.mat.P g.inv.P) j₀ j₀ = R.one0 := by
      have hP := congrArg (fun X => X.P j₀ j₀) g.mul_inv
      dsimp [smatMul, smatId, mat0Id] at hP
      rw [hgXi, mat11Mul_zero_left] at hP
      dsimp [mat0Add, mat0Zero] at hP
      rw [add0_zero] at hP
      simpa using hP
    have hrow : ∀ j : Fin k, R.mul10 θ (g.mat.P j₀ j) = R.zero1 := by
      intro j
      have hTheta := congrArg (fun X => X.Theta ⟨l, by omega⟩ j) hg
      dsimp [smatMul, embedPair, mat1Add, mat1Zero] at hTheta
      rw [hgTheta, mat01Mul_zero_right] at hTheta
      dsimp [mat1Zero] at hTheta
      rw [add1_zero] at hTheta
      dsimp [mat10Mul] at hTheta
      have hMtheta : ∀ t : Fin k, M.Theta ⟨l, by omega⟩ t = if t = j₀ then θ else R.zero1 := by
        intro t
        dsimp [M, canonicalBigCell, Theta₀]
        have hnot : ¬ (l < l) := Nat.lt_irrefl l
        simp only [dif_neg hnot]
        have hlsub : (⟨l - l, by omega⟩ : Fin q) = i₀ := Fin.ext (Nat.sub_self l)
        rw [hlsub]
        by_cases ht : t = j₀ <;> simp [ht]
      simp_rw [hMtheta] at hTheta
      rw [sumFin_single R.zero1 R.add1 R.add1_comm R.zero1_add k j₀] at hTheta
      · simp at hTheta
        exact hTheta
      · intro t ht
        simp [ht, mul10_zero1]
    have hsum0 : sumFin R.zero1 R.add1 k (fun j => R.mul10 (R.mul10 θ (g.mat.P j₀ j)) (g.inv.P j j₀)) = R.zero1 := by
      have hfun : (fun j : Fin k => R.mul10 (R.mul10 θ (g.mat.P j₀ j)) (g.inv.P j j₀)) = fun _ => R.zero1 := by
        funext j
        rw [hrow j, mul10_zero1]
      rw [hfun]
      exact sumFin_zero R.zero1 R.add1 (R.zero1_add R.zero1) k
    have hsum_eq : sumFin R.zero1 R.add1 k (fun j => R.mul10 (R.mul10 θ (g.mat.P j₀ j)) (g.inv.P j j₀)) = θ := by
      simp_rw [mul10_mul10]
      rw [← sumFin_map R.zero0 R.add0 R.zero1 R.add1 (R.mul10 θ)
        (mul10_zero0 R θ) (mul10_add0 R θ) k (fun j => R.mul00 (g.mat.P j₀ j) (g.inv.P j j₀))]
      change R.mul10 θ ((mat00Mul R g.mat.P g.inv.P) j₀ j₀) = θ
      rw [hPPinv, mul10_one0]
    exact hθ (hsum_eq.symm.trans hsum0)

/-! ### Part 5: Concrete witness -/

def boolSuperRing : SuperCommRing where
  E0 := Bool
  E1 := Bool
  zero0 := false
  one0 := true
  add0 := xor
  neg0 := id
  zero1 := false
  add1 := xor
  neg1 := id
  mul00 := (· && ·)
  mul01 := (· && ·)
  mul10 := (· && ·)
  mul11 := fun _ _ => false
  add0_assoc := by decide
  add0_comm := by decide
  zero0_add := by decide
  add0_left_neg := by decide
  add1_assoc := by decide
  add1_comm := by decide
  zero1_add := by decide
  add1_left_neg := by decide
  mul00_assoc := by decide
  mul00_comm := by decide
  one0_mul00 := by decide
  mul00_add := by decide
  mul01_assoc := by decide
  one0_mul01 := by decide
  mul01_add0 := by decide
  mul01_add1 := by decide
  mul10_eq := by decide
  mul11_anticomm := by decide
  mul11_add_left := by decide
  mul11_add_right := by decide
  mul00_mul11 := by decide
  mul10_mul11 := by decide

lemma part5_witness :
    ∃ (R : SuperCommRing) (M : EvenSuperMat R (1 + 1) (1 + 1) 1 1),
      InBigCell M ∧
      ∀ (P : Mat0 R (1 + 1) 1) (Q : Mat0 R (1 + 1) 1),
        ¬ SuperFrameEquiv M (embedPair P Q) := by
  obtain ⟨M, hM⟩ := part4_obstruction boolSuperRing 1 1 1 1 ⟨true, by simp [boolSuperRing]⟩ (by decide)
  exact ⟨boolSuperRing, M, hM⟩

end OMA.P_mo_241628

theorem OMA.solution : type_of% @OMA.S_mo_241628.main := by
  refine ⟨OMA.P_mo_241628.part1_schur, OMA.P_mo_241628.part2_bigCell,
    OMA.P_mo_241628.part3a_pureEven, OMA.P_mo_241628.part3b_canonicalFaithful,
    OMA.P_mo_241628.part4_obstruction, OMA.P_mo_241628.part5_witness⟩


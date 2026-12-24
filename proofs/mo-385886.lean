import OMAStatements.S_mo_385886
import Mathlib

-- Credit: @pankajarm
-- Galois descent for forms of free Hopf algebras, proved via a CommRing bridge, Kronecker-product
-- matrix transport of the Hopf axioms, and an explicit F_9/F_3 twist of F_3[C_3].

namespace OMA.X385886
open OMA.S_mo_385886

theorem cr_zero_mul (R : CommRingData) (a : R.α) : R.mul R.zero a = R.zero := by
  have h : R.mul R.zero a = R.add (R.mul R.zero a) (R.mul R.zero a) := by
    rw [← R.right_distrib, R.zero_add]
  have h2 := congrArg (fun x => R.add (R.neg (R.mul R.zero a)) x) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

instance crAdd (R : CommRingData) : Add R.α := ⟨R.add⟩
instance crZero (R : CommRingData) : Zero R.α := ⟨R.zero⟩
instance crNeg (R : CommRingData) : Neg R.α := ⟨R.neg⟩
instance crMul (R : CommRingData) : Mul R.α := ⟨R.mul⟩
instance crOne (R : CommRingData) : One R.α := ⟨R.one⟩

instance crInst (R : CommRingData) : CommRing R.α where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := cr_zero_mul R
  mul_zero := fun a => (R.mul_comm a R.zero).trans (cr_zero_mul R a)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem radd (R : CommRingData) (a b : R.α) : R.add a b = a + b := rfl
theorem rmul (R : CommRingData) (a b : R.α) : R.mul a b = a * b := rfl
theorem rzero (R : CommRingData) : R.zero = 0 := rfl
theorem rone (R : CommRingData) : R.one = 1 := rfl
theorem rneg (R : CommRingData) (a : R.α) : R.neg a = -a := rfl

theorem rSum_eq (R : CommRingData) (n : Nat) (f : Fin n → R.α) : rSum R n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    show R.add _ _ = _
    rw [ih]; rfl

theorem rDelta_eq (R : CommRingData) {n : Nat} (i j : Fin n) :
    rDelta R i j = if i = j then (1 : R.α) else 0 := rfl


open Matrix
open scoped Kronecker

structure Raw (K : Type) (n : ℕ) where
  m : Fin n → Fin n → Fin n → K
  u : Fin n → K
  c : Fin n → Fin n → Fin n → K
  eps : Fin n → K
  S : Matrix (Fin n) (Fin n) K

section core
variable {K : Type} [CommRing K] {n : ℕ}

def MM (m : Fin n → Fin n → Fin n → K) : Matrix (Fin n × Fin n) (Fin n) K :=
  Matrix.of fun ij k => m ij.1 ij.2 k
def MC (c : Fin n → Fin n → Fin n → K) : Matrix (Fin n) (Fin n × Fin n) K :=
  Matrix.of fun i ab => c i ab.1 ab.2

@[simp] theorem MM_apply (m : Fin n → Fin n → Fin n → K) (i j k : Fin n) : MM m (i, j) k = m i j k := rfl
@[simp] theorem MC_apply (c : Fin n → Fin n → Fin n → K) (i a b : Fin n) : MC c i (a, b) = c i a b := rfl

def IsoM (X Y : Raw K n) (A Ai : Matrix (Fin n) (Fin n) K) : Prop :=
  A * Ai = 1 ∧ Ai * A = 1 ∧ MM X.m * A = (A ⊗ₖ A) * MM Y.m ∧ X.u ᵥ* A = Y.u ∧
  MC X.c * (A ⊗ₖ A) = A * MC Y.c ∧ A *ᵥ Y.eps = X.eps ∧
  (X.S : Matrix (Fin n) (Fin n) K) * A = A * Y.S

theorem IsoM_refl (X : Raw K n) : IsoM X X 1 1 := by
  refine ⟨by simp, by simp, ?_, by simp, ?_, by simp, by simp⟩
  · rw [Matrix.one_kronecker_one]; simp
  · rw [Matrix.one_kronecker_one]; simp

theorem IsoM_symm {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai) :
    IsoM Y X Ai A := by
  obtain ⟨h1, h2, hm, hu, hc, he, hS⟩ := h
  have k1 : (Ai ⊗ₖ Ai) * (A ⊗ₖ A) = 1 := by rw [← Matrix.mul_kronecker_mul, h2, Matrix.one_kronecker_one]
  have k2 : (A ⊗ₖ A) * (Ai ⊗ₖ Ai) = 1 := by rw [← Matrix.mul_kronecker_mul, h1, Matrix.one_kronecker_one]
  refine ⟨h2, h1, ?_, ?_, ?_, ?_, ?_⟩
  · calc MM Y.m * Ai = (Ai ⊗ₖ Ai) * ((A ⊗ₖ A) * MM Y.m) * Ai := by
          rw [← Matrix.mul_assoc, k1, Matrix.one_mul]
      _ = (Ai ⊗ₖ Ai) * MM X.m := by rw [← hm, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  · rw [← hu, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  · calc MC Y.c * (Ai ⊗ₖ Ai) = Ai * (A * MC Y.c) * (Ai ⊗ₖ Ai) := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = Ai * MC X.c := by rw [← hc, Matrix.mul_assoc, Matrix.mul_assoc, k2, Matrix.mul_one]
  · rw [← he, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · calc (Y.S : Matrix (Fin n) (Fin n) K) * Ai = Ai * (A * Y.S) * Ai := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = Ai * X.S := by rw [← hS, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem IsoM_comp {X Y Z : Raw K n} {A Ai B Bi : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (h' : IsoM Y Z B Bi) : IsoM X Z (A * B) (Bi * Ai) := by
  obtain ⟨h1, h2, hm, hu, hc, he, hS⟩ := h
  obtain ⟨h1', h2', hm', hu', hc', he', hS'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, h1', Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ai, h2, Matrix.one_mul, h2']
  · rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, hm', Matrix.mul_assoc]
  · rw [← Matrix.vecMul_vecMul, hu, hu']
  · rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc', Matrix.mul_assoc]
  · rw [← Matrix.mulVec_mulVec, he', he]
  · rw [← Matrix.mul_assoc, hS, Matrix.mul_assoc, hS', Matrix.mul_assoc]

def transport (Y : Raw K n) (A Ai : Matrix (Fin n) (Fin n) K) : Raw K n where
  m := fun i j k => ((A ⊗ₖ A) * MM Y.m * Ai) (i, j) k
  u := Y.u ᵥ* Ai
  c := fun i a b => (A * MC Y.c * (Ai ⊗ₖ Ai)) i (a, b)
  eps := A *ᵥ Y.eps
  S := A * Y.S * Ai

theorem transport_iso (Y : Raw K n) (A Ai : Matrix (Fin n) (Fin n) K) (h1 : A * Ai = 1)
    (h2 : Ai * A = 1) : IsoM (transport Y A Ai) Y A Ai := by
  have k1 : (Ai ⊗ₖ Ai) * (A ⊗ₖ A) = 1 := by rw [← Matrix.mul_kronecker_mul, h2, Matrix.one_kronecker_one]
  have em : MM (transport Y A Ai).m = (A ⊗ₖ A) * MM Y.m * Ai := by ext ⟨i, j⟩ k; rfl
  have ec : MC (transport Y A Ai).c = A * MC Y.c * (Ai ⊗ₖ Ai) := by ext i ⟨a, b⟩; rfl
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [em, Matrix.mul_assoc, h2, Matrix.mul_one]
  · show Y.u ᵥ* Ai ᵥ* A = _
    rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  · rw [ec, Matrix.mul_assoc, k1, Matrix.mul_one]
  · rfl
  · show A * Y.S * Ai * A = _
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem IsoM_unique {X X' Y : Raw K n} {A Ai Ai' : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (h' : IsoM X' Y A Ai') : X = X' := by
  have hc := IsoM_comp h (IsoM_symm h')
  rw [h'.1] at hc
  obtain ⟨-, -, hm, hu, hc, he, hS⟩ := hc
  rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul] at hm hc
  rw [Matrix.vecMul_one] at hu
  rw [Matrix.one_mulVec] at he
  rw [Matrix.mul_one, Matrix.one_mul] at hS
  cases X; cases X'
  simp only [Raw.mk.injEq]
  refine ⟨?_, hu, ?_, he.symm, hS⟩
  · funext i j k; exact congrFun (congrFun hm (i, j)) k
  · funext i a b; exact congrFun (congrFun hc i) (a, b)

end core

section ax
variable {K : Type} [CommRing K] {n : ℕ}

theorem convA1 (m : Fin n → Fin n → Fin n → K) (i j k l : Fin n) :
    ((MM m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM m) ((i, j), k) l = ∑ p, m i j p * m p k l := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem convA2 (m : Fin n → Fin n → Fin n → K) (i j k l : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM m) * MM m) (i, (j, k)) l = ∑ p, m j k p * m i p l := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]; simp

theorem ax_assoc {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i j k l, ∑ p, Y.m i j p * Y.m p k l = ∑ p, Y.m j k p * Y.m i p l) :
    ∀ i j k l, ∑ p, X.m i j p * X.m p k l = ∑ p, X.m j k p * X.m i p l := by
  obtain ⟨h1, -, hm, -⟩ := h
  have k1 : (MM X.m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM X.m * A =
      ((A ⊗ₖ A) ⊗ₖ A) * ((MM Y.m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM Y.m) := by
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hm, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k2 : ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM X.m) * MM X.m * A =
      (A ⊗ₖ (A ⊗ₖ A)) * (((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM Y.m) * MM Y.m) := by
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hm, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hY' : ∀ a b c q, ((MM Y.m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM Y.m) ((a, b), c) q =
      (((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM Y.m) * MM Y.m) (a, (b, c)) q := by
    intro a b c q; rw [convA1, convA2, hY]
  generalize ((MM Y.m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM Y.m) = P1 at k1 hY'
  generalize (((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM Y.m) * MM Y.m) = P2 at k2 hY'
  intro i j k l
  rw [← convA1, ← convA2]
  have e1 : (MM X.m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM X.m =
      (MM X.m ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM X.m * A * Ai := by
    rw [Matrix.mul_assoc _ A, h1, Matrix.mul_one]
  have e2 : ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM X.m) * MM X.m =
      ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MM X.m) * MM X.m * A * Ai := by
    rw [Matrix.mul_assoc _ A, h1, Matrix.mul_one]
  rw [e1, e2, k1, k2, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, hY', mul_assoc]

def UR (u : Fin n → K) : Matrix Unit (Fin n) K := Matrix.of fun _ i => u i
def EC (e : Fin n → K) : Matrix (Fin n) Unit K := Matrix.of fun i _ => e i

theorem UR_mul (u : Fin n → K) (A : Matrix (Fin n) (Fin n) K) : UR u * A = UR (u ᵥ* A) := by
  ext _ j; simp [UR, Matrix.mul_apply, Matrix.vecMul, dotProduct]
theorem mul_EC (e : Fin n → K) (A : Matrix (Fin n) (Fin n) K) : A * EC e = EC (A *ᵥ e) := by
  ext i _; simp [EC, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem mcancel {ι κ : Type} [Fintype κ] [DecidableEq κ] {B Bi : Matrix κ κ K} (hB : B * Bi = 1)
    {P Q : Matrix ι κ K} (h : P * B = Q * B) : P = Q := by
  rw [← Matrix.mul_one P, ← hB, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hB, Matrix.mul_one]

theorem rowcancel {r r' κ : Type} [Fintype κ] [DecidableEq κ] {B Bi : Matrix κ κ K} (hB : B * Bi = 1)
    (V : Matrix r κ K) (W : Matrix r' κ K) (x : r) (y : r') (h : ∀ c, (V * B) x c = (W * B) y c) :
    ∀ c, V x c = W y c := by
  intro c
  rw [← Matrix.mul_one V, ← Matrix.mul_one W, ← hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.mul_apply]
  simp only [h]

theorem kk1 {A Ai : Matrix (Fin n) (Fin n) K} (h1 : A * Ai = 1) : (A ⊗ₖ A) * (Ai ⊗ₖ Ai) = 1 := by
  rw [← Matrix.mul_kronecker_mul, h1, Matrix.one_kronecker_one]

-- left unit
theorem convLU (u : Fin n → K) (m : Fin n → Fin n → Fin n → K) (j k : Fin n) :
    ((UR u ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM m) ((), j) k = ∑ i, u i * m i j k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, UR]

theorem ax_lu {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ j k, ∑ i, Y.u i * Y.m i j k = if j = k then 1 else 0) :
    ∀ j k, ∑ i, X.u i * X.m i j k = if j = k then 1 else 0 := by
  obtain ⟨h1, -, hm, hu, -⟩ := h
  have k1 : (UR X.u ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM X.m * A =
      ((1 : Matrix Unit Unit K) ⊗ₖ A) * ((UR Y.u ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM Y.m) := by
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, UR_mul, hu,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hP : (UR Y.u ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM Y.m =
      Matrix.of fun (x : Unit × Fin n) c => if x.2 = c then (1 : K) else 0 := by
    ext ⟨_, j⟩ c; rw [convLU, hY]; rfl
  intro j k
  rw [← convLU]
  have := rowcancel h1 _ (1 : Matrix (Fin n) (Fin n) K) ((), j) j (fun c => by
    rw [k1, hP]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]) k
  rw [this, Matrix.one_apply]

-- right unit
theorem convRU (u : Fin n → K) (m : Fin n → Fin n → Fin n → K) (i k : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ UR u) * MM m) (i, ()) k = ∑ j, u j * m i j k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, UR]
  rw [Finset.sum_comm]; simp

theorem ax_ru {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i k, ∑ j, Y.u j * Y.m i j k = if i = k then 1 else 0) :
    ∀ i k, ∑ j, X.u j * X.m i j k = if i = k then 1 else 0 := by
  obtain ⟨h1, -, hm, hu, -⟩ := h
  have k1 : ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ UR X.u) * MM X.m * A =
      (A ⊗ₖ (1 : Matrix Unit Unit K)) * (((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ UR Y.u) * MM Y.m) := by
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, UR_mul, hu,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hP : ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ UR Y.u) * MM Y.m =
      Matrix.of fun (x : Fin n × Unit) c => if x.1 = c then (1 : K) else 0 := by
    ext ⟨i, _⟩ c; rw [convRU, hY]; rfl
  intro i k
  rw [← convRU]
  have := rowcancel h1 _ (1 : Matrix (Fin n) (Fin n) K) (i, ()) i (fun c => by
    rw [k1, hP]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]) k
  rw [this, Matrix.one_apply]

-- left counit
theorem convLC (e : Fin n → K) (c : Fin n → Fin n → Fin n → K) (i k : Fin n) :
    (MC c * (EC e ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) i ((), k) = ∑ j, e j * c i j k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, EC, mul_comm]

theorem ax_lc {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i k, ∑ j, Y.eps j * Y.c i j k = if i = k then 1 else 0) :
    ∀ i k, ∑ j, X.eps j * X.c i j k = if i = k then 1 else 0 := by
  obtain ⟨h1, -, -, -, hc, he, -⟩ := h
  have hB : ((1 : Matrix Unit Unit K) ⊗ₖ A) * ((1 : Matrix Unit Unit K) ⊗ₖ Ai) = 1 := by
    rw [← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one]
  have k1 : MC X.c * (EC X.eps ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * ((1 : Matrix Unit Unit K) ⊗ₖ A) =
      A * (MC Y.c * (EC Y.eps ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) := by
    calc _ = MC X.c * ((A ⊗ₖ A) * (EC Y.eps ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← he,
            ← mul_EC]; simp only [Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hP : MC Y.c * (EC Y.eps ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) =
      Matrix.of fun (i : Fin n) (x : Unit × Fin n) => if i = x.2 then (1 : K) else 0 := by
    ext i ⟨_, k⟩; rw [convLC, hY]; rfl
  have k2 : (Matrix.of fun (i : Fin n) (x : Unit × Fin n) => if i = x.2 then (1 : K) else 0) *
      ((1 : Matrix Unit Unit K) ⊗ₖ A) =
      A * (MC Y.c * (EC Y.eps ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) := by
    rw [hP]; ext i ⟨_, z⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  have := mcancel hB (k1.trans k2.symm)
  intro i k
  rw [← convLC, this]
  simp

-- right counit
theorem convRC (e : Fin n → K) (c : Fin n → Fin n → Fin n → K) (i j : Fin n) :
    (MC c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ EC e)) i (j, ()) = ∑ k, e k * c i j k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, EC, mul_comm]
  rw [Finset.sum_comm]; simp

theorem ax_rc {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i j, ∑ k, Y.eps k * Y.c i j k = if i = j then 1 else 0) :
    ∀ i j, ∑ k, X.eps k * X.c i j k = if i = j then 1 else 0 := by
  obtain ⟨h1, -, -, -, hc, he, -⟩ := h
  have hB : (A ⊗ₖ (1 : Matrix Unit Unit K)) * (Ai ⊗ₖ (1 : Matrix Unit Unit K)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one]
  have k1 : MC X.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ EC X.eps) * (A ⊗ₖ (1 : Matrix Unit Unit K)) =
      A * (MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ EC Y.eps)) := by
    calc _ = MC X.c * ((A ⊗ₖ A) * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ EC Y.eps)) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← he,
            ← mul_EC]; simp only [Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hP : MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ EC Y.eps) =
      Matrix.of fun (i : Fin n) (x : Fin n × Unit) => if i = x.1 then (1 : K) else 0 := by
    ext i ⟨j, _⟩; rw [convRC, hY]; rfl
  have k2 : (Matrix.of fun (i : Fin n) (x : Fin n × Unit) => if i = x.1 then (1 : K) else 0) *
      (A ⊗ₖ (1 : Matrix Unit Unit K)) =
      A * (MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ EC Y.eps)) := by
    rw [hP]; ext i ⟨z, _⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  have := mcancel hB (k1.trans k2.symm)
  intro i j
  rw [← convRC, this]
  simp

-- coassoc
theorem convC1 (c : Fin n → Fin n → Fin n → K) (i j k l : Fin n) :
    (MC c * (MC c ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) i ((j, k), l) = ∑ p, c i p l * c p j k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

theorem convC2 (c : Fin n → Fin n → Fin n → K) (i j k l : Fin n) :
    (MC c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MC c)) i (j, (k, l)) = ∑ p, c i j p * c p k l := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]; simp

theorem ax_coassoc {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i j k l, ∑ p, Y.c i p l * Y.c p j k = ∑ p, Y.c i j p * Y.c p k l) :
    ∀ i j k l, ∑ p, X.c i p l * X.c p j k = ∑ p, X.c i j p * X.c p k l := by
  obtain ⟨h1, -, -, -, hc, -⟩ := h
  have k1 : MC X.c * (MC X.c ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * ((A ⊗ₖ A) ⊗ₖ A) =
      A * (MC Y.c * (MC Y.c ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, ← Matrix.mul_one A,
      Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have k2 : MC X.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MC X.c) * (A ⊗ₖ (A ⊗ₖ A)) =
      A * (MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MC Y.c)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, ← Matrix.mul_one A,
      Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hY' : ∀ t a b c, (MC Y.c * (MC Y.c ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) t ((a, b), c) =
      (MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MC Y.c)) t (a, (b, c)) := by
    intro t a b c; rw [convC1, convC2, hY]
  have i1 : ((A ⊗ₖ A) ⊗ₖ A) * ((Ai ⊗ₖ Ai) ⊗ₖ Ai) = 1 := by
    rw [← Matrix.mul_kronecker_mul, kk1 h1, h1, Matrix.one_kronecker_one]
  have i2 : (A ⊗ₖ (A ⊗ₖ A)) * (Ai ⊗ₖ (Ai ⊗ₖ Ai)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, kk1 h1, h1, Matrix.one_kronecker_one]
  generalize (MC Y.c * (MC Y.c ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))) = P1 at k1 hY'
  generalize (MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MC Y.c)) = P2 at k2 hY'
  intro i j k l
  rw [← convC1, ← convC2]
  rw [← Matrix.mul_one (MC X.c * (MC X.c ⊗ₖ (1 : Matrix (Fin n) (Fin n) K))), ← i1,
    ← Matrix.mul_one (MC X.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ MC X.c)), ← i2,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, k1, k2]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, hY', mul_assoc]

-- bialg_unit
theorem convBU1 (u : Fin n → K) (c : Fin n → Fin n → Fin n → K) (a b : Fin n) :
    (UR u * MC c) () (a, b) = ∑ p, u p * c p a b := by
  simp [Matrix.mul_apply, UR]

theorem ax_bu {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ a b, ∑ p, Y.u p * Y.c p a b = Y.u a * Y.u b) :
    ∀ a b, ∑ p, X.u p * X.c p a b = X.u a * X.u b := by
  obtain ⟨h1, -, -, hu, hc, -⟩ := h
  have k1 : UR X.u * MC X.c * (A ⊗ₖ A) = UR Y.u * MC Y.c := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, UR_mul, hu]
  have k2 : (UR X.u ⊗ₖ UR X.u) * (A ⊗ₖ A) = UR Y.u ⊗ₖ UR Y.u := by
    rw [← Matrix.mul_kronecker_mul, UR_mul, hu]
  intro a b
  have := rowcancel (kk1 h1) (UR X.u * MC X.c) (UR X.u ⊗ₖ UR X.u) () ((), ()) (fun c => by
    rw [k1, k2]; obtain ⟨x, y⟩ := c; rw [convBU1, hY]; rfl) (a, b)
  rw [← convBU1, this]; rfl

-- bialg_eps_mul
theorem ax_bem {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i j, ∑ p, Y.m i j p * Y.eps p = Y.eps i * Y.eps j) :
    ∀ i j, ∑ p, X.m i j p * X.eps p = X.eps i * X.eps j := by
  obtain ⟨-, -, hm, -, -, he, -⟩ := h
  have k1 : MM X.m * EC X.eps = (A ⊗ₖ A) * (MM Y.m * EC Y.eps) := by
    rw [← he, ← mul_EC, ← Matrix.mul_assoc, hm, Matrix.mul_assoc]
  have k2 : EC X.eps ⊗ₖ EC X.eps = (A ⊗ₖ A) * (EC Y.eps ⊗ₖ EC Y.eps) := by
    rw [← Matrix.mul_kronecker_mul, mul_EC, he]
  intro i j
  have e1 : ∑ p, X.m i j p * X.eps p = (MM X.m * EC X.eps) (i, j) () := by
    simp [Matrix.mul_apply, EC]
  have e2 : X.eps i * X.eps j = (EC X.eps ⊗ₖ EC X.eps) (i, j) ((), ()) := by
    simp [EC]
  rw [e1, e2, k1, k2, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  congr 1
  simp [Matrix.mul_apply, EC, hY]

-- bialg_eps_unit
theorem ax_beu {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∑ p, Y.u p * Y.eps p = 1) : ∑ p, X.u p * X.eps p = 1 := by
  obtain ⟨-, -, -, hu, -, he, -⟩ := h
  rw [← hY, ← hu, ← he]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

-- antipodes
theorem convSL (c : Fin n → Fin n → Fin n → K) (S : Matrix (Fin n) (Fin n) K)
    (m : Fin n → Fin n → Fin n → K) (i k : Fin n) :
    (MC c * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM m) i k =
      ∑ p, ∑ q, ∑ r, c i p q * S p r * m r q k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm]
  rw [Finset.sum_comm]

theorem convSR (c : Fin n → Fin n → Fin n → K) (S : Matrix (Fin n) (Fin n) K)
    (m : Fin n → Fin n → Fin n → K) (i k : Fin n) :
    (MC c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ S) * MM m) i k =
      ∑ p, ∑ q, ∑ r, c i p q * S q r * m p r k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

theorem convEU (e u : Fin n → K) (i k : Fin n) : (EC e * UR u) i k = e i * u k := by
  simp [Matrix.mul_apply, EC, UR]

theorem ax_sl {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i k, ∑ p, ∑ q, ∑ r, Y.c i p q * Y.S p r * Y.m r q k = Y.eps i * Y.u k) :
    ∀ i k, ∑ p, ∑ q, ∑ r, X.c i p q * X.S p r * X.m r q k = X.eps i * X.u k := by
  obtain ⟨h1, -, hm, hu, hc, he, hS⟩ := h
  have hYm : MC Y.c * (Y.S ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM Y.m = EC Y.eps * UR Y.u := by
    ext i k; rw [convSL, convEU, hY]
  have k1 : MC X.c * (X.S ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) * MM X.m * A =
      EC X.eps * UR X.u * A := by
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, Matrix.mul_assoc (MC X.c),
      ← Matrix.mul_kronecker_mul, hS, Matrix.one_mul, ← Matrix.mul_one A,
      Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (MC Y.c), hYm, ← Matrix.mul_assoc, mul_EC, he,
      Matrix.mul_assoc, UR_mul, hu]
  have := mcancel h1 k1
  intro i k
  rw [← convSL, this, convEU]

theorem ax_sr {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i k, ∑ p, ∑ q, ∑ r, Y.c i p q * Y.S q r * Y.m p r k = Y.eps i * Y.u k) :
    ∀ i k, ∑ p, ∑ q, ∑ r, X.c i p q * X.S q r * X.m p r k = X.eps i * X.u k := by
  obtain ⟨h1, -, hm, hu, hc, he, hS⟩ := h
  have hYm : MC Y.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ Y.S) * MM Y.m = EC Y.eps * UR Y.u := by
    ext i k; rw [convSR, convEU, hY]
  have k1 : MC X.c * ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ X.S) * MM X.m * A =
      EC X.eps * UR X.u * A := by
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, Matrix.mul_assoc (MC X.c),
      ← Matrix.mul_kronecker_mul, hS, Matrix.one_mul, ← Matrix.mul_one A,
      Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (MC Y.c), hYm, ← Matrix.mul_assoc, mul_EC, he,
      Matrix.mul_assoc, UR_mul, hu]
  have := mcancel h1 k1
  intro i k
  rw [← convSR, this, convEU]

-- bialg_mul
def eperm (n : ℕ) : ((Fin n × Fin n) × (Fin n × Fin n)) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem convBM1 (m c : Fin n → Fin n → Fin n → K) (i j a b : Fin n) :
    (MM m * MC c) (i, j) (a, b) = ∑ p, m i j p * c p a b := by
  simp [Matrix.mul_apply]

theorem convBM2 (m c : Fin n → Fin n → Fin n → K) (i j a b : Fin n) :
    ((MC c ⊗ₖ MC c).submatrix id (eperm n) * (MM m ⊗ₖ MM m)) (i, j) (a, b) =
      ∑ p, ∑ q, ∑ r, ∑ s, c i p q * c j r s * m p r a * m q s b := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, eperm, mul_assoc]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

theorem ax_bm {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : ∀ i j a b, ∑ p, Y.m i j p * Y.c p a b =
      ∑ p, ∑ q, ∑ r, ∑ s, Y.c i p q * Y.c j r s * Y.m p r a * Y.m q s b) :
    ∀ i j a b, ∑ p, X.m i j p * X.c p a b =
      ∑ p, ∑ q, ∑ r, ∑ s, X.c i p q * X.c j r s * X.m p r a * X.m q s b := by
  obtain ⟨h1, -, hm, -, hc, -⟩ := h
  have hYm : MM Y.m * MC Y.c = (MC Y.c ⊗ₖ MC Y.c).submatrix id (eperm n) * (MM Y.m ⊗ₖ MM Y.m) := by
    ext ⟨i, j⟩ ⟨a, b⟩; rw [convBM1, convBM2, hY]
  have K4e : ((A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A)).submatrix (eperm n) (eperm n) = (A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A) := by
    ext ⟨⟨p, r⟩, ⟨q, s⟩⟩ ⟨⟨p', r'⟩, ⟨q', s'⟩⟩
    simp [eperm, Matrix.kronecker_apply]; ring
  have sub : ∀ W : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) K,
      ((A ⊗ₖ A) * W).submatrix id (eperm n) = (A ⊗ₖ A) * W.submatrix id (eperm n) := by
    intro W
    rw [Matrix.submatrix_mul _ _ id id (eperm n) Function.bijective_id, Matrix.submatrix_id_id]
  have k1 : MM X.m * MC X.c * (A ⊗ₖ A) = (A ⊗ₖ A) * (MM Y.m * MC Y.c) := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hm, Matrix.mul_assoc]
  have k2 : (MC X.c ⊗ₖ MC X.c).submatrix id (eperm n) * (MM X.m ⊗ₖ MM X.m) * (A ⊗ₖ A) =
      (A ⊗ₖ A) * ((MC Y.c ⊗ₖ MC Y.c).submatrix id (eperm n) * (MM Y.m ⊗ₖ MM Y.m)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hm, Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc, ← K4e, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hc,
      Matrix.mul_kronecker_mul, sub, Matrix.mul_assoc]
  have := mcancel (kk1 h1) (k1.trans (hYm ▸ k2.symm))
  intro i j a b
  rw [← convBM1, ← convBM2, this]

end ax

section glue
variable {K : Type} [CommRing K] {n : ℕ}

def Ax (X : Raw K n) : Prop :=
  (∀ i j k l, ∑ p, X.m i j p * X.m p k l = ∑ p, X.m j k p * X.m i p l) ∧
  (∀ j k, ∑ i, X.u i * X.m i j k = if j = k then 1 else 0) ∧
  (∀ i k, ∑ j, X.u j * X.m i j k = if i = k then 1 else 0) ∧
  (∀ i j k l, ∑ p, X.c i p l * X.c p j k = ∑ p, X.c i j p * X.c p k l) ∧
  (∀ i k, ∑ j, X.eps j * X.c i j k = if i = k then 1 else 0) ∧
  (∀ i j, ∑ k, X.eps k * X.c i j k = if i = j then 1 else 0) ∧
  (∀ i j a b, ∑ p, X.m i j p * X.c p a b =
      ∑ p, ∑ q, ∑ r, ∑ s, X.c i p q * X.c j r s * X.m p r a * X.m q s b) ∧
  (∀ a b, ∑ p, X.u p * X.c p a b = X.u a * X.u b) ∧
  (∀ i j, ∑ p, X.m i j p * X.eps p = X.eps i * X.eps j) ∧
  (∑ p, X.u p * X.eps p = 1) ∧
  (∀ i k, ∑ p, ∑ q, ∑ r, X.c i p q * X.S p r * X.m r q k = X.eps i * X.u k) ∧
  (∀ i k, ∑ p, ∑ q, ∑ r, X.c i p q * X.S q r * X.m p r k = X.eps i * X.u k)

theorem Ax_of_iso {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai)
    (hY : Ax Y) : Ax X := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hY
  exact ⟨ax_assoc h a1, ax_lu h a2, ax_ru h a3, ax_coassoc h a4, ax_lc h a5, ax_rc h a6,
    ax_bm h a7, ax_bu h a8, ax_bem h a9, ax_beu h a10, ax_sl h a11, ax_sr h a12⟩

def Raw.map {L : Type} [CommRing L] (g : K →+* L) (X : Raw K n) : Raw L n where
  m i j k := g (X.m i j k)
  u i := g (X.u i)
  c i j k := g (X.c i j k)
  eps i := g (X.eps i)
  S := X.S.map g

theorem Ax_map {L : Type} [CommRing L] (g : K →+* L) {X : Raw K n} (h : Ax X) : Ax (X.map g) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨fun i j k l => ?_, fun j k => ?_, fun i k => ?_, fun i j k l => ?_, fun i k => ?_,
    fun i j => ?_, fun i j a b => ?_, fun a b => ?_, fun i j => ?_, ?_, fun i k => ?_,
    fun i k => ?_⟩ <;> simp only [Raw.map, Matrix.map_apply, ← map_mul, ← map_sum]
  · rw [a1]
  · rw [a2]; split_ifs <;> simp
  · rw [a3]; split_ifs <;> simp
  · rw [a4]
  · rw [a5]; split_ifs <;> simp
  · rw [a6]; split_ifs <;> simp
  · rw [a7]
  · rw [a8]
  · rw [a9]
  · rw [a10, map_one]
  · rw [a11]
  · rw [a12]

theorem Ax_reflect {L : Type} [CommRing L] (g : K →+* L) (hg : Function.Injective g) {X : Raw K n}
    (h : Ax (X.map g)) : Ax X := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  simp only [Raw.map, Matrix.map_apply, ← map_mul, ← map_sum] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine ⟨fun i j k l => hg (a1 i j k l), fun j k => hg ?_, fun i k => hg ?_,
    fun i j k l => hg (a4 i j k l), fun i k => hg ?_, fun i j => hg ?_, fun i j a b => hg (a7 i j a b),
    fun a b => hg (a8 a b), fun i j => hg (a9 i j), hg (by rw [a10, map_one]), fun i k => hg (a11 i k),
    fun i k => hg (a12 i k)⟩
  · rw [a2]; split_ifs <;> simp
  · rw [a3]; split_ifs <;> simp
  · rw [a5]; split_ifs <;> simp
  · rw [a6]; split_ifs <;> simp

theorem kron_map {L : Type} [CommRing L] (g : K →+* L) {a b c d : Type}
    (P : Matrix a b K) (Q : Matrix c d K) : (P ⊗ₖ Q).map g = P.map g ⊗ₖ Q.map g := by
  ext; simp

theorem IsoM_map {L : Type} [CommRing L] (g : K →+* L) {X Y : Raw K n}
    {A Ai : Matrix (Fin n) (Fin n) K} (h : IsoM X Y A Ai) :
    IsoM (X.map g) (Y.map g) (A.map g) (Ai.map g) := by
  obtain ⟨h1, h2, hm, hu, hc, he, hS⟩ := h
  have eM : MM (X.map g).m = (MM X.m).map g := by ext; rfl
  have eM' : MM (Y.map g).m = (MM Y.m).map g := by ext; rfl
  have eC : MC (X.map g).c = (MC X.c).map g := by ext; rfl
  have eC' : MC (Y.map g).c = (MC Y.c).map g := by ext; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero g) (map_one g)]
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero g) (map_one g)]
  · rw [eM, eM', ← kron_map, ← Matrix.map_mul, ← Matrix.map_mul, hm]
  · funext k
    have := congrFun hu k
    simp only [Raw.map, Matrix.vecMul, dotProduct, Matrix.map_apply] at this ⊢
    rw [← this, map_sum]; simp
  · rw [eC, eC', ← kron_map, ← Matrix.map_mul, ← Matrix.map_mul, hc]
  · funext k
    have := congrFun he k
    simp only [Raw.map, Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
    rw [← this, map_sum]; simp
  · show X.S.map g * A.map g = A.map g * Y.S.map g
    rw [← Matrix.map_mul, ← Matrix.map_mul, hS]

theorem IsoM_reflect {L : Type} [CommRing L] (g : K →+* L) (hg : Function.Injective g)
    {X Y : Raw K n} {A Ai : Matrix (Fin n) (Fin n) K}
    (h : IsoM (X.map g) (Y.map g) (A.map g) (Ai.map g)) : IsoM X Y A Ai := by
  obtain ⟨h1, h2, hm, hu, hc, he, hS⟩ := h
  have inj : ∀ {a b : Type} {P Q : Matrix a b K}, P.map g = Q.map g → P = Q := by
    intro a b P Q hPQ; ext i j; exact hg (congrFun (congrFun hPQ i) j)
  have eM : MM (X.map g).m = (MM X.m).map g := by ext; rfl
  have eM' : MM (Y.map g).m = (MM Y.m).map g := by ext; rfl
  have eC : MC (X.map g).c = (MC X.c).map g := by ext; rfl
  have eC' : MC (Y.map g).c = (MC Y.c).map g := by ext; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply inj; rw [Matrix.map_mul, h1, Matrix.map_one _ (map_zero g) (map_one g)]
  · apply inj; rw [Matrix.map_mul, h2, Matrix.map_one _ (map_zero g) (map_one g)]
  · apply inj; rw [Matrix.map_mul, Matrix.map_mul, kron_map, ← eM, ← eM', hm]
  · funext k
    have := congrFun hu k
    simp only [Raw.map, Matrix.vecMul, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum] at this
    exact hg this
  · apply inj; rw [Matrix.map_mul, Matrix.map_mul, kron_map, ← eC, ← eC', hc]
  · funext k
    have := congrFun he k
    simp only [Raw.map, Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum] at this
    exact hg this
  · apply inj; rw [Matrix.map_mul, Matrix.map_mul]; exact hS

end glue

section hopf

def toRaw {R : CommRingData} {n : ℕ} (H : FreeHopfAlg R n) : Raw R.α n := ⟨H.m, H.u, H.c, H.eps, H.S⟩

theorem Ax_toRaw {R : CommRingData} {n : ℕ} (H : FreeHopfAlg R n) : Ax (toRaw H) := by
  have a1 := H.assoc; have a2 := H.left_unit; have a3 := H.right_unit; have a4 := H.coassoc
  have a5 := H.left_counit; have a6 := H.right_counit; have a7 := H.bialg_mul
  have a8 := H.bialg_unit; have a9 := H.bialg_eps_mul; have a10 := H.bialg_eps_unit
  have a11 := H.antipode_left; have a12 := H.antipode_right
  simp only [rSum_eq, rmul, rDelta_eq, rone] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

def ofRaw {R : CommRingData} {n : ℕ} (X : Raw R.α n) (h : Ax X) : FreeHopfAlg R n where
  m := X.m
  u := X.u
  c := X.c
  eps := X.eps
  S := X.S
  assoc := by simp only [rSum_eq, rmul]; exact h.1
  left_unit := by simp only [rSum_eq, rmul, rDelta_eq]; exact h.2.1
  right_unit := by simp only [rSum_eq, rmul, rDelta_eq]; exact h.2.2.1
  coassoc := by simp only [rSum_eq, rmul]; exact h.2.2.2.1
  left_counit := by simp only [rSum_eq, rmul, rDelta_eq]; exact h.2.2.2.2.1
  right_counit := by simp only [rSum_eq, rmul, rDelta_eq]; exact h.2.2.2.2.2.1
  bialg_mul := by simp only [rSum_eq, rmul]; exact h.2.2.2.2.2.2.1
  bialg_unit := by simp only [rSum_eq, rmul]; exact h.2.2.2.2.2.2.2.1
  bialg_eps_mul := by simp only [rSum_eq, rmul]; exact h.2.2.2.2.2.2.2.2.1
  bialg_eps_unit := by simp only [rSum_eq, rmul, rone]; exact h.2.2.2.2.2.2.2.2.2.1
  antipode_left := by simp only [rSum_eq, rmul]; exact h.2.2.2.2.2.2.2.2.2.2.1
  antipode_right := by simp only [rSum_eq, rmul]; exact h.2.2.2.2.2.2.2.2.2.2.2

theorem toRaw_ofRaw {R : CommRingData} {n : ℕ} (X : Raw R.α n) (h : Ax X) : toRaw (ofRaw X h) = X := rfl

theorem matMul_eq (R : CommRingData) {n : ℕ} (A B : Matrix (Fin n) (Fin n) R.α) :
    matMul R A B = A * B := by
  funext i k; simp only [matMul, rSum_eq, rmul]; rfl

theorem rDelta_one (R : CommRingData) {n : ℕ} : (rDelta R : Fin n → Fin n → R.α) = (1 : Matrix (Fin n) (Fin n) R.α) := by
  funext i j; simp only [rDelta_eq, Matrix.one_apply]

theorem isInv_iff (R : CommRingData) {n : ℕ} (A Ai : Matrix (Fin n) (Fin n) R.α) :
    IsInvMat R A Ai ↔ (A * Ai = 1 ∧ Ai * A = 1) := by
  unfold IsInvMat; rw [matMul_eq, matMul_eq, rDelta_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

theorem iso_iff {R : CommRingData} {n : ℕ} (H1 H2 : FreeHopfAlg R n) (A Ai : Matrix (Fin n) (Fin n) R.α) :
    IsHopfIso H1 H2 A Ai ↔ IsoM (toRaw H1) (toRaw H2) A Ai := by
  unfold IsHopfIso IsoM
  rw [isInv_iff]
  simp only [rSum_eq, rmul]
  have em : (∀ i j k, ∑ p, H1.m i j p * A p k = ∑ a, ∑ b, A i a * A j b * H2.m a b k) ↔
      MM (toRaw H1).m * A = (A ⊗ₖ A) * MM (toRaw H2).m := by
    constructor
    · intro h; ext ⟨i, j⟩ k
      simp only [toRaw, Matrix.mul_apply, MM_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]
      exact h i j k
    · intro h i j k
      have := congrFun (congrFun h (i, j)) k
      simp only [toRaw, Matrix.mul_apply, MM_apply, Fintype.sum_prod_type, Matrix.kronecker_apply] at this
      exact this
  have eu : (∀ k, ∑ i, H1.u i * A i k = H2.u k) ↔ (toRaw H1).u ᵥ* A = (toRaw H2).u := by
    rw [funext_iff]; rfl
  have ec : (∀ i a b, ∑ x, ∑ y, H1.c i x y * A x a * A y b = ∑ p, A i p * H2.c p a b) ↔
      MC (toRaw H1).c * (A ⊗ₖ A) = A * MC (toRaw H2).c := by
    constructor
    · intro h; ext i ⟨a, b⟩
      simp only [toRaw, Matrix.mul_apply, MC_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]
      rw [← h i a b]; simp only [mul_assoc]
    · intro h i a b
      have := congrFun (congrFun h i) (a, b)
      simp only [toRaw, Matrix.mul_apply, MC_apply, Fintype.sum_prod_type, Matrix.kronecker_apply] at this
      rw [← this]; simp only [mul_assoc]
  have ee : (∀ i, ∑ j, A i j * H2.eps j = H1.eps i) ↔ A *ᵥ (toRaw H2).eps = (toRaw H1).eps := by
    rw [funext_iff]; rfl
  have eS : (∀ i k, ∑ p, H1.S i p * A p k = ∑ a, A i a * H2.S a k) ↔
      (toRaw H1).S * A = A * (toRaw H2).S := by
    constructor
    · intro h; ext i k; simp only [toRaw, Matrix.mul_apply]; exact h i k
    · intro h i k; have := congrFun (congrFun h i) k; simp only [toRaw, Matrix.mul_apply] at this; exact this
  rw [em, eu, ec, ee, eS, and_assoc]

def rh {R S : CommRingData} (f : RingHomData R S) : R.α →+* S.α where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem Raw.ext' {K : Type} {n : ℕ} {X Y : Raw K n} (h1 : X.m = Y.m) (h2 : X.u = Y.u) (h3 : X.c = Y.c)
    (h4 : X.eps = Y.eps) (h5 : X.S = Y.S) : X = Y := by
  cases X; cases Y; simp only [Raw.mk.injEq]; exact ⟨h1, h2, h3, h4, h5⟩

theorem bc_iff {R S : CommRingData} {n : ℕ} (f : RingHomData R S) (H : FreeHopfAlg R n)
    (HL : FreeHopfAlg S n) : OMA.S_mo_385886.IsBaseChange f H HL ↔ toRaw HL = (toRaw H).map (rh f) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine Raw.ext' (funext fun i => funext fun j => funext fun k => h1 i j k) (funext h2)
      (funext fun i => funext fun j => funext fun k => h3 i j k) (funext h4) ?_
    ext i j; exact h5 i j
  · intro h
    have h1 := congrArg Raw.m h; have h2 := congrArg Raw.u h; have h3 := congrArg Raw.c h
    have h4 := congrArg Raw.eps h; have h5 := congrArg Raw.S h
    refine ⟨fun i j k => ?_, fun i => congrFun h2 i, fun i j k => ?_, fun i => congrFun h4 i,
      fun i j => congrFun (congrFun h5 i) j⟩
    · exact congrFun (congrFun (congrFun h1 i) j) k
    · exact congrFun (congrFun (congrFun h3 i) j) k

end hopf

section galois
variable (E : GaloisExt)

def actRD (σ : E.G) : RingHomData E.L E.L :=
  ⟨E.act σ, E.act_zero σ, E.act_one_ring σ, E.act_add σ, E.act_mul_ring σ⟩
def actH (σ : E.G) : E.L.α →+* E.L.α := rh (actRD E σ)
def ioH : E.k.α →+* E.L.α := rh E.iota

theorem ioH_inj : Function.Injective (ioH E) := fun a b h => E.iota_inj a b h

theorem map_act_mul {n : ℕ} (σ τ : E.G) (A : Matrix (Fin n) (Fin n) E.L.α) :
    (A.map (actH E τ)).map (actH E σ) = A.map (actH E (E.gmul σ τ)) := by
  ext i j; exact (E.act_mul σ τ (A i j)).symm

theorem io_fixed {n : ℕ} (σ : E.G) (B : Matrix (Fin n) (Fin n) E.k.α) :
    (B.map (ioH E)).map (actH E σ) = B.map (ioH E) := by
  ext i j; exact E.act_iota σ (B i j)

theorem map1 {n : ℕ} (σ : E.G) : (1 : Matrix (Fin n) (Fin n) E.L.α).map (actH E σ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem raw_fixed {n : ℕ} {H : FreeHopfAlg E.k n} {HL : FreeHopfAlg E.L n}
    (h : OMA.S_mo_385886.IsBaseChange E.iota H HL) (σ : E.G) : (toRaw HL).map (actH E σ) = toRaw HL := by
  rw [bc_iff] at h
  rw [h]
  refine Raw.ext' ?_ ?_ ?_ ?_ ?_
  · funext i j k; exact E.act_iota σ _
  · funext i; exact E.act_iota σ _
  · funext i j k; exact E.act_iota σ _
  · funext i; exact E.act_iota σ _
  · ext i j; exact E.act_iota σ _

theorem cancel_l {K : Type} [CommRing K] {n : ℕ} {P Q : Matrix (Fin n) (Fin n) K} (h : P * Q = 1)
    (Z : Matrix (Fin n) (Fin n) K) : P * (Q * Z) = Z := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

theorem map_inv1 {n : ℕ} (σ : E.G) {P Q : Matrix (Fin n) (Fin n) E.L.α} (h : P * Q = 1) :
    P.map (actH E σ) * Q.map (actH E σ) = 1 := by
  rw [← Matrix.map_mul, h, map1]

variable {E}

def tM {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F : HopfForm E HL0) : Matrix (Fin n) (Fin n) E.L.α := F.triv.mat
def tI {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F : HopfForm E HL0) : Matrix (Fin n) (Fin n) E.L.α := F.triv.inv

theorem actMat_eq {n : ℕ} (σ : E.G) (A : Matrix (Fin n) (Fin n) E.L.α) :
    actMat E σ A = A.map (actH E σ) := rfl

theorem fc_eq {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F : HopfForm E HL0) (σ : E.G) :
    formCocycleMat E F σ = (tI F).map (actH E σ) * tM F := by
  unfold formCocycleMat; exact matMul_eq _ _ _

theorem fci_eq {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F : HopfForm E HL0) (σ : E.G) :
    formCocycleInv E F σ = tI F * (tM F).map (actH E σ) := by
  unfold formCocycleInv; exact matMul_eq _ _ _

theorem hT {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F : HopfForm E HL0) :
    IsoM (toRaw F.formL) (toRaw HL0) (tM F) (tI F) := (iso_iff _ _ _ _).1 F.triv.isIso

theorem hbc {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F : HopfForm E HL0) :
    toRaw F.formL = (toRaw F.form).map (ioH E) := (bc_iff _ _ _).1 F.isBC

theorem cocycle_of_form {n : ℕ} {HL0 : FreeHopfAlg E.L n}
    (hfix : ∀ σ, (toRaw HL0).map (actH E σ) = toRaw HL0) (F : HopfForm E HL0) :
    IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F) := by
  have h := hT F
  refine ⟨fun σ => ?_, fun σ τ => ?_⟩
  · refine (iso_iff _ _ _ _).2 ?_
    rw [fc_eq, fci_eq]
    have hσ := IsoM_map (actH E σ) h
    rw [raw_fixed E F.isBC σ, hfix σ] at hσ
    exact IsoM_comp (IsoM_symm hσ) h
  · simp only [fc_eq, matMul_eq, actMat_eq]
    rw [Matrix.map_mul, map_act_mul, Matrix.mul_assoc, cancel_l (map_inv1 E σ h.1)]

theorem wd {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F1 F2 : HopfForm E HL0) (B : HopfIso F1.form F2.form) :
    Cohomologous E HL0 (formCocycleMat E F1) (formCocycleMat E F2) := by
  have hB := (iso_iff _ _ _ _).1 B.isIso
  set Bm : Matrix (Fin n) (Fin n) E.k.α := B.mat
  set Bim : Matrix (Fin n) (Fin n) E.k.α := B.inv
  have hBL := IsoM_map (ioH E) hB
  rw [← hbc F1, ← hbc F2] at hBL
  set BL : Matrix (Fin n) (Fin n) E.L.α := Bm.map (ioH E) with hBLd
  set BLi : Matrix (Fin n) (Fin n) E.L.α := Bim.map (ioH E) with hBLid
  have h1 := hT F1
  have h2 := hT F2
  have hA := IsoM_comp (IsoM_symm h2) (IsoM_comp (IsoM_symm hBL) h1)
  refine ⟨tI F2 * (BLi * tM F1), (tI F1 * BL) * tM F2, (iso_iff _ _ _ _).2 hA, fun σ => ?_⟩
  have key : (tI F2).map (actH E σ) * tM F2 = ((tI F2 * (BLi * tM F1)).map (actH E σ) *
      ((tI F1).map (actH E σ) * tM F1)) * ((tI F1 * BL) * tM F2) := by
    rw [Matrix.map_mul, Matrix.map_mul, hBLid, io_fixed, ← hBLid]
    simp only [Matrix.mul_assoc]
    rw [cancel_l (map_inv1 E σ h1.1), cancel_l h1.1, cancel_l hBL.2.1]
  simp only [matMul_eq, fc_eq, actMat_eq]
  exact key

def retractMat {n : ℕ} (M : Matrix (Fin n) (Fin n) E.L.α) (h : ∀ σ, M.map (actH E σ) = M) :
    Matrix (Fin n) (Fin n) E.k.α :=
  fun i j => E.retract (M i j) (fun σ => congrFun (congrFun (h σ) i) j)

theorem retractMat_map {n : ℕ} (M : Matrix (Fin n) (Fin n) E.L.α) (h : ∀ σ, M.map (actH E σ) = M) :
    (retractMat M h).map (ioH E) = M := by
  ext i j; exact E.iota_retract _ _

theorem desc {n : ℕ} {HL0 : FreeHopfAlg E.L n} (F1 F2 : HopfForm E HL0)
    (h : Cohomologous E HL0 (formCocycleMat E F1) (formCocycleMat E F2)) :
    Nonempty (HopfIso F1.form F2.form) := by
  obtain ⟨A0, Ai0, hA, hc⟩ := h
  set A : Matrix (Fin n) (Fin n) E.L.α := A0
  set Ai : Matrix (Fin n) (Fin n) E.L.α := Ai0
  have hAm := (iso_iff _ _ _ _).1 hA
  have h1 := hT F1
  have h2 := hT F2
  have hBL := IsoM_comp h1 (IsoM_comp (IsoM_symm hAm) (IsoM_symm h2))
  set T1 := tM F1
  set T1i := tI F1
  set T2 := tM F2
  set T2i := tI F2
  have fixB : ∀ σ, (T1 * (Ai * T2i)).map (actH E σ) = T1 * (Ai * T2i) := by
    intro σ
    have hcσ := hc σ
    simp only [matMul_eq, fc_eq, actMat_eq] at hcσ
    have e : T2i.map (actH E σ) = A.map (actH E σ) * (T1i.map (actH E σ) * (T1 * (Ai * T2i))) := by
      calc T2i.map (actH E σ) = T2i.map (actH E σ) * T2 * T2i := by
            rw [Matrix.mul_assoc, h2.1, Matrix.mul_one]
        _ = _ := by
            rw [hcσ]; simp only [Matrix.mul_assoc]; rfl
    rw [Matrix.map_mul, Matrix.map_mul, e, cancel_l (map_inv1 E σ hAm.2.1),
      cancel_l (map_inv1 E σ h1.1)]
  have fixBi : ∀ σ, ((T2 * A) * T1i).map (actH E σ) = (T2 * A) * T1i := by
    intro σ
    have k : (T1 * (Ai * T2i)) * ((T2 * A) * T1i).map (actH E σ) = 1 := by
      rw [← fixB σ, ← Matrix.map_mul, hBL.1, map1]
    calc ((T2 * A) * T1i).map (actH E σ) = ((T2 * A) * T1i) * (T1 * (Ai * T2i)) *
          ((T2 * A) * T1i).map (actH E σ) := by rw [hBL.2.1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc _ (T1 * (Ai * T2i)), k, Matrix.mul_one]
  refine ⟨⟨retractMat _ fixB, retractMat _ fixBi, (iso_iff _ _ _ _).2 ?_⟩⟩
  apply IsoM_reflect (ioH E) (ioH_inj E)
  rw [retractMat_map, retractMat_map, ← hbc F1, ← hbc F2]
  exact hBL

end galois

section parts
variable {E : GaloisExt}

def retractRaw {n : ℕ} (X : Raw E.L.α n) (h : ∀ σ, X.map (actH E σ) = X) : Raw E.k.α n where
  m i j k := E.retract (X.m i j k)
    (fun σ => congrFun (congrFun (congrFun (congrArg Raw.m (h σ)) i) j) k)
  u i := E.retract (X.u i) (fun σ => congrFun (congrArg Raw.u (h σ)) i)
  c i j k := E.retract (X.c i j k)
    (fun σ => congrFun (congrFun (congrFun (congrArg Raw.c (h σ)) i) j) k)
  eps i := E.retract (X.eps i) (fun σ => congrFun (congrArg Raw.eps (h σ)) i)
  S i j := E.retract (X.S i j) (fun σ => congrFun (congrFun (congrArg Raw.S (h σ)) i) j)

theorem retractRaw_map {n : ℕ} (X : Raw E.L.α n) (h : ∀ σ, X.map (actH E σ) = X) :
    (retractRaw X h).map (ioH E) = X := by
  refine Raw.ext' ?_ ?_ ?_ ?_ ?_
  · funext i j k; exact E.iota_retract _ _
  · funext i; exact E.iota_retract _ _
  · funext i j k; exact E.iota_retract _ _
  · funext i; exact E.iota_retract _ _
  · ext i j; exact E.iota_retract _ _

theorem pre_e {n : ℕ} (σ : E.G) {Pm Pim : Matrix (Fin n) (Fin n) E.L.α} (h1 : Pm * Pim = 1)
    (cv : Matrix (Fin n) (Fin n) E.L.α) (hcv : cv = Pim.map (actH E σ) * Pm) :
    Pm.map (actH E σ) * cv = Pm := by
  rw [hcv, ← Matrix.mul_assoc, map_inv1 E σ h1, Matrix.one_mul]

theorem part2_core {n : ℕ} {HL0 : FreeHopfAlg E.L n}
    (hfix : ∀ σ, (toRaw HL0).map (actH E σ) = toRaw HL0) (c : Cocycle1 E HL0)
    (P Pinv : Fin n → Fin n → E.L.α) (hP : IsInvMat E.L P Pinv)
    (hcP : ∀ σ, c.val σ = matMul E.L (actMat E σ Pinv) P) :
    ∃ F : HopfForm E HL0, F.triv.mat = P ∧ F.triv.inv = Pinv ∧ formCocycleMat E F = c.val := by
  set Pm : Matrix (Fin n) (Fin n) E.L.α := P
  set Pim : Matrix (Fin n) (Fin n) E.L.α := Pinv
  have hPm := (isInv_iff _ _ _).1 hP
  have hX := transport_iso (toRaw HL0) Pm Pim hPm.1 hPm.2
  have axX := Ax_of_iso hX (Ax_toRaw HL0)
  have fixX : ∀ σ, (transport (toRaw HL0) Pm Pim).map (actH E σ) = transport (toRaw HL0) Pm Pim := by
    intro σ
    have h1 := IsoM_map (actH E σ) hX
    rw [hfix σ] at h1
    have hcσ := (iso_iff _ _ _ _).1 (c.isCocycle.1 σ)
    have h2 := IsoM_comp h1 hcσ
    have hcv := hcP σ
    simp only [matMul_eq, actMat_eq] at hcv
    rw [pre_e σ hPm.1 _ hcv] at h2
    exact IsoM_unique h2 hX
  set X := transport (toRaw HL0) Pm Pim
  have axXk : Ax (retractRaw X fixX) :=
    Ax_reflect (ioH E) (ioH_inj E) (by rw [retractRaw_map]; exact axX)
  refine ⟨HopfForm.mk (ofRaw (retractRaw X fixX) axXk) (ofRaw X axX)
    ((bc_iff _ _ _).2 (retractRaw_map X fixX).symm) ⟨Pm, Pim, (iso_iff _ _ _ _).2 hX⟩, rfl, rfl, ?_⟩
  funext σ
  exact (hcP σ).symm

theorem m3 {n : ℕ} (σ : E.G) (A C Ai : Matrix (Fin n) (Fin n) E.L.α) :
    matMul E.L (matMul E.L (actMat E σ A) C) Ai = A.map (actH E σ) * C * Ai :=
  (matMul_eq _ _ _).trans (congrArg (fun X : Matrix (Fin n) (Fin n) E.L.α => X * Ai) (matMul_eq _ _ _))

theorem cohom_symm {n : ℕ} {HL0 : FreeHopfAlg E.L n} {c1 c2 : E.G → Matrix (Fin n) (Fin n) E.L.α}
    (h : Cohomologous E HL0 c1 c2) : Cohomologous E HL0 c2 c1 := by
  obtain ⟨A0, Ai0, hA, hc⟩ := h
  set A : Matrix (Fin n) (Fin n) E.L.α := A0
  set Ai : Matrix (Fin n) (Fin n) E.L.α := Ai0
  have hAm := (iso_iff _ _ _ _).1 hA
  refine ⟨Ai, A, (iso_iff _ _ _ _).2 (IsoM_symm hAm), fun σ => ?_⟩
  have hcσ : c2 σ = A.map (actH E σ) * c1 σ * Ai := (hc σ).trans (m3 σ A (c1 σ) Ai)
  refine (?_ : c1 σ = Ai.map (actH E σ) * c2 σ * A).trans (m3 σ Ai (c2 σ) A).symm
  rw [hcσ]
  simp only [Matrix.mul_assoc]
  rw [cancel_l (map_inv1 E σ hAm.2.1), hAm.2.1, Matrix.mul_one]

theorem cohom_trans {n : ℕ} {HL0 : FreeHopfAlg E.L n} {c1 c2 c3 : E.G → Matrix (Fin n) (Fin n) E.L.α}
    (h : Cohomologous E HL0 c1 c2) (h' : Cohomologous E HL0 c2 c3) : Cohomologous E HL0 c1 c3 := by
  obtain ⟨A0, Ai0, hA, hc⟩ := h
  obtain ⟨B0, Bi0, hB, hc'⟩ := h'
  set A : Matrix (Fin n) (Fin n) E.L.α := A0
  set Ai : Matrix (Fin n) (Fin n) E.L.α := Ai0
  set B : Matrix (Fin n) (Fin n) E.L.α := B0
  set Bi : Matrix (Fin n) (Fin n) E.L.α := Bi0
  have hAm := (iso_iff _ _ _ _).1 hA
  have hBm := (iso_iff _ _ _ _).1 hB
  refine ⟨B * A, Ai * Bi, (iso_iff _ _ _ _).2 (IsoM_comp hBm hAm), fun σ => ?_⟩
  have hcσ : c2 σ = A.map (actH E σ) * c1 σ * Ai := (hc σ).trans (m3 σ A (c1 σ) Ai)
  have hcσ' : c3 σ = B.map (actH E σ) * c2 σ * Bi := (hc' σ).trans (m3 σ B (c2 σ) Bi)
  refine (?_ : c3 σ = (B * A).map (actH E σ) * c1 σ * (Ai * Bi)).trans (m3 σ _ (c1 σ) _).symm
  rw [hcσ', hcσ, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

theorem cohom_refl {n : ℕ} {HL0 : FreeHopfAlg E.L n} (c1 : E.G → Matrix (Fin n) (Fin n) E.L.α) :
    Cohomologous E HL0 c1 c1 := by
  refine ⟨(1 : Matrix (Fin n) (Fin n) E.L.α), (1 : Matrix (Fin n) (Fin n) E.L.α),
    (iso_iff _ _ _ _).2 (IsoM_refl _), fun σ => ?_⟩
  refine (?_ : c1 σ = (1 : Matrix (Fin n) (Fin n) E.L.α).map (actH E σ) * c1 σ * 1).trans
    (m3 σ _ (c1 σ) _).symm
  rw [map1, Matrix.one_mul, Matrix.mul_one]

theorem cocycle_ext {n : ℕ} {HL0 : FreeHopfAlg E.L n} (c d : Cocycle1 E HL0) (h1 : c.val = d.val)
    (h2 : c.inv = d.inv) : c = d := by
  cases c; cases d; simp only at h1 h2; subst h1; subst h2; rfl

theorem inv_unique {K : Type} [CommRing K] {n : ℕ} {M X Y : Matrix (Fin n) (Fin n) K}
    (h1 : M * X = 1) (h2 : Y * M = 1) : X = Y := by
  rw [← Matrix.one_mul X, ← h2, Matrix.mul_assoc, h1, Matrix.mul_one]

end parts

def trivForm {E : GaloisExt} {n : ℕ} (H0 : FreeHopfAlg E.k n) (HL0 : FreeHopfAlg E.L n)
    (hbc : OMA.S_mo_385886.IsBaseChange E.iota H0 HL0) : HopfForm E HL0 :=
  ⟨H0, HL0, hbc, ⟨(1 : Matrix (Fin n) (Fin n) E.L.α), (1 : Matrix (Fin n) (Fin n) E.L.α),
      (iso_iff _ _ _ _).2 (IsoM_refl _)⟩⟩

theorem ctriv_gen {E : GaloisExt} {n : ℕ} (H0 : FreeHopfAlg E.k n) (HL0 : FreeHopfAlg E.L n)
    (hbc : OMA.S_mo_385886.IsBaseChange E.iota H0 HL0) :
    formCocycleMat E (trivForm H0 HL0 hbc) = trivialCocycleMat E n := by
  have one_eq : ∀ σ, (1 : Matrix (Fin n) (Fin n) E.L.α).map (actH E σ) * 1 = 1 := by
    intro σ; rw [map1, Matrix.mul_one]
  funext σ
  exact (fc_eq _ σ).trans ((one_eq σ).trans (rDelta_one E.L).symm)

theorem part2 : ∀ (E : GaloisExt) (n : Nat) (H0 : FreeHopfAlg E.k n) (HL0 : FreeHopfAlg E.L n),
      OMA.S_mo_385886.IsBaseChange E.iota H0 HL0 ->
      ∀ (c : Cocycle1 E HL0) (P Pinv : Fin n -> Fin n -> E.L.α),
        IsInvMat E.L P Pinv ->
        (∀ σ, c.val σ = matMul E.L (actMat E σ Pinv) P) ->
        ∃ (F : HopfForm E HL0),
          F.triv.mat = P ∧ F.triv.inv = Pinv ∧ formCocycleMat E F = c.val := by
  intro E n H0 HL0 hbc c P Pinv hP hcP
  exact part2_core (raw_fixed E hbc) c P Pinv hP hcP

theorem part1 : ∀ (E : GaloisExt) (n : Nat) (H0 : FreeHopfAlg E.k n),
      ∃ (HL0 : FreeHopfAlg E.L n),
        OMA.S_mo_385886.IsBaseChange E.iota H0 HL0 ∧
        (∀ F : HopfForm E HL0,
          IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F)) ∧
        (∃ (Φ : FormClasses E HL0 -> H1 E HL0)
           (trivF : HopfForm E HL0)
           (trivC : Cocycle1 E HL0),
          trivF.form = H0 ∧
          trivC.val = trivialCocycleMat E n ∧
          (∀ (F : HopfForm E HL0)
             (hc : IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F)),
            Φ (Quot.mk _ F) = Quot.mk _ ⟨formCocycleMat E F, formCocycleInv E F, hc⟩) ∧
          Φ (Quot.mk _ trivF) = Quot.mk _ trivC ∧
          (∀ x y : FormClasses E HL0, Φ x = Φ y -> x = y) ∧
          (∀ F : HopfForm E HL0,
            Nonempty (HopfIso F.form H0) ↔
            Cohomologous E HL0 (formCocycleMat E F) (trivialCocycleMat E n)) ∧
          (HasGLDescent E n -> ∀ z : H1 E HL0, ∃ x : FormClasses E HL0, Φ x = z)) := by
  intro E n H0
  let HL0 : FreeHopfAlg E.L n := ofRaw ((toRaw H0).map (ioH E)) (Ax_map _ (Ax_toRaw H0))
  have hbc0 : OMA.S_mo_385886.IsBaseChange E.iota H0 HL0 := (bc_iff _ _ _).2 rfl
  have hfix := raw_fixed E hbc0
  refine ⟨HL0, hbc0, cocycle_of_form hfix, ?_⟩
  let Φ : FormClasses E HL0 → H1 E HL0 :=
    Quot.lift (fun F => Quot.mk _ ⟨formCocycleMat E F, formCocycleInv E F, cocycle_of_form hfix F⟩)
      (fun F1 F2 hF => Quot.sound (by obtain ⟨B⟩ := hF; exact wd F1 F2 B))
  let trivF : HopfForm E HL0 :=
    ⟨H0, HL0, hbc0, ⟨(1 : Matrix (Fin n) (Fin n) E.L.α), (1 : Matrix (Fin n) (Fin n) E.L.α),
      (iso_iff _ _ _ _).2 (IsoM_refl _)⟩⟩
  have one_eq : ∀ σ, (1 : Matrix (Fin n) (Fin n) E.L.α).map (actH E σ) * 1 = 1 := by
    intro σ; rw [map1, Matrix.mul_one]
  have ctriv : formCocycleMat E trivF = trivialCocycleMat E n := by
    funext σ
    exact (fc_eq trivF σ).trans ((one_eq σ).trans (rDelta_one E.L).symm)
  have cinv_triv : formCocycleInv E trivF = trivialCocycleMat E n := by
    funext σ
    refine (fci_eq trivF σ).trans ?_
    refine Eq.trans ?_ (rDelta_one E.L).symm
    show (1 : Matrix (Fin n) (Fin n) E.L.α) * (1 : Matrix (Fin n) (Fin n) E.L.α).map (actH E σ) = 1
    rw [map1, Matrix.mul_one]
  have hcT : IsCocycle1 E HL0 (trivialCocycleMat E n) (trivialCocycleMat E n) := by
    have := cocycle_of_form hfix trivF
    rw [ctriv, cinv_triv] at this; exact this
  let trivC : Cocycle1 E HL0 := ⟨trivialCocycleMat E n, trivialCocycleMat E n, hcT⟩
  refine ⟨Φ, trivF, trivC, rfl, rfl, fun F hc => rfl, ?_, ?_, ?_, ?_⟩
  · show Quot.mk _ _ = Quot.mk _ trivC
    congr 1
    exact cocycle_ext _ _ ctriv cinv_triv
  · intro x y
    induction x using Quot.ind with
    | mk F1 =>
    induction y using Quot.ind with
    | mk F2 =>
    intro hxy
    have hE := Quot.eqvGen_exact hxy
    have hc : Cohomologous E HL0 (formCocycleMat E F1) (formCocycleMat E F2) := by
      have key : ∀ a b : Cocycle1 E HL0, Relation.EqvGen CocycleCohom a b →
          Cohomologous E HL0 a.val b.val := by
        intro a b hab
        induction hab with
        | rel a b h => exact h
        | refl a => exact cohom_refl (c1 := a.val)
        | symm a b _ ih => exact cohom_symm (c1 := a.val) (c2 := b.val) ih
        | trans a b c _ _ ih1 ih2 => exact cohom_trans (c1 := a.val) (c2 := b.val) (c3 := c.val) ih1 ih2
      exact key _ _ hE
    obtain ⟨B⟩ := desc F1 F2 hc
    exact Quot.sound ⟨B⟩
  · intro F
    constructor
    · rintro ⟨B⟩
      have := wd F trivF B
      rwa [ctriv] at this
    · intro h
      rw [← ctriv] at h
      exact desc F trivF h
  · intro hGL z
    induction z using Quot.ind with
    | mk c =>
    obtain ⟨P, Pi, hP, hcP⟩ := hGL c.val c.inv (fun σ => (c.isCocycle.1 σ).1) c.isCocycle.2
    obtain ⟨F, -, -, hF⟩ := part2_core hfix c P Pi hP hcP
    refine ⟨Quot.mk _ F, ?_⟩
    show Quot.mk _ _ = Quot.mk _ c
    congr 1
    apply cocycle_ext _ _ hF
    funext σ
    have hF1 := (isInv_iff _ _ _).1 ((cocycle_of_form hfix F).1 σ).1
    have hc1 := (isInv_iff _ _ _).1 (c.isCocycle.1 σ).1
    have e : formCocycleMat E F σ = c.val σ := congrFun hF σ
    rw [e] at hF1
    exact inv_unique hF1.1 hc1.2

abbrev kF : CommRingData where
  α := ZMod 3
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add
  right_distrib := add_mul

def H0k : FreeHopfAlg kF 3 where
  m i j k := if i + j = k then 1 else 0
  u i := if i = 0 then 1 else 0
  c i a b := if a = i ∧ b = i then 1 else 0
  eps _ := 1
  S i k := if k = -i then 1 else 0
  assoc := by decide
  left_unit := by decide
  right_unit := by decide
  coassoc := by decide
  left_counit := by decide
  right_counit := by decide
  bialg_mul := by decide
  bialg_unit := by decide
  bialg_eps_mul := by decide
  bialg_eps_unit := by decide
  antipode_left := by decide
  antipode_right := by decide

def Hk : FreeHopfAlg kF 3 where
  m := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![2, 1, 0], ![0, 0, 2]],
    ![![0, 0, 1], ![0, 0, 2], ![2, 2, 0]]]
  u := ![1, 0, 0]
  c := ![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 2, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 2], ![0, 2, 0]]]
  eps := ![1, 2, 0]
  S := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]]
  assoc := by decide
  left_unit := by decide
  right_unit := by decide
  coassoc := by decide
  left_counit := by decide
  right_counit := by decide
  bialg_mul := by decide
  bialg_unit := by decide
  bialg_eps_mul := by decide
  bialg_eps_unit := by decide
  antipode_left := by decide
  antipode_right := by decide

def f9mul (x y : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

abbrev LF : CommRingData where
  α := ZMod 3 × ZMod 3
  zero := (0, 0)
  one := (1, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  mul := f9mul
  add_assoc a b c := by simp only [Prod.mk.injEq]; constructor <;> ring
  zero_add a := by simp
  add_zero a := by simp
  add_comm a b := by simp only [Prod.mk.injEq]; constructor <;> ring
  add_left_neg a := by simp
  mul_assoc a b c := by simp only [f9mul, Prod.mk.injEq]; constructor <;> ring
  one_mul a := by simp [f9mul]
  mul_one a := by simp [f9mul]
  mul_comm a b := by simp only [f9mul, Prod.mk.injEq]; constructor <;> ring
  left_distrib a b c := by simp only [f9mul, Prod.mk.injEq]; constructor <;> ring
  right_distrib a b c := by simp only [f9mul, Prod.mk.injEq]; constructor <;> ring

def frob (s : ZMod 2) (x : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := if s = 0 then x else (x.1, -x.2)

theorem fix_snd (x : ZMod 3 × ZMod 3) (h : frob 1 x = x) : (x.1, (0 : ZMod 3)) = x := by
  revert h; revert x; decide

abbrev EF : GaloisExt where
  k := kF
  L := LF
  G := ZMod 2
  gone := 0
  gmul := (· + ·)
  ginv := (- ·)
  gmul_assoc := add_assoc
  gone_mul := zero_add
  gmul_one := add_zero
  gmul_left_inv := neg_add_cancel
  gmul_right_inv := add_neg_cancel
  iota := ⟨fun a => (a, 0), rfl, rfl, fun a b => by simp, fun a b => by simp [f9mul]⟩
  iota_inj a b h := by simpa using h
  act := frob
  act_one x := by simp [frob]
  act_mul := by decide
  act_zero := by decide
  act_one_ring := by decide
  act_add := by decide
  act_mul_ring := by decide
  act_iota := by decide
  retract x _ := x.1
  iota_retract x h := fix_snd x (h 1)

def HL0x : FreeHopfAlg LF 3 where
  m i j k := (H0k.m i j k, 0)
  u i := (H0k.u i, 0)
  c i a b := (H0k.c i a b, 0)
  eps i := (H0k.eps i, 0)
  S i k := (H0k.S i k, 0)
  assoc := by decide
  left_unit := by decide
  right_unit := by decide
  coassoc := by decide
  left_counit := by decide
  right_counit := by decide
  bialg_mul := by decide
  bialg_unit := by decide
  bialg_eps_mul := by decide
  bialg_eps_unit := by decide
  antipode_left := by decide
  antipode_right := by decide

def HLkx : FreeHopfAlg LF 3 where
  m i j k := (Hk.m i j k, 0)
  u i := (Hk.u i, 0)
  c i a b := (Hk.c i a b, 0)
  eps i := (Hk.eps i, 0)
  S i k := (Hk.S i k, 0)
  assoc := by decide
  left_unit := by decide
  right_unit := by decide
  coassoc := by decide
  left_counit := by decide
  right_counit := by decide
  bialg_mul := by decide
  bialg_unit := by decide
  bialg_eps_mul := by decide
  bialg_eps_unit := by decide
  antipode_left := by decide
  antipode_right := by decide

def P3m : Fin 3 → Fin 3 → ZMod 3 × ZMod 3 :=
  ![![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (1, 0)], ![(0, 0), (0, 1), (0, 2)]]
def P3i : Fin 3 → Fin 3 → ZMod 3 × ZMod 3 :=
  ![![(1, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 1)], ![(0, 0), (2, 0), (0, 2)]]

theorem trivIso : IsHopfIso HLkx HL0x P3m P3i := by
  unfold IsHopfIso IsInvMat
  decide

theorem aux : ∀ a b : ZMod 3, 2 * a * a + b * b = a → 2 * a * b + 2 * b * a = b → b = 0 := by
  decide

theorem noniso (B : HopfIso Hk H0k) : False := by
  obtain ⟨A, Ai, hI, -, -, hc, -, -⟩ := B
  have hrow : ∀ p, A 2 p = 0 := by
    intro p
    have h1 := hc 1 p p
    have h2 := hc 2 p p
    simp [rSum, Hk, H0k] at h1 h2
    have e1 : ∀ i, ((if p = 0 then A i 0 else 0) + (if p = 1 then A i 1 else 0)) +
        (if p = 2 then A i 2 else 0) = A i p := by
      intro i; fin_cases p <;> simp
    rw [e1] at h1 h2
    exact aux _ _ h1 h2
  have := congrFun (congrFun hI.1 2) 2
  simp [rSum, matMul, rDelta, hrow] at this


theorem bc0 : OMA.S_mo_385886.IsBaseChange EF.iota H0k HL0x :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem bck : OMA.S_mo_385886.IsBaseChange EF.iota Hk HLkx :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def F3 : HopfForm EF HL0x := ⟨Hk, HLkx, bck, ⟨P3m, P3i, trivIso⟩⟩
def T3 : HopfForm EF HL0x := trivForm (E := EF) H0k HL0x bc0

theorem noncohom3 (h : Cohomologous EF HL0x (formCocycleMat EF F3) (trivialCocycleMat EF 3)) : False := by
  have h' : Cohomologous EF HL0x (formCocycleMat EF F3) (formCocycleMat EF T3) := by
    unfold T3; rw [ctriv_gen]; exact h
  have hB : Nonempty (HopfIso F3.form T3.form) := desc F3 T3 h'
  obtain ⟨B⟩ := hB
  exact noniso B

theorem part3 : ∃ (E : GaloisExt) (H0 : FreeHopfAlg E.k 3) (HL0 : FreeHopfAlg E.L 3)
       (F : HopfForm E HL0) (c : Cocycle1 E HL0),
      E.k.one ≠ E.k.zero ∧
      (∃ x : E.L.α, ∀ a : E.k.α, E.iota.toFun a ≠ x) ∧
      (∃ σ : E.G, ∃ x : E.L.α, E.act σ x ≠ x) ∧
      OMA.S_mo_385886.IsBaseChange E.iota H0 HL0 ∧
      formCocycleMat E F = c.val ∧
      (HopfIso F.form H0 -> False) ∧
      ¬ Cohomologous E HL0 c.val (trivialCocycleMat E 3) := by
  have hfix := raw_fixed EF bc0
  refine ⟨EF, H0k, HL0x, F3, ⟨formCocycleMat EF F3, formCocycleInv EF F3, cocycle_of_form hfix F3⟩,
    by decide, ⟨(0, 1), fun a h => ?_⟩, ⟨1, (0, 1), by decide⟩, bc0, rfl, noniso, noncohom3⟩
  have := congrArg Prod.snd h
  simp at this

end OMA.X385886

theorem OMA.solution : type_of% @OMA.S_mo_385886.main :=
  ⟨OMA.X385886.part1, OMA.X385886.part2, OMA.X385886.part3⟩

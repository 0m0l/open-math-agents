import OMAStatements.S_mo_260427

/-!
# Complete First-Principles Proof for MO 260427
*Representation type of certain tensor product algebras*

Imports only `OMAStatements.S_mo_260427` (single leaf import `Mathlib.Algebra.Field.Defs`).
-/

namespace OMA.P_mo_260427

open OMA.S_mo_260427

private lemma field_one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := by
  rcases Nontrivial.exists_pair_ne (α := K) with ⟨x, y, hxy⟩
  intro h
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private lemma field_zero_ne_one {K : Type} [Field K] : (0 : K) ≠ 1 :=
  Ne.symm field_one_ne_zero

private lemma field_inv_mul_cancel {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, Field.mul_inv_cancel a ha]

private lemma sub_eq_neg_add_aux {K : Type} [AddCommGroup K] (a b : K) : a - b = -b + a := by
  rw [sub_eq_add_neg, add_comm]

private lemma sub_eq_zero_aux {K : Type} [AddCommGroup K] {a b : K} (h : a - b = 0) : a = b := by
  calc a = a - b + b := (sub_add_cancel a b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

/-! ## Section 1: Elementary `finSum`, Field, and Matrix Algebra -/

private lemma finSum_congr {K : Type} [Zero K] [Add K] {n : ℕ} {f g : Fin n → K}
    (h : ∀ i : Fin n, f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private lemma finSum_zero {K : Type} [AddCommMonoid K] :
    ∀ n : ℕ, finSum n (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by dsimp only [finSum]; rw [finSum_zero n, add_zero]

private lemma finSum_eq_zero {K : Type} [AddCommMonoid K] {n : ℕ} {f : Fin n → K}
    (h : ∀ i : Fin n, f i = 0) : finSum n f = 0 := by
  rw [finSum_congr h, finSum_zero]

private lemma finSum_add {K : Type} [AddCommMonoid K] :
    ∀ (n : ℕ) (f g : Fin n → K),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => (add_zero (0 : K)).symm
  | n + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add n, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum n _) (f ⟨n, Nat.lt_succ_self n⟩), add_assoc]

private lemma neg_zero_aux {K : Type} [AddCommGroup K] : -(0 : K) = 0 := by
  have h : (0 : K) + -(0 : K) = 0 + 0 := by rw [add_neg_cancel, add_zero]
  exact add_left_cancel h

private lemma neg_add_aux {K : Type} [AddCommGroup K] (a b : K) : -(a + b) = -a + -b := by
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
    rw [add_neg_cancel, add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a),
        add_neg_cancel, add_zero, add_neg_cancel]
  exact add_left_cancel h

private lemma finSum_neg {K : Type} [AddCommGroup K] :
    ∀ (n : ℕ) (f : Fin n → K),
      finSum n (fun i => -f i) = -(finSum n f)
  | 0, _ => neg_zero_aux.symm
  | n + 1, f => by
    dsimp only [finSum]
    rw [finSum_neg n, neg_add_aux]

private lemma finSum_mul_left {K : Type} [Semiring K] (c : K) :
    ∀ (n : ℕ) (f : Fin n → K),
      finSum n (fun i => c * f i) = c * finSum n f
  | 0, _ => (mul_zero c).symm
  | n + 1, f => by
    dsimp only [finSum]
    rw [finSum_mul_left c n, mul_add]

private lemma finSum_mul_right {K : Type} [Semiring K] (c : K) :
    ∀ (n : ℕ) (f : Fin n → K),
      finSum n (fun i => f i * c) = finSum n f * c
  | 0, _ => (zero_mul c).symm
  | n + 1, f => by
    dsimp only [finSum]
    rw [finSum_mul_right c n, add_mul]

private lemma finSum_comm {K : Type} [AddCommMonoid K] :
    ∀ (m n : ℕ) (f : Fin m → Fin n → K),
      finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => (finSum_zero n).symm
  | m + 1, n, f => by
    dsimp only [finSum]
    rw [finSum_comm m n, ← finSum_add]

private lemma finSum_ite_eq {K : Type} [AddCommMonoid K] :
    ∀ (n : ℕ) (j : Fin n) (f : Fin n → K),
      finSum n (fun i => if i = j then f i else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    dsimp only [finSum]
    by_cases hj : j.val = n
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hjeq
      rw [if_pos rfl]
      have h0 : finSum n (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
        apply finSum_eq_zero
        intro i
        rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
      rw [h0, zero_add]
    · have hlt : j.val < n := by omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j :=
        fun h => hj (congrArg Fin.val h).symm
      rw [if_neg hne, add_zero]
      have hcongr : finSum n (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) =
          finSum n (fun i : Fin n =>
          if i = ⟨j.val, hlt⟩ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = j.val
        · rw [if_pos (Fin.ext hi), if_pos (Fin.ext hi)]
        · rw [if_neg (fun h => hi (congrArg Fin.val h)),
              if_neg (fun h => hi (congrArg Fin.val h))]
      rw [hcongr, finSum_ite_eq n ⟨j.val, hlt⟩]

private lemma finSum_ite_eq' {R : Type} [AddCommMonoid R] (n : ℕ) (k : Fin n) (f : Fin n → R) :
    finSum n (fun i => if k = i then f i else 0) = f k := by
  have h : (fun i : Fin n => if k = i then f i else 0) = fun i => if i = k then f i else 0 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · have hk : k ≠ i := fun h => hi h.symm
      rw [if_neg hk, if_neg hi]
  rw [h, finSum_ite_eq]

private lemma finSum_split {K : Type} [AddCommMonoid K] (m : ℕ) :
    ∀ (n : ℕ) (f : Fin (m + n) → K),
      finSum (m + n) f =
      finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      finSum n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)
  | 0, f => by
    dsimp only [finSum]
    rw [add_zero]
    exact finSum_congr (fun i => rfl)
  | n + 1, f => by
    have h1 : finSum (m + (n + 1)) f =
        finSum (m + n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨m + n, Nat.lt_succ_self (m + n)⟩ := rfl
    rw [h1, finSum_split m n, add_assoc]
    rfl

private lemma finSum_succ_head {K : Type} [AddCommMonoid K] :
    ∀ (n : ℕ) (f : Fin (n + 1) → K),
      finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ +
        finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    dsimp only [finSum]
    rw [zero_add, add_zero]
  | n + 1, f => by
    change finSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
      f ⟨0, Nat.zero_lt_succ (n + 1)⟩ +
        (finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩) +
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [finSum_succ_head n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), add_assoc]

private lemma finSum_nat_eq_zero_iff :
    ∀ (n : ℕ) (f : Fin n → ℕ),
      finSum n f = 0 ↔ ∀ i : Fin n, f i = 0
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
    dsimp only [finSum]
    constructor
    · intro h i
      have h1 : finSum n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      have h2 : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
      by_cases hi : i.val = n
      · exact (Fin.ext hi : i = ⟨n, Nat.lt_succ_self n⟩) ▸ h2
      · exact (finSum_nat_eq_zero_iff n _).1 h1 ⟨i.val, by omega⟩
    · intro h
      have h1 := (finSum_nat_eq_zero_iff n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).2
        (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have h2 := h ⟨n, Nat.lt_succ_self n⟩
      omega

private lemma matMul_assoc {K : Type} [Semiring K] {m k l n : ℕ}
    (A : Fin m → Fin k → K) (B : Fin k → Fin l → K) (C : Fin l → Fin n → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  calc finSum l (fun t => finSum k (fun s => A i s * B s t) * C t j)
      = finSum l (fun t => finSum k (fun s => (A i s * B s t) * C t j)) := by
        apply finSum_congr; intro t; rw [← finSum_mul_right]
    _ = finSum k (fun s => finSum l (fun t => (A i s * B s t) * C t j)) := finSum_comm l k _
    _ = finSum k (fun s => finSum l (fun t => A i s * (B s t * C t j))) := by
        apply finSum_congr; intro s; apply finSum_congr; intro t; exact mul_assoc _ _ _
    _ = finSum k (fun s => A i s * finSum l (fun t => B s t * C t j)) := by
        apply finSum_congr; intro s; exact finSum_mul_left _ l _

private lemma matMul_id_left {K : Type} [Semiring K] {m n : ℕ}
    (A : Fin m → Fin n → K) : matMul (matId m) A = A := by
  funext i j
  dsimp only [matMul, matId]
  have h : finSum m (fun t => (if i = t then (1 : K) else 0) * A t j) =
      finSum m (fun t => if i = t then A t j else 0) := by
    apply finSum_congr; intro t
    split
    · exact one_mul _
    · exact zero_mul _
  rw [h, finSum_ite_eq']

private lemma matMul_id_right {K : Type} [Semiring K] {m n : ℕ}
    (A : Fin m → Fin n → K) : matMul A (matId n) = A := by
  funext i j
  dsimp only [matMul, matId]
  have h : finSum n (fun t => A i t * (if t = j then (1 : K) else 0)) =
      finSum n (fun t => if t = j then A i t else 0) := by
    apply finSum_congr; intro t
    split
    · exact mul_one _
    · exact mul_zero _
  rw [h, finSum_ite_eq]

private lemma matMul_zero_left {K : Type} [Semiring K] {m k n : ℕ}
    (B : Fin k → Fin n → K) : matMul (matZero m k) B = matZero m n := by
  funext i j
  dsimp only [matMul, matZero]
  apply finSum_eq_zero; intro t; exact zero_mul _

private lemma matMul_zero_right {K : Type} [Semiring K] {m k n : ℕ}
    (A : Fin m → Fin k → K) : matMul A (matZero k n) = matZero m n := by
  funext i j
  dsimp only [matMul, matZero]
  apply finSum_eq_zero; intro t; exact mul_zero _

private lemma matVec_matMul {K : Type} [Semiring K] {m k n : ℕ}
    (A : Fin m → Fin k → K) (B : Fin k → Fin n → K) (v : Fin n → K) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  dsimp only [matVec, matMul]
  calc finSum n (fun j => finSum k (fun t => A i t * B t j) * v j)
      = finSum n (fun j => finSum k (fun t => (A i t * B t j) * v j)) := by
        apply finSum_congr; intro j; rw [← finSum_mul_right]
    _ = finSum k (fun t => finSum n (fun j => (A i t * B t j) * v j)) := finSum_comm n k _
    _ = finSum k (fun t => finSum n (fun j => A i t * (B t j * v j))) := by
        apply finSum_congr; intro t; apply finSum_congr; intro j; exact mul_assoc _ _ _
    _ = finSum k (fun t => A i t * finSum n (fun j => B t j * v j)) := by
        apply finSum_congr; intro t; exact finSum_mul_left _ n _

private lemma matVec_id {K : Type} [Semiring K] {n : ℕ} (v : Fin n → K) :
    matVec (matId n) v = v := by
  funext i
  dsimp only [matVec, matId]
  have h : finSum n (fun j => (if i = j then (1 : K) else 0) * v j) =
      finSum n (fun j => if i = j then v j else 0) := by
    apply finSum_congr; intro j; split
    · exact one_mul _
    · exact zero_mul _
  rw [h, finSum_ite_eq']

private lemma matVec_zero {K : Type} [Semiring K] {m n : ℕ} (v : Fin n → K) :
    matVec (matZero m n) v = fun _ => 0 := by
  funext i
  dsimp only [matVec, matZero]
  apply finSum_eq_zero; intro j; exact zero_mul _

private lemma matVec_apply_zero {K : Type} [Semiring K] {m n : ℕ}
    (A : Fin m → Fin n → K) : matVec A (fun _ => 0) = fun _ => 0 := by
  funext i
  dsimp only [matVec]
  apply finSum_eq_zero; intro j; exact mul_zero _

private lemma matVec_add {K : Type} [Semiring K] {m n : ℕ}
    (A : Fin m → Fin n → K) (u v : Fin n → K) :
    matVec A (fun i => u i + v i) = fun i => matVec A u i + matVec A v i := by
  funext i
  dsimp only [matVec]
  rw [← finSum_add]
  apply finSum_congr; intro j; exact mul_add _ _ _

private lemma matVec_smul {K : Type} [CommSemiring K] {m n : ℕ}
    (A : Fin m → Fin n → K) (c : K) (v : Fin n → K) :
    matVec A (fun i => c * v i) = fun i => c * matVec A v i := by
  funext i
  dsimp only [matVec]
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [← mul_assoc, mul_comm (A i j) c, mul_assoc]

private def stdBasis {K : Type} [Zero K] [One K] (n : ℕ) (j : Fin n) : Fin n → K :=
  fun i => if i = j then 1 else 0

private lemma matBlockDiag_mul {K : Type} [Semiring K] {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A₁ : Fin m₁ → Fin k₁ → K) (B₁ : Fin k₁ → Fin n₁ → K)
    (A₂ : Fin m₂ → Fin k₂ → K) (B₂ : Fin k₂ → Fin n₂ → K) :
    matMul (matBlockDiag A₁ A₂) (matBlockDiag B₁ B₂) =
      matBlockDiag (matMul A₁ B₁) (matMul A₂ B₂) := by
  funext i j
  dsimp only [matMul]
  rw [finSum_split k₁ k₂]
  dsimp only [matBlockDiag]
  by_cases hi : i.val < m₁
  · by_cases hj : j.val < n₁
    · rw [dif_pos hi, dif_pos hj]
      have h1 : finSum k₁ (fun t : Fin k₁ =>
          (if hi' : i.val < m₁ then
            if ht : t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨t.val, ht⟩ else 0
          else if ht : t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨t.val - k₁, by omega⟩) *
          (if ht : t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) =
          finSum k₁ (fun t : Fin k₁ => A₁ ⟨i.val, hi⟩ t * B₁ t ⟨j.val, hj⟩) := by
        apply finSum_congr; intro t
        rw [dif_pos hi, dif_pos t.isLt, dif_pos t.isLt, dif_pos hj]
      have h2 : finSum k₂ (fun t : Fin k₂ =>
          (if hi' : i.val < m₁ then
            if ht : k₁ + t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨k₁ + t.val, ht⟩ else 0
          else if ht : k₁ + t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨k₁ + t.val - k₁, by omega⟩) *
          (if ht : k₁ + t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨k₁ + t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨k₁ + t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) = 0 := by
        apply finSum_eq_zero; intro t
        rw [dif_pos hi, dif_neg (by omega), zero_mul]
      rw [h1, h2, add_zero]; rfl
    · rw [dif_pos hi, dif_neg hj]
      have h1 : finSum k₁ (fun t : Fin k₁ =>
          (if hi' : i.val < m₁ then
            if ht : t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨t.val, ht⟩ else 0
          else if ht : t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨t.val - k₁, by omega⟩) *
          (if ht : t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) = 0 := by
        apply finSum_eq_zero; intro t
        rw [dif_pos hi, dif_pos t.isLt, dif_pos t.isLt, dif_neg hj, mul_zero]
      have h2 : finSum k₂ (fun t : Fin k₂ =>
          (if hi' : i.val < m₁ then
            if ht : k₁ + t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨k₁ + t.val, ht⟩ else 0
          else if ht : k₁ + t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨k₁ + t.val - k₁, by omega⟩) *
          (if ht : k₁ + t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨k₁ + t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨k₁ + t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) = 0 := by
        apply finSum_eq_zero; intro t
        rw [dif_pos hi, dif_neg (by omega), zero_mul]
      rw [h1, h2, add_zero]
  · by_cases hj : j.val < n₁
    · rw [dif_neg hi, dif_pos hj]
      have h1 : finSum k₁ (fun t : Fin k₁ =>
          (if hi' : i.val < m₁ then
            if ht : t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨t.val, ht⟩ else 0
          else if ht : t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨t.val - k₁, by omega⟩) *
          (if ht : t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) = 0 := by
        apply finSum_eq_zero; intro t
        rw [dif_neg hi, dif_pos t.isLt, zero_mul]
      have h2 : finSum k₂ (fun t : Fin k₂ =>
          (if hi' : i.val < m₁ then
            if ht : k₁ + t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨k₁ + t.val, ht⟩ else 0
          else if ht : k₁ + t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨k₁ + t.val - k₁, by omega⟩) *
          (if ht : k₁ + t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨k₁ + t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨k₁ + t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) = 0 := by
        apply finSum_eq_zero; intro t
        rw [dif_neg hi, dif_neg (by omega), dif_neg (by omega), dif_pos hj, mul_zero]
      rw [h1, h2, add_zero]
    · rw [dif_neg hi, dif_neg hj]
      have h1 : finSum k₁ (fun t : Fin k₁ =>
          (if hi' : i.val < m₁ then
            if ht : t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨t.val, ht⟩ else 0
          else if ht : t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨t.val - k₁, by omega⟩) *
          (if ht : t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) = 0 := by
        apply finSum_eq_zero; intro t
        rw [dif_neg hi, dif_pos t.isLt, zero_mul]
      have h2 : finSum k₂ (fun t : Fin k₂ =>
          (if hi' : i.val < m₁ then
            if ht : k₁ + t.val < k₁ then A₁ ⟨i.val, hi'⟩ ⟨k₁ + t.val, ht⟩ else 0
          else if ht : k₁ + t.val < k₁ then 0 else A₂ ⟨i.val - m₁, by omega⟩ ⟨k₁ + t.val - k₁, by omega⟩) *
          (if ht : k₁ + t.val < k₁ then
            if hj' : j.val < n₁ then B₁ ⟨k₁ + t.val, ht⟩ ⟨j.val, hj'⟩ else 0
          else if hj' : j.val < n₁ then 0 else B₂ ⟨k₁ + t.val - k₁, by omega⟩ ⟨j.val - n₁, by omega⟩)) =
          finSum k₂ (fun t : Fin k₂ => A₂ ⟨i.val - m₁, by omega⟩ t * B₂ t ⟨j.val - n₁, by omega⟩) := by
        apply finSum_congr; intro t
        rw [dif_neg hi, dif_neg (by omega), dif_neg (by omega), dif_neg hj]
        have hsub : (⟨k₁ + t.val - k₁, by omega⟩ : Fin k₂) = t := Fin.ext (by dsimp only; omega)
        rw [hsub]
      rw [h1, h2, zero_add]; rfl

private lemma matBlockDiag_id {K : Type} [Zero K] [One K] (m₁ m₂ : ℕ) :
    matBlockDiag (matId (K := K) m₁) (matId (K := K) m₂) = matId (m₁ + m₂) := by
  funext i j
  dsimp only [matBlockDiag, matId]
  by_cases hi : i.val < m₁
  · by_cases hj : j.val < m₁
    · rw [dif_pos hi, dif_pos hj]
      by_cases heq : i.val = j.val
      · have h1 : (⟨i.val, hi⟩ : Fin m₁) = ⟨j.val, hj⟩ := Fin.ext heq
        have h2 : i = j := Fin.ext heq
        rw [if_pos h1, if_pos h2]
      · have h1 : (⟨i.val, hi⟩ : Fin m₁) ≠ ⟨j.val, hj⟩ := fun h => heq (congrArg (fun x : Fin m₁ => x.val) h)
        have h2 : i ≠ j := fun h => heq (congrArg Fin.val h)
        rw [if_neg h1, if_neg h2]
    · rw [dif_pos hi, dif_neg hj, if_neg (fun h => hj (by rw [← h]; exact hi))]
  · by_cases hj : j.val < m₁
    · rw [dif_neg hi, dif_pos hj, if_neg (fun h => hi (by rw [h]; exact hj))]
    · rw [dif_neg hi, dif_neg hj]
      by_cases heq : i.val = j.val
      · rw [if_pos (Fin.ext (by dsimp only; omega)), if_pos (Fin.ext heq)]
      · rw [if_neg (fun h => heq (by have := congrArg Fin.val h; dsimp only at this; omega)),
            if_neg (fun h => heq (congrArg Fin.val h))]

private lemma matBlockDiag_zero {K : Type} [Zero K] (m₁ n₁ m₂ n₂ : ℕ) :
    matBlockDiag (matZero (K := K) m₁ n₁) (matZero (K := K) m₂ n₂) =
      matZero (m₁ + m₂) (n₁ + n₂) := by
  funext i j
  dsimp only [matBlockDiag, matZero]
  split <;> split <;> rfl

private lemma matBlockDiag_pow {K : Type} [Semiring K] {m₁ m₂ : ℕ}
    (A₁ : Fin m₁ → Fin m₁ → K) (A₂ : Fin m₂ → Fin m₂ → K) :
    ∀ k : ℕ, matPow (matBlockDiag A₁ A₂) k = matBlockDiag (matPow A₁ k) (matPow A₂ k)
  | 0 => (matBlockDiag_id m₁ m₂).symm
  | k + 1 => by
    dsimp only [matPow]
    rw [matBlockDiag_pow A₁ A₂ k, matBlockDiag_mul]

private lemma pathComp_blockDiag {K : Type} [Semiring K] {n : ℕ}
    {d₁ d₂ : Fin n → ℕ}
    (F₁ : (i : ℕ) → (h : i + 1 < n) → Fin (d₁ ⟨i + 1, h⟩) → Fin (d₁ ⟨i, Nat.lt_of_succ_lt h⟩) → K)
    (F₂ : (i : ℕ) → (h : i + 1 < n) → Fin (d₂ ⟨i + 1, h⟩) → Fin (d₂ ⟨i, Nat.lt_of_succ_lt h⟩) → K) :
    ∀ (i len : ℕ) (hEnd : i + len < n),
      pathComp (dim := fun t => d₁ t + d₂ t) (fun t ht => matBlockDiag (F₁ t ht) (F₂ t ht)) i len hEnd =
        matBlockDiag (pathComp F₁ i len hEnd) (pathComp F₂ i len hEnd)
  | i, 0, hEnd => (matBlockDiag_id _ _).symm
  | i, len + 1, hEnd => by
    dsimp only [pathComp]
    rw [pathComp_blockDiag F₁ F₂ i len (by omega), matBlockDiag_mul]

/-! ### Representation Morphism & Direct Sum Basics -/

private def repHomId {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M : Rep K c r) : RepHom M M where
  map i := matId (M.dim i)
  commX i := by rw [matMul_id_left, matMul_id_right]
  commF i h := by rw [matMul_id_left, matMul_id_right]

private def repHomComp {K : Type} [Field K] {c : List ℕ} {r : ℕ} {M N P : Rep K c r}
    (g : RepHom N P) (f : RepHom M N) : RepHom M P where
  map i := matMul (g.map i) (f.map i)
  commX i := by rw [matMul_assoc, f.commX i, ← matMul_assoc, g.commX i, matMul_assoc]
  commF i h := by rw [matMul_assoc, f.commF i h, ← matMul_assoc, g.commF i h, matMul_assoc]

private def repIsoRefl {K : Type} [Field K] {c : List ℕ} {r : ℕ} (M : Rep K c r) : RepIso M M where
  toHom := repHomId M
  invHom := repHomId M
  left_inv _ := matMul_id_left _
  right_inv _ := matMul_id_left _

private def repIsoSymm {K : Type} [Field K] {c : List ℕ} {r : ℕ} {M N : Rep K c r}
    (e : RepIso M N) : RepIso N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def repIsoTrans {K : Type} [Field K] {c : List ℕ} {r : ℕ} {M N P : Rep K c r}
    (e₁ : RepIso M N) (e₂ : RepIso N P) : RepIso M P where
  toHom := repHomComp e₂.toHom e₁.toHom
  invHom := repHomComp e₁.invHom e₂.invHom
  left_inv i := by
    dsimp only [repHomComp]
    rw [matMul_assoc, ← matMul_assoc (e₂.invHom.map i), e₂.left_inv i, matMul_id_left, e₁.left_inv i]
  right_inv i := by
    dsimp only [repHomComp]
    rw [matMul_assoc, ← matMul_assoc (e₁.toHom.map i), e₁.right_inv i, matMul_id_left, e₂.right_inv i]

private def directSumDef {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    (M N : Rep K c r) : Rep K c r where
  dim i := M.dim i + N.dim i
  opX i := matBlockDiag (M.opX i) (N.opX i)
  opF i h := matBlockDiag (M.opF i h) (N.opF i h)
  nilpX i := by rw [matBlockDiag_pow, M.nilpX i, N.nilpX i, matBlockDiag_zero]
  comm i h := by rw [matBlockDiag_mul, matBlockDiag_mul, M.comm i h, N.comm i h]
  kupischRel i hi hEnd := by
    rw [pathComp_blockDiag, M.kupischRel i hi hEnd, N.kupischRel i hi hEnd, matBlockDiag_zero]

private lemma isDirectSum_directSumDef {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    (M N : Rep K c r) : IsDirectSum M N (directSumDef M N) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

private lemma isIndecomposable_of_end_idemp {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    (M : Rep K c r) (hpos : 0 < M.totalDim)
    (hidemp : ∀ e : RepHom M M,
      (∀ i, matMul (e.map i) (e.map i) = e.map i) →
      (∀ i, e.map i = matZero (M.dim i) (M.dim i)) ∨ (∀ i, e.map i = matId (M.dim i))) :
    IsIndecomposable M := by
  refine ⟨hpos, fun M₁ M₂ S hS ⟨iso⟩ => ?_⟩
  rcases hS with ⟨hdim, hX, hF⟩
  let proj : RepHom S S := {
    map := fun i a b =>
      if a = b then (if a.val < M₁.dim i then 1 else 0) else 0
    commX := fun i => by
      funext a b
      dsimp only [matMul]
      have h1 : finSum (S.dim i) (fun t =>
          (if a = t then (if a.val < M₁.dim i then (1 : K) else 0) else 0) * S.opX i t b) =
          (if a.val < M₁.dim i then (1 : K) else 0) * S.opX i a b := by
        have hc : finSum (S.dim i) (fun t =>
            (if a = t then (if a.val < M₁.dim i then (1 : K) else 0) else 0) * S.opX i t b) =
            finSum (S.dim i) (fun t =>
            if a = t then (if a.val < M₁.dim i then (1 : K) else 0) * S.opX i t b else 0) := by
          apply finSum_congr; intro t; split
          · rfl
          · exact zero_mul _
        rw [hc, finSum_ite_eq']
      have h2 : finSum (S.dim i) (fun t =>
          S.opX i a t * (if t = b then (if t.val < M₁.dim i then (1 : K) else 0) else 0)) =
          S.opX i a b * (if b.val < M₁.dim i then (1 : K) else 0) := by
        have hc : finSum (S.dim i) (fun t =>
            S.opX i a t * (if t = b then (if t.val < M₁.dim i then (1 : K) else 0) else 0)) =
            finSum (S.dim i) (fun t =>
            if t = b then S.opX i a t * (if t.val < M₁.dim i then (1 : K) else 0) else 0) := by
          apply finSum_congr; intro t; split
          · rfl
          · exact mul_zero _
        rw [hc, finSum_ite_eq]
      rw [h1, h2]
      have hXi := hX i
      have hcast : ∀ {m n : ℕ} (h : m = n) (A : Fin m → Fin m → K) (x y : Fin m),
          (h ▸ A : Fin n → Fin n → K) ⟨x.val, h ▸ x.isLt⟩ ⟨y.val, h ▸ y.isLt⟩ = A x y := by
        intro m n h A x y; subst h; rfl
      have hXab : S.opX i a b =
          matBlockDiag (M₁.opX i) (M₂.opX i)
            ⟨a.val, hdim i ▸ a.isLt⟩ ⟨b.val, hdim i ▸ b.isLt⟩ := by
        rw [← hcast (hdim i) (S.opX i) a b, hXi]
      rw [hXab]
      dsimp only [matBlockDiag]
      by_cases ha : a.val < M₁.dim i
      · by_cases hb : b.val < M₁.dim i
        · rw [if_pos ha, if_pos hb, one_mul, mul_one]
        · rw [dif_pos ha, dif_neg hb, mul_zero, zero_mul]
      · by_cases hb : b.val < M₁.dim i
        · rw [dif_neg ha, dif_pos hb, mul_zero, zero_mul]
        · rw [if_neg ha, if_neg hb, zero_mul, mul_zero]
    commF := fun i h => by
      funext a b
      dsimp only [matMul]
      have h1 : finSum (S.dim ⟨i + 1, h⟩) (fun t =>
          (if a = t then (if a.val < M₁.dim ⟨i + 1, h⟩ then (1 : K) else 0) else 0) * S.opF i h t b) =
          (if a.val < M₁.dim ⟨i + 1, h⟩ then (1 : K) else 0) * S.opF i h a b := by
        have hc : finSum (S.dim ⟨i + 1, h⟩) (fun t =>
            (if a = t then (if a.val < M₁.dim ⟨i + 1, h⟩ then (1 : K) else 0) else 0) * S.opF i h t b) =
            finSum (S.dim ⟨i + 1, h⟩) (fun t =>
            if a = t then (if a.val < M₁.dim ⟨i + 1, h⟩ then (1 : K) else 0) * S.opF i h t b else 0) := by
          apply finSum_congr; intro t; split
          · rfl
          · exact zero_mul _
        rw [hc, finSum_ite_eq']
      have h2 : finSum (S.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
          S.opF i h a t * (if t = b then (if t.val < M₁.dim ⟨i, Nat.lt_of_succ_lt h⟩ then (1 : K) else 0) else 0)) =
          S.opF i h a b * (if b.val < M₁.dim ⟨i, Nat.lt_of_succ_lt h⟩ then (1 : K) else 0) := by
        have hc : finSum (S.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
            S.opF i h a t * (if t = b then (if t.val < M₁.dim ⟨i, Nat.lt_of_succ_lt h⟩ then (1 : K) else 0) else 0)) =
            finSum (S.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
            if t = b then S.opF i h a t * (if t.val < M₁.dim ⟨i, Nat.lt_of_succ_lt h⟩ then (1 : K) else 0) else 0) := by
          apply finSum_congr; intro t; split
          · rfl
          · exact mul_zero _
        rw [hc, finSum_ite_eq]
      rw [h1, h2, hF i h a b]
      dsimp only [matBlockDiag]
      by_cases ha : a.val < M₁.dim ⟨i + 1, h⟩
      · by_cases hb : b.val < M₁.dim ⟨i, Nat.lt_of_succ_lt h⟩
        · rw [if_pos ha, if_pos hb, one_mul, mul_one]
        · rw [dif_pos ha, dif_neg hb, mul_zero, zero_mul]
      · by_cases hb : b.val < M₁.dim ⟨i, Nat.lt_of_succ_lt h⟩
        · rw [dif_neg ha, dif_pos hb, mul_zero, zero_mul]
        · rw [if_neg ha, if_neg hb, zero_mul, mul_zero]
  }
  have hproj2 : ∀ i, matMul (proj.map i) (proj.map i) = proj.map i := by
    intro i; funext a b
    dsimp only [matMul, proj]
    have hc : finSum (S.dim i) (fun t =>
        (if a = t then (if a.val < M₁.dim i then (1 : K) else 0) else 0) *
        (if t = b then (if t.val < M₁.dim i then (1 : K) else 0) else 0)) =
        finSum (S.dim i) (fun t =>
        if a = t then (if a.val < M₁.dim i then (1 : K) else 0) *
          (if t = b then (if t.val < M₁.dim i then (1 : K) else 0) else 0) else 0) := by
      apply finSum_congr; intro t; split
      · rfl
      · exact zero_mul _
    rw [hc, finSum_ite_eq']
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]
      by_cases ha : a.val < M₁.dim i
      · rw [if_pos ha, mul_one]
      · rw [if_neg ha, mul_zero]
    · rw [if_neg hab, mul_zero]
  let e : RepHom M M := repHomComp iso.invHom (repHomComp proj iso.toHom)
  have he2 : ∀ i, matMul (e.map i) (e.map i) = e.map i := by
    intro i
    dsimp only [e, repHomComp]
    calc matMul (matMul (iso.invHom.map i) (matMul (proj.map i) (iso.toHom.map i)))
          (matMul (iso.invHom.map i) (matMul (proj.map i) (iso.toHom.map i)))
        = matMul (iso.invHom.map i) (matMul (proj.map i)
            (matMul (matMul (iso.toHom.map i) (iso.invHom.map i))
              (matMul (proj.map i) (iso.toHom.map i)))) := by
          simp only [matMul_assoc]
      _ = matMul (iso.invHom.map i) (matMul (matMul (proj.map i) (proj.map i)) (iso.toHom.map i)) := by
          rw [iso.right_inv i, matMul_id_left, matMul_assoc]
      _ = matMul (iso.invHom.map i) (matMul (proj.map i) (iso.toHom.map i)) := by
          rw [hproj2 i]
  rcases hidemp e he2 with hzero | hid
  · left
    dsimp only [Rep.totalDim]
    rw [finSum_nat_eq_zero_iff]
    intro i
    apply Classical.byContradiction
    intro hne
    have hlt : 0 < M₁.dim i := by omega
    have h0S : 0 < S.dim i := by have := hdim i; omega
    have hproj_eq : proj.map i = matZero (S.dim i) (S.dim i) := by
      calc proj.map i
          = matMul (matId (S.dim i)) (matMul (proj.map i) (matId (S.dim i))) := by
            rw [matMul_id_left, matMul_id_right]
        _ = matMul (iso.toHom.map i) (matMul (e.map i) (iso.invHom.map i)) := by
            dsimp only [e, repHomComp]
            rw [← iso.right_inv i]
            simp only [matMul_assoc]
        _ = matZero (S.dim i) (S.dim i) := by
            rw [hzero i, matMul_zero_left, matMul_zero_right]
    have hval := congrFun (congrFun hproj_eq ⟨0, h0S⟩) ⟨0, h0S⟩
    dsimp only [proj, matZero] at hval
    rw [if_pos rfl, if_pos hlt] at hval
    exact field_one_ne_zero hval
  · right
    dsimp only [Rep.totalDim]
    rw [finSum_nat_eq_zero_iff]
    intro i
    apply Classical.byContradiction
    intro hne
    have hlt : 0 < M₂.dim i := by omega
    have hmS : M₁.dim i < S.dim i := by have := hdim i; omega
    have hproj_eq : proj.map i = matId (S.dim i) := by
      calc proj.map i
          = matMul (matId (S.dim i)) (matMul (proj.map i) (matId (S.dim i))) := by
            rw [matMul_id_left, matMul_id_right]
        _ = matMul (iso.toHom.map i) (matMul (e.map i) (iso.invHom.map i)) := by
            dsimp only [e, repHomComp]
            rw [← iso.right_inv i]
            simp only [matMul_assoc]
        _ = matId (S.dim i) := by
            rw [hid i, matMul_id_left, iso.right_inv i]
    have hval := congrFun (congrFun hproj_eq ⟨M₁.dim i, hmS⟩) ⟨M₁.dim i, hmS⟩
    dsimp only [proj, matId] at hval
    rw [if_pos rfl, if_neg (Nat.lt_irrefl _), if_pos rfl] at hval
    exact field_zero_ne_one hval

/-! ## Section 2: Elementary Linear Algebra on `Fin n → K` -/

private def dotProd {K : Type} [Semiring K] (n : ℕ) (u v : Fin n → K) : K :=
  finSum n (fun i => u i * v i)

private lemma dotProd_zero_left {K : Type} [Field K] (n : ℕ) (v : Fin n → K) :
    dotProd n (fun _ => 0) v = 0 := by
  dsimp only [dotProd]
  apply finSum_eq_zero; intro i; exact zero_mul _

private lemma dotProd_zero_right {K : Type} [Semiring K] (n : ℕ) (u : Fin n → K) :
    dotProd n u (fun _ => 0) = 0 := by
  dsimp only [dotProd]; apply finSum_eq_zero; intro i; exact mul_zero _

private lemma dotProd_add_right {K : Type} [Semiring K] (n : ℕ) (u v w : Fin n → K) :
    dotProd n u (fun i => v i + w i) = dotProd n u v + dotProd n u w := by
  dsimp only [dotProd]; rw [← finSum_add]
  apply finSum_congr; intro i; exact mul_add _ _ _

private lemma dotProd_smul_right {K : Type} [CommSemiring K] (n : ℕ) (u : Fin n → K) (c : K) (v : Fin n → K) :
    dotProd n u (fun i => c * v i) = c * dotProd n u v := by
  dsimp only [dotProd]; rw [← finSum_mul_left]
  apply finSum_congr; intro i; rw [← mul_assoc, mul_comm (u i) c, mul_assoc]

private lemma dotProd_sub_right {K : Type} [CommRing K] (n : ℕ) (u v w : Fin n → K) :
    dotProd n u (fun i => v i - w i) = dotProd n u v - dotProd n u w := by
  have h : (fun i => v i - w i) = (fun i => v i + (-1) * w i) := by
    funext i; rw [neg_one_mul, sub_eq_add_neg]
  rw [h, dotProd_add_right, dotProd_smul_right, neg_one_mul, sub_eq_add_neg]

private lemma dotProd_matVec {K : Type} [CommSemiring K] {m n : ℕ}
    (u : Fin m → K) (A : Fin m → Fin n → K) (v : Fin n → K) :
    dotProd m u (matVec A v) = dotProd n (fun j => finSum m (fun i => u i * A i j)) v := by
  dsimp only [dotProd, matVec]
  calc finSum m (fun i => u i * finSum n (fun j => A i j * v j))
      = finSum m (fun i => finSum n (fun j => u i * (A i j * v j))) := by
        apply finSum_congr; intro i; rw [← finSum_mul_left]
    _ = finSum n (fun j => finSum m (fun i => u i * (A i j * v j))) := finSum_comm m n _
    _ = finSum n (fun j => finSum m (fun i => (u i * A i j) * v j)) := by
        apply finSum_congr; intro j; apply finSum_congr; intro i; exact (mul_assoc _ _ _).symm
    _ = finSum n (fun j => finSum m (fun i => u i * A i j) * v j) := by
        apply finSum_congr; intro j; exact finSum_mul_right _ m _

private structure Subspace (K : Type) [Field K] (n : ℕ) where
  mem : (Fin n → K) → Prop
  zero_mem : mem (fun _ => 0)
  add_mem : ∀ u v, mem u → mem v → mem (fun i => u i + v i)
  smul_mem : ∀ c u, mem u → mem (fun i => c * u i)

private lemma Subspace.sub_mem {K : Type} [Field K] {n : ℕ} (S : Subspace K n)
    {u v : Fin n → K} (hu : S.mem u) (hv : S.mem v) : S.mem (fun i => u i - v i) := by
  have h : (fun i => u i - v i) = (fun i => u i + (-1) * v i) := by
    funext i; rw [neg_one_mul, sub_eq_add_neg]
  rw [h]
  exact S.add_mem u _ hu (S.smul_mem (-1) v hv)

/-- Functional separation over any field `K`: if `v ∉ S`, there is a linear functional `λ`
with `λ · v = 1` and `λ · s = 0` for all `s ∈ S`. -/
private lemma exists_functional_sep {K : Type} [Field K] :
    ∀ (n : ℕ) (S : Subspace K n) (v : Fin n → K), ¬ S.mem v →
      ∃ lam : Fin n → K, dotProd n lam v = 1 ∧ ∀ s : Fin n → K, S.mem s → dotProd n lam s = 0
  | 0, S, v, hv => by
    exfalso
    apply hv
    have h0 : v = fun _ => 0 := funext (fun i => Fin.elim0 i)
    rw [h0]; exact S.zero_mem
  | n + 1, S, v, hv => by
    let head0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let tailVec : (Fin (n + 1) → K) → (Fin n → K) :=
      fun x i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let consVec : K → (Fin n → K) → (Fin (n + 1) → K) :=
      fun a x i => if hi : i.val = 0 then a else x ⟨i.val - 1, by omega⟩
    have hdot_cons : ∀ (a : K) (lam' : Fin n → K) (x : Fin (n + 1) → K),
        dotProd (n + 1) (consVec a lam') x = a * x head0 + dotProd n lam' (tailVec x) := by
      intro a lam' x
      dsimp only [dotProd]
      rw [finSum_succ_head]
      have hhd : consVec a lam' head0 * x head0 = a * x head0 := by
        dsimp only [consVec, head0]; rw [dif_pos rfl]
      have htl : finSum n (fun i => consVec a lam' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ *
          x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          finSum n (fun i => lam' i * tailVec x i) := by
        apply finSum_congr; intro i
        dsimp only [consVec, tailVec]
        rw [dif_neg (Nat.succ_ne_zero i.val)]
        have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [hfin]
      rw [hhd, htl]
    by_cases hhead : ∀ s : Fin (n + 1) → K, S.mem s → s head0 = 0
    · by_cases hv0 : v head0 = 0
      · let S' : Subspace K n := {
          mem := fun x => S.mem (consVec 0 x)
          zero_mem := by
            have h0 : consVec 0 (fun _ => 0) = fun _ => 0 := by
              funext i; dsimp only [consVec]; split <;> rfl
            rw [h0]; exact S.zero_mem
          add_mem := fun x y hx hy => by
            have h : consVec 0 (fun i => x i + y i) = fun i => consVec 0 x i + consVec 0 y i := by
              funext i; dsimp only [consVec]; split
              · exact (add_zero 0).symm
              · rfl
            rw [h]; exact S.add_mem _ _ hx hy
          smul_mem := fun c x hx => by
            have h : consVec 0 (fun i => c * x i) = fun i => c * consVec 0 x i := by
              funext i; dsimp only [consVec]; split
              · exact (mul_zero c).symm
              · rfl
            rw [h]; exact S.smul_mem c _ hx
        }
        have hv' : ¬ S'.mem (tailVec v) := by
          intro hmem
          apply hv
          have heq : consVec 0 (tailVec v) = v := by
            funext i; dsimp only [consVec, tailVec]
            by_cases hi : i.val = 0
            · rw [dif_pos hi]; exact (Fin.ext hi : i = head0) ▸ hv0.symm
            · rw [dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
          change S.mem (consVec 0 (tailVec v)) at hmem
          rwa [heq] at hmem
        rcases exists_functional_sep n S' (tailVec v) hv' with ⟨lam', hlam'v, hlam'S⟩
        refine ⟨consVec 0 lam', ?_, ?_⟩
        · rw [hdot_cons, zero_mul, zero_add, hlam'v]
        · intro s hs
          rw [hdot_cons, zero_mul, zero_add]
          apply hlam'S
          have heq : consVec 0 (tailVec s) = s := by
            funext i; dsimp only [consVec, tailVec]
            by_cases hi : i.val = 0
            · rw [dif_pos hi]; exact (Fin.ext hi : i = head0) ▸ (hhead s hs).symm
            · rw [dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
          change S.mem (consVec 0 (tailVec s))
          rwa [heq]
      · refine ⟨consVec (v head0)⁻¹ (fun _ => 0), ?_, ?_⟩
        · rw [hdot_cons (v head0)⁻¹ (fun _ => 0) v, dotProd_zero_left, add_zero, field_inv_mul_cancel hv0]
        · intro s hs
          rw [hdot_cons (v head0)⁻¹ (fun _ => 0) s, dotProd_zero_left, add_zero, hhead s hs, mul_zero]
    · have hex : ∃ u : Fin (n + 1) → K, S.mem u ∧ u head0 ≠ 0 := by
        apply Classical.byContradiction
        intro hne
        apply hhead
        intro s hs
        apply Classical.byContradiction
        intro hnz
        exact hne ⟨s, hs, hnz⟩
      rcases hex with ⟨u₀, hu₀S, hu₀nz⟩
      let u : Fin (n + 1) → K := fun i => (u₀ head0)⁻¹ * u₀ i
      have huS : S.mem u := S.smul_mem _ _ hu₀S
      have hu0 : u head0 = 1 := field_inv_mul_cancel hu₀nz
      let S' : Subspace K n := {
        mem := fun x => S.mem (consVec 0 x)
        zero_mem := by
          have h0 : consVec 0 (fun _ => 0) = fun _ => 0 := by
            funext i; dsimp only [consVec]; split <;> rfl
          rw [h0]; exact S.zero_mem
        add_mem := fun x y hx hy => by
          have h : consVec 0 (fun i => x i + y i) = fun i => consVec 0 x i + consVec 0 y i := by
            funext i; dsimp only [consVec]; split
            · exact (add_zero 0).symm
            · rfl
          rw [h]; exact S.add_mem _ _ hx hy
        smul_mem := fun c x hx => by
          have h : consVec 0 (fun i => c * x i) = fun i => c * consVec 0 x i := by
            funext i; dsimp only [consVec]; split
            · exact (mul_zero c).symm
            · rfl
          rw [h]; exact S.smul_mem c _ hx
      }
      let v_adj : Fin (n + 1) → K := fun i => v i - v head0 * u i
      have hv_adj0 : v_adj head0 = 0 := by
        dsimp only [v_adj]; rw [hu0, mul_one, sub_self]
      have hv' : ¬ S'.mem (tailVec v_adj) := by
        intro hmem
        have heq : consVec 0 (tailVec v_adj) = v_adj := by
          funext i; dsimp only [consVec, tailVec]
          by_cases hi : i.val = 0
          · rw [dif_pos hi]; exact (Fin.ext hi : i = head0) ▸ hv_adj0.symm
          · rw [dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
        have hvadjS : S.mem v_adj := by
          change S.mem (consVec 0 (tailVec v_adj)) at hmem
          rwa [heq] at hmem
        apply hv
        have hvEq : v = fun i => v_adj i + v head0 * u i := by
          funext i; dsimp only [v_adj]; rw [sub_add_cancel]
        rw [hvEq]
        exact S.add_mem _ _ hvadjS (S.smul_mem _ _ huS)
      rcases exists_functional_sep n S' (tailVec v_adj) hv' with ⟨lam', hlam'v, hlam'S⟩
      let a : K := -(dotProd n lam' (tailVec u))
      refine ⟨consVec a lam', ?_, ?_⟩
      · rw [hdot_cons]
        have hrel : dotProd n lam' (tailVec v_adj) =
            dotProd n lam' (tailVec v) - v head0 * dotProd n lam' (tailVec u) := by
          have ht : tailVec v_adj = fun i => tailVec v i - v head0 * tailVec u i := rfl
          rw [ht, dotProd_sub_right, dotProd_smul_right]
        dsimp only [a]
        rw [neg_mul, ← sub_eq_neg_add_aux, mul_comm (dotProd n lam' (tailVec u)), ← hrel, hlam'v]
      · intro s hs
        rw [hdot_cons]
        let s_adj : Fin (n + 1) → K := fun i => s i - s head0 * u i
        have hs_adj0 : s_adj head0 = 0 := by
          dsimp only [s_adj]; rw [hu0, mul_one, sub_self]
        have hs_adjS : S.mem s_adj := S.sub_mem hs (S.smul_mem _ _ huS)
        have hs' : S'.mem (tailVec s_adj) := by
          have heq : consVec 0 (tailVec s_adj) = s_adj := by
            funext i; dsimp only [consVec, tailVec]
            by_cases hi : i.val = 0
            · rw [dif_pos hi]; exact (Fin.ext hi : i = head0) ▸ hs_adj0.symm
            · rw [dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
          change S.mem (consVec 0 (tailVec s_adj))
          rwa [heq]
        have hrel : dotProd n lam' (tailVec s_adj) =
            dotProd n lam' (tailVec s) - s head0 * dotProd n lam' (tailVec u) := by
          have ht : tailVec s_adj = fun i => tailVec s i - s head0 * tailVec u i := rfl
          rw [ht, dotProd_sub_right, dotProd_smul_right]
        dsimp only [a]
        rw [neg_mul, ← sub_eq_neg_add_aux, mul_comm (dotProd n lam' (tailVec u)), ← hrel]
        exact hlam'S _ hs'

/-- Linear independence of `k` vectors in `K^n`. -/
private def LinIndep {K : Type} [Field K] {k n : ℕ} (b : Fin k → Fin n → K) : Prop :=
  ∀ c : Fin k → K, (fun j => finSum k (fun i => c i * b i j)) = (fun _ => 0) →
    ∀ i : Fin k, c i = 0

/-- Spanning of a subspace `W` by `k` vectors in `K^n`. -/
private def InSpan {K : Type} [Field K] {k n : ℕ} (b : Fin k → Fin n → K) (v : Fin n → K) : Prop :=
  ∃ c : Fin k → K, v = fun j => finSum k (fun i => c i * b i j)

/-- Any `k > n` vectors in `K^n` are linearly dependent (Gaussian elimination). -/
private lemma not_linIndep_of_gt {K : Type} [Field K] :
    ∀ (n k : ℕ), n < k → ∀ b : Fin k → Fin n → K, ¬ LinIndep b
  | 0, k, hk, b, hind => by
    have h0 : (fun j : Fin 0 => finSum k (fun i => (1 : K) * b i j)) = fun _ => 0 :=
      funext (fun j => Fin.elim0 j)
    exact field_one_ne_zero (hind (fun _ => 1) h0 ⟨0, hk⟩)
  | n + 1, k, hk, b, hind => by
    let head0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    by_cases hall : ∀ i : Fin k, b i head0 = 0
    · let b' : Fin k → Fin n → K := fun i j => b i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      apply not_linIndep_of_gt n k (by omega) b'
      intro c hc
      apply hind c
      funext j
      by_cases hj : j.val = 0
      · have hjeq : j = head0 := Fin.ext hj
        rw [hjeq]
        apply finSum_eq_zero; intro i; rw [hall i, mul_zero]
      · have := congrFun hc ⟨j.val - 1, by omega⟩
        have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
        dsimp only [b'] at this
        rwa [hfin] at this
    · have hex : ∃ p : Fin k, b p head0 ≠ 0 := by
        apply Classical.byContradiction; intro hne
        apply hall; intro i; apply Classical.byContradiction; intro hnz; exact hne ⟨i, hnz⟩
      rcases hex with ⟨p, hp⟩
      -- Drop index `p` and eliminate coordinate `0` from the remaining `k - 1` vectors
      let skipP : Fin (k - 1) → Fin k := fun i =>
        if hi : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      let b' : Fin (k - 1) → Fin n → K := fun i j =>
        b (skipP i) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
        (b (skipP i) head0 * (b p head0)⁻¹) * b p ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      apply not_linIndep_of_gt n (k - 1) (by omega) b'
      intro c hc
      -- Lift `c` to `cFull : Fin k → K`
      let cFull : Fin k → K := fun i =>
        if hi : i = p then
          -(finSum (k - 1) (fun t => c t * (b (skipP t) head0 * (b p head0)⁻¹)))
        else
          if hlt : i.val < p.val then c ⟨i.val, by omega⟩
          else c ⟨i.val - 1, by omega⟩
      have hcFull_sum : ∀ f : Fin k → K,
          finSum k (fun i => cFull i * f i) =
            cFull p * f p + finSum (k - 1) (fun t => c t * f (skipP t)) := by
        intro f
        have hfin_cast : ∀ {a b : ℕ} (hab : a = b) (g : Fin a → K),
            finSum a g = finSum b (fun i => g ⟨i.val, hab ▸ i.isLt⟩) := by
          intro a b hab g; subst hab; rfl
        have hk1 : k = p.val + (1 + (k - 1 - p.val)) := by omega
        have hk2 : k - 1 = p.val + (k - 1 - p.val) := by omega
        rw [hfin_cast hk1, finSum_split p.val (1 + (k - 1 - p.val)),
            finSum_split 1 (k - 1 - p.val)]
        have hmid : finSum 1 (fun j : Fin 1 =>
            cFull ⟨p.val + (j.val), by omega⟩ * f ⟨p.val + (j.val), by omega⟩) =
            cFull p * f p := by
          dsimp only [finSum]; rw [zero_add]
          have hp0 : (⟨p.val + 0, by omega⟩ : Fin k) = p := Fin.ext (by dsimp only; omega)
          rw [hp0]
        rw [hmid, ← add_assoc, add_comm (finSum p.val _) (cFull p * f p), add_assoc]
        congr 1
        rw [hfin_cast hk2, finSum_split p.val (k - 1 - p.val)]
        congr 1
        · apply finSum_congr; intro t
          dsimp only [cFull, skipP]
          have hne : (⟨t.val, by omega⟩ : Fin k) ≠ p :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [dif_neg hne, dif_pos t.isLt, dif_pos t.isLt]
        · apply finSum_congr; intro t
          dsimp only [cFull, skipP]
          have hne : (⟨p.val + (1 + t.val), by omega⟩ : Fin k) ≠ p :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          have hnotlt : ¬ (p.val + (1 + t.val) < p.val) := by omega
          have hnotlt2 : ¬ (p.val + t.val < p.val) := by omega
          rw [dif_neg hne, dif_neg hnotlt, dif_neg hnotlt2]
          have hidx1 : (⟨p.val + (1 + t.val) - 1, by omega⟩ : Fin (k - 1)) =
              ⟨p.val + t.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hidx2 : (⟨p.val + (1 + t.val), by omega⟩ : Fin k) =
              ⟨p.val + t.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx1, hidx2]
      have hzero_all : (fun j : Fin (n + 1) => finSum k (fun i => cFull i * b i j)) = fun _ => 0 := by
        funext j
        rw [hcFull_sum (fun i => b i j)]
        dsimp only [cFull]
        rw [dif_pos rfl]
        by_cases hj : j.val = 0
        · have hjeq : j = head0 := Fin.ext hj
          rw [hjeq, neg_mul, ← finSum_mul_right]
          have hsimp : finSum (k - 1) (fun t => c t * (b (skipP t) head0 * (b p head0)⁻¹) * b p head0) =
              finSum (k - 1) (fun t => c t * b (skipP t) head0) := by
            apply finSum_congr; intro t
            rw [mul_assoc, mul_assoc, field_inv_mul_cancel hp, mul_one]
          rw [hsimp, neg_add_cancel]
        · have h1 := congrFun hc ⟨j.val - 1, by omega⟩
          have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
          dsimp only [b'] at h1
          rw [hfin] at h1
          have h2 : finSum (k - 1) (fun t => c t * (b (skipP t) j - b (skipP t) head0 * (b p head0)⁻¹ * b p j)) =
              -(finSum (k - 1) (fun t => c t * (b (skipP t) head0 * (b p head0)⁻¹))) * b p j +
              finSum (k - 1) (fun t => c t * b (skipP t) j) := by
            rw [neg_mul, ← finSum_mul_right, ← finSum_neg, add_comm, ← finSum_add]
            apply finSum_congr; intro t
            rw [sub_eq_add_neg, mul_add, mul_neg, mul_assoc (c t), mul_assoc (b (skipP t) head0)]
          rw [← h2, h1]
      have hall0 := hind cFull hzero_all
      intro t
      have ht := hall0 (skipP t)
      dsimp only [cFull, skipP] at ht
      by_cases hlt : t.val < p.val
      · rw [dif_pos hlt] at ht
        have hne : (⟨t.val, by omega⟩ : Fin k) ≠ p :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        rw [dif_neg hne, dif_pos hlt] at ht
        exact ht
      · rw [dif_neg hlt] at ht
        have hne : (⟨t.val + 1, by omega⟩ : Fin k) ≠ p :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hnotlt : ¬ ((⟨t.val + 1, by omega⟩ : Fin k).val < p.val) := by dsimp only; omega
        rw [dif_neg hne, dif_neg hnotlt] at ht
        have hfin : (⟨t.val + 1 - 1, by omega⟩ : Fin (k - 1)) = t := Fin.ext (by dsimp only; omega)
        rwa [hfin] at ht

/-- Two-sided invertible matrices over a field must be square. -/
private lemma mat_inv_dim_eq {K : Type} [Field K] {m n : ℕ}
    (A : Fin m → Fin n → K) (B : Fin n → Fin m → K)
    (hBA : matMul B A = matId n) (hAB : matMul A B = matId m) : m = n := by
  have hle : ∀ {p q : ℕ} (P : Fin p → Fin q → K) (Q : Fin q → Fin p → K),
      matMul Q P = matId q → q ≤ p := by
    intro p q P Q hQP
    apply Classical.byContradiction
    intro hgt
    have hlt : p < q := by omega
    apply not_linIndep_of_gt p q hlt (fun j i => P i j)
    intro c hc i
    have hvec : matVec P c = fun _ => 0 := by
      funext a
      dsimp only [matVec]
      have h1 := congrFun hc a
      have hcomm : finSum q (fun j => P a j * c j) = finSum q (fun j => c j * P a j) := by
        apply finSum_congr; intro j; exact mul_comm _ _
      rw [hcomm, h1]
    have h2 : matVec (matMul Q P) c = fun _ => 0 := by
      rw [matVec_matMul, hvec, matVec_apply_zero]
    rw [hQP, matVec_id] at h2
    exact congrFun h2 i
  have h1 := hle A B hBA
  have h2 := hle B A hAB
  omega

private lemma repIso_dim_eq {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    {M N : Rep K c r} (e : RepIso M N) (i : Fin c.length) : M.dim i = N.dim i :=
  (mat_inv_dim_eq (e.toHom.map i) (e.invHom.map i) (e.left_inv i) (e.right_inv i)).symm

/-- Every subspace `W` of `K^n` has a finite basis of size `k ≤ n`. -/
private lemma subspace_exists_basis {K : Type} [Field K] :
    ∀ (n : ℕ) (W : Subspace K n),
      ∃ (k : ℕ) (b : Fin k → Fin n → K),
        k ≤ n ∧ LinIndep b ∧ ∀ v : Fin n → K, W.mem v ↔ InSpan b v
  | 0, W => by
    refine ⟨0, fun i => Fin.elim0 i, Nat.le_refl 0, fun _ _ i => Fin.elim0 i, fun v => ?_⟩
    have hv0 : v = fun _ => 0 := funext (fun i => Fin.elim0 i)
    subst hv0
    exact ⟨fun _ => ⟨fun i => Fin.elim0 i, rfl⟩, fun _ => W.zero_mem⟩
  | n + 1, W => by
    let head0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let tailVec : (Fin (n + 1) → K) → (Fin n → K) :=
      fun x i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let consVec : K → (Fin n → K) → (Fin (n + 1) → K) :=
      fun a x i => if hi : i.val = 0 then a else x ⟨i.val - 1, by omega⟩
    let W' : Subspace K n := {
      mem := fun x => W.mem (consVec 0 x)
      zero_mem := by
        have h0 : consVec 0 (fun _ => 0) = fun _ => 0 := by
          funext i; dsimp only [consVec]; split <;> rfl
        rw [h0]; exact W.zero_mem
      add_mem := fun x y hx hy => by
        have h : consVec 0 (fun i => x i + y i) = fun i => consVec 0 x i + consVec 0 y i := by
          funext i; dsimp only [consVec]; split
          · exact (add_zero 0).symm
          · rfl
        rw [h]; exact W.add_mem _ _ hx hy
      smul_mem := fun c x hx => by
        have h : consVec 0 (fun i => c * x i) = fun i => c * consVec 0 x i := by
          funext i; dsimp only [consVec]; split
          · exact (mul_zero c).symm
          · rfl
        rw [h]; exact W.smul_mem c _ hx
    }
    rcases subspace_exists_basis n W' with ⟨k, b', hkle, hind', hspan'⟩
    by_cases hhead : ∀ w : Fin (n + 1) → K, W.mem w → w head0 = 0
    · let b : Fin k → Fin (n + 1) → K := fun i => consVec 0 (b' i)
      refine ⟨k, b, by omega, ?_, ?_⟩
      · intro c hc
        apply hind' c
        funext j
        have := congrFun hc ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        dsimp only [b, consVec] at this
        have hcongr : finSum k (fun i => c i * (if hi : j.val + 1 = 0 then 0 else b' i ⟨j.val + 1 - 1, by omega⟩)) =
            finSum k (fun i => c i * b' i j) := by
          apply finSum_congr; intro i
          rw [dif_neg (Nat.succ_ne_zero j.val)]
          have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [hfin]
        rwa [hcongr] at this
      · intro v
        constructor
        · intro hv
          have hv0 : v head0 = 0 := hhead v hv
          have hvEq : consVec 0 (tailVec v) = v := by
            funext i; dsimp only [consVec, tailVec]
            by_cases hi : i.val = 0
            · rw [dif_pos hi]; exact (Fin.ext hi : i = head0) ▸ hv0.symm
            · rw [dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
          have hv' : W'.mem (tailVec v) := by change W.mem (consVec 0 (tailVec v)); rwa [hvEq]
          rcases (hspan' (tailVec v)).1 hv' with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          funext j
          by_cases hj : j.val = 0
          · have hjeq : j = head0 := Fin.ext hj
            rw [hjeq, hv0]
            symm; apply finSum_eq_zero; intro i
            dsimp only [b, consVec]; rw [dif_pos rfl, mul_zero]
          · have := congrFun hc ⟨j.val - 1, by omega⟩
            dsimp only [tailVec] at this
            have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
            rw [hfin] at this
            rw [this]
            apply finSum_congr; intro i
            dsimp only [b, consVec]; rw [dif_neg hj]
        · rintro ⟨c, rfl⟩
          have hmem : ∀ m : ℕ, (hm : m ≤ k) →
              W.mem (fun j => finSum m (fun i => c ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ j)) := by
            intro m
            induction m with
            | zero => intro _; exact W.zero_mem
            | succ m ihm =>
              intro hm
              have hsplit : (fun j => finSum (m + 1) (fun i => c ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ j)) =
                  fun j => finSum m (fun i => c ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ j) +
                    c ⟨m, by omega⟩ * b ⟨m, by omega⟩ j := rfl
              rw [hsplit]
              apply W.add_mem _ _ (ihm (by omega))
              apply W.smul_mem
              have hb' : W'.mem (b' ⟨m, by omega⟩) :=
                (hspan' _).2 ⟨stdBasis k ⟨m, by omega⟩, by
                  funext j
                  have h1 : finSum k (fun i => stdBasis k ⟨m, by omega⟩ i * b' i j) =
                      finSum k (fun i => if i = ⟨m, by omega⟩ then b' i j else 0) := by
                    apply finSum_congr; intro i; dsimp only [stdBasis]; split
                    · exact one_mul _
                    · exact zero_mul _
                  rw [h1, finSum_ite_eq]⟩
              exact hb'
          exact hmem k (Nat.le_refl k)
    · have hex : ∃ u₀ : Fin (n + 1) → K, W.mem u₀ ∧ u₀ head0 ≠ 0 := by
        apply Classical.byContradiction; intro hne
        apply hhead; intro w hw; apply Classical.byContradiction; intro hnz; exact hne ⟨w, hw, hnz⟩
      rcases hex with ⟨u₀, hu₀W, hu₀nz⟩
      let u : Fin (n + 1) → K := fun j => (u₀ head0)⁻¹ * u₀ j
      have huW : W.mem u := W.smul_mem _ _ hu₀W
      have hu0 : u head0 = 1 := field_inv_mul_cancel hu₀nz
      let b : Fin (k + 1) → Fin (n + 1) → K := fun i =>
        if hi : i.val < k then consVec 0 (b' ⟨i.val, hi⟩) else u
      refine ⟨k + 1, b, by omega, ?_, ?_⟩
      · intro c hc
        have hlast : c ⟨k, Nat.lt_succ_self k⟩ = 0 := by
          have h0 := congrFun hc head0
          dsimp only [finSum] at h0
          have hsum0 : finSum k (fun i : Fin k =>
              c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ head0) = 0 := by
            apply finSum_eq_zero; intro i
            dsimp only [b, consVec]; rw [dif_pos i.isLt, dif_pos rfl, mul_zero]
          dsimp only [b] at h0
          rw [dif_neg (Nat.lt_irrefl k), hu0, mul_one] at h0
          rw [hsum0, zero_add] at h0
          exact h0
        have hrest : ∀ i : Fin k, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = 0 := by
          apply hind' (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          funext j
          have hj := congrFun hc ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          dsimp only [finSum] at hj
          rw [hlast, zero_mul, add_zero] at hj
          have hcongr : finSum k (fun i : Fin k =>
              c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
              finSum k (fun i : Fin k => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * b' i j) := by
            apply finSum_congr; intro i
            dsimp only [b, consVec]
            rw [dif_pos i.isLt, dif_neg (Nat.succ_ne_zero j.val)]
            have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
            rw [hfin]
          rwa [hcongr] at hj
        intro i
        by_cases hi : i.val < k
        · exact hrest ⟨i.val, hi⟩
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
          rwa [heq]
      · intro v
        constructor
        · intro hv
          let v_adj : Fin (n + 1) → K := fun j => v j - v head0 * u j
          have hv_adj0 : v_adj head0 = 0 := by dsimp only [v_adj]; rw [hu0, mul_one, sub_self]
          have hv_adjW : W.mem v_adj := W.sub_mem hv (W.smul_mem _ _ huW)
          have hv' : W'.mem (tailVec v_adj) := by
            have heq : consVec 0 (tailVec v_adj) = v_adj := by
              funext j; dsimp only [consVec, tailVec]
              by_cases hj : j.val = 0
              · rw [dif_pos hj]; exact (Fin.ext hj : j = head0) ▸ hv_adj0.symm
              · rw [dif_neg hj]; congr 1; apply Fin.ext; dsimp only; omega
            change W.mem (consVec 0 (tailVec v_adj))
            rwa [heq]
          rcases (hspan' (tailVec v_adj)).1 hv' with ⟨c', hc'⟩
          let c : Fin (k + 1) → K := fun i =>
            if hi : i.val < k then c' ⟨i.val, hi⟩ else v head0
          refine ⟨c, ?_⟩
          funext j
          dsimp only [finSum]
          have hlast : c ⟨k, Nat.lt_succ_self k⟩ * b ⟨k, Nat.lt_succ_self k⟩ j = v head0 * u j := by
            dsimp only [c, b]; rw [dif_neg (Nat.lt_irrefl k), dif_neg (Nat.lt_irrefl k)]
          rw [hlast]
          by_cases hj : j.val = 0
          · have hjeq : j = head0 := Fin.ext hj
            rw [hjeq, hu0, mul_one]
            have hsum0 : finSum k (fun i : Fin k =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ head0) = 0 := by
              apply finSum_eq_zero; intro i
              dsimp only [b, consVec]; rw [dif_pos i.isLt, dif_pos rfl, mul_zero]
            rw [hsum0, zero_add]
          · have h1 := congrFun hc' ⟨j.val - 1, by omega⟩
            dsimp only [tailVec, v_adj] at h1
            have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
            rw [hfin] at h1
            have hsum : finSum k (fun i : Fin k =>
                c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) =
                finSum k (fun i : Fin k => c' i * b' i ⟨j.val - 1, by omega⟩) := by
              apply finSum_congr; intro i
              dsimp only [c, b, consVec]
              rw [dif_pos i.isLt, dif_pos i.isLt, dif_neg hj]
            rw [hsum, ← h1, sub_add_cancel]
        · rintro ⟨c, rfl⟩
          have hsplit : (fun j => finSum (k + 1) (fun i => c i * b i j)) =
              fun j => finSum k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
                c ⟨k, Nat.lt_succ_self k⟩ * u j := by
            funext j; dsimp only [finSum, b]; rw [dif_neg (Nat.lt_irrefl k)]
          rw [hsplit]
          apply W.add_mem _ _ _ (W.smul_mem _ _ huW)
          have hmem : ∀ m : ℕ, (hm : m ≤ k) →
              W.mem (fun j => finSum m (fun i =>
                c ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ j)) := by
            intro m
            induction m with
            | zero => intro _; exact W.zero_mem
            | succ m ihm =>
              intro hm
              have hs : (fun j => finSum (m + 1) (fun i => c ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ j)) =
                  fun j => finSum m (fun i => c ⟨i.val, by omega⟩ * b ⟨i.val, by omega⟩ j) +
                    c ⟨m, by omega⟩ * b ⟨m, by omega⟩ j := rfl
              rw [hs]
              apply W.add_mem _ _ (ihm (by omega))
              apply W.smul_mem
              have hbeq : b ⟨m, by omega⟩ = consVec 0 (b' ⟨m, by omega⟩) := by
                dsimp only [b]; rw [dif_pos (by omega)]
              rw [hbeq]
              exact (hspan' _).2 ⟨stdBasis k ⟨m, by omega⟩, by
                funext j
                have h1 : finSum k (fun i => stdBasis k ⟨m, by omega⟩ i * b' i j) =
                    finSum k (fun i => if i = ⟨m, by omega⟩ then b' i j else 0) := by
                  apply finSum_congr; intro i; dsimp only [stdBasis]; split
                  · exact one_mul _
                  · exact zero_mul _
                rw [h1, finSum_ite_eq]⟩
          exact hmem k (Nat.le_refl k)

/-- Matrix inversion from a basis of `K^n`: if `b : Fin k → Fin n → K` is linearly independent
and spans all of `K^n`, then `k = n` and the column matrix `P i j := b j i` has a two-sided
inverse `Q : Fin k → Fin n → K`. -/
private lemma basis_exists_inv_mat {K : Type} [Field K] {k n : ℕ}
    (b : Fin k → Fin n → K) (hind : LinIndep b) (hspan : ∀ v : Fin n → K, InSpan b v) :
    ∃ Q : Fin k → Fin n → K,
      matMul Q (fun i j => b j i) = matId k ∧
      matMul (fun i j => b j i) Q = matId n := by
  let P : Fin n → Fin k → K := fun i j => b j i
  have hcoord : ∀ j : Fin n, ∃ c : Fin k → K, stdBasis n j = fun i => finSum k (fun t => c t * b t i) :=
    fun j => hspan (stdBasis n j)
  let Q : Fin k → Fin n → K := fun t j => Classical.choose (hcoord j) t
  have hPQ : matMul P Q = matId n := by
    funext i j
    dsimp only [matMul, P, Q]
    have hspec := congrFun (Classical.choose_spec (hcoord j)) i
    have hcomm : finSum k (fun t => b t i * Classical.choose (hcoord j) t) =
        finSum k (fun t => Classical.choose (hcoord j) t * b t i) := by
      apply finSum_congr; intro t; exact mul_comm _ _
    rw [hcomm, ← hspec]
    rfl
  have hQP : matMul Q P = matId k := by
    funext a t
    have hcol : matVec P (fun s => matMul Q P s t - matId k s t) = fun _ => 0 := by
      have hsub : (fun s => matMul Q P s t - matId k s t) =
          (fun s => matMul Q P s t + (-1) * matId k s t) := by
        funext s; rw [neg_one_mul, sub_eq_add_neg]
      rw [hsub, matVec_add, matVec_smul]
      funext i
      have h1 : matVec P (fun s => matMul Q P s t) i = P i t := by
        have := congrFun (congrFun (matMul_assoc P Q P) i) t
        rw [hPQ, matMul_id_left] at this
        exact this.symm
      have h2 : matVec P (fun s => matId k s t) i = P i t :=
        congrFun (congrFun (matMul_id_right P) i) t
      change matVec P (fun s => matMul Q P s t) i + (-1 : K) * matVec P (fun s => matId k s t) i = 0
      rw [h1, h2, neg_one_mul, add_neg_cancel]
    have h0 : ∀ s : Fin k, matMul Q P s t - matId k s t = 0 := by
      apply hind (fun s => matMul Q P s t - matId k s t)
      funext i
      have hi := congrFun hcol i
      dsimp only [matVec, P] at hi
      have hcomm : finSum k (fun s => (matMul Q P s t - matId k s t) * b s i) =
          finSum k (fun s => b s i * (matMul Q P s t - matId k s t)) := by
        apply finSum_congr; intro s; exact mul_comm _ _
      rw [hcomm, hi]
    exact sub_eq_zero_aux (h0 a)
  exact ⟨Q, hQP, hPQ⟩

/-- Universal direct-sum splitting lemma: if `M : Rep K c r` has a subrepresentation `U`
embedded via linearly independent columns `u i : Fin (U.dim i) → Fin (M.dim i) → K`
intertwining `opX` and `opF`, and a complementary `(opX, opF)`-invariant subspace `W i`
at every vertex, then `M ≅ U ⊕ W` for a genuine `W : Rep K c r`!
In particular, if `M` is indecomposable and `0 < U.totalDim`, then `M ≅ U`. -/
private lemma rep_split_of_complementary {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    (M U : Rep K c r)
    (u : (i : Fin c.length) → Fin (U.dim i) → Fin (M.dim i) → K)
    (huInd : ∀ i, LinIndep (u i))
    (huX : ∀ (i : Fin c.length) (a : Fin (U.dim i)),
      matVec (M.opX i) (u i a) = fun x => finSum (U.dim i) (fun b => U.opX i b a * u i b x))
    (huF : ∀ (i : ℕ) (h : i + 1 < c.length) (a : Fin (U.dim ⟨i, Nat.lt_of_succ_lt h⟩)),
      matVec (M.opF i h) (u ⟨i, Nat.lt_of_succ_lt h⟩ a) =
        fun x => finSum (U.dim ⟨i + 1, h⟩) (fun b => U.opF i h b a * u ⟨i + 1, h⟩ b x))
    (W : (i : Fin c.length) → Subspace K (M.dim i))
    (hWX : ∀ (i : Fin c.length) (v : Fin (M.dim i) → K), (W i).mem v → (W i).mem (matVec (M.opX i) v))
    (hWF : ∀ (i : ℕ) (h : i + 1 < c.length) (v : Fin (M.dim ⟨i, Nat.lt_of_succ_lt h⟩) → K),
      (W ⟨i, Nat.lt_of_succ_lt h⟩).mem v → (W ⟨i + 1, h⟩).mem (matVec (M.opF i h) v))
    (hDisj : ∀ (i : Fin c.length) (v : Fin (M.dim i) → K),
      InSpan (u i) v → (W i).mem v → v = fun _ => 0)
    (hSum : ∀ (i : Fin c.length) (v : Fin (M.dim i) → K),
      ∃ (v₁ v₂ : Fin (M.dim i) → K), InSpan (u i) v₁ ∧ (W i).mem v₂ ∧
        v = fun x => v₁ x + v₂ x) :
    ∃ (Wrep : Rep K c r), Nonempty (RepIso M (directSumDef U Wrep)) := by
  -- Pick a basis `w i` of `W i` at each vertex `i`
  have hbas : ∀ i : Fin c.length,
      ∃ (k : ℕ) (w : Fin k → Fin (M.dim i) → K),
        k ≤ M.dim i ∧ LinIndep w ∧ ∀ v, (W i).mem v ↔ InSpan w v :=
    fun i => subspace_exists_basis (M.dim i) (W i)
  let dW : Fin c.length → ℕ := fun i => Classical.choose (hbas i)
  let w : (i : Fin c.length) → Fin (dW i) → Fin (M.dim i) → K :=
    fun i => Classical.choose (Classical.choose_spec (hbas i))
  have hwInd : ∀ i, LinIndep (w i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hbas i))).2.1
  have hwSpan : ∀ i v, (W i).mem v ↔ InSpan (w i) v :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hbas i))).2.2
  -- Combined basis `uw i : Fin (U.dim i + dW i) → Fin (M.dim i) → K`
  let uw : (i : Fin c.length) → Fin (U.dim i + dW i) → Fin (M.dim i) → K :=
    fun i t => if ht : t.val < U.dim i then u i ⟨t.val, ht⟩ else w i ⟨t.val - U.dim i, by omega⟩
  have huwInd : ∀ i, LinIndep (uw i) := by
    intro i coef hcoef
    let v₁ : Fin (M.dim i) → K :=
      fun x => finSum (U.dim i) (fun a => coef ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ * u i a x)
    let v₂ : Fin (M.dim i) → K :=
      fun x => finSum (dW i) (fun b => coef ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ * w i b x)
    have hvsum : ∀ x, v₁ x + v₂ x = 0 := by
      intro x
      have hx := congrFun hcoef x
      rw [finSum_split (U.dim i) (dW i)] at hx
      have h1 : finSum (U.dim i) (fun a : Fin (U.dim i) =>
          coef ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ *
          uw i ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ x) = v₁ x := by
        apply finSum_congr; intro a; dsimp only [uw]; rw [dif_pos a.isLt]
      have h2 : finSum (dW i) (fun b : Fin (dW i) =>
          coef ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ *
          uw i ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ x) = v₂ x := by
        apply finSum_congr; intro b; dsimp only [uw]; rw [dif_neg (by omega)]
        have hfin : (⟨U.dim i + b.val - U.dim i, by omega⟩ : Fin (dW i)) = b := Fin.ext (by dsimp only; omega)
        rw [hfin]
      rw [h1, h2] at hx; exact hx
    have hv₁_inU : InSpan (u i) v₁ := ⟨_, rfl⟩
    have hv₂_inW : (W i).mem v₂ := (hwSpan i v₂).2 ⟨_, rfl⟩
    have hv₁_eq_neg : v₁ = fun x => (-1 : K) * v₂ x := by
      funext x; rw [neg_one_mul]
      have := hvsum x
      calc v₁ x = v₁ x + v₂ x - v₂ x := (add_sub_cancel_right _ _).symm
        _ = 0 - v₂ x := by rw [this]
        _ = -v₂ x := zero_sub _
    have hv₁_inW : (W i).mem v₁ := hv₁_eq_neg ▸ (W i).smul_mem (-1) v₂ hv₂_inW
    have hv₁0 : v₁ = fun _ => 0 := hDisj i v₁ hv₁_inU hv₁_inW
    have hv₂0 : v₂ = fun _ => 0 := by
      funext x; have := hvsum x; rw [congrFun hv₁0 x, zero_add] at this; exact this
    have hcoefU := huInd i _ hv₁0
    have hcoefW := hwInd i _ hv₂0
    intro t
    by_cases ht : t.val < U.dim i
    · exact hcoefU ⟨t.val, ht⟩
    · have h1 := hcoefW ⟨t.val - U.dim i, by omega⟩
      have hfin : (⟨U.dim i + (t.val - U.dim i), by omega⟩ : Fin (U.dim i + dW i)) = t :=
        Fin.ext (by dsimp only; omega)
      rwa [hfin] at h1
  have huwSpan : ∀ i v, InSpan (uw i) v := by
    intro i v
    rcases hSum i v with ⟨v₁, v₂, ⟨c₁, rfl⟩, hv₂W, rfl⟩
    rcases (hwSpan i v₂).1 hv₂W with ⟨c₂, rfl⟩
    let coef : Fin (U.dim i + dW i) → K := fun t =>
      if ht : t.val < U.dim i then c₁ ⟨t.val, ht⟩ else c₂ ⟨t.val - U.dim i, by omega⟩
    refine ⟨coef, ?_⟩
    funext x
    rw [finSum_split (U.dim i) (dW i)]
    congr 1
    · apply finSum_congr; intro a; dsimp only [coef, uw]; rw [dif_pos a.isLt, dif_pos a.isLt]
    · apply finSum_congr; intro b; dsimp only [coef, uw]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have hfin : (⟨U.dim i + b.val - U.dim i, by omega⟩ : Fin (dW i)) = b := Fin.ext (by dsimp only; omega)
      rw [hfin]
  -- Extract invertible change-of-basis matrices `P i` and `Q i` at every vertex `i`
  let P : (i : Fin c.length) → Fin (M.dim i) → Fin (U.dim i + dW i) → K :=
    fun i x t => uw i t x
  have hQex : ∀ i, ∃ Q : Fin (U.dim i + dW i) → Fin (M.dim i) → K,
      matMul Q (P i) = matId (U.dim i + dW i) ∧ matMul (P i) Q = matId (M.dim i) :=
    fun i => basis_exists_inv_mat (uw i) (huwInd i) (huwSpan i)
  let Q : (i : Fin c.length) → Fin (U.dim i + dW i) → Fin (M.dim i) → K :=
    fun i => Classical.choose (hQex i)
  have hQP : ∀ i, matMul (Q i) (P i) = matId (U.dim i + dW i) :=
    fun i => (Classical.choose_spec (hQex i)).1
  have hPQ : ∀ i, matMul (P i) (Q i) = matId (M.dim i) :=
    fun i => (Classical.choose_spec (hQex i)).2
  -- Extract induced `opX` and `opF` matrices on `W`
  have hWX_coord : ∀ (i : Fin c.length) (b : Fin (dW i)),
      ∃ coef : Fin (dW i) → K,
        matVec (M.opX i) (w i b) = fun x => finSum (dW i) (fun a => coef a * w i a x) := by
    intro i b
    have hwmem : (W i).mem (w i b) := (hwSpan i (w i b)).2 ⟨stdBasis (dW i) b, by
      funext x
      have h1 : finSum (dW i) (fun a => stdBasis (dW i) b a * w i a x) =
          finSum (dW i) (fun a => if a = b then w i a x else 0) := by
        apply finSum_congr; intro a; dsimp only [stdBasis]; split
        · exact one_mul _
        · exact zero_mul _
      rw [h1, finSum_ite_eq]⟩
    exact (hwSpan i _).1 (hWX i _ hwmem)
  let opXW : (i : Fin c.length) → Fin (dW i) → Fin (dW i) → K :=
    fun i a b => Classical.choose (hWX_coord i b) a
  have hWF_coord : ∀ (i : ℕ) (h : i + 1 < c.length) (b : Fin (dW ⟨i, Nat.lt_of_succ_lt h⟩)),
      ∃ coef : Fin (dW ⟨i + 1, h⟩) → K,
        matVec (M.opF i h) (w ⟨i, Nat.lt_of_succ_lt h⟩ b) =
          fun x => finSum (dW ⟨i + 1, h⟩) (fun a => coef a * w ⟨i + 1, h⟩ a x) := by
    intro i h b
    have hwmem : (W ⟨i, Nat.lt_of_succ_lt h⟩).mem (w ⟨i, Nat.lt_of_succ_lt h⟩ b) :=
      (hwSpan _ _).2 ⟨stdBasis _ b, by
        funext x
        have h1 : finSum (dW ⟨i, Nat.lt_of_succ_lt h⟩) (fun a => stdBasis _ b a * w _ a x) =
            finSum (dW ⟨i, Nat.lt_of_succ_lt h⟩) (fun a => if a = b then w _ a x else 0) := by
          apply finSum_congr; intro a; dsimp only [stdBasis]; split
          · exact one_mul _
          · exact zero_mul _
        rw [h1, finSum_ite_eq]⟩
    exact (hwSpan _ _).1 (hWF i h _ hwmem)
  let opFW : (i : ℕ) → (h : i + 1 < c.length) →
      Fin (dW ⟨i + 1, h⟩) → Fin (dW ⟨i, Nat.lt_of_succ_lt h⟩) → K :=
    fun i h a b => Classical.choose (hWF_coord i h b) a
  -- Key intertwining identities: `M.opX i * P i = P i * blockDiag(U.opX i, opXW i)`
  -- and `M.opF i h * P i = P (i+1) * blockDiag(U.opF i h, opFW i h)`
  have hcommX : ∀ i : Fin c.length,
      matMul (M.opX i) (P i) = matMul (P i) (matBlockDiag (U.opX i) (opXW i)) := by
    intro i; funext x t
    dsimp only [matMul]
    rw [finSum_split (U.dim i) (dW i)]
    by_cases ht : t.val < U.dim i
    · have hL : finSum (M.dim i) (fun y => M.opX i x y * P i y t) =
          matVec (M.opX i) (u i ⟨t.val, ht⟩) x := by
        dsimp only [matVec, P, uw]; apply finSum_congr; intro y; rw [dif_pos ht]
      rw [hL, huX i ⟨t.val, ht⟩]
      have hR1 : finSum (U.dim i) (fun a : Fin (U.dim i) =>
          P i x ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ *
          matBlockDiag (U.opX i) (opXW i) ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ t) =
          finSum (U.dim i) (fun a => U.opX i a ⟨t.val, ht⟩ * u i a x) := by
        apply finSum_congr; intro a
        dsimp only [P, uw, matBlockDiag]
        rw [dif_pos a.isLt, dif_pos a.isLt, dif_pos ht, mul_comm]
      have hR2 : finSum (dW i) (fun b : Fin (dW i) =>
          P i x ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ *
          matBlockDiag (U.opX i) (opXW i) ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ t) = 0 := by
        apply finSum_eq_zero; intro b
        dsimp only [matBlockDiag]; rw [dif_neg (by omega), dif_pos ht, mul_zero]
      rw [hR1, hR2, add_zero]
    · have hL : finSum (M.dim i) (fun y => M.opX i x y * P i y t) =
          matVec (M.opX i) (w i ⟨t.val - U.dim i, by omega⟩) x := by
        dsimp only [matVec, P, uw]; apply finSum_congr; intro y; rw [dif_neg ht]
      rw [hL]
      have hspec := congrFun (Classical.choose_spec (hWX_coord i ⟨t.val - U.dim i, by omega⟩)) x
      rw [hspec]
      have hR1 : finSum (U.dim i) (fun a : Fin (U.dim i) =>
          P i x ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ *
          matBlockDiag (U.opX i) (opXW i) ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ t) = 0 := by
        apply finSum_eq_zero; intro a
        dsimp only [matBlockDiag]; rw [dif_pos a.isLt, dif_neg ht, mul_zero]
      have hR2 : finSum (dW i) (fun b : Fin (dW i) =>
          P i x ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ *
          matBlockDiag (U.opX i) (opXW i) ⟨U.dim i + b.val, Nat.add_lt_add_left b.isLt _⟩ t) =
          finSum (dW i) (fun b => opXW i b ⟨t.val - U.dim i, by omega⟩ * w i b x) := by
        apply finSum_congr; intro b
        dsimp only [P, uw, matBlockDiag]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg ht, mul_comm]
        have hfin : (⟨U.dim i + b.val - U.dim i, by omega⟩ : Fin (dW i)) = b := Fin.ext (by dsimp only; omega)
        rw [hfin]
      rw [hR1, hR2, zero_add]
  have hcommF : ∀ (i : ℕ) (h : i + 1 < c.length),
      matMul (M.opF i h) (P ⟨i, Nat.lt_of_succ_lt h⟩) =
        matMul (P ⟨i + 1, h⟩) (matBlockDiag (U.opF i h) (opFW i h)) := by
    intro i h; funext x t
    dsimp only [matMul]
    rw [finSum_split (U.dim ⟨i + 1, h⟩) (dW ⟨i + 1, h⟩)]
    by_cases ht : t.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩
    · have hL : finSum (M.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun y => M.opF i h x y * P ⟨i, Nat.lt_of_succ_lt h⟩ y t) =
          matVec (M.opF i h) (u ⟨i, Nat.lt_of_succ_lt h⟩ ⟨t.val, ht⟩) x := by
        dsimp only [matVec, P, uw]; apply finSum_congr; intro y; rw [dif_pos ht]
      rw [hL, huF i h ⟨t.val, ht⟩]
      have hR1 : finSum (U.dim ⟨i + 1, h⟩) (fun a : Fin (U.dim ⟨i + 1, h⟩) =>
          P ⟨i + 1, h⟩ x ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ *
          matBlockDiag (U.opF i h) (opFW i h) ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ t) =
          finSum (U.dim ⟨i + 1, h⟩) (fun a => U.opF i h a ⟨t.val, ht⟩ * u ⟨i + 1, h⟩ a x) := by
        apply finSum_congr; intro a
        dsimp only [P, uw, matBlockDiag]
        rw [dif_pos a.isLt, dif_pos a.isLt, dif_pos ht, mul_comm]
      have hR2 : finSum (dW ⟨i + 1, h⟩) (fun b : Fin (dW ⟨i + 1, h⟩) =>
          P ⟨i + 1, h⟩ x ⟨U.dim ⟨i + 1, h⟩ + b.val, Nat.add_lt_add_left b.isLt _⟩ *
          matBlockDiag (U.opF i h) (opFW i h) ⟨U.dim ⟨i + 1, h⟩ + b.val, Nat.add_lt_add_left b.isLt _⟩ t) = 0 := by
        apply finSum_eq_zero; intro b
        dsimp only [matBlockDiag]; rw [dif_neg (by omega), dif_pos ht, mul_zero]
      rw [hR1, hR2, add_zero]
    · have hL : finSum (M.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun y => M.opF i h x y * P ⟨i, Nat.lt_of_succ_lt h⟩ y t) =
          matVec (M.opF i h) (w ⟨i, Nat.lt_of_succ_lt h⟩ ⟨t.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩) x := by
        dsimp only [matVec, P, uw]; apply finSum_congr; intro y; rw [dif_neg ht]
      rw [hL]
      have hspec := congrFun (Classical.choose_spec (hWF_coord i h ⟨t.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩)) x
      rw [hspec]
      have hR1 : finSum (U.dim ⟨i + 1, h⟩) (fun a : Fin (U.dim ⟨i + 1, h⟩) =>
          P ⟨i + 1, h⟩ x ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ *
          matBlockDiag (U.opF i h) (opFW i h) ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ t) = 0 := by
        apply finSum_eq_zero; intro a
        dsimp only [matBlockDiag]; rw [dif_pos a.isLt, dif_neg ht, mul_zero]
      have hR2 : finSum (dW ⟨i + 1, h⟩) (fun b : Fin (dW ⟨i + 1, h⟩) =>
          P ⟨i + 1, h⟩ x ⟨U.dim ⟨i + 1, h⟩ + b.val, Nat.add_lt_add_left b.isLt _⟩ *
          matBlockDiag (U.opF i h) (opFW i h) ⟨U.dim ⟨i + 1, h⟩ + b.val, Nat.add_lt_add_left b.isLt _⟩ t) =
          finSum (dW ⟨i + 1, h⟩) (fun b => opFW i h b ⟨t.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩ * w ⟨i + 1, h⟩ b x) := by
        apply finSum_congr; intro b
        dsimp only [P, uw, matBlockDiag]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg ht, mul_comm]
        have hfin : (⟨U.dim ⟨i + 1, h⟩ + b.val - U.dim ⟨i + 1, h⟩, by omega⟩ : Fin (dW ⟨i + 1, h⟩)) = b :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
      rw [hR1, hR2, zero_add]
  -- Deduce `Wrep` relations by conjugating `M`'s relations with `Q` and `P`!
  have hblk_eq : ∀ {m₁ n₁ m₂ n₂ : ℕ} {A₁ B₁ : Fin m₁ → Fin n₁ → K} {A₂ B₂ : Fin m₂ → Fin n₂ → K},
      matBlockDiag A₁ A₂ = matBlockDiag B₁ B₂ → A₂ = B₂ := by
    intro m₁ n₁ m₂ n₂ A₁ B₁ A₂ B₂ h
    funext a b
    have hval := congrFun (congrFun h ⟨m₁ + a.val, Nat.add_lt_add_left a.isLt m₁⟩)
      ⟨n₁ + b.val, Nat.add_lt_add_left b.isLt n₁⟩
    dsimp only [matBlockDiag] at hval
    rw [dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega)] at hval
    have ha : (⟨m₁ + a.val - m₁, by omega⟩ : Fin m₂) = a := Fin.ext (by dsimp only; omega)
    have hb : (⟨n₁ + b.val - n₁, by omega⟩ : Fin n₂) = b := Fin.ext (by dsimp only; omega)
    rwa [ha, hb] at hval
  have hnilpW : ∀ i, matPow (opXW i) r = matZero (dW i) (dW i) := by
    intro i
    have hpow : ∀ k : ℕ, matMul (matPow (M.opX i) k) (P i) =
        matMul (P i) (matPow (matBlockDiag (U.opX i) (opXW i)) k) := by
      intro k
      induction k with
      | zero => dsimp only [matPow]; rw [matMul_id_left, matMul_id_right]
      | succ k ih =>
        dsimp only [matPow]
        rw [matMul_assoc, ih, ← matMul_assoc, hcommX i, matMul_assoc]
    have h1 := hpow r
    rw [M.nilpX i, matMul_zero_left, matBlockDiag_pow] at h1
    have h2 := congrArg (matMul (Q i)) h1
    rw [matMul_zero_right, ← matMul_assoc, hQP i, matMul_id_left, ← matBlockDiag_zero] at h2
    exact hblk_eq h2.symm
  have hcommW : ∀ (i : ℕ) (h : i + 1 < c.length),
      matMul (opFW i h) (opXW ⟨i, Nat.lt_of_succ_lt h⟩) =
        matMul (opXW ⟨i + 1, h⟩) (opFW i h) := by
    intro i h
    have h1 : matMul (P ⟨i + 1, h⟩) (matBlockDiag (matMul (U.opF i h) (U.opX ⟨i, Nat.lt_of_succ_lt h⟩))
          (matMul (opFW i h) (opXW ⟨i, Nat.lt_of_succ_lt h⟩))) =
        matMul (P ⟨i + 1, h⟩) (matBlockDiag (matMul (U.opX ⟨i + 1, h⟩) (U.opF i h))
          (matMul (opXW ⟨i + 1, h⟩) (opFW i h))) := by
      rw [← matBlockDiag_mul, ← matBlockDiag_mul, ← matMul_assoc, ← hcommF i h, matMul_assoc,
          ← hcommX ⟨i, Nat.lt_of_succ_lt h⟩, ← matMul_assoc, M.comm i h, matMul_assoc,
          hcommF i h, ← matMul_assoc, hcommX ⟨i + 1, h⟩, matMul_assoc]
    have h2 := congrArg (matMul (Q ⟨i + 1, h⟩)) h1
    rw [← matMul_assoc, ← matMul_assoc, hQP ⟨i + 1, h⟩, matMul_id_left, matMul_id_left] at h2
    exact hblk_eq h2
  have hkupW : ∀ (i : ℕ) (hi : i < c.length) (hEnd : i + c[i]'hi < c.length),
      pathComp opFW i (c[i]'hi) hEnd = matZero (dW ⟨i + c[i]'hi, hEnd⟩) (dW ⟨i, hi⟩) := by
    intro i hi hEnd
    have hpath : ∀ (len : ℕ) (hE : i + len < c.length),
        matMul (pathComp M.opF i len hE) (P ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i len) hE⟩) =
          matMul (P ⟨i + len, hE⟩) (matBlockDiag (pathComp U.opF i len hE) (pathComp opFW i len hE)) := by
      intro len
      induction len with
      | zero =>
        intro hE; dsimp only [pathComp]
        have hid : matBlockDiag (matId (K := K) (U.dim ⟨i, hE⟩)) (matId (dW ⟨i, hE⟩)) =
            matId (U.dim ⟨i, hE⟩ + dW ⟨i, hE⟩) := matBlockDiag_id _ _
        rw [hid]
        exact (matMul_id_left (P ⟨i, hE⟩)).trans (matMul_id_right (P ⟨i, hE⟩)).symm
      | succ len ih =>
        intro hE; dsimp only [pathComp]
        rw [matMul_assoc, ih (by omega), ← matMul_assoc, hcommF (i + len) (by omega),
            matMul_assoc, matBlockDiag_mul]; rfl
    have h1 := hpath (c[i]'hi) hEnd
    rw [M.kupischRel i hi hEnd, matMul_zero_left] at h1
    have h2 := congrArg (matMul (Q ⟨i + c[i]'hi, hEnd⟩)) h1
    rw [matMul_zero_right, ← matMul_assoc, hQP ⟨i + c[i]'hi, hEnd⟩, matMul_id_left, ← matBlockDiag_zero] at h2
    exact hblk_eq h2.symm
  let Wrep : Rep K c r := {
    dim := dW
    opX := opXW
    opF := opFW
    nilpX := hnilpW
    comm := hcommW
    kupischRel := hkupW
  }
  refine ⟨Wrep, ⟨{
    toHom := {
      map := Q
      commX := fun i => by
        have h := congrArg (fun M' => matMul (Q i) (matMul M' (Q i))) (hcommX i)
        simp only [matMul_assoc] at h
        rw [hPQ i, matMul_id_right] at h
        rw [← matMul_assoc (Q i) (P i), hQP i, matMul_id_left] at h
        exact h
      commF := fun i h => by
        have h1 := congrArg (fun M' => matMul (Q ⟨i + 1, h⟩) (matMul M' (Q ⟨i, Nat.lt_of_succ_lt h⟩)))
          (hcommF i h)
        simp only [matMul_assoc] at h1
        rw [hPQ ⟨i, Nat.lt_of_succ_lt h⟩, matMul_id_right] at h1
        rw [← matMul_assoc (Q ⟨i + 1, h⟩) (P ⟨i + 1, h⟩), hQP ⟨i + 1, h⟩, matMul_id_left] at h1
        exact h1
    }
    invHom := {
      map := P
      commX := fun i => (hcommX i).symm
      commF := fun i h => (hcommF i h).symm
    }
    left_inv := hPQ
    right_inv := hQP
  }⟩⟩

/-- Corollary of `rep_split_of_complementary`: if `M` is indecomposable and `0 < U.totalDim`,
then `M ≅ U`! -/
private lemma rep_iso_of_indec_split {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    {M U Wrep : Rep K c r} (hM : IsIndecomposable M) (hUpos : 0 < U.totalDim)
    (iso : RepIso M (directSumDef U Wrep)) : Nonempty (RepIso M U) := by
  have hW0 : Wrep.totalDim = 0 := by
    rcases hM.2 U Wrep (directSumDef U Wrep) (isDirectSum_directSumDef U Wrep) ⟨iso⟩ with h1 | h2
    · omega
    · exact h2
  have hWdim : ∀ i : Fin c.length, Wrep.dim i = 0 :=
    (finSum_nat_eq_zero_iff c.length Wrep.dim).1 hW0
  let e : RepIso (directSumDef U Wrep) U := {
    toHom := {
      map := fun i a b => if a.val = b.val then 1 else 0
      commX := fun i => by
        funext a b; dsimp only [matMul, directSumDef, matBlockDiag]
        have hb : b.val < U.dim i := by have := hWdim i; have hb' := b.isLt; dsimp only [directSumDef] at hb'; omega
        have h1 : finSum (U.dim i + Wrep.dim i) (fun t =>
            (if a.val = t.val then (1 : K) else 0) *
            (if ht : t.val < U.dim i then
              if hb' : b.val < U.dim i then U.opX i ⟨t.val, ht⟩ ⟨b.val, hb'⟩ else 0
            else if hb' : b.val < U.dim i then 0 else Wrep.opX i ⟨t.val - U.dim i, by omega⟩ ⟨b.val - U.dim i, by omega⟩)) =
            U.opX i a ⟨b.val, hb⟩ := by
          have ha : a.val < U.dim i + Wrep.dim i := by omega
          have hcongr : finSum (U.dim i + Wrep.dim i) (fun t =>
              (if a.val = t.val then (1 : K) else 0) *
              (if ht : t.val < U.dim i then
                if hb' : b.val < U.dim i then U.opX i ⟨t.val, ht⟩ ⟨b.val, hb'⟩ else 0
              else if hb' : b.val < U.dim i then 0 else Wrep.opX i ⟨t.val - U.dim i, by omega⟩ ⟨b.val - U.dim i, by omega⟩)) =
              finSum (U.dim i + Wrep.dim i) (fun t =>
                if (⟨a.val, ha⟩ : Fin (U.dim i + Wrep.dim i)) = t then
                  if ht : t.val < U.dim i then
                    if hb' : b.val < U.dim i then U.opX i ⟨t.val, ht⟩ ⟨b.val, hb'⟩ else 0
                  else 0
                else 0) := by
            apply finSum_congr; intro t
            by_cases hat : a.val = t.val
            · have htlt : t.val < U.dim i := by omega
              rw [if_pos hat, one_mul, if_pos (Fin.ext hat), dif_pos htlt, dif_pos hb, dif_pos htlt, dif_pos hb]
            · rw [if_neg hat, zero_mul, if_neg (fun h => hat (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq', dif_pos a.isLt, dif_pos hb]
        have h2 : finSum (U.dim i) (fun t =>
            U.opX i a t * (if t.val = b.val then (1 : K) else 0)) =
            U.opX i a ⟨b.val, hb⟩ := by
          have hcongr : finSum (U.dim i) (fun t => U.opX i a t * (if t.val = b.val then (1 : K) else 0)) =
              finSum (U.dim i) (fun t => if t = ⟨b.val, hb⟩ then U.opX i a t else 0) := by
            apply finSum_congr; intro t
            by_cases htb : t.val = b.val
            · rw [if_pos htb, mul_one, if_pos (Fin.ext htb)]
            · rw [if_neg htb, mul_zero, if_neg (fun h => htb (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq]
        rw [h1, h2]
      commF := fun i h => by
        funext a b; dsimp only [matMul, directSumDef, matBlockDiag]
        have hb : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ := by
          have := hWdim ⟨i, Nat.lt_of_succ_lt h⟩; have hb' := b.isLt; dsimp only [directSumDef] at hb'; omega
        have h1 : finSum (U.dim ⟨i + 1, h⟩ + Wrep.dim ⟨i + 1, h⟩) (fun t =>
            (if a.val = t.val then (1 : K) else 0) *
            (if ht : t.val < U.dim ⟨i + 1, h⟩ then
              if hb' : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then U.opF i h ⟨t.val, ht⟩ ⟨b.val, hb'⟩ else 0
            else if hb' : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then 0 else Wrep.opF i h ⟨t.val - U.dim ⟨i + 1, h⟩, by omega⟩ ⟨b.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩)) =
            U.opF i h a ⟨b.val, hb⟩ := by
          have ha : a.val < U.dim ⟨i + 1, h⟩ + Wrep.dim ⟨i + 1, h⟩ := by omega
          have hcongr : finSum (U.dim ⟨i + 1, h⟩ + Wrep.dim ⟨i + 1, h⟩) (fun t =>
              (if a.val = t.val then (1 : K) else 0) *
              (if ht : t.val < U.dim ⟨i + 1, h⟩ then
                if hb' : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then U.opF i h ⟨t.val, ht⟩ ⟨b.val, hb'⟩ else 0
              else if hb' : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then 0 else Wrep.opF i h ⟨t.val - U.dim ⟨i + 1, h⟩, by omega⟩ ⟨b.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩)) =
              finSum (U.dim ⟨i + 1, h⟩ + Wrep.dim ⟨i + 1, h⟩) (fun t =>
                if (⟨a.val, ha⟩ : Fin (U.dim ⟨i + 1, h⟩ + Wrep.dim ⟨i + 1, h⟩)) = t then
                  if ht : t.val < U.dim ⟨i + 1, h⟩ then
                    if hb' : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then U.opF i h ⟨t.val, ht⟩ ⟨b.val, hb'⟩ else 0
                  else 0
                else 0) := by
            apply finSum_congr; intro t
            by_cases hat : a.val = t.val
            · have htlt : t.val < U.dim ⟨i + 1, h⟩ := by omega
              rw [if_pos hat, one_mul, if_pos (Fin.ext hat), dif_pos htlt, dif_pos hb, dif_pos htlt, dif_pos hb]
            · rw [if_neg hat, zero_mul, if_neg (fun h => hat (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq', dif_pos a.isLt, dif_pos hb]
        have h2 : finSum (U.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
            U.opF i h a t * (if t.val = b.val then (1 : K) else 0)) =
            U.opF i h a ⟨b.val, hb⟩ := by
          have hcongr : finSum (U.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
              U.opF i h a t * (if t.val = b.val then (1 : K) else 0)) =
              finSum (U.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t => if t = ⟨b.val, hb⟩ then U.opF i h a t else 0) := by
            apply finSum_congr; intro t
            by_cases htb : t.val = b.val
            · rw [if_pos htb, mul_one, if_pos (Fin.ext htb)]
            · rw [if_neg htb, mul_zero, if_neg (fun h => htb (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq]
        rw [h1, h2]
    }
    invHom := {
      map := fun i a b => if a.val = b.val then 1 else 0
      commX := fun i => by
        funext a b; dsimp only [matMul, directSumDef, matBlockDiag]
        have ha : a.val < U.dim i := by have := hWdim i; have ha' := a.isLt; dsimp only [directSumDef] at ha'; omega
        have h1 : finSum (U.dim i) (fun t =>
            (if a.val = t.val then (1 : K) else 0) * U.opX i t b) = U.opX i ⟨a.val, ha⟩ b := by
          have hcongr : finSum (U.dim i) (fun t => (if a.val = t.val then (1 : K) else 0) * U.opX i t b) =
              finSum (U.dim i) (fun t => if (⟨a.val, ha⟩ : Fin (U.dim i)) = t then U.opX i t b else 0) := by
            apply finSum_congr; intro t
            by_cases hat : a.val = t.val
            · rw [if_pos hat, one_mul, if_pos (Fin.ext hat)]
            · rw [if_neg hat, zero_mul, if_neg (fun h => hat (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq']
        have h2 : finSum (U.dim i + Wrep.dim i) (fun t =>
            (if ha' : a.val < U.dim i then
              if ht : t.val < U.dim i then U.opX i ⟨a.val, ha'⟩ ⟨t.val, ht⟩ else 0
            else if ht : t.val < U.dim i then 0 else Wrep.opX i ⟨a.val - U.dim i, by omega⟩ ⟨t.val - U.dim i, by omega⟩) *
            (if t.val = b.val then (1 : K) else 0)) = U.opX i ⟨a.val, ha⟩ b := by
          have hb : b.val < U.dim i + Wrep.dim i := by omega
          have hcongr : finSum (U.dim i + Wrep.dim i) (fun t =>
              (if ha' : a.val < U.dim i then
                if ht : t.val < U.dim i then U.opX i ⟨a.val, ha'⟩ ⟨t.val, ht⟩ else 0
              else if ht : t.val < U.dim i then 0 else Wrep.opX i ⟨a.val - U.dim i, by omega⟩ ⟨t.val - U.dim i, by omega⟩) *
              (if t.val = b.val then (1 : K) else 0)) =
              finSum (U.dim i + Wrep.dim i) (fun t =>
                if t = ⟨b.val, hb⟩ then
                  if ht : t.val < U.dim i then U.opX i ⟨a.val, ha⟩ ⟨t.val, ht⟩ else 0
                else 0) := by
            apply finSum_congr; intro t
            by_cases htb : t.val = b.val
            · rw [if_pos htb, mul_one, if_pos (Fin.ext htb), dif_pos ha]
            · rw [if_neg htb, mul_zero, if_neg (fun h => htb (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq, dif_pos b.isLt]
        rw [h1, h2]
      commF := fun i h => by
        funext a b; dsimp only [matMul, directSumDef, matBlockDiag]
        have ha : a.val < U.dim ⟨i + 1, h⟩ := by have := hWdim ⟨i + 1, h⟩; have ha' := a.isLt; dsimp only [directSumDef] at ha'; omega
        have h1 : finSum (U.dim ⟨i + 1, h⟩) (fun t =>
            (if a.val = t.val then (1 : K) else 0) * U.opF i h t b) = U.opF i h ⟨a.val, ha⟩ b := by
          have hcongr : finSum (U.dim ⟨i + 1, h⟩) (fun t => (if a.val = t.val then (1 : K) else 0) * U.opF i h t b) =
              finSum (U.dim ⟨i + 1, h⟩) (fun t => if (⟨a.val, ha⟩ : Fin (U.dim ⟨i + 1, h⟩)) = t then U.opF i h t b else 0) := by
            apply finSum_congr; intro t
            by_cases hat : a.val = t.val
            · rw [if_pos hat, one_mul, if_pos (Fin.ext hat)]
            · rw [if_neg hat, zero_mul, if_neg (fun h => hat (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq']
        have h2 : finSum (U.dim ⟨i, Nat.lt_of_succ_lt h⟩ + Wrep.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
            (if ha' : a.val < U.dim ⟨i + 1, h⟩ then
              if ht : t.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then U.opF i h ⟨a.val, ha'⟩ ⟨t.val, ht⟩ else 0
            else if ht : t.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then 0 else Wrep.opF i h ⟨a.val - U.dim ⟨i + 1, h⟩, by omega⟩ ⟨t.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩) *
            (if t.val = b.val then (1 : K) else 0)) = U.opF i h ⟨a.val, ha⟩ b := by
          have hb : b.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ + Wrep.dim ⟨i, Nat.lt_of_succ_lt h⟩ := by omega
          have hcongr : finSum (U.dim ⟨i, Nat.lt_of_succ_lt h⟩ + Wrep.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
              (if ha' : a.val < U.dim ⟨i + 1, h⟩ then
                if ht : t.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then U.opF i h ⟨a.val, ha'⟩ ⟨t.val, ht⟩ else 0
              else if ht : t.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then 0 else Wrep.opF i h ⟨a.val - U.dim ⟨i + 1, h⟩, by omega⟩ ⟨t.val - U.dim ⟨i, Nat.lt_of_succ_lt h⟩, by omega⟩) *
              (if t.val = b.val then (1 : K) else 0)) =
              finSum (U.dim ⟨i, Nat.lt_of_succ_lt h⟩ + Wrep.dim ⟨i, Nat.lt_of_succ_lt h⟩) (fun t =>
                if t = ⟨b.val, hb⟩ then
                  if ht : t.val < U.dim ⟨i, Nat.lt_of_succ_lt h⟩ then U.opF i h ⟨a.val, ha⟩ ⟨t.val, ht⟩ else 0
                else 0) := by
            apply finSum_congr; intro t
            by_cases htb : t.val = b.val
            · rw [if_pos htb, mul_one, if_pos (Fin.ext htb), dif_pos ha]
            · rw [if_neg htb, mul_zero, if_neg (fun h => htb (congrArg Fin.val h))]
          rw [hcongr, finSum_ite_eq, dif_pos b.isLt]
        rw [h1, h2]
    }
    left_inv := fun i => by
      funext a b; dsimp only [matMul, matId, directSumDef]
      have ha : a.val < U.dim i := by have := hWdim i; have ha' := a.isLt; dsimp only [directSumDef] at ha'; omega
      have hcongr : finSum (U.dim i) (fun t => (if a.val = t.val then (1 : K) else 0) * (if t.val = b.val then 1 else 0)) =
          finSum (U.dim i) (fun t => if (⟨a.val, ha⟩ : Fin (U.dim i)) = t then (if t.val = b.val then (1 : K) else 0) else 0) := by
        apply finSum_congr; intro t
        by_cases hat : a.val = t.val
        · rw [if_pos hat, one_mul, if_pos (Fin.ext hat)]
        · rw [if_neg hat, zero_mul, if_neg (fun h => hat (congrArg Fin.val h))]
      rw [hcongr, finSum_ite_eq']
      change (if a.val = b.val then (1 : K) else 0) = if a = b then 1 else 0
      by_cases hab : a.val = b.val
      · have heq : a = b := Fin.ext hab
        rw [if_pos hab, if_pos heq]
      · have hne : a ≠ b := fun h => hab (congrArg Fin.val h)
        rw [if_neg hab, if_neg hne]
    right_inv := fun i => by
      funext a b; dsimp only [matMul, matId, directSumDef]
      have ha : a.val < U.dim i + Wrep.dim i := by omega
      have hcongr : finSum (U.dim i + Wrep.dim i) (fun t => (if a.val = t.val then (1 : K) else 0) * (if t.val = b.val then 1 else 0)) =
          finSum (U.dim i + Wrep.dim i) (fun t => if (⟨a.val, ha⟩ : Fin (U.dim i + Wrep.dim i)) = t then (if t.val = b.val then (1 : K) else 0) else 0) := by
        apply finSum_congr; intro t
        by_cases hat : a.val = t.val
        · rw [if_pos hat, one_mul, if_pos (Fin.ext hat)]
        · rw [if_neg hat, zero_mul, if_neg (fun h => hat (congrArg Fin.val h))]
      rw [hcongr, finSum_ite_eq']
      change (if a.val = b.val then (1 : K) else 0) = if a = b then 1 else 0
      by_cases hab : a.val = b.val
      · have heq : a = b := Fin.ext hab
        rw [if_pos hab, if_pos heq]
      · have hne : a ≠ b := fun h => hab (congrArg Fin.val h)
        rw [if_neg hab, if_neg hne]
  }
  exact ⟨repIsoTrans iso e⟩

/-! ## Section 3: Part 1 — Monotonicity of Representation-Finiteness -/

private def matCast {K : Type} {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Fin m₁ → Fin n₁ → K) : Fin m₂ → Fin n₂ → K :=
  fun i j => A ⟨i.val, hm.symm ▸ i.isLt⟩ ⟨j.val, hn.symm ▸ j.isLt⟩

private lemma matCast_mul {K : Type} [Semiring K] {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (A : Fin m₁ → Fin k₁ → K) (B : Fin k₁ → Fin n₁ → K) :
    matMul (matCast hm hk A) (matCast hk hn B) = matCast hm hn (matMul A B) := by
  subst hm; subst hk; subst hn; rfl

private lemma matCast_id {K : Type} [Zero K] [One K] {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    matCast hm hm (matId (K := K) m₁) = matId m₂ := by
  subst hm; rfl

private lemma matCast_zero {K : Type} [Zero K] {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) :
    matCast hm hn (matZero (K := K) m₁ n₁) = matZero m₂ n₂ := by
  subst hm; subst hn; rfl

private lemma matCast_pow {K : Type} [Semiring K] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (A : Fin m₁ → Fin m₁ → K) (k : ℕ) :
    matPow (matCast hm hm A) k = matCast hm hm (matPow A k) := by
  subst hm; rfl

private lemma matCast_id_mul {K : Type} [Semiring K] {m₁ m₂ n : ℕ} (hm : m₁ = m₂)
    (A : Fin m₁ → Fin n → K) :
    matMul (matCast hm rfl (matId m₁)) A = matCast hm rfl A := by
  subst hm; exact matMul_id_left A

private lemma matCast_mul_id {K : Type} [Semiring K] {m n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (A : Fin m → Fin n₁ → K) :
    matMul A (matCast rfl hn (matId n₁)) = matCast rfl hn A := by
  subst hn; exact matMul_id_right A

private lemma matCast_eq_rec {K : Type} {m n : ℕ} (h : m = n) (A : Fin m → Fin m → K) :
    matCast h h A = (h ▸ A : Fin n → Fin n → K) := by
  subst h; rfl

private lemma truncKupisch_length (c : List ℕ) (a m : ℕ) :
    (truncKupisch c a m).length = m := by
  dsimp only [truncKupisch]; exact List.length_ofFn

private def zeroRep (K : Type) [Field K] (c : List ℕ) (r : ℕ) : Rep K c r where
  dim _ := 0
  opX _ := matZero 0 0
  opF _ _ := matZero 0 0
  nilpX _ := by funext a; exact Fin.elim0 a
  comm _ _ := by funext a; exact Fin.elim0 a
  kupischRel _ _ _ := by funext a; exact Fin.elim0 a

private lemma matPow_eq_zero_of_le {K : Type} [Semiring K] {n : ℕ}
    (A : Fin n → Fin n → K) {r' r : ℕ} (h : matPow A r' = matZero n n) (hle : r' ≤ r) :
    matPow A r = matZero n n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact h
  | succ d ih =>
    have hstep : r' + (d + 1) = (r' + d) + 1 := by omega
    rw [hstep]
    dsimp only [matPow]
    rw [ih (Nat.le_add_right r' d), matMul_zero_right]

private lemma pathComp_eq_zero_of_le {K : Type} [Semiring K] {n : ℕ} {dim : Fin n → ℕ}
    (opF : (i : ℕ) → (h : i + 1 < n) → Fin (dim ⟨i + 1, h⟩) → Fin (dim ⟨i, Nat.lt_of_succ_lt h⟩) → K)
    (i len₁ len₂ : ℕ) (hle : len₁ ≤ len₂) (hEnd₂ : i + len₂ < n)
    (h0 : pathComp opF i len₁ (by omega) = matZero (dim ⟨i + len₁, by omega⟩) (dim ⟨i, by omega⟩)) :
    pathComp opF i len₂ hEnd₂ = matZero (dim ⟨i + len₂, hEnd₂⟩) (dim ⟨i, by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact h0
  | succ d ih =>
    have hEq : pathComp opF i (len₁ + (d + 1)) hEnd₂ =
        matMul (opF (i + (len₁ + d)) (by omega)) (pathComp opF i (len₁ + d) (by omega)) := rfl
    rw [hEq, ih (Nat.le_add_right len₁ d) (by omega) h0, matMul_zero_right]
    rfl

/-- Canonical isomorphism `S ≅ directSumDef S₁ S₂` whenever `IsDirectSum S₁ S₂ S`. -/
private def isoOfIsDirectSum {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    {S₁ S₂ S : Rep K c r} (hS : IsDirectSum S₁ S₂ S) :
    RepIso S (directSumDef S₁ S₂) := by
  let hdim : ∀ i : Fin c.length, S.dim i = S₁.dim i + S₂.dim i := Classical.choose hS
  have hspec := Classical.choose_spec hS
  have hX : ∀ i : Fin c.length,
      matCast (hdim i) (hdim i) (S.opX i) = matBlockDiag (S₁.opX i) (S₂.opX i) :=
    fun i => (matCast_eq_rec (hdim i) (S.opX i)).trans (hspec.1 i)
  have hF : ∀ (i : ℕ) (h : i + 1 < c.length),
      matCast (hdim ⟨i + 1, h⟩) (hdim ⟨i, Nat.lt_of_succ_lt h⟩) (S.opF i h) =
        matBlockDiag (S₁.opF i h) (S₂.opF i h) := by
    intro i h
    funext a b
    dsimp only [matCast]
    exact hspec.2 i h ⟨a.val, (hdim ⟨i + 1, h⟩).symm ▸ a.isLt⟩ ⟨b.val, (hdim ⟨i, Nat.lt_of_succ_lt h⟩).symm ▸ b.isLt⟩
  exact {
    toHom := {
      map := fun i => matCast (hdim i) rfl (matId (S.dim i))
      commX := fun i => by
        dsimp only [directSumDef]
        rw [← hX i, matCast_id_mul, matCast_mul, matMul_id_right]
      commF := fun i h => by
        dsimp only [directSumDef]
        rw [← hF i h, matCast_id_mul, matCast_mul, matMul_id_right]
    }
    invHom := {
      map := fun i => matCast rfl (hdim i) (matId (S.dim i))
      commX := fun i => by
        dsimp only [directSumDef]
        rw [← hX i, matCast_mul, matMul_id_left, matCast_mul_id]
      commF := fun i h => by
        dsimp only [directSumDef]
        rw [← hF i h, matCast_mul, matMul_id_left, matCast_mul_id]
    }
    left_inv := fun i => by dsimp only [directSumDef]; rw [matCast_mul, matMul_id_left, matCast_id]
    right_inv := fun i => by dsimp only [directSumDef]; rw [matCast_mul, matMul_id_left, matCast_id]
  }

/-- Full-and-faithful embedding of `Rep K c' r'` into `Rep K c r` when `c' ≤ c` and `r' ≤ r`. -/
private def liftQuot {K : Type} [Field K] {c c' : List ℕ} {r r' : ℕ}
    (hlen : c'.length = c.length)
    (hc : ∀ (i : ℕ) (hi : i < c.length), c'[i]'(by omega) ≤ c[i]'hi)
    (hrr : r' ≤ r) (M : Rep K c' r') : Rep K c r where
  dim i := M.dim ⟨i.val, by omega⟩
  opX i := M.opX ⟨i.val, by omega⟩
  opF i h := M.opF i (by omega)
  nilpX i := matPow_eq_zero_of_le _ (M.nilpX ⟨i.val, by omega⟩) hrr
  comm i h := M.comm i (by omega)
  kupischRel i hi hEnd := by
    have hle := hc i hi
    have hcomp : ∀ (len : ℕ) (hE : i + len < c.length),
        pathComp (dim := fun t : Fin c.length => M.dim ⟨t.val, by omega⟩)
          (fun t ht => M.opF t (by omega)) i len hE =
          pathComp M.opF i len (by omega) := by
      intro len; induction len with
      | zero => intro _; rfl
      | succ len ih => intro hE; dsimp only [pathComp]; rw [ih (by omega)]
    rw [hcomp]
    exact pathComp_eq_zero_of_le M.opF i (c'[i]'(by omega)) (c[i]'hi) hle (by omega)
      (M.kupischRel i (by omega) (by omega))

private lemma liftQuot_totalDim {K : Type} [Field K] {c c' : List ℕ} {r r' : ℕ}
    (hlen : c'.length = c.length)
    (hc : ∀ (i : ℕ) (hi : i < c.length), c'[i]'(by omega) ≤ c[i]'hi)
    (hrr : r' ≤ r) (M : Rep K c' r') :
    (liftQuot hlen hc hrr M).totalDim = M.totalDim := by
  dsimp only [Rep.totalDim, liftQuot]
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin b → ℕ),
      finSum a (fun i => f ⟨i.val, hab ▸ i.isLt⟩) = finSum b f := by
    intro a b hab f; subst hab; rfl
  exact hcast hlen.symm M.dim

private def liftQuot_iso_of {K : Type} [Field K] {c c' : List ℕ} {r r' : ℕ}
    (hlen : c'.length = c.length)
    (hc : ∀ (i : ℕ) (hi : i < c.length), c'[i]'(by omega) ≤ c[i]'hi)
    (hrr : r' ≤ r) {M N : Rep K c' r'}
    (e : RepIso (liftQuot hlen hc hrr M) (liftQuot hlen hc hrr N)) : RepIso M N where
  toHom := {
    map := fun i => e.toHom.map ⟨i.val, by omega⟩
    commX := fun i => e.toHom.commX ⟨i.val, by omega⟩
    commF := fun i h => e.toHom.commF i (by omega)
  }
  invHom := {
    map := fun i => e.invHom.map ⟨i.val, by omega⟩
    commX := fun i => e.invHom.commX ⟨i.val, by omega⟩
    commF := fun i h => e.invHom.commF i (by omega)
  }
  left_inv i := e.left_inv ⟨i.val, by omega⟩
  right_inv i := e.right_inv ⟨i.val, by omega⟩

private lemma liftQuot_indec {K : Type} [Field K] {c c' : List ℕ} {r r' : ℕ}
    (hlen : c'.length = c.length)
    (hc : ∀ (i : ℕ) (hi : i < c.length), c'[i]'(by omega) ≤ c[i]'hi)
    (hrr : r' ≤ r) {M : Rep K c' r'} (hM : IsIndecomposable M) :
    IsIndecomposable (liftQuot hlen hc hrr M) := by
  refine ⟨by rw [liftQuot_totalDim]; exact hM.1, ?_⟩
  intro S₁ S₂ S hS ⟨iso⟩
  let e : RepIso (liftQuot hlen hc hrr M) (directSumDef S₁ S₂) :=
    repIsoTrans iso (isoOfIsDirectSum hS)
  have hblk_zero : ∀ {m₁ n₁ m₂ n₂ : ℕ} {A₁ : Fin m₁ → Fin n₁ → K} {A₂ : Fin m₂ → Fin n₂ → K},
      matBlockDiag A₁ A₂ = matZero (m₁ + m₂) (n₁ + n₂) →
      A₁ = matZero m₁ n₁ ∧ A₂ = matZero m₂ n₂ := by
    intro m₁ n₁ m₂ n₂ A₁ A₂ h0
    constructor
    · funext a b
      have h := congrFun (congrFun h0 ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩)
        ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)⟩
      dsimp only [matBlockDiag, matZero] at h
      rwa [dif_pos a.isLt, dif_pos b.isLt] at h
    · funext a b
      have h := congrFun (congrFun h0 ⟨m₁ + a.val, Nat.add_lt_add_left a.isLt m₁⟩)
        ⟨n₁ + b.val, Nat.add_lt_add_left b.isLt n₁⟩
      dsimp only [matBlockDiag, matZero] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      have ha : (⟨m₁ + a.val - m₁, by omega⟩ : Fin m₂) = a := Fin.ext (by dsimp only; omega)
      have hb : (⟨n₁ + b.val - n₁, by omega⟩ : Fin n₂) = b := Fin.ext (by dsimp only; omega)
      rwa [ha, hb] at h
  have hX_pow : ∀ (i : Fin c.length) (k : ℕ),
      matMul (e.toHom.map i) (matPow ((liftQuot hlen hc hrr M).opX i) k) =
        matMul (matPow ((directSumDef S₁ S₂).opX i) k) (e.toHom.map i) := by
    intro i k; induction k with
    | zero => dsimp only [matPow]; rw [matMul_id_left, matMul_id_right]
    | succ k ih =>
      dsimp only [matPow]
      rw [← matMul_assoc, e.toHom.commX i, matMul_assoc, ih, ← matMul_assoc]
  have hnilp12 : ∀ i : Fin c.length,
      matPow (S₁.opX i) r' = matZero (S₁.dim i) (S₁.dim i) ∧
      matPow (S₂.opX i) r' = matZero (S₂.dim i) (S₂.dim i) := by
    intro i
    have h1 := hX_pow i r'
    have hM0 : matPow ((liftQuot hlen hc hrr M).opX i) r' = matZero _ _ := M.nilpX ⟨i.val, by omega⟩
    rw [hM0, matMul_zero_right] at h1
    have h2 := congrArg (fun X => matMul X (e.invHom.map i)) h1
    rw [matMul_zero_left, matMul_assoc, e.right_inv i, matMul_id_right] at h2
    dsimp only [directSumDef] at h2
    rw [matBlockDiag_pow] at h2
    exact hblk_zero h2.symm
  have hpath_comm : ∀ (i len : ℕ) (hE : i + len < c.length),
      matMul (e.toHom.map ⟨i + len, hE⟩) (pathComp (liftQuot hlen hc hrr M).opF i len hE) =
        matMul (pathComp (directSumDef S₁ S₂).opF i len hE)
          (e.toHom.map ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i len) hE⟩) := by
    intro i len; induction len with
    | zero =>
      intro hE; dsimp only [pathComp]
      exact (matMul_id_right _).trans (matMul_id_left _).symm
    | succ len ih =>
      intro hE; dsimp only [pathComp]
      calc matMul (e.toHom.map ⟨i + (len + 1), hE⟩)
            (matMul ((liftQuot hlen hc hrr M).opF (i + len) (by omega)) (pathComp (liftQuot hlen hc hrr M).opF i len (by omega)))
          = matMul (matMul (e.toHom.map ⟨i + len + 1, hE⟩) ((liftQuot hlen hc hrr M).opF (i + len) (by omega)))
              (pathComp (liftQuot hlen hc hrr M).opF i len (by omega)) := (matMul_assoc _ _ _).symm
        _ = matMul ((directSumDef S₁ S₂).opF (i + len) hE)
              (matMul (e.toHom.map ⟨i + len, by omega⟩) (pathComp (liftQuot hlen hc hrr M).opF i len (by omega))) := by
            rw [e.toHom.commF (i + len) hE, matMul_assoc]
        _ = matMul (matMul ((directSumDef S₁ S₂).opF (i + len) hE) (pathComp (directSumDef S₁ S₂).opF i len (by omega)))
              (e.toHom.map ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i (len + 1)) hE⟩) := by
            rw [ih (by omega), ← matMul_assoc]
  have hkup12 : ∀ (i : ℕ) (hi : i < c'.length) (hEnd : i + c'[i]'hi < c'.length),
      pathComp S₁.opF i (c'[i]'hi) (by omega) = matZero _ _ ∧
      pathComp S₂.opF i (c'[i]'hi) (by omega) = matZero _ _ := by
    intro i hi hEnd
    have h1 := hpath_comm i (c'[i]'hi) (by omega)
    have hcomp : ∀ (len : ℕ) (hE : i + len < c.length),
        pathComp (liftQuot hlen hc hrr M).opF i len hE = pathComp M.opF i len (by omega) := by
      intro len; induction len with
      | zero => intro _; rfl
      | succ len ih =>
        intro hE
        change matMul (M.opF (i + len) (by omega)) (pathComp (liftQuot hlen hc hrr M).opF i len (by omega)) =
          matMul (M.opF (i + len) (by omega)) (pathComp M.opF i len (by omega))
        rw [ih (by omega)]; rfl
    have hM0 : pathComp (liftQuot hlen hc hrr M).opF i (c'[i]'hi) (by omega) =
        matZero ((liftQuot hlen hc hrr M).dim ⟨i + c'[i]'hi, by omega⟩)
          ((liftQuot hlen hc hrr M).dim ⟨i, by omega⟩) :=
      (hcomp (c'[i]'hi) (by omega)).trans (M.kupischRel i hi hEnd)
    rw [hM0, matMul_zero_right] at h1
    have h2 := congrArg (fun X => matMul X (e.invHom.map ⟨i, by omega⟩)) h1
    rw [matMul_zero_left, matMul_assoc, e.right_inv ⟨i, by omega⟩, matMul_id_right] at h2
    have hbd : pathComp (directSumDef S₁ S₂).opF i (c'[i]'hi) (by omega) =
        matBlockDiag (pathComp S₁.opF i (c'[i]'hi) (by omega)) (pathComp S₂.opF i (c'[i]'hi) (by omega)) :=
      pathComp_blockDiag S₁.opF S₂.opF i (c'[i]'hi) (by omega)
    rw [hbd] at h2
    exact hblk_zero h2.symm
  let T₁ : Rep K c' r' := {
    dim := fun i => S₁.dim ⟨i.val, by omega⟩
    opX := fun i => S₁.opX ⟨i.val, by omega⟩
    opF := fun i h => S₁.opF i (by omega)
    nilpX := fun i => (hnilp12 ⟨i.val, by omega⟩).1
    comm := fun i h => S₁.comm i (by omega)
    kupischRel := fun i hi hEnd => by
      have hcomp : ∀ (len : ℕ) (hE : i + len < c'.length),
          pathComp (dim := fun t : Fin c'.length => S₁.dim ⟨t.val, by omega⟩)
            (fun t ht => S₁.opF t (by omega)) i len hE = pathComp S₁.opF i len (by omega) := by
        intro len; induction len with
        | zero => intro _; rfl
        | succ len ih => intro hE; dsimp only [pathComp]; rw [ih (by omega)]
      rw [hcomp]; exact (hkup12 i hi hEnd).1
  }
  let T₂ : Rep K c' r' := {
    dim := fun i => S₂.dim ⟨i.val, by omega⟩
    opX := fun i => S₂.opX ⟨i.val, by omega⟩
    opF := fun i h => S₂.opF i (by omega)
    nilpX := fun i => (hnilp12 ⟨i.val, by omega⟩).2
    comm := fun i h => S₂.comm i (by omega)
    kupischRel := fun i hi hEnd => by
      have hcomp : ∀ (len : ℕ) (hE : i + len < c'.length),
          pathComp (dim := fun t : Fin c'.length => S₂.dim ⟨t.val, by omega⟩)
            (fun t ht => S₂.opF t (by omega)) i len hE = pathComp S₂.opF i len (by omega) := by
        intro len; induction len with
        | zero => intro _; rfl
        | succ len ih => intro hE; dsimp only [pathComp]; rw [ih (by omega)]
      rw [hcomp]; exact (hkup12 i hi hEnd).2
  }
  have he' : RepIso M (directSumDef T₁ T₂) := liftQuot_iso_of hlen hc hrr e
  have hT := hM.2 T₁ T₂ (directSumDef T₁ T₂) (isDirectSum_directSumDef T₁ T₂) ⟨he'⟩
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin b → ℕ),
      finSum a (fun i => f ⟨i.val, hab ▸ i.isLt⟩) = finSum b f := by
    intro a b hab f; subst hab; rfl
  rcases hT with h1 | h2
  · left; exact (hcast hlen S₁.dim).symm.trans h1
  · right; exact (hcast hlen S₂.dim).symm.trans h2

private lemma part1_quotient_mono (K : Type) [Field K] (c c' : List ℕ) (r r' : ℕ)
    (hlen : c'.length = c.length)
    (hc : ∀ (i : ℕ) (hi : i < c.length), c'[i]'(by omega) ≤ c[i]'hi)
    (hrr : r' ≤ r) (hfin : IsRepFinite K c r) :
    IsRepFinite K c' r' := by
  rcases hfin with ⟨L, hL⟩
  let pullback : Rep K c r → Rep K c' r' := fun N =>
    @dite _ (∃ M : Rep K c' r', Nonempty (RepIso (liftQuot hlen hc hrr M) N))
      (Classical.propDecidable _)
      (fun h => Classical.choose h)
      (fun _ => zeroRep K c' r')
  refine ⟨L.map pullback, fun M hM => ?_⟩
  rcases hL (liftQuot hlen hc hrr M) (liftQuot_indec hlen hc hrr hM) with ⟨N, hNmem, ⟨isoMN⟩⟩
  refine ⟨pullback N, List.mem_map.2 ⟨N, hNmem, rfl⟩, ?_⟩
  have hex : ∃ M₀ : Rep K c' r', Nonempty (RepIso (liftQuot hlen hc hrr M₀) N) := ⟨M, ⟨isoMN⟩⟩
  have hpb : pullback N = Classical.choose hex := by dsimp only [pullback]; exact dif_pos hex
  rw [hpb]
  rcases Classical.choose_spec hex with ⟨isoPB⟩
  exact ⟨liftQuot_iso_of hlen hc hrr (repIsoTrans isoMN (repIsoSymm isoPB))⟩

/-- Contiguous interval truncation dimension helper. -/
private def truncDim {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (M : Rep K (truncKupisch c a m) r) (i : Fin c.length) : ℕ :=
  if hi : a ≤ i.val ∧ i.val < a + m then
    M.dim ⟨i.val - a, by rw [truncKupisch_length]; omega⟩
  else 0

private lemma truncDim_in {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (M : Rep K (truncKupisch c a m) r) (i : Fin c.length) (hi : a ≤ i.val ∧ i.val < a + m) :
    truncDim M i = M.dim ⟨i.val - a, by rw [truncKupisch_length]; omega⟩ :=
  dif_pos hi

private lemma truncDim_out {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (M : Rep K (truncKupisch c a m) r) (i : Fin c.length) (hi : ¬ (a ≤ i.val ∧ i.val < a + m)) :
    truncDim M i = 0 :=
  dif_neg hi

private lemma truncDim_shift {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) (M : Rep K (truncKupisch c a m) r)
    (k : Fin (truncKupisch c a m).length) :
    M.dim k = truncDim M ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩ := by
  have hk : k.val < m := by have := truncKupisch_length c a m; have := k.isLt; omega
  rw [truncDim_in M _ (by dsimp only; omega)]
  congr 1; exact Fin.ext (by dsimp only; omega)

/-- Contiguous interval truncation embedding `Rep K (truncKupisch c a m) r → Rep K c r`
using `matCast` so every matrix identity is pure substitution! -/
private def liftTrunc {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (_ham : a + m ≤ c.length) (M : Rep K (truncKupisch c a m) r) : Rep K c r where
  dim := truncDim M
  opX i :=
    if hi : a ≤ i.val ∧ i.val < a + m then
      matCast (truncDim_in M i hi).symm (truncDim_in M i hi).symm
        (M.opX ⟨i.val - a, by rw [truncKupisch_length]; omega⟩)
    else matZero _ _
  opF i h :=
    if h1 : a ≤ i ∧ i + 1 < a + m then
      have h0 : M.dim ⟨i - a, by rw [truncKupisch_length]; omega⟩ =
          truncDim M ⟨i, Nat.lt_of_succ_lt h⟩ := (truncDim_in M ⟨i, Nat.lt_of_succ_lt h⟩ (by dsimp only; omega)).symm
      have h2 : M.dim ⟨i - a + 1, by rw [truncKupisch_length]; omega⟩ =
          truncDim M ⟨i + 1, h⟩ := by
        rw [truncDim_in M ⟨i + 1, h⟩ (by dsimp only; omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      matCast h2 h0 (M.opF (i - a) (by rw [truncKupisch_length]; omega))
    else matZero _ _
  nilpX i := by
    by_cases hi : a ≤ i.val ∧ i.val < a + m
    · rw [dif_pos hi, matCast_pow, M.nilpX, matCast_zero]
    · rw [dif_neg hi]
      funext x; have hx := x.isLt; have h0 := truncDim_out M i hi; omega
  comm i h := by
    by_cases h1 : a ≤ i ∧ i + 1 < a + m
    · have hi0 : a ≤ i ∧ i < a + m := by omega
      have hi1 : a ≤ i + 1 ∧ i + 1 < a + m := by omega
      dsimp only
      rw [dif_pos h1, dif_pos hi0, dif_pos hi1]
      have hidx : (⟨i + 1 - a, by rw [truncKupisch_length]; omega⟩ :
          Fin (truncKupisch c a m).length) = ⟨i - a + 1, by rw [truncKupisch_length]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hXeq : ∀ (p q : Fin (truncKupisch c a m).length) (hpq : p = q)
          (hp : M.dim p = truncDim M ⟨i + 1, h⟩) (hq : M.dim q = truncDim M ⟨i + 1, h⟩),
          matCast hp hp (M.opX p) = matCast hq hq (M.opX q) := by
        intro p q hpq hp hq; subst hpq; rfl
      have h2 : M.dim ⟨i - a + 1, by rw [truncKupisch_length]; omega⟩ =
          truncDim M ⟨i + 1, h⟩ := by
        rw [truncDim_in M ⟨i + 1, h⟩ hi1]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hXeq _ _ hidx _ h2, matCast_mul, matCast_mul, M.comm (i - a) (by rw [truncKupisch_length]; omega)]
    · rw [dif_neg h1, matMul_zero_left, matMul_zero_right]
  kupischRel i hi hEnd := by
    by_cases h1 : a ≤ i ∧ i + c[i]'hi < a + m
    · have hpath : ∀ (len : ℕ) (hE : i + len < c.length) (hIn : i + len < a + m),
          have h0 : M.dim ⟨i - a, by rw [truncKupisch_length]; omega⟩ =
              truncDim M ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i len) hE⟩ :=
            (truncDim_in M ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i len) hE⟩ (by dsimp only; omega)).symm
          have h2 : M.dim ⟨i - a + len, by rw [truncKupisch_length]; omega⟩ =
              truncDim M ⟨i + len, hE⟩ := by
            rw [truncDim_in M ⟨i + len, hE⟩ (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          pathComp (dim := truncDim M)
            (fun t ht => if ht1 : a ≤ t ∧ t + 1 < a + m then
              have ht0 : M.dim ⟨t - a, by rw [truncKupisch_length]; omega⟩ =
                  truncDim M ⟨t, Nat.lt_of_succ_lt ht⟩ := (truncDim_in M ⟨t, Nat.lt_of_succ_lt ht⟩ (by dsimp only; omega)).symm
              have ht2 : M.dim ⟨t - a + 1, by rw [truncKupisch_length]; omega⟩ =
                  truncDim M ⟨t + 1, ht⟩ := by
                rw [truncDim_in M ⟨t + 1, ht⟩ (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
              matCast ht2 ht0 (M.opF (t - a) (by rw [truncKupisch_length]; omega))
            else matZero _ _) i len hE =
          matCast h2 h0 (pathComp M.opF (i - a) len (by rw [truncKupisch_length]; omega)) := by
        intro len; induction len with
        | zero => intro hE hIn; dsimp only [pathComp]; exact (matCast_id _).symm
        | succ len ih =>
          intro hE hIn; dsimp only [pathComp]
          rw [dif_pos (by omega), ih (by omega) (by omega)]
          have hFeq : ∀ (p q : ℕ) (hp : p + 1 < (truncKupisch c a m).length)
              (hq : q + 1 < (truncKupisch c a m).length) (hpq : p = q)
              (hp1 : M.dim ⟨p + 1, hp⟩ = truncDim M ⟨i + (len + 1), hE⟩)
              (hp0 : M.dim ⟨p, Nat.lt_of_succ_lt hp⟩ = truncDim M ⟨i + len, by omega⟩)
              (hq1 : M.dim ⟨q + 1, hq⟩ = truncDim M ⟨i + (len + 1), hE⟩)
              (hq0 : M.dim ⟨q, Nat.lt_of_succ_lt hq⟩ = truncDim M ⟨i + len, by omega⟩),
              matCast hp1 hp0 (M.opF p hp) = matCast hq1 hq0 (M.opF q hq) := by
            intro p q hp hq hpq hp1 hp0 hq1 hq0; subst hpq; rfl
          have hq1 : M.dim ⟨i - a + len + 1, by rw [truncKupisch_length]; omega⟩ =
              truncDim M ⟨i + (len + 1), hE⟩ := by
            rw [truncDim_in M ⟨i + (len + 1), hE⟩ (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          have hq0 : M.dim ⟨i - a + len, by rw [truncKupisch_length]; omega⟩ =
              truncDim M ⟨i + len, by omega⟩ := by
            rw [truncDim_in M ⟨i + len, by omega⟩ (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hFeq (i + len - a) (i - a + len) _ _ (by omega) _ _ hq1 hq0, matCast_mul]
      rw [hpath (c[i]'hi) hEnd h1.2]
      have htrunc_eq : (truncKupisch c a m)[i - a]'(by rw [truncKupisch_length]; omega) = c[i]'hi := by
        simp only [truncKupisch, List.getElem_ofFn]
        have hgetD : c.getD (a + (i - a)) 1 = c[i]'hi := by
          have ha_eq : a + (i - a) = i := by omega
          rw [ha_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rfl
        rw [hgetD]
        exact Nat.min_eq_left (by omega)
      have hMrel := M.kupischRel (i - a) (by rw [truncKupisch_length]; omega)
        (by rw [htrunc_eq, truncKupisch_length]; omega)
      have hcast_path : ∀ (l₁ l₂ : ℕ) (h1' : i - a + l₁ < (truncKupisch c a m).length)
          (h2' : i - a + l₂ < (truncKupisch c a m).length) (hl : l₁ = l₂)
          (hdim1 : M.dim ⟨i - a + l₁, h1'⟩ = truncDim M ⟨i + c[i]'hi, hEnd⟩)
          (hdim2 : M.dim ⟨i - a + l₂, h2'⟩ = truncDim M ⟨i + c[i]'hi, hEnd⟩)
          (hdim0 : M.dim ⟨i - a, by rw [truncKupisch_length]; omega⟩ = truncDim M ⟨i, hi⟩),
          matCast hdim1 hdim0 (pathComp M.opF (i - a) l₁ h1') =
          matCast hdim2 hdim0 (pathComp M.opF (i - a) l₂ h2') := by
        intro l₁ l₂ h1' h2' hl hdim1 hdim2 hdim0; subst hl; rfl
      have hdim2 : M.dim ⟨i - a + (truncKupisch c a m)[i - a]'(by rw [truncKupisch_length]; omega),
          by rw [htrunc_eq, truncKupisch_length]; omega⟩ = truncDim M ⟨i + c[i]'hi, hEnd⟩ := by
        rw [truncDim_in M ⟨i + c[i]'hi, hEnd⟩ (by dsimp only; omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hcast_path (c[i]'hi) _ _ _ htrunc_eq.symm _ hdim2 (truncDim_in M ⟨i, hi⟩ (by dsimp only; omega)).symm, hMrel, matCast_zero]
    · funext x y
      by_cases hi0 : a ≤ i ∧ i < a + m
      · have hhi1 : ¬ (a ≤ i + c[i]'hi ∧ i + c[i]'hi < a + m) := by omega
        have hx := x.isLt; have h0 := truncDim_out M ⟨i + c[i]'hi, hEnd⟩ hhi1; omega
      · have hy := y.isLt; have h0 := truncDim_out M ⟨i, hi⟩ hi0; omega

private lemma liftTrunc_totalDim {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) (M : Rep K (truncKupisch c a m) r) :
    (liftTrunc ham M).totalDim = M.totalDim := by
  dsimp only [Rep.totalDim, liftTrunc]
  have hcast : ∀ {p q : ℕ} (hpq : p = q) (f : Fin p → ℕ),
      finSum p f = finSum q (fun i => f ⟨i.val, hpq ▸ i.isLt⟩) := by
    intro p q hpq f; subst hpq; rfl
  have hnat_split : ∀ (p q : ℕ) (f : Fin (p + q) → ℕ),
      finSum (p + q) f =
        finSum p (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
        finSum q (fun j => f ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩) := by
    intro p q; induction q with
    | zero => intro f; dsimp only [finSum]; exact (Nat.add_zero _).symm
    | succ q ih =>
      intro f
      change finSum (p + q) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨p + q, Nat.lt_succ_self _⟩ = _
      rw [ih, Nat.add_assoc]; rfl
  have hnat_zero : ∀ {p : ℕ} {f : Fin p → ℕ}, (∀ i, f i = 0) → finSum p f = 0 :=
    fun h => (finSum_nat_eq_zero_iff _ _).2 h
  have hclen : c.length = a + (m + (c.length - (a + m))) := by omega
  rw [hcast hclen, hnat_split a (m + (c.length - (a + m))), hnat_split m (c.length - (a + m))]
  have h1 : finSum a (fun i : Fin a => truncDim M ⟨i.val, by omega⟩) = 0 :=
    hnat_zero (fun i => truncDim_out M _ (by dsimp only; omega))
  have h3 : finSum (c.length - (a + m)) (fun i : Fin (c.length - (a + m)) =>
      truncDim M ⟨a + (m + i.val), by omega⟩) = 0 :=
    hnat_zero (fun i => truncDim_out M _ (by dsimp only; omega))
  rw [h1, h3, Nat.zero_add, Nat.add_zero]
  have hmlen : m = (truncKupisch c a m).length := (truncKupisch_length c a m).symm
  rw [hcast hmlen]
  apply finSum_congr; intro k
  exact (truncDim_shift ham M k).symm

/-- Restrict any `R : Rep K c r` to the contiguous interval `[a, a + m - 1]`. -/
private def restrTrunc {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) (R : Rep K c r) : Rep K (truncKupisch c a m) r where
  dim k := R.dim ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
  opX k := R.opX ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
  opF k hk := R.opF (a + k) (by have := truncKupisch_length c a m; omega)
  nilpX k := R.nilpX ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
  comm k hk := R.comm (a + k) (by have := truncKupisch_length c a m; omega)
  kupischRel k hk hEnd := by
    have hlen_t : (truncKupisch c a m).length = m := by rw [truncKupisch, List.length_ofFn]
    have hkm : k < m := by omega
    have hEnd_m : k + (truncKupisch c a m)[k]'hk < m := by omega
    have hval : (truncKupisch c a m)[k]'hk = min (c[a + k]'(by omega)) (m - k) := by
      simp only [truncKupisch, List.getElem_ofFn, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    have heq_c : (truncKupisch c a m)[k]'hk = c[a + k]'(by omega) := by
      rw [hval]; exact Nat.min_eq_left (by omega)
    have hcomp : ∀ (len : ℕ) (hE : k + len < (truncKupisch c a m).length),
        pathComp (dim := fun t : Fin (truncKupisch c a m).length =>
            R.dim ⟨a + t.val, by have := truncKupisch_length c a m; have := t.isLt; omega⟩)
          (fun t ht => R.opF (a + t) (by have := truncKupisch_length c a m; omega)) k len hE =
        matCast (congrArg R.dim (Fin.ext (by dsimp only; omega))) rfl
          (pathComp R.opF (a + k) len (by have := truncKupisch_length c a m; omega)) := by
      intro len; induction len with
      | zero => intro hE; dsimp only [pathComp]; exact (matCast_id _).symm
      | succ len ih =>
        intro hE; dsimp only [pathComp]
        rw [ih (by omega)]
        have hFeq : ∀ (p q : ℕ) (hp : p + 1 < c.length) (hq : q + 1 < c.length) (hpq : p = q)
            (h1 : R.dim ⟨p + 1, hp⟩ = R.dim ⟨q + 1, hq⟩)
            (h0 : R.dim ⟨p, Nat.lt_of_succ_lt hp⟩ = R.dim ⟨q, Nat.lt_of_succ_lt hq⟩),
            matCast h1 h0 (R.opF p hp) = R.opF q hq := by
          intro p q hp hq hpq h1 h0; subst hpq; rfl
        rw [← hFeq (a + k + len) (a + (k + len)) _ _ (by omega)
            (congrArg R.dim (Fin.ext (by dsimp only; omega)))
            (congrArg R.dim (Fin.ext (by dsimp only; omega))), matCast_mul]
    rw [hcomp]
    have hR := R.kupischRel (a + k) (by omega) (by omega)
    have hpath_eq : ∀ (l₁ l₂ : ℕ) (h1 : a + k + l₁ < c.length) (h2 : a + k + l₂ < c.length) (hl : l₁ = l₂)
        (hd1 : R.dim ⟨a + k + l₁, h1⟩ = R.dim ⟨a + (k + (truncKupisch c a m)[k]'hk), by omega⟩)
        (hd2 : R.dim ⟨a + k + l₂, h2⟩ = R.dim ⟨a + (k + (truncKupisch c a m)[k]'hk), by omega⟩),
        matCast hd1 rfl (pathComp R.opF (a + k) l₁ h1) =
        matCast hd2 rfl (pathComp R.opF (a + k) l₂ h2) := by
      intro l₁ l₂ h1 h2 hl hd1 hd2; subst hl; rfl
    rw [hpath_eq _ (c[a + k]'(by omega)) (by omega) (by omega) heq_c _ (congrArg R.dim (Fin.ext (by dsimp only; omega))),
        hR, matCast_zero]

private def restrTrunc_iso {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) {R₁ R₂ : Rep K c r} (e : RepIso R₁ R₂) :
    RepIso (restrTrunc ham R₁) (restrTrunc ham R₂) where
  toHom := {
    map := fun k => e.toHom.map ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
    commX := fun k => e.toHom.commX ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
    commF := fun k hk => e.toHom.commF (a + k) (by have := truncKupisch_length c a m; omega)
  }
  invHom := {
    map := fun k => e.invHom.map ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
    commX := fun k => e.invHom.commX ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
    commF := fun k hk => e.invHom.commF (a + k) (by have := truncKupisch_length c a m; omega)
  }
  left_inv k := e.left_inv ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩
  right_inv k := e.right_inv ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩

private def restrTrunc_liftTrunc_iso {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) (M : Rep K (truncKupisch c a m) r) :
    RepIso M (restrTrunc ham (liftTrunc ham M)) where
  toHom := {
    map := fun k => matCast (truncDim_shift ham M k) rfl (matId (M.dim k))
    commX := fun k => by
      dsimp only [restrTrunc, liftTrunc]
      have hk : k.val < m := by have := truncKupisch_length c a m; have := k.isLt; omega
      rw [dif_pos (by omega)]
      have hidx : (⟨a + k.val - a, by have := truncKupisch_length c a m; omega⟩ :
          Fin (truncKupisch c a m).length) = k := Fin.ext (by dsimp only; omega)
      have hXeq : ∀ (p q : Fin (truncKupisch c a m).length) (hpq : p = q)
          (hp : M.dim p = truncDim M ⟨a + k.val, by omega⟩)
          (hq : M.dim q = truncDim M ⟨a + k.val, by omega⟩),
          matCast hp hp (M.opX p) = matCast hq hq (M.opX q) := by
        intro p q hpq hp hq; subst hpq; rfl
      rw [hXeq _ k hidx _ (truncDim_shift ham M k), matCast_id_mul, matCast_mul, matMul_id_right]
    commF := fun k hk => by
      dsimp only [restrTrunc, liftTrunc]
      have hkm : k + 1 < m := by have := truncKupisch_length c a m; omega
      rw [dif_pos (by omega)]
      have hFeq : ∀ (p q : ℕ) (hp : p + 1 < (truncKupisch c a m).length)
          (hq : q + 1 < (truncKupisch c a m).length) (hpq : p = q)
          (hp1 : M.dim ⟨p + 1, hp⟩ = truncDim M ⟨a + k + 1, by omega⟩)
          (hp0 : M.dim ⟨p, Nat.lt_of_succ_lt hp⟩ = truncDim M ⟨a + k, by omega⟩)
          (hq1 : M.dim ⟨q + 1, hq⟩ = truncDim M ⟨a + (k + 1), by omega⟩)
          (hq0 : M.dim ⟨q, Nat.lt_of_succ_lt hq⟩ = truncDim M ⟨a + k, by omega⟩),
          matCast hp1 hp0 (M.opF p hp) = matCast hq1 hq0 (M.opF q hq) := by
        intro p q hp hq hpq hp1 hp0 hq1 hq0; subst hpq; rfl
      rw [hFeq (a + k - a) k _ hk (by omega) _ _ (truncDim_shift ham M ⟨k + 1, hk⟩) (truncDim_shift ham M ⟨k, Nat.lt_of_succ_lt hk⟩),
          matCast_id_mul, matCast_mul, matMul_id_right]
  }
  invHom := {
    map := fun k => matCast rfl (truncDim_shift ham M k) (matId (M.dim k))
    commX := fun k => by
      dsimp only [restrTrunc, liftTrunc]
      have hk : k.val < m := by have := truncKupisch_length c a m; have := k.isLt; omega
      rw [dif_pos (by omega)]
      have hidx : (⟨a + k.val - a, by have := truncKupisch_length c a m; omega⟩ :
          Fin (truncKupisch c a m).length) = k := Fin.ext (by dsimp only; omega)
      have hXeq : ∀ (p q : Fin (truncKupisch c a m).length) (hpq : p = q)
          (hp : M.dim p = truncDim M ⟨a + k.val, by omega⟩)
          (hq : M.dim q = truncDim M ⟨a + k.val, by omega⟩),
          matCast hp hp (M.opX p) = matCast hq hq (M.opX q) := by
        intro p q hpq hp hq; subst hpq; rfl
      rw [hXeq _ k hidx _ (truncDim_shift ham M k), matCast_mul, matMul_id_left, matCast_mul_id]
    commF := fun k hk => by
      dsimp only [restrTrunc, liftTrunc]
      have hkm : k + 1 < m := by have := truncKupisch_length c a m; omega
      rw [dif_pos (by omega)]
      have hFeq : ∀ (p q : ℕ) (hp : p + 1 < (truncKupisch c a m).length)
          (hq : q + 1 < (truncKupisch c a m).length) (hpq : p = q)
          (hp1 : M.dim ⟨p + 1, hp⟩ = truncDim M ⟨a + k + 1, by omega⟩)
          (hp0 : M.dim ⟨p, Nat.lt_of_succ_lt hp⟩ = truncDim M ⟨a + k, by omega⟩)
          (hq1 : M.dim ⟨q + 1, hq⟩ = truncDim M ⟨a + (k + 1), by omega⟩)
          (hq0 : M.dim ⟨q, Nat.lt_of_succ_lt hq⟩ = truncDim M ⟨a + k, by omega⟩),
          matCast hp1 hp0 (M.opF p hp) = matCast hq1 hq0 (M.opF q hq) := by
        intro p q hp hq hpq hp1 hp0 hq1 hq0; subst hpq; rfl
      rw [hFeq (a + k - a) k _ hk (by omega) _ _ (truncDim_shift ham M ⟨k + 1, hk⟩) (truncDim_shift ham M ⟨k, Nat.lt_of_succ_lt hk⟩),
          matCast_mul, matMul_id_left, matCast_mul_id]
  }
  left_inv k := by dsimp only [restrTrunc, liftTrunc]; rw [matCast_mul, matMul_id_left, matCast_id]
  right_inv k := by dsimp only [restrTrunc, liftTrunc]; rw [matCast_mul, matMul_id_left, matCast_id]

private def liftTrunc_iso_of {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) {M N : Rep K (truncKupisch c a m) r}
    (e : RepIso (liftTrunc ham M) (liftTrunc ham N)) : RepIso M N :=
  repIsoTrans (restrTrunc_liftTrunc_iso ham M)
    (repIsoTrans (restrTrunc_iso ham e) (repIsoSymm (restrTrunc_liftTrunc_iso ham N)))

private lemma liftTrunc_indec {K : Type} [Field K] {c : List ℕ} {r a m : ℕ}
    (ham : a + m ≤ c.length) {M : Rep K (truncKupisch c a m) r} (hM : IsIndecomposable M) :
    IsIndecomposable (liftTrunc ham M) := by
  refine ⟨by rw [liftTrunc_totalDim]; exact hM.1, ?_⟩
  intro S₁ S₂ S hS ⟨iso⟩
  rcases hS with ⟨hdim, hX, hF⟩
  have hSdim : ∀ i : Fin c.length, S.dim i = (liftTrunc ham M).dim i :=
    fun i => (repIso_dim_eq iso i).symm
  have hzero_out : ∀ i : Fin c.length, ¬ (a ≤ i.val ∧ i.val < a + m) → S₁.dim i = 0 ∧ S₂.dim i = 0 := by
    intro i hnot
    have h1 := hSdim i
    dsimp only [liftTrunc] at h1
    rw [truncDim_out M i hnot] at h1
    have h2 := hdim i
    omega
  have hTS : IsDirectSum (restrTrunc ham S₁) (restrTrunc ham S₂) (restrTrunc ham S) :=
    ⟨fun k => hdim ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩,
     fun k => hX ⟨a + k.val, by have := truncKupisch_length c a m; have := k.isLt; omega⟩,
     fun k hk x y => hF (a + k) (by have := truncKupisch_length c a m; omega) x y⟩
  have hisoT : RepIso M (restrTrunc ham S) :=
    repIsoTrans (restrTrunc_liftTrunc_iso ham M) (restrTrunc_iso ham iso)
  rcases hM.2 (restrTrunc ham S₁) (restrTrunc ham S₂) (restrTrunc ham S) hTS ⟨hisoT⟩ with h1 | h2
  · left
    dsimp only [Rep.totalDim]
    rw [finSum_nat_eq_zero_iff]
    intro i
    by_cases hi : a ≤ i.val ∧ i.val < a + m
    · have := (finSum_nat_eq_zero_iff _ (restrTrunc ham S₁).dim).1 h1
        ⟨i.val - a, by rw [truncKupisch_length]; omega⟩
      dsimp only [restrTrunc] at this
      have hidx : (⟨a + (i.val - a), by omega⟩ : Fin c.length) = i := Fin.ext (by dsimp only; omega)
      rwa [hidx] at this
    · exact (hzero_out i hi).1
  · right
    dsimp only [Rep.totalDim]
    rw [finSum_nat_eq_zero_iff]
    intro i
    by_cases hi : a ≤ i.val ∧ i.val < a + m
    · have := (finSum_nat_eq_zero_iff _ (restrTrunc ham S₂).dim).1 h2
        ⟨i.val - a, by rw [truncKupisch_length]; omega⟩
      dsimp only [restrTrunc] at this
      have hidx : (⟨a + (i.val - a), by omega⟩ : Fin c.length) = i := Fin.ext (by dsimp only; omega)
      rwa [hidx] at this
    · exact (hzero_out i hi).2

private lemma part1_trunc_mono (K : Type) [Field K] (c : List ℕ) (r a m : ℕ)
    (ham : a + m ≤ c.length) (hfin : IsRepFinite K c r) :
    IsRepFinite K (truncKupisch c a m) r := by
  rcases hfin with ⟨L, hL⟩
  let pullback : Rep K c r → Rep K (truncKupisch c a m) r := fun N =>
    @dite _ (∃ M : Rep K (truncKupisch c a m) r, Nonempty (RepIso (liftTrunc ham M) N))
      (Classical.propDecidable _)
      (fun h => Classical.choose h)
      (fun _ => zeroRep K (truncKupisch c a m) r)
  refine ⟨L.map pullback, fun M hM => ?_⟩
  rcases hL (liftTrunc ham M) (liftTrunc_indec ham hM) with ⟨N, hNmem, ⟨isoMN⟩⟩
  refine ⟨pullback N, List.mem_map.2 ⟨N, hNmem, rfl⟩, ?_⟩
  have hex : ∃ M₀ : Rep K (truncKupisch c a m) r, Nonempty (RepIso (liftTrunc ham M₀) N) := ⟨M, ⟨isoMN⟩⟩
  have hpb : pullback N = Classical.choose hex := by dsimp only [pullback]; exact dif_pos hex
  rw [hpb]
  rcases Classical.choose_spec hex with ⟨isoPB⟩
  exact ⟨liftTrunc_iso_of ham (repIsoTrans isoMN (repIsoSymm isoPB))⟩

/-! ## Section 4: Part 2 — Linear Nakayama Algebras (`r = 1`) -/

private lemma add_sub_cancel_left_aux {K : Type} [Field K] (a b : K) : b + (a - b) = a := by
  rw [sub_eq_add_neg, add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]

private lemma nat_exists_max (P : ℕ → Prop) (N : ℕ) (h0 : P 0) (hN : ¬ P N) :
    ∃ L : ℕ, L < N ∧ P L ∧ ¬ P (L + 1) := by
  induction N with
  | zero => exact False.elim (hN h0)
  | succ N ih =>
    by_cases hPN : P N
    · exact ⟨N, Nat.lt_succ_self N, hPN, hN⟩
    · rcases ih hPN with ⟨L, hLN, hPL, hPL1⟩
      exact ⟨L, Nat.lt_succ_of_lt hLN, hPL, hPL1⟩

private lemma kupisch_monotone {c : List ℕ} (hkup : IsLinearKupisch c) :
    ∀ (i t : ℕ) (hit : i ≤ t) (ht : t < c.length),
      i + c[i]'(by omega) ≤ t + c[t]'ht := by
  intro i t hit ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hit
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h1 := ih (Nat.le_add_right i d) (by omega)
    have h2 := (hkup.2.2 (i + d) (by omega)).2
    have hidx : i + (d + 1) = i + d + 1 := by omega
    simp only [hidx]
    omega

private lemma pathComp_vec_comp {K : Type} [Semiring K] {n : ℕ} {dim : Fin n → ℕ}
    (opF : (i : ℕ) → (h : i + 1 < n) → Fin (dim ⟨i + 1, h⟩) → Fin (dim ⟨i, Nat.lt_of_succ_lt h⟩) → K)
    (i len₁ len₂ : ℕ) (hEnd : i + (len₁ + len₂) < n)
    (v : Fin (dim ⟨i, by omega⟩) → K) :
    matVec (pathComp opF (i + len₁) len₂ (by omega))
      (matVec (pathComp opF i len₁ (by omega)) v) =
    fun x => matVec (pathComp opF i (len₁ + len₂) hEnd) v ⟨x.val, by
      have hx := x.isLt
      have hidx : (⟨i + len₁ + len₂, by omega⟩ : Fin n) = ⟨i + (len₁ + len₂), hEnd⟩ :=
        Fin.ext (by dsimp only; omega)
      exact congrArg dim hidx ▸ hx⟩ := by
  induction len₂ with
  | zero =>
    dsimp only [pathComp]
    funext x
    have h1 := congrFun (matVec_id (matVec (pathComp opF i len₁ (by omega)) v)) x
    exact h1
  | succ len₂ ih =>
    dsimp only [pathComp]
    rw [matVec_matMul, ih (by omega)]
    funext x
    have hF : ∀ (p q : ℕ) (hp : p + 1 < n) (hq : q + 1 < n) (hpq : p = q)
        (w : Fin (dim ⟨q, Nat.lt_of_succ_lt hq⟩) → K) (a : Fin (dim ⟨p + 1, hp⟩)),
        matVec (opF p hp) (fun y => w ⟨y.val, by subst hpq; exact y.isLt⟩) a =
        matVec (opF q hq) w ⟨a.val, by subst hpq; exact a.isLt⟩ := by
      intro p q hp hq hpq w a; subst hpq; rfl
    rw [hF (i + len₁ + len₂) (i + (len₁ + len₂)) _ _ (by omega)]
    rw [← matVec_matMul]
    rfl

/-- Canonical interval module `M[i, j]` for `r = 1`. Also produces the zero module when `j < i`. -/
private def intervalRep (K : Type) [Field K] (c : List ℕ) (hkup : IsLinearKupisch c) (i j : ℕ)
    (hrel : ∀ (hi : i < c.length), i ≤ j → j - i < c[i]'hi) : Rep K c 1 where
  dim t := if i ≤ t.val ∧ t.val ≤ j then 1 else 0
  opX _ := matZero _ _
  opF _ _ _ _ := 1
  nilpX _ := by dsimp only [matPow]; exact matMul_zero_left _
  comm _ _ := by rw [matMul_zero_right, matMul_zero_left]
  kupischRel t ht hEnd := by
    funext x y
    by_cases ht1 : i ≤ t ∧ t ≤ j
    · have hi : i < c.length := by omega
      have hij : i ≤ j := by omega
      have hlt := hrel hi hij
      have hmon := kupisch_monotone hkup i t ht1.1 ht
      have hnot : ¬ (i ≤ t + c[t]'ht ∧ t + c[t]'ht ≤ j) := by omega
      have hx : x.val < 0 := by simpa [hnot] using x.isLt
      omega
    · have hy : y.val < 0 := by simpa [ht1] using y.isLt
      omega

private lemma isIntervalRep_intervalRep (K : Type) [Field K] (c : List ℕ) (hkup : IsLinearKupisch c)
    (i j : ℕ) (hrel : ∀ (hi : i < c.length), i ≤ j → j - i < c[i]'hi) :
    IsIntervalRep i j (intervalRep K c hkup i j hrel) :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

private lemma intervalRep_indec (K : Type) [Field K] (c : List ℕ) (hkup : IsLinearKupisch c)
    (i j : ℕ) (hi : i < c.length) (hij : i ≤ j) (_hj : j < c.length)
    (hrel : j - i < c[i]'hi) :
    IsIndecomposable (intervalRep K c hkup i j (fun _ _ => hrel)) := by
  let M := intervalRep K c hkup i j (fun _ _ => hrel)
  have hpos : 0 < M.totalDim := by
    apply Classical.byContradiction
    intro hle
    have h0 : M.totalDim = 0 := by omega
    have hdi := (finSum_nat_eq_zero_iff c.length M.dim).1 h0 ⟨i, hi⟩
    dsimp only [M, intervalRep] at hdi
    rw [if_pos ⟨Nat.le_refl i, hij⟩] at hdi
    omega
  apply isIndecomposable_of_end_idemp M hpos
  intro e he2
  have hdi : M.dim ⟨i, hi⟩ = 1 := by dsimp only [M, intervalRep]; exact if_pos ⟨Nat.le_refl i, hij⟩
  let a : K := e.map ⟨i, hi⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
  have hconst : ∀ (t : ℕ) (ht : t < c.length) (ht1 : i ≤ t ∧ t ≤ j)
      (x y : Fin (M.dim ⟨t, ht⟩)), e.map ⟨t, ht⟩ x y = a := by
    intro t ht ht1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1.1
    induction d with
    | zero =>
      intro x y
      have hdimt : M.dim ⟨i + 0, ht⟩ = 1 := by dsimp only [M, intervalRep]; exact if_pos ht1
      have hx : x = ⟨0, by omega⟩ := Fin.ext (by have := x.isLt; omega)
      have hy : y = ⟨0, by omega⟩ := Fin.ext (by have := y.isLt; omega)
      subst hx; subst hy; rfl
    | succ d ih =>
      intro x y
      have hdim0 : M.dim ⟨i + d, by omega⟩ = 1 := by dsimp only [M, intervalRep]; exact if_pos (by omega)
      have hdim1 : M.dim ⟨i + (d + 1), ht⟩ = 1 := by dsimp only [M, intervalRep]; exact if_pos (by omega)
      have hx : x = ⟨0, by omega⟩ := Fin.ext (by have := x.isLt; omega)
      have hy : y = ⟨0, by omega⟩ := Fin.ext (by have := y.isLt; omega)
      subst hx; subst hy
      have hdim1' : M.dim ⟨i + d + 1, ht⟩ = 1 := hdim1
      have hcomm := congrFun (congrFun (e.commF (i + d) ht) ⟨0, by omega⟩) ⟨0, by omega⟩
      dsimp only [matMul] at hcomm
      have hfin1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → K), finSum m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; dsimp only [finSum]; exact zero_add _
      rw [hfin1 hdim1', hfin1 hdim0] at hcomm
      dsimp only [M, intervalRep] at hcomm
      rw [mul_one, one_mul] at hcomm
      exact hcomm.trans (ih (by omega) (by omega) ⟨0, by omega⟩ ⟨0, by omega⟩)
  have ha2 : a * a = a := by
    have h := congrFun (congrFun (he2 ⟨i, hi⟩) ⟨0, by omega⟩) ⟨0, by omega⟩
    dsimp only [matMul] at h
    have hfin1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → K), finSum m f = f ⟨0, by omega⟩ := by
      intro m hm f; subst hm; dsimp only [finSum]; exact zero_add _
    rw [hfin1 hdi] at h
    exact h
  by_cases ha0 : a = 0
  · left; intro t; funext x y
    by_cases ht : i ≤ t.val ∧ t.val ≤ j
    · rw [hconst t.val t.isLt ht x y, ha0]; rfl
    · have hx : x.val < 0 := by simpa [M, intervalRep, ht] using x.isLt
      omega
  · right
    have ha1 : a = 1 := by
      calc a = 1 * a := (one_mul a).symm
        _ = (a⁻¹ * a) * a := by rw [field_inv_mul_cancel ha0]
        _ = a⁻¹ * (a * a) := mul_assoc _ _ _
        _ = a⁻¹ * a := by rw [ha2]
        _ = 1 := field_inv_mul_cancel ha0
    intro t; funext x y
    by_cases ht : i ≤ t.val ∧ t.val ≤ j
    · have hdimt : M.dim t = 1 := by dsimp only [M, intervalRep]; exact if_pos ht
      have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      rw [hconst t.val t.isLt ht x y, ha1]; dsimp only [matId]; rw [if_pos hxy]
    · have hx : x.val < 0 := by simpa [M, intervalRep, ht] using x.isLt
      omega

private lemma nakayama_indec_classify (K : Type) [Field K] (c : List ℕ) (hkup : IsLinearKupisch c)
    (M : Rep K c 1) (hM : IsIndecomposable M) :
    ∃ (i j : ℕ) (hi : i < c.length) (N : Rep K c 1),
      i ≤ j ∧ j < c.length ∧ j - i < c[i]'hi ∧
      IsIntervalRep i j N ∧ Nonempty (RepIso M N) := by
  have hX0 : ∀ t : Fin c.length, M.opX t = matZero (M.dim t) (M.dim t) := by
    intro t
    have h := M.nilpX t
    dsimp only [matPow] at h
    rw [matMul_id_right] at h
    exact h
  let hasPath : ℕ → Prop := fun L =>
    ∃ (i : ℕ) (hE : i + L < c.length) (v : Fin (M.dim ⟨i, by omega⟩) → K),
      matVec (pathComp M.opF i L hE) v ≠ fun _ => 0
  have h0 : hasPath 0 := by
    have hex : ∃ t : Fin c.length, 0 < M.dim t := by
      apply Classical.byContradiction
      intro hne
      have hall : ∀ t : Fin c.length, M.dim t = 0 := by
        intro t; apply Classical.byContradiction; intro hnz; exact hne ⟨t, by omega⟩
      have htot : M.totalDim = 0 := (finSum_nat_eq_zero_iff c.length M.dim).2 hall
      have := hM.1; omega
    rcases hex with ⟨t, ht⟩
    refine ⟨t.val, t.isLt, stdBasis (M.dim t) ⟨0, ht⟩, ?_⟩
    dsimp only [pathComp]
    intro hzero
    have hzero' : (stdBasis (M.dim t) ⟨0, ht⟩ : Fin (M.dim t) → K) = fun _ => 0 := by
      have hm := matVec_id (stdBasis (M.dim t) ⟨0, ht⟩ : Fin (M.dim t) → K)
      exact hm.symm.trans hzero
    have h1 := congrFun hzero' ⟨0, ht⟩
    dsimp only [stdBasis] at h1
    rw [if_pos rfl] at h1
    exact field_one_ne_zero h1
  have hN : ¬ hasPath c.length := by
    rintro ⟨i, hE, _, _⟩; omega
  rcases nat_exists_max hasPath c.length h0 hN with ⟨L, _, ⟨i, hE, v, hv⟩, hmax⟩
  let j : ℕ := i + L
  have hi : i < c.length := by omega
  have hj : j < c.length := hE
  have hij : i ≤ j := by omega
  have hrel : j - i < c[i]'hi := by
    apply Classical.byContradiction
    intro hge
    have hle : c[i]'hi ≤ L := by omega
    have hcomp0 : pathComp M.opF i L hE = matZero _ _ :=
      pathComp_eq_zero_of_le M.opF i (c[i]'hi) L hle hE (M.kupischRel i hi (by omega))
    apply hv
    rw [hcomp0, matVec_zero]
  let U : Rep K c 1 := intervalRep K c hkup i j (fun _ _ => hrel)
  let uvec : (t : Fin c.length) → (i ≤ t.val ∧ t.val ≤ j) → (Fin (M.dim t) → K) :=
    fun t ht => fun x =>
      matVec (pathComp M.opF i (t.val - i) (by omega)) v
        ⟨x.val, by
          have hidx : (⟨i + (t.val - i), by omega⟩ : Fin c.length) = t := Fin.ext (by dsimp only; omega)
          exact congrArg M.dim hidx.symm ▸ x.isLt⟩
  let uj : Fin (M.dim ⟨j, hj⟩) → K := uvec ⟨j, hj⟩ ⟨hij, Nat.le_refl j⟩
  have huj_ne : uj ≠ fun _ => 0 := by
    intro hzero
    apply hv
    funext x
    have h1 := congrFun hzero x
    dsimp only [uj, uvec] at h1
    have hL : j - i = L := by omega
    have hcast : ∀ (l₁ l₂ : ℕ) (h1' : i + l₁ < c.length) (h2' : i + l₂ < c.length) (hl : l₁ = l₂)
        (a : Fin (M.dim ⟨i + l₁, h1'⟩)),
        matVec (pathComp M.opF i l₁ h1') v a =
        matVec (pathComp M.opF i l₂ h2') v ⟨a.val, by subst hl; exact a.isLt⟩ := by
      intro l₁ l₂ h1' h2' hl a; subst hl; rfl
    rw [hcast (j - i) L _ hE hL] at h1
    exact h1
  let Sj : Subspace K (M.dim ⟨j, hj⟩) := {
    mem := fun y =>
      if hi0 : 0 < i then
        ∃ w : Fin (M.dim ⟨i - 1, by omega⟩) → K,
          y = fun x => matVec (pathComp M.opF (i - 1) (L + 1) (by omega)) w
            ⟨x.val, by
              have hidx : (⟨i - 1 + (L + 1), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
              exact congrArg M.dim hidx.symm ▸ x.isLt⟩
      else y = fun _ => 0
    zero_mem := by
      by_cases hi0 : 0 < i
      · rw [dif_pos hi0]; refine ⟨fun _ => 0, ?_⟩; funext x; rw [matVec_apply_zero]
      · rw [dif_neg hi0]
    add_mem := fun y₁ y₂ hy₁ hy₂ => by
      by_cases hi0 : 0 < i
      · rw [dif_pos hi0] at hy₁ hy₂ ⊢
        rcases hy₁ with ⟨w₁, rfl⟩; rcases hy₂ with ⟨w₂, rfl⟩
        refine ⟨fun a => w₁ a + w₂ a, ?_⟩
        funext x; rw [matVec_add]
      · rw [dif_neg hi0] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]; funext _; exact add_zero (0 : K)
    smul_mem := fun s y hy => by
      by_cases hi0 : 0 < i
      · rw [dif_pos hi0] at hy ⊢
        rcases hy with ⟨w, rfl⟩
        refine ⟨fun a => s * w a, ?_⟩
        funext x; rw [matVec_smul]
      · rw [dif_neg hi0] at hy ⊢; rw [hy]; funext _; exact mul_zero s
  }
  have huj_not_Sj : ¬ Sj.mem uj := by
    intro hmem
    by_cases hi0 : 0 < i
    · dsimp only [Sj] at hmem; rw [dif_pos hi0] at hmem
      rcases hmem with ⟨w, hw⟩
      apply hmax
      refine ⟨i - 1, by omega, w, ?_⟩
      intro hzero
      apply huj_ne
      rw [hw]; funext x; exact congrFun hzero _
    · dsimp only [Sj] at hmem; rw [dif_neg hi0] at hmem
      exact huj_ne hmem
  rcases exists_functional_sep (M.dim ⟨j, hj⟩) Sj uj huj_not_Sj with ⟨lam, hlam_uj, hlam_Sj⟩
  let evalToJ : (t : Fin c.length) → (i ≤ t.val ∧ t.val ≤ j) → (Fin (M.dim t) → K) → K :=
    fun t ht x =>
      dotProd (M.dim ⟨j, hj⟩) lam (fun a =>
        matVec (pathComp M.opF t.val (j - t.val) (by omega)) x
          ⟨a.val, by
            have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
            exact congrArg M.dim hidx.symm ▸ a.isLt⟩)
  have heval_u : ∀ (t : Fin c.length) (ht : i ≤ t.val ∧ t.val ≤ j), evalToJ t ht (uvec t ht) = 1 := by
    intro t ht
    dsimp only [evalToJ]
    have hvec : (fun a : Fin (M.dim ⟨j, hj⟩) =>
        matVec (pathComp M.opF t.val (j - t.val) (by omega)) (uvec t ht)
          ⟨a.val, by
            have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
            exact congrArg M.dim hidx.symm ▸ a.isLt⟩) = uj := by
      have hcomp := pathComp_vec_comp M.opF i (t.val - i) (j - t.val) (by omega) v
      funext a
      have hcast_t : ∀ (p q : ℕ) (hp : p + (j - t.val) < c.length) (hq : q + (j - t.val) < c.length) (hpq : p = q)
          (w : Fin (M.dim ⟨p, by omega⟩) → K) (b : Fin (M.dim ⟨q + (j - t.val), hq⟩)),
          matVec (pathComp M.opF q (j - t.val) hq) (fun y => w ⟨y.val, by subst hpq; exact y.isLt⟩) b =
          matVec (pathComp M.opF p (j - t.val) hp) w ⟨b.val, by subst hpq; exact b.isLt⟩ := by
        intro p q hp hq hpq w b; subst hpq; rfl
      rw [hcast_t (i + (t.val - i)) t.val (by omega) (by omega) (by omega)
          (matVec (pathComp M.opF i (t.val - i) (by omega)) v)]
      rw [hcomp]
      dsimp only [uj, uvec]
      have hcast_l : ∀ (l₁ l₂ : ℕ) (h1' : i + l₁ < c.length) (h2' : i + l₂ < c.length) (hl : l₁ = l₂)
          (b : Fin (M.dim ⟨i + l₁, h1'⟩)),
          matVec (pathComp M.opF i l₁ h1') v b =
          matVec (pathComp M.opF i l₂ h2') v ⟨b.val, by subst hl; exact b.isLt⟩ := by
        intro l₁ l₂ h1' h2' hl b; subst hl; rfl
      exact hcast_l (t.val - i + (j - t.val)) (j - i) _ _ (by omega) _
    rw [hvec, hlam_uj]
  let W : (t : Fin c.length) → Subspace K (M.dim t) := fun t => {
    mem := fun x => if ht : i ≤ t.val ∧ t.val ≤ j then evalToJ t ht x = 0 else True
    zero_mem := by
      by_cases ht : i ≤ t.val ∧ t.val ≤ j
      · rw [dif_pos ht]; dsimp only [evalToJ]
        rw [matVec_apply_zero, dotProd_zero_right]
      · rw [dif_neg ht]; trivial
    add_mem := fun x y hx hy => by
      by_cases ht : i ≤ t.val ∧ t.val ≤ j
      · rw [dif_pos ht] at hx hy ⊢
        dsimp only [evalToJ] at hx hy ⊢
        rw [matVec_add, dotProd_add_right, hx, hy, add_zero]
      · rw [dif_neg ht]; trivial
    smul_mem := fun s x hx => by
      by_cases ht : i ≤ t.val ∧ t.val ≤ j
      · rw [dif_pos ht] at hx ⊢
        dsimp only [evalToJ] at hx ⊢
        rw [matVec_smul, dotProd_smul_right, hx, mul_zero]
      · rw [dif_neg ht]; trivial
  }
  let u : (t : Fin c.length) → Fin (U.dim t) → Fin (M.dim t) → K :=
    fun t a =>
      if ht : i ≤ t.val ∧ t.val ≤ j then uvec t ht
      else Fin.elim0 ⟨a.val, by simpa [U, intervalRep, ht] using a.isLt⟩
  have huInd : ∀ t, LinIndep (u t) := by
    intro t coef hcoef a
    by_cases ht : i ≤ t.val ∧ t.val ≤ j
    · have hdimt : U.dim t = 1 := by dsimp only [U, intervalRep]; exact if_pos ht
      have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
      subst ha0
      have hvec : (fun x => coef ⟨0, by omega⟩ * uvec t ht x) = fun _ => 0 := by
        funext x
        have h1 := congrFun hcoef x
        have hfin1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → K), finSum m f = f ⟨0, by omega⟩ := by
          intro m hm f; subst hm; dsimp only [finSum]; exact zero_add _
        rw [hfin1 hdimt] at h1
        dsimp only [u] at h1; rw [dif_pos ht] at h1; exact h1
      have hev : evalToJ t ht (fun x => coef ⟨0, by omega⟩ * uvec t ht x) = coef ⟨0, by omega⟩ := by
        dsimp only [evalToJ]
        rw [matVec_smul]
        have hdot : dotProd (M.dim ⟨j, hj⟩) lam (fun a => coef ⟨0, by omega⟩ * matVec (pathComp M.opF t.val (j - t.val) (by omega)) (uvec t ht)
            ⟨a.val, by have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega); exact congrArg M.dim hidx.symm ▸ a.isLt⟩) =
            coef ⟨0, by omega⟩ * evalToJ t ht (uvec t ht) :=
          dotProd_smul_right (M.dim ⟨j, hj⟩) lam (coef ⟨0, by omega⟩) _
        rw [hdot, heval_u t ht, mul_one]
      rw [hvec] at hev
      have hz : evalToJ t ht (fun _ => 0) = 0 := by
        dsimp only [evalToJ]
        rw [matVec_apply_zero, dotProd_zero_right]
      exact hev.symm.trans hz
    · have ha : a.val < 0 := by simpa [U, intervalRep, ht] using a.isLt
      omega
  have huX : ∀ (t : Fin c.length) (a : Fin (U.dim t)),
      matVec (M.opX t) (u t a) = fun x => finSum (U.dim t) (fun b => U.opX t b a * u t b x) := by
    intro t a; funext x
    rw [hX0 t, matVec_zero]
    symm; apply finSum_eq_zero; intro b; dsimp only [U, intervalRep, matZero]; exact zero_mul _
  have huF : ∀ (t : ℕ) (h : t + 1 < c.length) (a : Fin (U.dim ⟨t, Nat.lt_of_succ_lt h⟩)),
      matVec (M.opF t h) (u ⟨t, Nat.lt_of_succ_lt h⟩ a) =
        fun x => finSum (U.dim ⟨t + 1, h⟩) (fun b => U.opF t h b a * u ⟨t + 1, h⟩ b x) := by
    intro t h a
    have ht : i ≤ t ∧ t ≤ j := by
      apply Classical.byContradiction; intro hnot
      have ha : a.val < 0 := by simpa [U, intervalRep, hnot] using a.isLt
      omega
    by_cases ht1 : t < j
    · have hdim1 : U.dim ⟨t + 1, h⟩ = 1 := by dsimp only [U, intervalRep]; exact if_pos (by omega)
      funext x
      have hfin1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → K), finSum m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; dsimp only [finSum]; exact zero_add _
      rw [hfin1 hdim1]
      dsimp only [U, intervalRep, u]
      rw [dif_pos ht, dif_pos (by omega), one_mul]
      dsimp only [uvec]
      have hstep : t + 1 - i = (t - i) + 1 := by omega
      have hcast_l : ∀ (l₁ l₂ : ℕ) (h1' : i + l₁ < c.length) (h2' : i + l₂ < c.length) (hl : l₁ = l₂)
          (b : Fin (M.dim ⟨i + l₁, h1'⟩)),
          matVec (pathComp M.opF i l₁ h1') v b =
          matVec (pathComp M.opF i l₂ h2') v ⟨b.val, by subst hl; exact b.isLt⟩ := by
        intro l₁ l₂ h1' h2' hl b; subst hl; rfl
      rw [hcast_l (t + 1 - i) ((t - i) + 1) _ _ hstep]
      dsimp only [pathComp]
      rw [matVec_matMul]
      have hF_eq : ∀ (p q : ℕ) (hp : p + 1 < c.length) (hq : q + 1 < c.length) (hpq : p = q)
          (w : Fin (M.dim ⟨p, Nat.lt_of_succ_lt hp⟩) → K) (b : Fin (M.dim ⟨q + 1, hq⟩)),
          matVec (M.opF q hq) (fun y => w ⟨y.val, by subst hpq; exact y.isLt⟩) b =
          matVec (M.opF p hp) w ⟨b.val, by subst hpq; exact b.isLt⟩ := by
        intro p q hp hq hpq w b; subst hpq; rfl
      exact hF_eq (i + (t - i)) t (by omega) h (by omega) _ x
    · have htj : t = j := by omega
      have hdim1 : U.dim ⟨t + 1, h⟩ = 0 := by dsimp only [U, intervalRep]; exact if_neg (by omega)
      funext x
      have hfin0 : ∀ {m : ℕ} (hm : m = 0) (f : Fin m → K), finSum m f = 0 := by
        intro m hm f; subst hm; rfl
      rw [hfin0 hdim1]
      dsimp only [u]; rw [dif_pos ht]
      have hzero_vec : matVec (M.opF t h) (uvec ⟨t, Nat.lt_of_succ_lt h⟩ ht) = fun _ => 0 := by
        apply Classical.byContradiction
        intro hne
        apply hmax
        refine ⟨i, by omega, v, ?_⟩
        intro hz
        apply hne
        funext y
        have hstep : pathComp M.opF i (L + 1) (by omega) =
            matMul (M.opF (i + L) (by omega)) (pathComp M.opF i L hE) := rfl
        have hy := congrFun hz ⟨y.val, by
          have hidx : (⟨t + 1, h⟩ : Fin c.length) = ⟨i + (L + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          exact congrArg M.dim hidx ▸ y.isLt⟩
        rw [hstep, matVec_matMul] at hy
        have hF_eq : ∀ (p q : ℕ) (hp : p + 1 < c.length) (hq : q + 1 < c.length) (hpq : p = q)
            (w : Fin (M.dim ⟨p, Nat.lt_of_succ_lt hp⟩) → K) (b : Fin (M.dim ⟨q + 1, hq⟩)),
            matVec (M.opF q hq) (fun z => w ⟨z.val, by subst hpq; exact z.isLt⟩) b =
            matVec (M.opF p hp) w ⟨b.val, by subst hpq; exact b.isLt⟩ := by
          intro p q hp hq hpq w b; subst hpq; rfl
        have hcast_l : ∀ (l₁ l₂ : ℕ) (h1' : i + l₁ < c.length) (h2' : i + l₂ < c.length) (hl : l₁ = l₂)
            (b : Fin (M.dim ⟨i + l₁, h1'⟩)),
            matVec (pathComp M.opF i l₁ h1') v b =
            matVec (pathComp M.opF i l₂ h2') v ⟨b.val, by subst hl; exact b.isLt⟩ := by
          intro l₁ l₂ h1' h2' hl b; subst hl; rfl
        have hu_eq : uvec ⟨t, Nat.lt_of_succ_lt h⟩ ht =
            fun z => matVec (pathComp M.opF i L hE) v
              ⟨z.val, by
                have hidx : (⟨t, Nat.lt_of_succ_lt h⟩ : Fin c.length) = ⟨i + L, hE⟩ := Fin.ext (by dsimp only; omega)
                exact congrArg M.dim hidx ▸ z.isLt⟩ := by
          funext z; dsimp only [uvec]; exact hcast_l (t - i) L _ hE (by omega) _
        rw [hu_eq, hF_eq (i + L) t (by omega) h (by omega) (matVec (pathComp M.opF i L hE) v) y]
        exact hy
      exact congrFun hzero_vec x
  have hWX : ∀ (t : Fin c.length) (x : Fin (M.dim t) → K), (W t).mem x → (W t).mem (matVec (M.opX t) x) := by
    intro t x _
    rw [hX0 t, matVec_zero]
    exact (W t).zero_mem
  have hWF : ∀ (t : ℕ) (h : t + 1 < c.length) (x : Fin (M.dim ⟨t, Nat.lt_of_succ_lt h⟩) → K),
      (W ⟨t, Nat.lt_of_succ_lt h⟩).mem x → (W ⟨t + 1, h⟩).mem (matVec (M.opF t h) x) := by
    intro t h x hx
    dsimp only [W] at hx ⊢
    by_cases ht1 : i ≤ t + 1 ∧ t + 1 ≤ j
    · rw [dif_pos ht1]
      by_cases ht0 : i ≤ t ∧ t ≤ j
      · rw [dif_pos ht0] at hx
        have hcomp_step : (fun a : Fin (M.dim ⟨j, hj⟩) =>
            matVec (pathComp M.opF (t + 1) (j - (t + 1)) (by omega)) (matVec (M.opF t h) x)
              ⟨a.val, by
                have hidx : (⟨t + 1 + (j - (t + 1)), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
                exact congrArg M.dim hidx.symm ▸ a.isLt⟩) =
            (fun a : Fin (M.dim ⟨j, hj⟩) =>
            matVec (pathComp M.opF t (j - t) (by omega)) x
              ⟨a.val, by
                have hidx : (⟨t + (j - t), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
                exact congrArg M.dim hidx.symm ▸ a.isLt⟩) := by
          have h1 := pathComp_vec_comp M.opF t 1 (j - (t + 1)) (by omega) x
          have hp1 : pathComp M.opF t 1 h = M.opF t h := by
            dsimp only [pathComp]; exact matMul_id_right _
          rw [hp1] at h1
          funext a
          have h1a := congrFun h1 ⟨a.val, by
            have hidx : (⟨t + 1 + (j - (t + 1)), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
            exact congrArg M.dim hidx.symm ▸ a.isLt⟩
          rw [h1a]
          have hcast_l : ∀ (l₁ l₂ : ℕ) (h1' : t + l₁ < c.length) (h2' : t + l₂ < c.length) (hl : l₁ = l₂)
              (b : Fin (M.dim ⟨t + l₁, h1'⟩)),
              matVec (pathComp M.opF t l₁ h1') x b =
              matVec (pathComp M.opF t l₂ h2') x ⟨b.val, by subst hl; exact b.isLt⟩ := by
            intro l₁ l₂ h1' h2' hl b; subst hl; rfl
          exact hcast_l (1 + (j - (t + 1))) (j - t) _ _ (by omega) _
        dsimp only [evalToJ] at hx ⊢
        rw [hcomp_step]; exact hx
      · have hi0 : 0 < i := by omega
        have hti : t = i - 1 := by omega
        dsimp only [evalToJ]
        apply hlam_Sj
        dsimp only [Sj]; rw [dif_pos hi0]
        refine ⟨fun z => x ⟨z.val, by
          have hidx : (⟨i - 1, by omega⟩ : Fin c.length) = ⟨t, Nat.lt_of_succ_lt h⟩ := Fin.ext (by dsimp only; omega)
          exact congrArg M.dim hidx ▸ z.isLt⟩, ?_⟩
        have h1 := pathComp_vec_comp M.opF t 1 (j - (t + 1)) (by omega) x
        have hp1 : pathComp M.opF t 1 h = M.opF t h := by dsimp only [pathComp]; exact matMul_id_right _
        rw [hp1] at h1
        funext a
        have h1a := congrFun h1 ⟨a.val, by
          have hidx : (⟨t + 1 + (j - (t + 1)), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
          exact congrArg M.dim hidx.symm ▸ a.isLt⟩
        rw [h1a]
        have hcast_both : ∀ (p q l₁ l₂ : ℕ) (hp : p + l₁ < c.length) (hq : q + l₂ < c.length)
            (hpq : p = q) (hl : l₁ = l₂) (w : Fin (M.dim ⟨p, by omega⟩) → K)
            (b : Fin (M.dim ⟨p + l₁, hp⟩)),
            matVec (pathComp M.opF p l₁ hp) w b =
            matVec (pathComp M.opF q l₂ hq) (fun z => w ⟨z.val, by subst hpq; exact z.isLt⟩)
              ⟨b.val, by subst hpq; subst hl; exact b.isLt⟩ := by
          intro p q l₁ l₂ hp hq hpq hl w b; subst hpq; subst hl; rfl
        exact hcast_both t (i - 1) (1 + (j - (t + 1))) (L + 1) _ _ hti (by omega) x _
    · rw [dif_neg ht1]; trivial
  have hDisj : ∀ (t : Fin c.length) (x : Fin (M.dim t) → K), InSpan (u t) x → (W t).mem x → x = fun _ => 0 := by
    intro t x ⟨coef, hx⟩ hxW
    by_cases ht : i ≤ t.val ∧ t.val ≤ j
    · have hdimt : U.dim t = 1 := by dsimp only [U, intervalRep]; exact if_pos ht
      have hfin1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → K), finSum m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; dsimp only [finSum]; exact zero_add _
      have hx' : x = fun a => coef ⟨0, by omega⟩ * uvec t ht a := by
        funext a; rw [hx]; dsimp only; rw [hfin1 hdimt (fun b => coef b * u t b a)]; dsimp only [u]; rw [dif_pos ht]
      dsimp only [W] at hxW; rw [dif_pos ht] at hxW
      rw [hx'] at hxW
      have hev : evalToJ t ht (fun a => coef ⟨0, by omega⟩ * uvec t ht a) = coef ⟨0, by omega⟩ := by
        dsimp only [evalToJ]
        rw [matVec_smul]
        have hdot : dotProd (M.dim ⟨j, hj⟩) lam (fun b => coef ⟨0, by omega⟩ * matVec (pathComp M.opF t.val (j - t.val) (by omega)) (uvec t ht)
            ⟨b.val, by have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega); exact congrArg M.dim hidx.symm ▸ b.isLt⟩) =
            coef ⟨0, by omega⟩ * evalToJ t ht (uvec t ht) :=
          dotProd_smul_right (M.dim ⟨j, hj⟩) lam (coef ⟨0, by omega⟩) _
        rw [hdot, heval_u t ht, mul_one]
      have hc0 : coef ⟨0, by omega⟩ = 0 := hev.symm.trans hxW
      rw [hx', hc0]; funext _; exact zero_mul _
    · have hdimt : U.dim t = 0 := by dsimp only [U, intervalRep]; exact if_neg ht
      have hfin0 : ∀ {m : ℕ} (hm : m = 0) (f : Fin m → K), finSum m f = 0 := by
        intro m hm f; subst hm; rfl
      rw [hx]; funext a; exact hfin0 hdimt _
  have hSum : ∀ (t : Fin c.length) (x : Fin (M.dim t) → K),
      ∃ (v₁ v₂ : Fin (M.dim t) → K), InSpan (u t) v₁ ∧ (W t).mem v₂ ∧ x = fun a => v₁ a + v₂ a := by
    intro t x
    by_cases ht : i ≤ t.val ∧ t.val ≤ j
    · have hdimt : U.dim t = 1 := by dsimp only [U, intervalRep]; exact if_pos ht
      let s : K := evalToJ t ht x
      refine ⟨fun a => s * uvec t ht a, fun a => x a - s * uvec t ht a, ?_, ?_, ?_⟩
      · refine ⟨fun _ => s, ?_⟩
        funext a
        have hfin1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → K), finSum m f = f ⟨0, by omega⟩ := by
          intro m hm f; subst hm; dsimp only [finSum]; exact zero_add _
        rw [hfin1 hdimt]; dsimp only [u]; rw [dif_pos ht]
      · dsimp only [W]; rw [dif_pos ht]
        dsimp only [evalToJ]
        have hs' : (fun a => x a - s * uvec t ht a) = fun a => x a + (-s) * uvec t ht a := by
          funext a; rw [sub_eq_add_neg, neg_mul]
        rw [hs', matVec_add, matVec_smul]
        have hdot1 := dotProd_add_right (M.dim ⟨j, hj⟩) lam
          (fun b => matVec (pathComp M.opF t.val (j - t.val) (by omega)) x
            ⟨b.val, by have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega); exact congrArg M.dim hidx.symm ▸ b.isLt⟩)
          (fun b => (-s) * matVec (pathComp M.opF t.val (j - t.val) (by omega)) (uvec t ht)
            ⟨b.val, by have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega); exact congrArg M.dim hidx.symm ▸ b.isLt⟩)
        rw [hdot1]
        have hdot2 := dotProd_smul_right (M.dim ⟨j, hj⟩) lam (-s)
          (fun b => matVec (pathComp M.opF t.val (j - t.val) (by omega)) (uvec t ht)
            ⟨b.val, by have hidx : (⟨t.val + (j - t.val), by omega⟩ : Fin c.length) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega); exact congrArg M.dim hidx.symm ▸ b.isLt⟩)
        rw [hdot2, show dotProd (M.dim ⟨j, hj⟩) lam (fun b => matVec (pathComp M.opF t.val (j - t.val) (by omega)) (uvec t ht) _) = 1 from heval_u t ht]
        rw [mul_one]
        exact add_neg_cancel s
      · funext a; dsimp only; exact (add_sub_cancel_left_aux (x a) (s * uvec t ht a)).symm
    · refine ⟨fun _ => 0, x, ⟨fun _ => 0, by funext a; symm; apply finSum_eq_zero; intro _; exact zero_mul _⟩, ?_, ?_⟩
      · dsimp only [W]; rw [dif_neg ht]; trivial
      · funext a; exact (zero_add (x a)).symm
  rcases rep_split_of_complementary M U u huInd huX huF W hWX hWF hDisj hSum with ⟨Wrep, ⟨isoSplit⟩⟩
  have hUpos : 0 < U.totalDim := (intervalRep_indec K c hkup i j hi hij hj hrel).1
  exact ⟨i, j, hi, U, hij, hj, hrel, isIntervalRep_intervalRep K c hkup i j _,
    rep_iso_of_indec_split hM hUpos isoSplit⟩

private lemma nakayama_interval_unique (K : Type) [Field K] (c : List ℕ)
    (i₁ j₁ i₂ j₂ : ℕ) (M₁ M₂ : Rep K c 1)
    (h1 : i₁ ≤ j₁) (hj1 : j₁ < c.length) (h2 : i₂ ≤ j₂) (hj2 : j₂ < c.length)
    (hI1 : IsIntervalRep i₁ j₁ M₁) (hI2 : IsIntervalRep i₂ j₂ M₂)
    (hiso : Nonempty (RepIso M₁ M₂)) : i₁ = i₂ ∧ j₁ = j₂ := by
  rcases hiso with ⟨e⟩
  have hdim := repIso_dim_eq e
  have hiff : ∀ (t : ℕ) (ht : t < c.length), (i₁ ≤ t ∧ t ≤ j₁) ↔ (i₂ ≤ t ∧ t ≤ j₂) := by
    intro t ht
    have hd := hdim ⟨t, ht⟩
    rw [hI1.1 ⟨t, ht⟩, hI2.1 ⟨t, ht⟩] at hd
    constructor
    · intro h; rw [if_pos h] at hd; apply Classical.byContradiction; intro hnot; rw [if_neg hnot] at hd; omega
    · intro h; rw [if_pos h] at hd; apply Classical.byContradiction; intro hnot; rw [if_neg hnot] at hd; omega
  have ha1 := (hiff i₁ (by omega)).1 ⟨Nat.le_refl i₁, h1⟩
  have ha2 := (hiff i₂ (by omega)).2 ⟨Nat.le_refl i₂, h2⟩
  have hb1 := (hiff j₁ hj1).1 ⟨h1, Nat.le_refl j₁⟩
  have hb2 := (hiff j₂ hj2).2 ⟨h2, Nat.le_refl j₂⟩
  omega

private lemma nakayama_ar_mesh (K : Type) [Field K] (c : List ℕ) (hkup : IsLinearKupisch c)
    (i j : ℕ) (hi : i < c.length) (_hj : j + 1 < c.length) (hij : i ≤ j)
    (hrel : j + 1 - i < c[i]'hi) :
    ∃ (A B₁ B₂ B C : Rep K c 1) (f : RepHom A B) (g : RepHom B C),
      IsIntervalRep (i + 1) (j + 1) A ∧
      IsIntervalRep (i + 1) j B₁ ∧
      IsIntervalRep i (j + 1) B₂ ∧
      IsDirectSum B₁ B₂ B ∧
      IsIntervalRep i j C ∧
      IsShortExact f g := by
  have hrelA : ∀ (hi1 : i + 1 < c.length), i + 1 ≤ j + 1 → j + 1 - (i + 1) < c[i + 1]'hi1 := by
    intro hi1 _; have hmon := kupisch_monotone hkup i (i + 1) (Nat.le_succ i) hi1; omega
  have hrelB1 : ∀ (hi1 : i + 1 < c.length), i + 1 ≤ j → j - (i + 1) < c[i + 1]'hi1 := by
    intro hi1 _; have hmon := kupisch_monotone hkup i (i + 1) (Nat.le_succ i) hi1; omega
  let A : Rep K c 1 := intervalRep K c hkup (i + 1) (j + 1) hrelA
  let B₁ : Rep K c 1 := intervalRep K c hkup (i + 1) j hrelB1
  let B₂ : Rep K c 1 := intervalRep K c hkup i (j + 1) (fun _ _ => hrel)
  let B : Rep K c 1 := directSumDef B₁ B₂
  let C : Rep K c 1 := intervalRep K c hkup i j (fun _ _ => by omega)
  let f : RepHom A B := {
    map := fun _ _ _ => 1
    commX := fun _ => by
      dsimp only [A, B, B₁, B₂, directSumDef, intervalRep]
      rw [matBlockDiag_zero, matMul_zero_right, matMul_zero_left]
    commF := fun t ht => by
      funext a b
      dsimp only [matMul, A, B, B₁, B₂, directSumDef, intervalRep, matBlockDiag]
      have hbt : i + 1 ≤ t ∧ t ≤ j + 1 := by
        apply Classical.byContradiction; intro hnot
        have hb : b.val < 0 := by simpa [A, intervalRep, hnot] using b.isLt
        omega
      have hat1 : t + 1 ≤ j + 1 := by
        apply Classical.byContradiction; intro hnot
        have h0 : (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) + (if i ≤ t + 1 ∧ t + 1 ≤ j + 1 then 1 else 0) = 0 := by
          rw [if_neg (by omega), if_neg (by omega)]
        have ha : a.val < 0 := by
          have ha' := a.isLt
          dsimp only [B, B₁, B₂, directSumDef, intervalRep] at ha'
          omega
        omega
      have hdimA1 : (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j + 1 then 1 else 0) = 1 := if_pos (by omega)
      have hfin1 : ∀ {m : ℕ} (hm : m = 1) (fn : Fin m → K), finSum m fn = fn ⟨0, by omega⟩ := by
        intro m hm fn; subst hm; dsimp only [finSum]; exact zero_add _
      have hL : finSum (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j + 1 then 1 else 0) (fun _ => (1 : K) * 1) = 1 := by
        rw [hfin1 hdimA1, mul_one]
      rw [hL, finSum_split]
      by_cases ha : a.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0)
      · have hdimB1_0 : (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) = 1 := by
          have ht1 : i + 1 ≤ t + 1 ∧ t + 1 ≤ j := by
            apply Classical.byContradiction; intro hnot; rw [if_neg hnot] at ha; omega
          exact if_pos (by omega)
        have hR1 : finSum (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) (fun x =>
            (if ha' : a.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hx : x.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then (1 : K) else 0
            else if hx : x.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1) * 1) = 1 := by
          rw [hfin1 hdimB1_0, dif_pos ha, dif_pos (by omega), mul_one]
        have hR2 : finSum (if i ≤ t ∧ t ≤ j + 1 then 1 else 0) (fun y =>
            (if ha' : a.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hy : (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then (1 : K) else 0
            else if hy : (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1) * 1) = 0 := by
          apply finSum_eq_zero; intro y; rw [dif_pos ha, dif_neg (by omega), zero_mul]
        rw [hR1, hR2, add_zero]
      · have hdimB2_0 : (if i ≤ t ∧ t ≤ j + 1 then 1 else 0) = 1 := if_pos (by omega)
        have hR1 : finSum (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) (fun x =>
            (if ha' : a.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hx : x.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then (1 : K) else 0
            else if hx : x.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1) * 1) = 0 := by
          apply finSum_eq_zero; intro x; rw [dif_neg ha, dif_pos x.isLt, zero_mul]
        have hR2 : finSum (if i ≤ t ∧ t ≤ j + 1 then 1 else 0) (fun y =>
            (if ha' : a.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hy : (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then (1 : K) else 0
            else if hy : (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1) * 1) = 1 := by
          rw [hfin1 hdimB2_0, dif_neg ha, dif_neg (by omega), mul_one]
        rw [hR1, hR2, zero_add]
  }
  let g : RepHom B C := {
    map := fun t _ b => if b.val < B₁.dim t then 1 else -1
    commX := fun _ => by
      dsimp only [B, B₁, B₂, C, directSumDef, intervalRep]
      rw [matBlockDiag_zero, matMul_zero_right, matMul_zero_left]
    commF := fun t ht => by
      funext a b
      dsimp only [matMul, B, B₁, B₂, C, directSumDef, intervalRep, matBlockDiag]
      have hat : i ≤ t + 1 ∧ t + 1 ≤ j := by
        apply Classical.byContradiction; intro hnot
        have ha : a.val < 0 := by simpa [C, intervalRep, hnot] using a.isLt
        omega
      have hdimC0 : (if i ≤ t ∧ t ≤ j then 1 else 0) = 1 := by
        have hbt : i ≤ t := by
          apply Classical.byContradiction; intro hnot
          have hb : b.val < 0 := by
            simpa [B, B₁, B₂, directSumDef, intervalRep, show ¬ (i + 1 ≤ t ∧ t ≤ j) by omega, show ¬ (i ≤ t ∧ t ≤ j + 1) by omega] using b.isLt
          omega
        exact if_pos (by omega)
      have hfin1 : ∀ {m : ℕ} (hm : m = 1) (fn : Fin m → K), finSum m fn = fn ⟨0, by omega⟩ := by
        intro m hm fn; subst hm; dsimp only [finSum]; exact zero_add _
      symm; rw [hfin1 hdimC0, one_mul]; symm
      rw [finSum_split]
      by_cases hb : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0)
      · have hbt1 : i + 1 ≤ t ∧ t ≤ j := by
          apply Classical.byContradiction; intro hnot; rw [if_neg hnot] at hb; omega
        have hdimB1_1 : (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) = 1 := if_pos (by omega)
        have hL1 : finSum (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) (fun x =>
            (if x.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then (1 : K) else -1) *
            (if hx : x.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 1 else 0
            else if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1)) = 1 := by
          rw [hfin1 hdimB1_1, if_pos (by omega), dif_pos (by omega), dif_pos hb, mul_one]
        have hL2 : finSum (if i ≤ t + 1 ∧ t + 1 ≤ j + 1 then 1 else 0) (fun y =>
            (if (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then (1 : K) else -1) *
            (if hy : (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 1 else 0
            else if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1)) = 0 := by
          apply finSum_eq_zero; intro y; rw [dif_neg (by omega), dif_pos hb, mul_zero]
        exact (congrArg₂ HAdd.hAdd hL1 hL2).trans (by simp [hb])
      · have hdimB2_1 : (if i ≤ t + 1 ∧ t + 1 ≤ j + 1 then 1 else 0) = 1 := if_pos (by omega)
        have hL1 : finSum (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) (fun x =>
            (if x.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then (1 : K) else -1) *
            (if hx : x.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 1 else 0
            else if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1)) = 0 := by
          apply finSum_eq_zero; intro x; rw [dif_pos x.isLt, dif_neg hb, mul_zero]
        have hL2 : finSum (if i ≤ t + 1 ∧ t + 1 ≤ j + 1 then 1 else 0) (fun y =>
            (if (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then (1 : K) else -1) *
            (if hy : (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) + y.val < (if i + 1 ≤ t + 1 ∧ t + 1 ≤ j then 1 else 0) then
              if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 1 else 0
            else if hb' : b.val < (if i + 1 ≤ t ∧ t ≤ j then 1 else 0) then 0 else 1)) = -1 := by
          rw [hfin1 hdimB2_1, if_neg (by omega), dif_neg (by omega), dif_neg hb, mul_one]
        exact (congrArg₂ HAdd.hAdd hL1 hL2).trans (by simp [hb])
  }
  refine ⟨A, B₁, B₂, B, C, f, g,
    isIntervalRep_intervalRep K c hkup (i + 1) (j + 1) hrelA,
    isIntervalRep_intervalRep K c hkup (i + 1) j hrelB1,
    isIntervalRep_intervalRep K c hkup i (j + 1) _,
    isDirectSum_directSumDef B₁ B₂,
    isIntervalRep_intervalRep K c hkup i j _, ?_⟩
  have hfin1 : ∀ {m : ℕ} (hm : m = 1) (fn : Fin m → K), finSum m fn = fn ⟨0, by omega⟩ := by
    intro m hm fn; subst hm; dsimp only [finSum]; exact zero_add _
  refine ⟨?_, ?_, ?_⟩
  · intro t x hx
    funext a
    have ht : i + 1 ≤ t.val ∧ t.val ≤ j + 1 := by
      apply Classical.byContradiction; intro hnot
      have ha : a.val < 0 := by simpa [A, intervalRep, hnot] using a.isLt
      omega
    have hdimA : A.dim t = 1 := by dsimp only [A, intervalRep]; exact if_pos ht
    have hdimB2 : B₂.dim t = 1 := by dsimp only [B₂, intervalRep]; exact if_pos (by omega)
    have hval := congrFun hx ⟨B₁.dim t, by dsimp only [B, directSumDef]; omega⟩
    dsimp only [matVec, f] at hval
    rw [hfin1 hdimA, one_mul] at hval
    have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
    rw [ha0]; exact hval
  · intro t z
    by_cases ht : i ≤ t.val ∧ t.val ≤ j
    · have hdimC : C.dim t = 1 := by dsimp only [C, intervalRep]; exact if_pos ht
      have hdimB2 : B₂.dim t = 1 := by dsimp only [B₂, intervalRep]; exact if_pos (by omega)
      refine ⟨fun b => if b.val < B₁.dim t then 0 else -z ⟨0, by omega⟩, ?_⟩
      funext a
      have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
      rw [ha0]
      dsimp only [matVec, g, B, directSumDef]
      rw [finSum_split]
      have h1 : finSum (B₁.dim t) (fun x =>
          (if x.val < B₁.dim t then (1 : K) else -1) * if x.val < B₁.dim t then 0 else -z ⟨0, by omega⟩) = 0 := by
        apply finSum_eq_zero; intro x; simp only [x.isLt, ↓reduceIte, mul_zero]
      have h2 : finSum (B₂.dim t) (fun y =>
          (if B₁.dim t + y.val < B₁.dim t then (1 : K) else -1) *
          if B₁.dim t + y.val < B₁.dim t then 0 else -z ⟨0, by omega⟩) = z ⟨0, by omega⟩ := by
        rw [hfin1 hdimB2, if_neg (by omega), if_neg (by omega), neg_one_mul, neg_neg]
      rw [h1, h2, zero_add]
    · refine ⟨fun _ => 0, ?_⟩
      funext a; have ha : a.val < 0 := by simpa [C, intervalRep, ht] using a.isLt
      omega
  · intro t y
    constructor
    · intro hgy
      by_cases ht : i + 1 ≤ t.val ∧ t.val ≤ j + 1
      · have hdimA : A.dim t = 1 := by dsimp only [A, intervalRep]; exact if_pos ht
        have hdimB2 : B₂.dim t = 1 := by dsimp only [B₂, intervalRep]; exact if_pos (by omega)
        refine ⟨fun _ => y ⟨B₁.dim t, by dsimp only [B, directSumDef]; omega⟩, ?_⟩
        funext b
        dsimp only [matVec, f]
        rw [hfin1 hdimA, one_mul]
        by_cases hb : b.val < B₁.dim t
        · have htC : i ≤ t.val ∧ t.val ≤ j := by
            have htB1 : i + 1 ≤ t.val ∧ t.val ≤ j := by
              apply Classical.byContradiction; intro hnot
              dsimp only [B₁, intervalRep] at hb; rw [if_neg hnot] at hb; omega
            omega
          have hdimB1 : B₁.dim t = 1 := by dsimp only [B₁, intervalRep]; exact if_pos (by omega)
          have hdimC : C.dim t = 1 := by dsimp only [C, intervalRep]; exact if_pos htC
          have h0 := congrFun hgy ⟨0, by omega⟩
          dsimp only [matVec, g, B, directSumDef] at h0
          rw [finSum_split] at h0
          have h1 : finSum (B₁.dim t) (fun x =>
              (if x.val < B₁.dim t then (1 : K) else -1) * y ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩) =
              y ⟨0, by dsimp only [B, directSumDef]; omega⟩ := by
            rw [hfin1 hdimB1, if_pos (by omega), one_mul]
          have h2 : finSum (B₂.dim t) (fun x =>
              (if B₁.dim t + x.val < B₁.dim t then (1 : K) else -1) * y ⟨B₁.dim t + x.val, Nat.add_lt_add_left x.isLt _⟩) =
              -(y ⟨B₁.dim t, by dsimp only [B, directSumDef]; omega⟩) := by
            rw [hfin1 hdimB2, if_neg (by omega), neg_one_mul]
            have heq : (⟨B₁.dim t + 0, Nat.add_lt_add_left (by omega : 0 < B₂.dim t) (B₁.dim t)⟩ : Fin (B.dim t)) =
                ⟨B₁.dim t, by dsimp only [B, directSumDef]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]
          have h0' : (finSum (B₁.dim t) (fun x => (if x.val < B₁.dim t then (1 : K) else -1) * y ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩)) +
              (finSum (B₂.dim t) (fun z => (if B₁.dim t + z.val < B₁.dim t then (1 : K) else -1) * y ⟨B₁.dim t + z.val, Nat.add_lt_add_left z.isLt _⟩)) = 0 := h0
          rw [h1, h2] at h0'
          have h0 := h0'
          have hb0 : b = ⟨0, by dsimp only [B, directSumDef]; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hb0]
          exact (sub_eq_zero_aux (by rw [sub_eq_add_neg]; exact h0)).symm
        · have hb1 : b = ⟨B₁.dim t, by dsimp only [B, directSumDef]; omega⟩ := by
            have := b.isLt; dsimp only [B, directSumDef] at this; exact Fin.ext (by dsimp only; omega)
          rw [hb1]
      · refine ⟨fun _ => 0, ?_⟩
        funext b
        have hdimA : A.dim t = 0 := by dsimp only [A, intervalRep]; exact if_neg ht
        have hfin0 : ∀ {m : ℕ} (hm : m = 0) (fn : Fin m → K), finSum m fn = 0 := by
          intro m hm fn; subst hm; rfl
        dsimp only [matVec, f]; rw [hfin0 hdimA]
        by_cases hti : t.val = i
        · have hdimB1 : B₁.dim t = 0 := by dsimp only [B₁, intervalRep]; exact if_neg (by omega)
          have hdimB2 : B₂.dim t = 1 := by dsimp only [B₂, intervalRep]; exact if_pos (by omega)
          have hdimC : C.dim t = 1 := by dsimp only [C, intervalRep]; exact if_pos (by omega)
          have h0 := congrFun hgy ⟨0, by omega⟩
          dsimp only [matVec, g, B, directSumDef] at h0
          rw [finSum_split, hfin0 hdimB1, zero_add, hfin1 hdimB2, if_neg (by omega), neg_one_mul] at h0
          have hb0 : b = ⟨B₁.dim t + 0, by dsimp only [B, directSumDef]; omega⟩ := by
            have := b.isLt; dsimp only [B, directSumDef] at this; exact Fin.ext (by dsimp only; omega)
          rw [hb0]
          have hneg : -(-y ⟨B₁.dim t + 0, by dsimp only [B, directSumDef]; omega⟩) = -0 := congrArg Neg.neg h0
          rw [neg_neg, neg_zero_aux] at hneg
          exact hneg.symm
        · have hb : b.val < 0 := by simpa [B, B₁, B₂, directSumDef, intervalRep, show ¬ (i + 1 ≤ t.val ∧ t.val ≤ j) by omega, show ¬ (i ≤ t.val ∧ t.val ≤ j + 1) by omega] using b.isLt
          omega
    · rintro ⟨x, rfl⟩
      funext a
      have htC : i ≤ t.val ∧ t.val ≤ j := by
        apply Classical.byContradiction; intro hnot
        have ha : a.val < 0 := by simpa [C, intervalRep, hnot] using a.isLt
        omega
      by_cases ht1 : i + 1 ≤ t.val
      · have hdimA : A.dim t = 1 := by dsimp only [A, intervalRep]; exact if_pos (by omega)
        have hdimB1 : B₁.dim t = 1 := by dsimp only [B₁, intervalRep]; exact if_pos (by omega)
        have hdimB2 : B₂.dim t = 1 := by dsimp only [B₂, intervalRep]; exact if_pos (by omega)
        dsimp only [matVec, g, f, B, directSumDef]
        rw [finSum_split]
        have h1 : finSum (B₁.dim t) (fun u =>
            (if u.val < B₁.dim t then (1 : K) else -1) * finSum (A.dim t) (fun v => (1 : K) * x v)) =
            x ⟨0, by omega⟩ := by
          rw [hfin1 hdimB1, if_pos (by omega), one_mul, hfin1 hdimA, one_mul]
        have h2 : finSum (B₂.dim t) (fun u =>
            (if B₁.dim t + u.val < B₁.dim t then (1 : K) else -1) * finSum (A.dim t) (fun v => (1 : K) * x v)) =
            -(x ⟨0, by omega⟩) := by
          rw [hfin1 hdimB2, if_neg (by omega), neg_one_mul, hfin1 hdimA, one_mul]
        rw [h1, h2, add_neg_cancel]
      · have hdimA : A.dim t = 0 := by dsimp only [A, intervalRep]; exact if_neg (by omega)
        have hfin0 : ∀ {m : ℕ} (hm : m = 0) (fn : Fin m → K), finSum m fn = 0 := by
          intro m hm fn; subst hm; rfl
        dsimp only [matVec, g, f]
        apply finSum_eq_zero; intro b; rw [hfin0 hdimA, mul_zero]

private lemma nakayama_repFinite (K : Type) [Field K] (c : List ℕ) (hkup : IsLinearKupisch c) :
    IsRepFinite K c 1 := by
  let mkRow : (i : ℕ) → List (Rep K c 1) := fun i =>
    if hi : i < c.length then
      List.ofFn (fun d : Fin (min (c[i]'hi) (c.length - i)) =>
        intervalRep K c hkup i (i + d.val) (fun _ _ => by have := d.isLt; omega))
    else []
  let L : List (Rep K c 1) := (List.ofFn (fun i : Fin c.length => mkRow i.val)).flatten
  refine ⟨L, fun M hM => ?_⟩
  rcases nakayama_indec_classify K c hkup M hM with ⟨i, j, hi, N, hij, hj, hrel, hIN, ⟨iso⟩⟩
  let d : Fin (min (c[i]'hi) (c.length - i)) := ⟨j - i, by omega⟩
  let N₀ : Rep K c 1 := intervalRep K c hkup i (i + d.val) (fun _ _ => by have := d.isLt; omega)
  have hmem : N₀ ∈ L := by
    dsimp only [L]
    rw [List.mem_flatten]
    refine ⟨mkRow i, ?_, ?_⟩
    · rw [List.mem_ofFn]; exact ⟨⟨i, hi⟩, rfl⟩
    · dsimp only [mkRow]; rw [dif_pos hi, List.mem_ofFn]; exact ⟨d, rfl⟩
  have hdim_eq : ∀ t : Fin c.length, N.dim t = N₀.dim t := by
    intro t; rw [hIN.1 t]; dsimp only [N₀, intervalRep, d]
    have hjeq : i + (j - i) = j := by omega
    rw [hjeq]
  let iso2 : RepIso N N₀ := {
    toHom := {
      map := fun t => matCast (hdim_eq t) rfl (matId (N.dim t))
      commX := fun t => by
        have hNX : N.opX t = matZero _ _ := by
          have h := N.nilpX t; dsimp only [matPow] at h; rwa [matMul_id_right] at h
        rw [hNX, matMul_zero_right]; dsimp only [N₀, intervalRep]; exact (matMul_zero_left _).symm
      commF := fun t ht => by
        rw [matCast_id_mul]
        have hNF : matCast (hdim_eq ⟨t + 1, ht⟩) (hdim_eq ⟨t, Nat.lt_of_succ_lt ht⟩) (N.opF t ht) = N₀.opF t ht := by
          funext a b; dsimp only [matCast, N₀, intervalRep]; exact hIN.2 t ht _ _
        rw [← hNF, matCast_mul, matMul_id_right]
    }
    invHom := {
      map := fun t => matCast rfl (hdim_eq t) (matId (N.dim t))
      commX := fun t => by
        have hNX : N.opX t = matZero _ _ := by
          have h := N.nilpX t; dsimp only [matPow] at h; rwa [matMul_id_right] at h
        rw [hNX, matMul_zero_left]; dsimp only [N₀, intervalRep]; exact matMul_zero_right _
      commF := fun t ht => by
        have hNF : matCast (hdim_eq ⟨t + 1, ht⟩) (hdim_eq ⟨t, Nat.lt_of_succ_lt ht⟩) (N.opF t ht) = N₀.opF t ht := by
          funext a b; dsimp only [matCast, N₀, intervalRep]; exact hIN.2 t ht _ _
        rw [← hNF, matCast_mul, matMul_id_left, matCast_mul_id]
    }
    left_inv := fun t => by rw [matCast_mul, matMul_id_left, matCast_id]
    right_inv := fun t => by rw [matCast_mul, matMul_id_left, matCast_id]
  }
  exact ⟨N₀, hmem, ⟨repIsoTrans iso iso2⟩⟩

/-! ## Section 5: Part 3 — Nilpotent Jordan Blocks (`c = [1]`) -/

private def jordanMat (K : Type) [Zero K] [One K] (k : ℕ) : Fin k → Fin k → K :=
  fun a b => if a.val = b.val + 1 then 1 else 0

private lemma jordanMat_pow {K : Type} [Semiring K] (k : ℕ) :
    ∀ (m : ℕ) (a b : Fin k),
      matPow (jordanMat K k) m a b = if a.val = b.val + m then 1 else 0
  | 0, a, b => by
    dsimp only [matPow, matId]
    by_cases h : a.val = b.val + 0
    · rw [if_pos (Fin.ext (by omega)), if_pos h]
    · rw [if_neg (fun h' => h (by have := congrArg Fin.val h'; omega)), if_neg h]
  | m + 1, a, b => by
    dsimp only [matPow, matMul, jordanMat]
    have hcongr : finSum k (fun t =>
        (if a.val = t.val + 1 then (1 : K) else 0) * matPow (jordanMat K k) m t b) =
        finSum k (fun t =>
        if a.val = t.val + 1 then (if t.val = b.val + m then (1 : K) else 0) else 0) := by
      apply finSum_congr; intro t
      rw [jordanMat_pow k m t b]
      by_cases h : a.val = t.val + 1
      · rw [if_pos h, if_pos h, one_mul]
      · rw [if_neg h, if_neg h, zero_mul]
    rw [hcongr]
    by_cases ha0 : a.val = 0
    · have h0 : finSum k (fun t : Fin k => if a.val = t.val + 1 then (if t.val = b.val + m then (1 : K) else 0) else 0) = 0 := by
        apply finSum_eq_zero; intro t; rw [if_neg (by omega)]
      rw [h0, if_neg (by omega)]
    · let t0 : Fin k := ⟨a.val - 1, by omega⟩
      have hc2 : finSum k (fun t : Fin k => if a.val = t.val + 1 then (if t.val = b.val + m then (1 : K) else 0) else 0) =
          finSum k (fun t : Fin k => if t = t0 then (if t.val = b.val + m then (1 : K) else 0) else 0) := by
        apply finSum_congr; intro t
        by_cases h : t.val = a.val - 1
        · rw [if_pos (by omega), if_pos (Fin.ext h)]
        · rw [if_neg (by omega), if_neg (fun h' => h (congrArg Fin.val h'))]
      rw [hc2, finSum_ite_eq]
      dsimp only [t0]
      by_cases h : a.val = b.val + (m + 1)
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]

private def jordanRep (K : Type) [Field K] {r : ℕ} (k : ℕ) (hkr : k ≤ r) : Rep K [1] r where
  dim _ := k
  opX _ := jordanMat K k
  opF _ h := False.elim (by dsimp only [List.length] at h; omega)
  nilpX _ := by
    funext a b
    rw [jordanMat_pow k r a b, if_neg (by have := a.isLt; omega)]
    rfl
  comm _ h := False.elim (by dsimp only [List.length] at h; omega)
  kupischRel i hi hEnd := by
    dsimp only [List.length] at hi hEnd
    have hi0 : i = 0 := by omega
    subst hi0
    dsimp only [List.getElem_cons_zero] at hEnd
    omega

private lemma isJordanRep_jordanRep (K : Type) [Field K] {r : ℕ} (k : ℕ) (hkr : k ≤ r) :
    IsJordanRep k (jordanRep K k hkr) :=
  ⟨rfl, fun _ _ => rfl⟩

private lemma jordanRep_indec (K : Type) [Field K] {r : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    IsIndecomposable (jordanRep K k hkr) := by
  let M := jordanRep K k hkr
  have hpos : 0 < M.totalDim := by
    dsimp only [Rep.totalDim, M, jordanRep, List.length_cons, List.length_nil, finSum]; omega
  apply isIndecomposable_of_end_idemp M hpos
  intro e he2
  let E : Fin k → Fin k → K := e.map ⟨0, Nat.zero_lt_one⟩
  have hEcomm : matMul E (jordanMat K k) = matMul (jordanMat K k) E := e.commX ⟨0, Nat.zero_lt_one⟩
  have hE2 : matMul E E = E := he2 ⟨0, Nat.zero_lt_one⟩
  have hEJ : ∀ a b : Fin k, matMul E (jordanMat K k) a b =
      if hb : b.val + 1 < k then E a ⟨b.val + 1, hb⟩ else 0 := by
    intro a b; dsimp only [matMul, jordanMat]
    by_cases hb : b.val + 1 < k
    · rw [dif_pos hb]
      have hc : finSum k (fun t => E a t * if t.val = b.val + 1 then (1 : K) else 0) =
          finSum k (fun t => if t = ⟨b.val + 1, hb⟩ then E a t else 0) := by
        apply finSum_congr; intro t
        by_cases h : t.val = b.val + 1
        · rw [if_pos h, mul_one, if_pos (Fin.ext h)]
        · rw [if_neg h, mul_zero, if_neg (fun h' => h (congrArg Fin.val h'))]
      rw [hc, finSum_ite_eq]
    · rw [dif_neg hb]; apply finSum_eq_zero; intro t; rw [if_neg (by have := t.isLt; omega), mul_zero]
  have hJE : ∀ a b : Fin k, matMul (jordanMat K k) E a b =
      if ha : 0 < a.val then E ⟨a.val - 1, by omega⟩ b else 0 := by
    intro a b; dsimp only [matMul, jordanMat]
    by_cases ha : 0 < a.val
    · rw [dif_pos ha]
      have hc : finSum k (fun t => (if a.val = t.val + 1 then (1 : K) else 0) * E t b) =
          finSum k (fun t => if t = ⟨a.val - 1, by omega⟩ then E t b else 0) := by
        apply finSum_congr; intro t
        by_cases h : t.val = a.val - 1
        · rw [if_pos (by omega), one_mul, if_pos (Fin.ext h)]
        · rw [if_neg (by omega), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
      rw [hc, finSum_ite_eq]
    · rw [dif_neg ha]; apply finSum_eq_zero; intro t; rw [if_neg (by omega), zero_mul]
  have hlt0 : ∀ (a b : Fin k), a.val < b.val → E a b = 0 := by
    intro a
    induction ha_val : a.val generalizing a with
    | zero =>
      intro b hlt
      have h := congrFun (congrFun hEcomm a) ⟨b.val - 1, by omega⟩
      rw [hEJ, hJE, dif_pos (by dsimp only; omega), dif_neg (by omega)] at h
      have hb_eq : (⟨b.val - 1 + 1, by omega⟩ : Fin k) = b := Fin.ext (by dsimp only; omega)
      rwa [hb_eq] at h
    | succ m ih =>
      intro b hlt
      have h := congrFun (congrFun hEcomm a) ⟨b.val - 1, by omega⟩
      rw [hEJ, hJE, dif_pos (by dsimp only; omega), dif_pos (by omega)] at h
      have hb_eq : (⟨b.val - 1 + 1, by omega⟩ : Fin k) = b := Fin.ext (by dsimp only; omega)
      rw [hb_eq] at h
      rw [h]
      exact ih ⟨a.val - 1, by omega⟩ (by dsimp only; omega) ⟨b.val - 1, by omega⟩ (by dsimp only; omega)
  let d : K := E ⟨0, by omega⟩ ⟨0, by omega⟩
  have hdiag : ∀ a : Fin k, E a a = d := by
    intro a
    induction ha_val : a.val generalizing a with
    | zero =>
      have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha_val
      rw [ha0]
    | succ m ih =>
      have h := congrFun (congrFun hEcomm a) ⟨m, by omega⟩
      rw [hEJ, hJE, dif_pos (by dsimp only; omega), dif_pos (by omega)] at h
      have ha1 : (⟨m + 1, by omega⟩ : Fin k) = a := Fin.ext (by dsimp only; omega)
      have ha2 : (⟨a.val - 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha1, ha2] at h
      rw [h]
      exact ih ⟨m, by omega⟩ rfl
  have hd2 : d * d = d := by
    have h := congrFun (congrFun hE2 ⟨0, by omega⟩) ⟨0, by omega⟩
    dsimp only [matMul] at h
    have hc : finSum k (fun t => E ⟨0, by omega⟩ t * E t ⟨0, by omega⟩) =
        finSum k (fun t => if t = ⟨0, by omega⟩ then E ⟨0, by omega⟩ t * E t ⟨0, by omega⟩ else 0) := by
      apply finSum_congr; intro t
      by_cases ht : t.val = 0
      · rw [if_pos (Fin.ext ht)]
      · rw [if_neg (fun h' => ht (congrArg Fin.val h')), hlt0 ⟨0, by omega⟩ t (by dsimp only; omega), zero_mul]
    rw [hc, finSum_ite_eq] at h
    exact h
  have hstrict_zero : ∀ (F : Fin k → Fin k → K),
      (∀ a b : Fin k, a.val ≤ b.val → F a b = 0) → matMul F F = F → F = matZero k k := by
    intro F hF0 hF2
    have hstep : ∀ (s : ℕ) (a b : Fin k), a.val - b.val ≤ s → F a b = 0 := by
      intro s
      induction s with
      | zero => intro a b hle; exact hF0 a b (by omega)
      | succ s ih =>
        intro a b hle
        rw [← congrFun (congrFun hF2 a) b]
        dsimp only [matMul]
        apply finSum_eq_zero; intro t
        by_cases h1 : a.val ≤ t.val
        · rw [hF0 a t h1, zero_mul]
        · by_cases h2 : t.val ≤ b.val
          · rw [hF0 t b h2, mul_zero]
          · rw [ih a t (by omega), zero_mul]
    funext a b
    exact hstep k a b (by have := a.isLt; omega)
  by_cases hd0 : d = 0
  · left; intro i
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi0]
    exact hstrict_zero E (fun a b hle => by
      by_cases heq : a.val = b.val
      · rw [Fin.ext heq, hdiag b, hd0]
      · exact hlt0 a b (by omega)) hE2
  · right
    have hd1 : d = 1 := by
      calc d = 1 * d := (one_mul d).symm
        _ = (d⁻¹ * d) * d := by rw [field_inv_mul_cancel hd0]
        _ = d⁻¹ * (d * d) := mul_assoc _ _ _
        _ = d⁻¹ * d := by rw [hd2]
        _ = 1 := field_inv_mul_cancel hd0
    let F : Fin k → Fin k → K := fun a b => matId k a b - E a b
    have hF0 : ∀ a b : Fin k, a.val ≤ b.val → F a b = 0 := by
      intro a b hle; dsimp only [F, matId]
      by_cases heq : a.val = b.val
      · have hab : a = b := Fin.ext heq
        rw [if_pos hab, hab, hdiag b, hd1, sub_self]
      · rw [if_neg (fun h' => heq (congrArg Fin.val h')), hlt0 a b (by omega), sub_self]
    have hF2 : matMul F F = F := by
      funext a b; dsimp only [matMul, F]
      have h1 : finSum k (fun t => (matId k a t - E a t) * (matId k t b - E t b)) =
          matMul (matId k) (matId k) a b - matMul (matId k) E a b - matMul E (matId k) a b + matMul E E a b := by
        dsimp only [matMul]
        have hlin : finSum k (fun t => (matId k a t - E a t) * (matId k t b - E t b)) =
            finSum k (fun t => matId k a t * matId k t b + -(matId k a t * E t b) + -(E a t * matId k t b) + E a t * E t b) := by
          apply finSum_congr; intro t
          rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, mul_add, mul_add, neg_mul, mul_neg, mul_neg, neg_mul, neg_neg]
          rw [← add_assoc]
        rw [hlin, finSum_add, finSum_add, finSum_add, finSum_neg, finSum_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [h1, matMul_id_left, matMul_id_left, matMul_id_right, hE2]
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    have hFz := hstrict_zero F hF0 hF2
    intro i
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi0]
    funext a b
    exact (sub_eq_zero_aux (congrFun (congrFun hFz a) b)).symm

private lemma jordan_indec_classify (K : Type) [Field K] {r : ℕ}
    (M : Rep K [1] r) (hM : IsIndecomposable M) :
    ∃ (k : ℕ) (N : Rep K [1] r),
      1 ≤ k ∧ k ≤ r ∧ IsJordanRep k N ∧ Nonempty (RepIso M N) := by
  let idx0 : Fin ([1] : List ℕ).length := ⟨0, Nat.zero_lt_one⟩
  let n : ℕ := M.dim idx0
  let A : Fin n → Fin n → K := M.opX idx0
  have hn : 0 < n := by
    have h := hM.1; dsimp only [Rep.totalDim, List.length_cons, List.length_nil, finSum] at h; dsimp only [n, idx0]; omega
  let hasPow : ℕ → Prop := fun L => ∃ v : Fin n → K, matVec (matPow A L) v ≠ fun _ => 0
  have h0 : hasPow 0 := by
    refine ⟨stdBasis n ⟨0, hn⟩, ?_⟩
    dsimp only [matPow]; rw [matVec_id]
    intro hz
    have h1 := congrFun hz ⟨0, hn⟩; dsimp only [stdBasis] at h1; rw [if_pos rfl] at h1
    exact field_one_ne_zero h1
  have hr0 : ¬ hasPow r := by
    rintro ⟨v, hv⟩; apply hv; rw [M.nilpX idx0, matVec_zero]
  rcases nat_exists_max hasPow r h0 hr0 with ⟨L, hLr, ⟨v, hv⟩, hmax⟩
  let k : ℕ := L + 1
  have hk1 : 1 ≤ k := by omega
  have hkr : k ≤ r := by omega
  have hAk0 : ∀ w : Fin n → K, matVec (matPow A k) w = fun _ => 0 := by
    intro w; apply Classical.byContradiction; intro hne; exact hmax ⟨w, hne⟩
  have hpow_add : ∀ (p q : ℕ) (w : Fin n → K),
      matVec (matPow A p) (matVec (matPow A q) w) = matVec (matPow A (p + q)) w := by
    intro p q w
    induction p with
    | zero => dsimp only [matPow]; rw [matVec_id, Nat.zero_add]
    | succ p ih =>
      have hstep : p + 1 + q = (p + q) + 1 := by omega
      rw [hstep]; dsimp only [matPow]; rw [matVec_matMul, ih, matVec_matMul]
  let uvec : Fin k → Fin n → K := fun a => matVec (matPow A a.val) v
  have hex_coord : ∃ p0 : Fin n, uvec ⟨L, by omega⟩ p0 ≠ 0 := by
    apply Classical.byContradiction; intro hne; apply hv; funext p
    apply Classical.byContradiction; intro hnz; exact hne ⟨p, hnz⟩
  rcases hex_coord with ⟨p0, hp0⟩
  let lam : Fin n → K := fun p => if p = p0 then (uvec ⟨L, by omega⟩ p0)⁻¹ else 0
  have hlam_top : dotProd n lam (uvec ⟨L, by omega⟩) = 1 := by
    dsimp only [dotProd, lam]
    have hc : finSum n (fun p => (if p = p0 then (uvec ⟨L, by omega⟩ p0)⁻¹ else 0) * uvec ⟨L, by omega⟩ p) =
        finSum n (fun p => if p = p0 then (uvec ⟨L, by omega⟩ p0)⁻¹ * uvec ⟨L, by omega⟩ p else 0) := by
      apply finSum_congr; intro p; split
      · rfl
      · exact zero_mul _
    rw [hc, finSum_ite_eq, field_inv_mul_cancel hp0]
  let W0 : Subspace K n := {
    mem := fun x => ∀ m : ℕ, m < k → dotProd n lam (matVec (matPow A m) x) = 0
    zero_mem := fun m _ => by rw [matVec_apply_zero, dotProd_zero_right]
    add_mem := fun x y hx hy m hm => by rw [matVec_add, dotProd_add_right, hx m hm, hy m hm, add_zero]
    smul_mem := fun s x hx m hm => by rw [matVec_smul, dotProd_smul_right, hx m hm, mul_zero]
  }
  have hlin_comb : ∀ (coef : Fin k → K) (m : ℕ),
      dotProd n lam (matVec (matPow A m) (fun x => finSum k (fun a => coef a * uvec a x))) =
      finSum k (fun a => coef a * dotProd n lam (matVec (matPow A (m + a.val)) v)) := by
    intro coef m
    have hmv : matVec (matPow A m) (fun x => finSum k (fun a => coef a * uvec a x)) =
        fun x => finSum k (fun a => coef a * matVec (matPow A (m + a.val)) v x) := by
      funext x; dsimp only [matVec]
      have h1 : finSum n (fun y => matPow A m x y * finSum k (fun a => coef a * uvec a y)) =
          finSum n (fun y => finSum k (fun a => matPow A m x y * (coef a * uvec a y))) := by
        apply finSum_congr; intro y; exact (finSum_mul_left _ _ _).symm
      rw [h1, finSum_comm]
      apply finSum_congr; intro a
      have h2 : finSum n (fun y => matPow A m x y * (coef a * uvec a y)) =
          coef a * finSum n (fun y => matPow A m x y * uvec a y) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro y; rw [← mul_assoc, mul_comm (matPow A m x y), mul_assoc]
      rw [h2]; congr 1; exact congrFun (hpow_add m a.val v) x
    rw [hmv]; dsimp only [dotProd]
    have h1 : finSum n (fun x => lam x * finSum k (fun a => coef a * matVec (matPow A (m + a.val)) v x)) =
        finSum n (fun x => finSum k (fun a => lam x * (coef a * matVec (matPow A (m + a.val)) v x))) := by
      apply finSum_congr; intro x; exact (finSum_mul_left _ _ _).symm
    rw [h1, finSum_comm]
    apply finSum_congr; intro a; rw [← finSum_mul_left]
    apply finSum_congr; intro x; rw [← mul_assoc, mul_comm (lam x), mul_assoc]
  have hAk_ge : ∀ m : ℕ, k ≤ m → dotProd n lam (matVec (matPow A m) v) = 0 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm, ← hpow_add, hAk0, matVec_apply_zero, dotProd_zero_right]
  have hspan_W_disj : ∀ (coef : Fin k → K),
      W0.mem (fun x => finSum k (fun a => coef a * uvec a x)) → ∀ a : Fin k, coef a = 0 := by
    intro coef hmem
    have hprefix : ∀ (t : ℕ) (s : ℕ) (hs : s < t) (hsk : s < k), coef ⟨s, hsk⟩ = 0 := by
      intro t
      induction t with
      | zero => intro s hs; omega
      | succ t ih =>
        intro s hs hsk
        by_cases hst : s < t
        · exact ih s hst hsk
        · have hseq : s = t := by omega
          subst hseq
          have hm := hmem (L - s) (by omega)
          rw [hlin_comb coef (L - s)] at hm
          have honly : finSum k (fun a => coef a * dotProd n lam (matVec (matPow A (L - s + a.val)) v)) =
              finSum k (fun a => if a = ⟨s, hsk⟩ then coef a * 1 else 0) := by
            apply finSum_congr; intro a
            by_cases ha : a.val = s
            · have ha1 : a = ⟨s, hsk⟩ := Fin.ext ha
              rw [if_pos ha1, ha1]
              have hLs : L - s + s = L := by omega
              dsimp only; rw [hLs]; exact congrArg (coef ⟨s, hsk⟩ * ·) hlam_top
            · rw [if_neg (fun h' => ha (congrArg Fin.val h'))]
              by_cases hlt : a.val < s
              · rw [ih a.val hlt a.isLt, zero_mul]
              · rw [hAk_ge (L - s + a.val) (by omega), mul_zero]
          rw [honly, finSum_ite_eq, mul_one] at hm
          exact hm
    intro a; exact hprefix k a.val a.isLt a.isLt
  have hsum_decomp : ∀ x : Fin n → K, ∃ (v₁ v₂ : Fin n → K), InSpan uvec v₁ ∧ W0.mem v₂ ∧ x = fun p => v₁ p + v₂ p := by
    -- Peel top functional `dotProd lam (A^m x)` from `m = L` down to `m = 0`!
    have hpeel : ∀ (d : ℕ) (hd : d ≤ k) (x : Fin n → K),
        ∃ (v₁ v₂ : Fin n → K), InSpan uvec v₁ ∧
          (∀ m : ℕ, k - d ≤ m → m < k → dotProd n lam (matVec (matPow A m) v₂) = 0) ∧
          x = fun p => v₁ p + v₂ p := by
      intro d
      induction d with
      | zero =>
        intro _ x
        refine ⟨fun _ => 0, x, ⟨fun _ => 0, by funext p; symm; apply finSum_eq_zero; intro _; exact zero_mul _⟩,
          fun m h1 h2 => by omega, funext fun p => (zero_add (x p)).symm⟩
      | succ d ih =>
        intro hd x
        rcases ih (by omega) x with ⟨v₁, y, ⟨c₁, rfl⟩, hy, hx⟩
        let m₀ : ℕ := k - (d + 1)
        let a₀ : Fin k := ⟨L - m₀, by omega⟩
        let s : K := dotProd n lam (matVec (matPow A m₀) y)
        let c₂ : Fin k → K := fun a => c₁ a + if a = a₀ then s else 0
        let v₁' : Fin n → K := fun p => finSum k (fun a => c₂ a * uvec a p)
        let y' : Fin n → K := fun p => y p - s * uvec a₀ p
        refine ⟨v₁', y', ⟨c₂, rfl⟩, ?_, ?_⟩
        · intro m hm1 hm2
          have hy' : matVec (matPow A m) y' = fun p => matVec (matPow A m) y p - s * matVec (matPow A (m + a₀.val)) v p := by
            funext p
            have h1 : y' = fun q => y q + (-s) * uvec a₀ q := by funext q; dsimp only [y']; rw [sub_eq_add_neg, neg_mul]
            rw [h1, matVec_add, matVec_smul]; dsimp only; rw [neg_mul, ← sub_eq_add_neg, hpow_add]
          rw [hy', dotProd_sub_right, dotProd_smul_right]
          by_cases hmeq : m = m₀
          · subst hmeq
            have hsum_L : m₀ + a₀.val = L := by dsimp only [a₀, m₀]; omega
            rw [hsum_L]
            have h1 : dotProd n lam (matVec (matPow A L) v) = 1 := hlam_top
            rw [h1, mul_one, sub_self]
          · have hm_gt : k - d ≤ m := by omega
            have hge_k : k ≤ m + a₀.val := by dsimp only [a₀, m₀]; omega
            rw [hy m hm_gt hm2, hAk_ge (m + a₀.val) hge_k, mul_zero, sub_self]
        · funext p
          rw [hx]
          have hv1' : v₁' p = finSum k (fun a => c₁ a * uvec a p) + s * uvec a₀ p := by
            dsimp only [v₁', c₂]
            have h1 : finSum k (fun a => (c₁ a + if a = a₀ then s else 0) * uvec a p) =
                finSum k (fun a => c₁ a * uvec a p + (if a = a₀ then s * uvec a p else 0)) := by
              apply finSum_congr; intro a; rw [add_mul]; congr 1
              by_cases ha : a = a₀
              · rw [if_pos ha, if_pos ha]
              · rw [if_neg ha, if_neg ha, zero_mul]
            rw [h1, finSum_add, finSum_ite_eq]
          rw [hv1']; dsimp only [y']
          rw [add_assoc, add_sub_cancel_left_aux]
    intro x
    rcases hpeel k (Nat.le_refl k) x with ⟨v₁, v₂, h1, h2, h3⟩
    exact ⟨v₁, v₂, h1, fun m hm => h2 m (by omega) hm, h3⟩
  let U : Rep K [1] r := jordanRep K k hkr
  let u : (i : Fin ([1] : List ℕ).length) → Fin (U.dim i) → Fin (M.dim i) → K :=
    fun i a =>
      have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      hi0 ▸ uvec a
  let W : (i : Fin ([1] : List ℕ).length) → Subspace K (M.dim i) := fun i =>
    have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    hi0 ▸ W0
  have huInd : ∀ i, LinIndep (u i) := by
    intro i coef hcoef
    have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    apply hspan_W_disj coef
    have hcoef' : (fun x => finSum k (fun a => coef a * uvec a x)) = fun _ => 0 := hcoef
    rw [hcoef']; exact W0.zero_mem
  have huX : ∀ (i : Fin ([1] : List ℕ).length) (a : Fin (U.dim i)),
      matVec (M.opX i) (u i a) = fun x => finSum (U.dim i) (fun b => U.opX i b a * u i b x) := by
    intro i a
    have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    dsimp only [u, U, jordanRep, jordanMat]
    funext x
    by_cases ha : a.val + 1 < k
    · have hL : matVec A (uvec a) x = uvec ⟨a.val + 1, ha⟩ x := by
        dsimp only [uvec]; have := hpow_add 1 a.val v
        have h1 : matPow A 1 = A := by dsimp only [matPow]; exact matMul_id_right A
        rw [h1] at this
        have hstep : 1 + a.val = a.val + 1 := by omega
        rw [hstep] at this
        exact congrFun this x
      have hR : finSum k (fun b : Fin k => (if b.val = a.val + 1 then (1 : K) else 0) * uvec b x) =
          uvec ⟨a.val + 1, ha⟩ x := by
        have hc : finSum k (fun b : Fin k => (if b.val = a.val + 1 then (1 : K) else 0) * uvec b x) =
            finSum k (fun b : Fin k => if b = ⟨a.val + 1, ha⟩ then uvec b x else 0) := by
          apply finSum_congr; intro b
          by_cases hb : b.val = a.val + 1
          · rw [if_pos hb, one_mul, if_pos (Fin.ext hb)]
          · rw [if_neg hb, zero_mul, if_neg (fun h' => hb (congrArg Fin.val h'))]
        rw [hc, finSum_ite_eq]
      rw [hL, hR]
    · have haL : a.val + 1 = k := by have := a.isLt; dsimp only [U, jordanRep] at this; omega
      have hL : matVec A (uvec a) x = 0 := by
        dsimp only [uvec]; have := hpow_add 1 a.val v
        have h1 : matPow A 1 = A := by dsimp only [matPow]; exact matMul_id_right A
        rw [h1] at this
        have hstep : 1 + a.val = k := by omega
        rw [hstep, hAk0] at this
        exact congrFun this x
      have hR : finSum k (fun b : Fin k => (if b.val = a.val + 1 then (1 : K) else 0) * uvec b x) = 0 := by
        apply finSum_eq_zero; intro b; rw [if_neg (by have := b.isLt; omega), zero_mul]
      rw [hL, hR]
  have huF : ∀ (i : ℕ) (h : i + 1 < ([1] : List ℕ).length) (a : Fin (U.dim ⟨i, Nat.lt_of_succ_lt h⟩)),
      matVec (M.opF i h) (u ⟨i, Nat.lt_of_succ_lt h⟩ a) =
        fun x => finSum (U.dim ⟨i + 1, h⟩) (fun b => U.opF i h b a * u ⟨i + 1, h⟩ b x) := by
    intro i h; dsimp only [List.length] at h; omega
  have hWX : ∀ (i : Fin ([1] : List ℕ).length) (x : Fin (M.dim i) → K), (W i).mem x → (W i).mem (matVec (M.opX i) x) := by
    intro i x hx
    have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    intro m hm
    have h1 : matVec (matPow A m) (matVec A x) = matVec (matPow A (m + 1)) x := by
      have h := hpow_add m 1 x
      have hA1 : matPow A 1 = A := by dsimp only [matPow]; exact matMul_id_right A
      rwa [hA1] at h
    rw [h1]
    by_cases hm1 : m + 1 < k
    · exact hx (m + 1) hm1
    · have hmk : m + 1 = k := by omega
      rw [hmk, hAk0, dotProd_zero_right]
  have hWF : ∀ (i : ℕ) (h : i + 1 < ([1] : List ℕ).length) (x : Fin (M.dim ⟨i, Nat.lt_of_succ_lt h⟩) → K),
      (W ⟨i, Nat.lt_of_succ_lt h⟩).mem x → (W ⟨i + 1, h⟩).mem (matVec (M.opF i h) x) := by
    intro i h; dsimp only [List.length] at h; omega
  have hDisj : ∀ (i : Fin ([1] : List ℕ).length) (x : Fin (M.dim i) → K), InSpan (u i) x → (W i).mem x → x = fun _ => 0 := by
    intro i x hxS hxW
    have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    rcases hxS with ⟨coef, rfl⟩
    have hc0 := hspan_W_disj coef hxW
    funext p; apply finSum_eq_zero; intro a; rw [hc0 a, zero_mul]
  have hSum : ∀ (i : Fin ([1] : List ℕ).length) (x : Fin (M.dim i) → K),
      ∃ (v₁ v₂ : Fin (M.dim i) → K), InSpan (u i) v₁ ∧ (W i).mem v₂ ∧ x = fun p => v₁ p + v₂ p := by
    intro i x
    have hi0 : i = idx0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    exact hsum_decomp x
  rcases rep_split_of_complementary M U u huInd huX huF W hWX hWF hDisj hSum with ⟨Wrep, ⟨isoSplit⟩⟩
  have hUpos : 0 < U.totalDim := (jordanRep_indec K k hk1 hkr).1
  exact ⟨k, U, hk1, hkr, isJordanRep_jordanRep K k hkr, rep_iso_of_indec_split hM hUpos isoSplit⟩

private lemma jordan_unique (K : Type) [Field K] {r : ℕ} (k₁ k₂ : ℕ) (M₁ M₂ : Rep K [1] r)
    (h1 : IsJordanRep k₁ M₁) (h2 : IsJordanRep k₂ M₂) (hiso : Nonempty (RepIso M₁ M₂)) :
    k₁ = k₂ := by
  rcases hiso with ⟨e⟩
  have h := repIso_dim_eq e ⟨0, Nat.zero_lt_one⟩
  rw [h1.1, h2.1] at h; exact h

private lemma jordan_ar_mesh (K : Type) [Field K] {r : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkr : k < r) :
    ∃ (A B₁ B₂ B C : Rep K [1] r) (f : RepHom A B) (g : RepHom B C),
      IsJordanRep k A ∧
      IsJordanRep (k - 1) B₁ ∧
      IsJordanRep (k + 1) B₂ ∧
      IsDirectSum B₁ B₂ B ∧
      IsJordanRep k C ∧
      IsShortExact f g := by
  let A : Rep K [1] r := jordanRep K k (by omega)
  let B₁ : Rep K [1] r := jordanRep K (k - 1) (by omega)
  let B₂ : Rep K [1] r := jordanRep K (k + 1) (by omega)
  let B : Rep K [1] r := directSumDef B₁ B₂
  let C : Rep K [1] r := jordanRep K k (by omega)
  -- `f : J_k → J_{k-1} ⊕ J_{k+1}` maps `e_j ↦ (e_j [j < k-1], e_{j+1})`
  let fMat : Fin ((k - 1) + (k + 1)) → Fin k → K := fun a b =>
    if a.val < k - 1 then (if a.val = b.val then 1 else 0)
    else (if a.val - (k - 1) = b.val + 1 then 1 else 0)
  -- `g : J_{k-1} ⊕ J_{k+1} → J_k` maps `(e_j, 0) ↦ e_{j+1}` and `(0, e_j) ↦ -e_j [j < k]`
  let gMat : Fin k → Fin ((k - 1) + (k + 1)) → K := fun a b =>
    if b.val < k - 1 then (if a.val = b.val + 1 then 1 else 0)
    else (if a.val = b.val - (k - 1) then -1 else 0)
  let f : RepHom A B := {
    map := fun _ => fMat
    commX := fun _ => by
      funext a b; dsimp only [matMul, A, B, B₁, B₂, directSumDef, jordanRep, jordanMat, matBlockDiag, fMat]
      -- LHS: `∑_t fMat a t * [t = b + 1]`
      have hL : finSum k (fun t => fMat a t * if t.val = b.val + 1 then (1 : K) else 0) =
          if hb : b.val + 1 < k then fMat a ⟨b.val + 1, hb⟩ else 0 := by
        by_cases hb : b.val + 1 < k
        · rw [dif_pos hb]
          have hc : finSum k (fun t => fMat a t * if t.val = b.val + 1 then (1 : K) else 0) =
              finSum k (fun t => if t = ⟨b.val + 1, hb⟩ then fMat a t else 0) := by
            apply finSum_congr; intro t
            by_cases h : t.val = b.val + 1
            · rw [if_pos h, mul_one, if_pos (Fin.ext h)]
            · rw [if_neg h, mul_zero, if_neg (fun h' => h (congrArg Fin.val h'))]
          rw [hc, finSum_ite_eq]
        · rw [dif_neg hb]; apply finSum_eq_zero; intro t; rw [if_neg (by have := t.isLt; omega), mul_zero]
      -- RHS: `∑_t blockDiag(J_{k-1}, J_{k+1}) a t * fMat t b`
      rw [hL, finSum_split]
      by_cases ha : a.val < k - 1
      · have hR2 : finSum (k + 1) (fun y =>
            (if ha' : a.val < k - 1 then
              if hy : (k - 1) + y.val < k - 1 then (if a.val = (k - 1) + y.val + 1 then (1 : K) else 0) else 0
            else if hy : (k - 1) + y.val < k - 1 then 0 else if a.val - (k - 1) = (k - 1) + y.val - (k - 1) + 1 then 1 else 0) *
            fMat ⟨(k - 1) + y.val, Nat.add_lt_add_left y.isLt _⟩ b) = 0 := by
          apply finSum_eq_zero; intro y; rw [dif_pos ha, dif_neg (by omega), zero_mul]
        rw [hR2, add_zero]
        have hR1 : finSum (k - 1) (fun x =>
            (if ha' : a.val < k - 1 then
              if hx : x.val < k - 1 then (if a.val = x.val + 1 then (1 : K) else 0) else 0
            else if hx : x.val < k - 1 then 0 else if a.val - (k - 1) = x.val - (k - 1) + 1 then 1 else 0) *
            fMat ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ b) =
            if a.val = b.val + 1 then (1 : K) else 0 := by
          by_cases ha0 : a.val = 0
          · rw [if_neg (by omega)]; apply finSum_eq_zero; intro x; rw [dif_pos ha, dif_pos x.isLt, if_neg (by omega), zero_mul]
          · have hc : finSum (k - 1) (fun x =>
                (if ha' : a.val < k - 1 then
                  if hx : x.val < k - 1 then (if a.val = x.val + 1 then (1 : K) else 0) else 0
                else if hx : x.val < k - 1 then 0 else if a.val - (k - 1) = x.val - (k - 1) + 1 then 1 else 0) *
                fMat ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ b) =
                finSum (k - 1) (fun x => if x = ⟨a.val - 1, by omega⟩ then (if x.val = b.val then (1 : K) else 0) else 0) := by
              apply finSum_congr; intro x; rw [dif_pos ha, dif_pos x.isLt]; dsimp only [fMat]; rw [if_pos x.isLt]
              by_cases h : x.val = a.val - 1
              · rw [if_pos (by omega), one_mul, if_pos (Fin.ext h)]
              · rw [if_neg (by omega), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
            rw [hc, finSum_ite_eq]; dsimp only
            by_cases h : a.val = b.val + 1
            · rw [if_pos (by omega), if_pos h]
            · rw [if_neg (by omega), if_neg h]
        rw [hR1]; dsimp only [fMat]
        by_cases hb : b.val + 1 < k
        · rw [dif_pos hb, if_pos ha]
        · rw [dif_neg hb, if_neg (by omega)]
      · have hR1 : finSum (k - 1) (fun x =>
            (if ha' : a.val < k - 1 then
              if hx : x.val < k - 1 then (if a.val = x.val + 1 then (1 : K) else 0) else 0
            else if hx : x.val < k - 1 then 0 else if a.val - (k - 1) = x.val - (k - 1) + 1 then 1 else 0) *
            fMat ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ b) = 0 := by
          apply finSum_eq_zero; intro x; rw [dif_neg ha, dif_pos x.isLt, zero_mul]
        rw [hR1, zero_add]
        have hR2 : finSum (k + 1) (fun y =>
            (if ha' : a.val < k - 1 then
              if hy : (k - 1) + y.val < k - 1 then (if a.val = (k - 1) + y.val + 1 then (1 : K) else 0) else 0
            else if hy : (k - 1) + y.val < k - 1 then 0 else if a.val - (k - 1) = (k - 1) + y.val - (k - 1) + 1 then 1 else 0) *
            fMat ⟨(k - 1) + y.val, Nat.add_lt_add_left y.isLt _⟩ b) =
            if a.val - (k - 1) = b.val + 2 then (1 : K) else 0 := by
          by_cases ha0 : a.val - (k - 1) = 0
          · rw [if_neg (by omega)]; apply finSum_eq_zero; intro y; rw [dif_neg ha, dif_neg (by omega), if_neg (by omega), zero_mul]
          · have hc : finSum (k + 1) (fun y =>
                (if ha' : a.val < k - 1 then
                  if hy : (k - 1) + y.val < k - 1 then (if a.val = (k - 1) + y.val + 1 then (1 : K) else 0) else 0
                else if hy : (k - 1) + y.val < k - 1 then 0 else if a.val - (k - 1) = (k - 1) + y.val - (k - 1) + 1 then 1 else 0) *
                fMat ⟨(k - 1) + y.val, Nat.add_lt_add_left y.isLt _⟩ b) =
                finSum (k + 1) (fun y => if y = ⟨a.val - (k - 1) - 1, by have := a.isLt; dsimp only [B, B₁, B₂, directSumDef, jordanRep] at this; omega⟩ then
                  (if y.val = b.val + 1 then (1 : K) else 0) else 0) := by
              apply finSum_congr; intro y; rw [dif_neg ha, dif_neg (by omega)]; dsimp only [fMat]
              have hnotlt : ¬ ((k - 1) + y.val < k - 1) := by omega
              have hsub : (k - 1) + y.val - (k - 1) = y.val := by omega
              rw [if_neg hnotlt, hsub]
              by_cases h : y.val = a.val - (k - 1) - 1
              · rw [if_pos (by omega), one_mul, if_pos (Fin.ext h)]
              · rw [if_neg (by omega), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
            rw [hc, finSum_ite_eq]; dsimp only
            by_cases h : a.val - (k - 1) = b.val + 2
            · rw [if_pos (by omega), if_pos h]
            · rw [if_neg (by omega), if_neg h]
        rw [hR2]; dsimp only [fMat]
        by_cases hb : b.val + 1 < k
        · rw [dif_pos hb, if_neg ha]
        · rw [dif_neg hb, if_neg (by have := a.isLt; dsimp only [B, B₁, B₂, directSumDef, jordanRep] at this; omega)]
    commF := fun _ h => False.elim (by dsimp only [List.length] at h; omega)
  }
  let g : RepHom B C := {
    map := fun _ => gMat
    commX := fun _ => by
      funext a b; dsimp only [matMul, B, B₁, B₂, C, directSumDef, jordanRep, jordanMat, matBlockDiag, gMat]
      -- RHS: `∑_t [a = t + 1] * gMat t b`
      have hR : finSum k (fun t => (if a.val = t.val + 1 then (1 : K) else 0) * gMat t b) =
          if ha : 0 < a.val then gMat ⟨a.val - 1, by have := a.isLt; dsimp only [C, jordanRep] at this; omega⟩ b else 0 := by
        by_cases ha : 0 < a.val
        · rw [dif_pos ha]
          have hc : finSum k (fun t => (if a.val = t.val + 1 then (1 : K) else 0) * gMat t b) =
              finSum k (fun t => if t = ⟨a.val - 1, by have := a.isLt; dsimp only [C, jordanRep] at this; omega⟩ then gMat t b else 0) := by
            apply finSum_congr; intro t
            by_cases h : t.val = a.val - 1
            · rw [if_pos (by omega), one_mul, if_pos (Fin.ext h)]
            · rw [if_neg (by omega), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
          rw [hc, finSum_ite_eq]
        · rw [dif_neg ha]; apply finSum_eq_zero; intro t; rw [if_neg (by omega), zero_mul]
      rw [hR]; rw [finSum_split]
      by_cases hb : b.val < k - 1
      · have hL2 : finSum (k + 1) (fun y =>
            gMat a ⟨(k - 1) + y.val, Nat.add_lt_add_left y.isLt _⟩ *
            (if hy : (k - 1) + y.val < k - 1 then
              if hb' : b.val < k - 1 then (if (k - 1) + y.val = b.val + 1 then (1 : K) else 0) else 0
            else if hb' : b.val < k - 1 then 0 else if (k - 1) + y.val - (k - 1) = b.val - (k - 1) + 1 then 1 else 0)) = 0 := by
          apply finSum_eq_zero; intro y; rw [dif_neg (by omega), dif_pos hb, mul_zero]
        rw [hL2, add_zero]
        have hL1 : finSum (k - 1) (fun x =>
            gMat a ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ *
            (if hx : x.val < k - 1 then
              if hb' : b.val < k - 1 then (if x.val = b.val + 1 then (1 : K) else 0) else 0
            else if hb' : b.val < k - 1 then 0 else if x.val - (k - 1) = b.val - (k - 1) + 1 then 1 else 0)) =
            if a.val = b.val + 2 then (1 : K) else 0 := by
          by_cases hb1 : b.val + 1 < k - 1
          · have hc : finSum (k - 1) (fun x =>
                gMat a ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ *
                (if hx : x.val < k - 1 then
                  if hb' : b.val < k - 1 then (if x.val = b.val + 1 then (1 : K) else 0) else 0
                else if hb' : b.val < k - 1 then 0 else if x.val - (k - 1) = b.val - (k - 1) + 1 then 1 else 0)) =
                finSum (k - 1) (fun x => if x = ⟨b.val + 1, hb1⟩ then (if a.val = x.val + 1 then (1 : K) else 0) else 0) := by
              apply finSum_congr; intro x; rw [dif_pos x.isLt, dif_pos hb]; dsimp only [gMat]; rw [if_pos x.isLt]
              by_cases h : x.val = b.val + 1
              · rw [if_pos h, mul_one, if_pos (Fin.ext h)]
              · rw [if_neg h, mul_zero, if_neg (fun h' => h (congrArg Fin.val h'))]
            rw [hc, finSum_ite_eq]
          · rw [if_neg (by have := a.isLt; dsimp only [C, jordanRep] at this; omega)]
            apply finSum_eq_zero; intro x; rw [dif_pos x.isLt, dif_pos hb, if_neg (by have := x.isLt; omega), mul_zero]
        rw [hL1]; dsimp only [gMat]
        by_cases ha : 0 < a.val
        · rw [dif_pos ha, if_pos hb]
          by_cases h : a.val = b.val + 2
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [dif_neg ha, if_neg (by omega)]
      · have hL1 : finSum (k - 1) (fun x =>
            gMat a ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ *
            (if hx : x.val < k - 1 then
              if hb' : b.val < k - 1 then (if x.val = b.val + 1 then (1 : K) else 0) else 0
            else if hb' : b.val < k - 1 then 0 else if x.val - (k - 1) = b.val - (k - 1) + 1 then 1 else 0)) = 0 := by
          apply finSum_eq_zero; intro x; rw [dif_pos x.isLt, dif_neg hb, mul_zero]
        rw [hL1, zero_add]
        have hL2 : finSum (k + 1) (fun y =>
            gMat a ⟨(k - 1) + y.val, Nat.add_lt_add_left y.isLt _⟩ *
            (if hy : (k - 1) + y.val < k - 1 then
              if hb' : b.val < k - 1 then (if (k - 1) + y.val = b.val + 1 then (1 : K) else 0) else 0
            else if hb' : b.val < k - 1 then 0 else if (k - 1) + y.val - (k - 1) = b.val - (k - 1) + 1 then 1 else 0)) =
            if a.val = b.val - (k - 1) + 1 then (-1 : K) else 0 := by
          by_cases hb1 : b.val - (k - 1) + 1 < k + 1
          · have hc : finSum (k + 1) (fun y =>
                gMat a ⟨(k - 1) + y.val, Nat.add_lt_add_left y.isLt _⟩ *
                (if hy : (k - 1) + y.val < k - 1 then
                  if hb' : b.val < k - 1 then (if (k - 1) + y.val = b.val + 1 then (1 : K) else 0) else 0
                else if hb' : b.val < k - 1 then 0 else if (k - 1) + y.val - (k - 1) = b.val - (k - 1) + 1 then 1 else 0)) =
                finSum (k + 1) (fun y => if y = ⟨b.val - (k - 1) + 1, hb1⟩ then
                  (if a.val = y.val then (-1 : K) else 0) else 0) := by
              apply finSum_congr; intro y; rw [dif_neg (by omega), dif_neg hb]; dsimp only [gMat]; rw [if_neg (by omega)]
              have hsub : (k - 1) + y.val - (k - 1) = y.val := by omega
              rw [hsub]
              by_cases h : y.val = b.val - (k - 1) + 1
              · rw [if_pos h, mul_one, if_pos (Fin.ext h)]
              · rw [if_neg h, mul_zero, if_neg (fun h' => h (congrArg Fin.val h'))]
            rw [hc, finSum_ite_eq]
          · rw [if_neg (by have := a.isLt; dsimp only [C, jordanRep] at this; omega)]
            apply finSum_eq_zero; intro y; rw [dif_neg (by omega), dif_neg hb, if_neg (by have := y.isLt; omega), mul_zero]
        rw [hL2]; dsimp only [gMat]
        by_cases ha : 0 < a.val
        · rw [dif_pos ha, if_neg hb]
          by_cases h : a.val = b.val - (k - 1) + 1
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [dif_neg ha, if_neg (by omega)]
    commF := fun _ h => False.elim (by dsimp only [List.length] at h; omega)
  }
  refine ⟨A, B₁, B₂, B, C, f, g,
    isJordanRep_jordanRep K k (by omega),
    isJordanRep_jordanRep K (k - 1) (by omega),
    isJordanRep_jordanRep K (k + 1) (by omega),
    isDirectSum_directSumDef B₁ B₂,
    isJordanRep_jordanRep K k (by omega), ?_⟩
  have hfx : ∀ (x : Fin k → K) (a : Fin ((k - 1) + (k + 1))),
      matVec fMat x a =
        if ha : a.val < k - 1 then x ⟨a.val, by omega⟩
        else if ha0 : a.val = k - 1 then 0
        else x ⟨a.val - k, by have := a.isLt; omega⟩ := by
    intro x a; dsimp only [matVec, fMat]
    by_cases ha : a.val < k - 1
    · rw [dif_pos ha]
      have hc : finSum k (fun j => (if a.val < k - 1 then if a.val = j.val then (1 : K) else 0 else if a.val - (k - 1) = j.val + 1 then 1 else 0) * x j) =
          finSum k (fun j => if j = ⟨a.val, by omega⟩ then x j else 0) := by
        apply finSum_congr; intro j; rw [if_pos ha]
        by_cases h : j.val = a.val
        · rw [if_pos h.symm, one_mul, if_pos (Fin.ext h)]
        · rw [if_neg (Ne.symm h), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
      rw [hc, finSum_ite_eq]
    · rw [dif_neg ha]
      by_cases ha0 : a.val = k - 1
      · rw [dif_pos ha0]; apply finSum_eq_zero; intro j; rw [if_neg ha, if_neg (by omega), zero_mul]
      · rw [dif_neg ha0]
        have hc : finSum k (fun j => (if a.val < k - 1 then if a.val = j.val then (1 : K) else 0 else if a.val - (k - 1) = j.val + 1 then 1 else 0) * x j) =
            finSum k (fun j => if j = ⟨a.val - k, by have := a.isLt; omega⟩ then x j else 0) := by
          apply finSum_congr; intro j; rw [if_neg ha]
          by_cases h : j.val = a.val - k
          · rw [if_pos (by omega), one_mul, if_pos (Fin.ext h)]
          · rw [if_neg (by omega), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
        rw [hc, finSum_ite_eq]
  have hgy : ∀ (y : Fin ((k - 1) + (k + 1)) → K) (a : Fin k),
      matVec gMat y a =
        (if ha : 0 < a.val then y ⟨a.val - 1, by omega⟩ else 0) -
        y ⟨(k - 1) + a.val, by have := a.isLt; omega⟩ := by
    intro y a; dsimp only [matVec, gMat]
    rw [finSum_split]
    have h1 : finSum (k - 1) (fun x =>
        (if x.val < k - 1 then if a.val = x.val + 1 then (1 : K) else 0 else if a.val = x.val - (k - 1) then -1 else 0) *
        y ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩) =
        if ha : 0 < a.val then y ⟨a.val - 1, by omega⟩ else 0 := by
      by_cases ha : 0 < a.val
      · rw [dif_pos ha]
        have hc : finSum (k - 1) (fun x =>
            (if x.val < k - 1 then if a.val = x.val + 1 then (1 : K) else 0 else if a.val = x.val - (k - 1) then -1 else 0) *
            y ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩) =
            finSum (k - 1) (fun x => if x = ⟨a.val - 1, by have := a.isLt; omega⟩ then
              y ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩ else 0) := by
          apply finSum_congr; intro x; rw [if_pos x.isLt]
          by_cases h : x.val = a.val - 1
          · rw [if_pos (by omega), one_mul, if_pos (Fin.ext h)]
          · rw [if_neg (by omega), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
        rw [hc, finSum_ite_eq]
      · rw [dif_neg ha]; apply finSum_eq_zero; intro x; rw [if_pos x.isLt, if_neg (by omega), zero_mul]
    have h2 : finSum (k + 1) (fun z =>
        (if (k - 1) + z.val < k - 1 then if a.val = (k - 1) + z.val + 1 then (1 : K) else 0 else if a.val = (k - 1) + z.val - (k - 1) then -1 else 0) *
        y ⟨(k - 1) + z.val, Nat.add_lt_add_left z.isLt _⟩) =
        -(y ⟨(k - 1) + a.val, by have := a.isLt; omega⟩) := by
      have hc : finSum (k + 1) (fun z =>
          (if (k - 1) + z.val < k - 1 then if a.val = (k - 1) + z.val + 1 then (1 : K) else 0 else if a.val = (k - 1) + z.val - (k - 1) then -1 else 0) *
          y ⟨(k - 1) + z.val, Nat.add_lt_add_left z.isLt _⟩) =
          finSum (k + 1) (fun z => if z = ⟨a.val, by have := a.isLt; omega⟩ then
            -(y ⟨(k - 1) + z.val, Nat.add_lt_add_left z.isLt _⟩) else 0) := by
        apply finSum_congr; intro z; rw [if_neg (by omega)]
        have hsub : (k - 1) + z.val - (k - 1) = z.val := by omega
        rw [hsub]
        by_cases h : z.val = a.val
        · rw [if_pos h.symm, neg_one_mul, if_pos (Fin.ext h)]
        · rw [if_neg (Ne.symm h), zero_mul, if_neg (fun h' => h (congrArg Fin.val h'))]
      rw [hc, finSum_ite_eq]
    rw [h1, h2, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    dsimp only [A, B, B₁, B₂, directSumDef, jordanRep, f] at x hx ⊢
    funext j
    have hkj : k + j.val < (k - 1) + (k + 1) := by have := j.isLt; omega
    have h := congrFun hx ⟨k + j.val, hkj⟩
    rw [hfx x ⟨k + j.val, hkj⟩, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)] at h
    have hj : (⟨k + j.val - k, by have := j.isLt; omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
    rwa [hj] at h
  · intro i z
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    dsimp only [B, B₁, B₂, C, directSumDef, jordanRep, g] at z ⊢
    refine ⟨fun b => if hb : b.val < k - 1 then 0 else if hb2 : b.val - (k - 1) < k then -z ⟨b.val - (k - 1), hb2⟩ else 0, ?_⟩
    funext a; rw [hgy]
    have h1 : (if ha : 0 < a.val then
        (if hb : a.val - 1 < k - 1 then (0 : K) else if hb2 : a.val - 1 - (k - 1) < k then -z ⟨a.val - 1 - (k - 1), hb2⟩ else 0) else 0) = 0 := by
      split
      · rw [dif_pos (by have := a.isLt; omega)]
      · rfl
    have h2 : (if hb : (k - 1) + a.val < k - 1 then (0 : K) else if hb2 : (k - 1) + a.val - (k - 1) < k then -z ⟨(k - 1) + a.val - (k - 1), hb2⟩ else 0) = -z a := by
      rw [dif_neg (by omega), dif_pos (by have := a.isLt; omega)]
      congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [h1, h2, zero_sub, neg_neg]
  · intro i y
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    dsimp only [A, B, B₁, B₂, C, directSumDef, jordanRep, f, g] at y ⊢
    constructor
    · intro hg0
      refine ⟨fun j => y ⟨k + j.val, by have := j.isLt; omega⟩, ?_⟩
      funext a; rw [hfx]
      by_cases ha : a.val < k - 1
      · rw [dif_pos ha]
        have h := congrFun hg0 ⟨a.val + 1, by omega⟩
        rw [hgy] at h
        rw [dif_pos (by dsimp only; omega)] at h
        have hsub := sub_eq_zero_aux h
        have h1 : (⟨a.val + 1 - 1, by omega⟩ : Fin ((k - 1) + (k + 1))) = a := Fin.ext (by dsimp only; omega)
        have h2 : (⟨(k - 1) + (a.val + 1), by omega⟩ : Fin ((k - 1) + (k + 1))) = ⟨k + a.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2] at hsub
        exact hsub.symm
      · rw [dif_neg ha]
        by_cases ha0 : a.val = k - 1
        · rw [dif_pos ha0]
          have h := congrFun hg0 ⟨0, by omega⟩
          rw [hgy, dif_neg (by dsimp only; omega), zero_sub] at h
          have hneg : -(-y ⟨(k - 1) + 0, by omega⟩) = -0 := congrArg Neg.neg h
          rw [neg_neg, neg_zero_aux] at hneg
          have ha_eq : (⟨(k - 1) + 0, by omega⟩ : Fin ((k - 1) + (k + 1))) = a := Fin.ext (by dsimp only; omega)
          rw [ha_eq] at hneg
          exact hneg.symm
        · rw [dif_neg ha0]
          congr 1; exact Fin.ext (by dsimp only; omega)
    · rintro ⟨x, rfl⟩
      funext a; rw [hgy]
      by_cases ha : 0 < a.val
      · rw [dif_pos ha, hfx, hfx, dif_pos (by dsimp only; omega), dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
        have hidx : (⟨(k - 1) + a.val - k, by have := a.isLt; omega⟩ : Fin k) = ⟨a.val - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, sub_self]
      · rw [dif_neg ha, hfx, dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega), sub_self]

private lemma jordan_repFinite (K : Type) [Field K] (r : ℕ) :
    IsRepFinite K [1] r := by
  let L : List (Rep K [1] r) := List.ofFn (fun k : Fin r => jordanRep K (k.val + 1) (by have := k.isLt; omega))
  refine ⟨L, fun M hM => ?_⟩
  rcases jordan_indec_classify K M hM with ⟨k, N, hk1, hkr, hJN, ⟨iso⟩⟩
  let N₀ : Rep K [1] r := jordanRep K k hkr
  have hmem : N₀ ∈ L := by
    dsimp only [L]; rw [List.mem_ofFn]
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    have hkeq : k - 1 + 1 = k := by omega
    have hJeq : ∀ (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r), a = b → jordanRep K a ha = jordanRep K b hb := by
      intro a b ha hb hab; subst hab; rfl
    exact hJeq (k - 1 + 1) k _ hkr hkeq
  have hdim_eq : ∀ i : Fin ([1] : List ℕ).length, N.dim i = N₀.dim i := by
    intro i
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi0, hJN.1]; rfl
  let iso2 : RepIso N N₀ := {
    toHom := {
      map := fun i => matCast (hdim_eq i) rfl (matId (N.dim i))
      commX := fun i => by
        rw [matCast_id_mul]
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi0
        have hNX : matCast (hdim_eq ⟨0, Nat.zero_lt_one⟩) (hdim_eq ⟨0, Nat.zero_lt_one⟩) (N.opX ⟨0, Nat.zero_lt_one⟩) =
            N₀.opX ⟨0, Nat.zero_lt_one⟩ := by
          funext a b; dsimp only [matCast, N₀, jordanRep, jordanMat]
          exact hJN.2 _ _
        rw [← hNX, matCast_mul, matMul_id_right]
      commF := fun _ h => False.elim (by dsimp only [List.length] at h; omega)
    }
    invHom := {
      map := fun i => matCast rfl (hdim_eq i) (matId (N.dim i))
      commX := fun i => by
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi0
        have hNX : matCast (hdim_eq ⟨0, Nat.zero_lt_one⟩) (hdim_eq ⟨0, Nat.zero_lt_one⟩) (N.opX ⟨0, Nat.zero_lt_one⟩) =
            N₀.opX ⟨0, Nat.zero_lt_one⟩ := by
          funext a b; dsimp only [matCast, N₀, jordanRep, jordanMat]
          exact hJN.2 _ _
        rw [← hNX, matCast_mul, matMul_id_left, matCast_mul_id]
      commF := fun _ h => False.elim (by dsimp only [List.length] at h; omega)
    }
    left_inv := fun i => by rw [matCast_mul, matMul_id_left, matCast_id]
    right_inv := fun i => by rw [matCast_mul, matMul_id_left, matCast_id]
  }
  exact ⟨N₀, hmem, ⟨repIsoTrans iso iso2⟩⟩


-- ============================================================================
-- Section 6: Part 4 — Complete 9-Indecomposable Classification of C([2, 1], 2)
-- ============================================================================

private lemma finSum_1 {K : Type} [AddCommMonoid K] (f : Fin 1 → K) :
    finSum 1 f = f ⟨0, by omega⟩ := by
  dsimp only [finSum]; exact zero_add _

private lemma finSum_2 {K : Type} [AddCommMonoid K] (f : Fin 2 → K) :
    finSum 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  dsimp only [finSum]; rw [zero_add]

private lemma finSum_3 {K : Type} [AddCommMonoid K] (f : Fin 3 → K) :
    finSum 3 f = (f ⟨0, by omega⟩ + f ⟨1, by omega⟩) + f ⟨2, by decide⟩ := by
  dsimp only [finSum]; rw [zero_add]

private lemma finSum_4 {K : Type} [AddCommMonoid K] (f : Fin 4 → K) :
    finSum 4 f = ((f ⟨0, by omega⟩ + f ⟨1, by omega⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩ := by
  dsimp only [finSum]; rw [zero_add]

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) :
    ∀ x : Fin 2, P x := by
  intro x
  by_cases hx : x.val = 0
  · exact (Fin.ext hx : x = ⟨0, by omega⟩) ▸ h0
  · have hx1 : x.val = 1 := by have := x.isLt; omega
    exact (Fin.ext hx1 : x = ⟨1, by omega⟩) ▸ h1

private lemma fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x := by
  intro x
  by_cases hx0 : x.val = 0
  · exact (Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ h0
  · by_cases hx1 : x.val = 1
    · exact (Fin.ext hx1 : x = ⟨1, by omega⟩) ▸ h1
    · have hx2 : x.val = 2 := by have := x.isLt; omega
      exact (Fin.ext hx2 : x = ⟨2, by decide⟩) ▸ h2

private lemma fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ x : Fin 4, P x := by
  intro x
  by_cases hx0 : x.val = 0
  · exact (Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ h0
  · by_cases hx1 : x.val = 1
    · exact (Fin.ext hx1 : x = ⟨1, by omega⟩) ▸ h1
    · by_cases hx2 : x.val = 2
      · exact (Fin.ext hx2 : x = ⟨2, by decide⟩) ▸ h2
      · have hx3 : x.val = 3 := by have := x.isLt; omega
        exact (Fin.ext hx3 : x = ⟨3, by decide⟩) ▸ h3

/-- Helper to build a representation of `C([2, 1], 2)` from `(d0, d1, X0, X1, F)`. -/
private def mkRep21 {K : Type} [Field K] (d0 d1 : ℕ)
    (X0 : Fin d0 → Fin d0 → K) (X1 : Fin d1 → Fin d1 → K) (F : Fin d1 → Fin d0 → K)
    (hX0 : matMul X0 X0 = matZero d0 d0) (hX1 : matMul X1 X1 = matZero d1 d1)
    (hcomm : matMul X1 F = matMul F X0) : Rep K [2, 1] 2 where
  dim i := match i.val with | 0 => d0 | _ => d1
  opX i := match i with
    | ⟨0, _⟩ => X0
    | ⟨_ + 1, _⟩ => X1
  opF i h := match i with
    | 0 => F
    | _ + 1 => False.elim (by dsimp only [List.length_cons, List.length_nil] at h; omega)
  nilpX i := by
    match i with
    | ⟨0, _⟩ => change matMul X0 (matMul X0 (matId d0)) = matZero d0 d0; rw [matMul_id_right]; exact hX0
    | ⟨_ + 1, _⟩ => change matMul X1 (matMul X1 (matId d1)) = matZero d1 d1; rw [matMul_id_right]; exact hX1
  comm i h := by
    match i with
    | 0 => exact hcomm.symm
    | _ + 1 => exfalso; dsimp only [List.length_cons, List.length_nil] at h; omega
  kupischRel i hi hEnd := by
    dsimp only [List.length_cons, List.length_nil] at hi hEnd
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [List.getElem_cons_zero] at hEnd; omega
    · have hi1 : i = 1 := by omega
      subst hi1; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega

private lemma jordanMat2_sq (K : Type) [Field K] :
    matMul (jordanMat K 2) (jordanMat K 2) = matZero 2 2 := by
  funext a b
  dsimp only [matMul, jordanMat, matZero]
  rw [finSum_2]
  revert a b
  refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;> simp

private def repA2_0 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 1 0 (matZero 1 1) (matZero 0 0) (matZero 0 1)
    (matMul_zero_left _) (matMul_zero_left _) (by rw [matMul_zero_left, matMul_zero_left])

private def repA2_1 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 0 1 (matZero 0 0) (matZero 1 1) (matZero 1 0)
    (matMul_zero_left _) (matMul_zero_left _) (by rw [matMul_zero_left, matMul_zero_left])

private def repA2_2 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 2 0 (jordanMat K 2) (matZero 0 0) (matZero 0 2)
    (jordanMat2_sq K) (matMul_zero_left _) (by rw [matMul_zero_left, matMul_zero_left])

private def repA2_3 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 0 2 (matZero 0 0) (jordanMat K 2) (matZero 2 0)
    (matMul_zero_left _) (jordanMat2_sq K) (by rw [matMul_zero_right, matMul_zero_left])

private def repA2_4 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 1 1 (matZero 1 1) (matZero 1 1) (matId 1)
    (matMul_zero_left _) (matMul_zero_left _) (by rw [matMul_zero_left, matMul_zero_right])

private def matIota (K : Type) [Zero K] [One K] : Fin 2 → Fin 1 → K :=
  fun a _ => if a.val = 1 then 1 else 0

private def repA2_5 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 1 2 (matZero 1 1) (jordanMat K 2) (matIota K)
    (matMul_zero_left _) (jordanMat2_sq K) (by
      rw [matMul_zero_right]
      funext a b
      dsimp only [matMul, jordanMat, matIota, matZero]
      rw [finSum_2]
      revert a
      refine fin2_cases ?_ ?_ <;> simp)

private def matPi (K : Type) [Zero K] [One K] : Fin 1 → Fin 2 → K :=
  fun _ b => if b.val = 0 then 1 else 0

private def repA2_6 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 2 1 (jordanMat K 2) (matZero 1 1) (matPi K)
    (jordanMat2_sq K) (matMul_zero_left _) (by
      rw [matMul_zero_left]
      funext a b
      dsimp only [matMul, jordanMat, matPi, matZero]
      rw [finSum_2]
      revert b
      refine fin2_cases ?_ ?_ <;> simp)

private def repA2_7 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 2 2 (jordanMat K 2) (jordanMat K 2) (matId 2)
    (jordanMat2_sq K) (jordanMat2_sq K) (by rw [matMul_id_right, matMul_id_left])

private def repA2_8 (K : Type) [Field K] : Rep K [2, 1] 2 :=
  mkRep21 2 2 (jordanMat K 2) (jordanMat K 2) (jordanMat K 2)
    (jordanMat2_sq K) (jordanMat2_sq K) rfl

/-- Simpler version when `0 < n` is explicit, avoiding the `n = 0` branch. -/
private lemma lower_const_diag_idemp_pos {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin n → K) (a : K)
    (hupper : ∀ i j : Fin n, i.val < j.val → E i j = 0)
    (hdiag : ∀ i : Fin n, E i i = a)
    (hE2 : matMul E E = E) :
    (a = 0 ∧ E = matZero n n) ∨ (a = 1 ∧ E = matId n) := by
  have hstrict : ∀ (F : Fin n → Fin n → K),
      (∀ i j : Fin n, i.val ≤ j.val → F i j = 0) → matMul F F = F → F = matZero n n := by
    intro F hF0 hF2
    have hdist : ∀ d : ℕ, ∀ i j : Fin n, i.val - j.val ≤ d → F i j = 0 := by
      intro d
      induction d with
      | zero => intro i j hij; exact hF0 i j (by omega)
      | succ d ih =>
        intro i j hij
        by_cases hle : i.val ≤ j.val
        · exact hF0 i j hle
        · have h := congrFun (congrFun hF2 i) j
          rw [← h]; dsimp only [matMul]
          apply finSum_eq_zero; intro t
          by_cases hti : i.val ≤ t.val
          · rw [hF0 i t hti, zero_mul]
          · by_cases htj : t.val ≤ j.val
            · rw [hF0 t j htj, mul_zero]
            · rw [ih t j (by omega), mul_zero]
    funext i j; exact hdist n i j (by have := i.isLt; omega)
  have ha2 : a * a = a := by
    have h := congrFun (congrFun hE2 ⟨0, hn⟩) ⟨0, hn⟩
    dsimp only [matMul] at h
    have hc : finSum n (fun t => E ⟨0, hn⟩ t * E t ⟨0, hn⟩) =
        finSum n (fun t => if t = ⟨0, hn⟩ then a * a else 0) := by
      apply finSum_congr; intro t
      by_cases ht : t.val = 0
      · have hteq : t = ⟨0, hn⟩ := Fin.ext ht
        rw [if_pos hteq, hteq, hdiag]
      · rw [if_neg (fun h' => ht (congrArg Fin.val h')), hupper ⟨0, hn⟩ t (by dsimp only; omega), zero_mul]
    rw [hc, finSum_ite_eq, hdiag] at h
    exact h
  by_cases ha0 : a = 0
  · left
    refine ⟨ha0, hstrict E (fun i j hij => ?_) hE2⟩
    by_cases heq : i.val = j.val
    · rw [Fin.ext heq, hdiag, ha0]
    · exact hupper i j (by omega)
  · right
    have ha1 : a = 1 := by
      calc a = 1 * a := (one_mul a).symm
        _ = (a⁻¹ * a) * a := by rw [field_inv_mul_cancel ha0]
        _ = a⁻¹ * (a * a) := mul_assoc _ _ _
        _ = a⁻¹ * a := by rw [ha2]
        _ = 1 := field_inv_mul_cancel ha0
    let F : Fin n → Fin n → K := fun i j => matId n i j - E i j
    have hF0 : ∀ i j : Fin n, i.val ≤ j.val → F i j = 0 := by
      intro i j hij
      dsimp only [F, matId]
      by_cases heq : i = j
      · rw [if_pos heq, heq, hdiag, ha1, sub_self]
      · have hlt : i.val < j.val := by
          have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        rw [if_neg heq, hupper i j hlt, sub_self]
    have hF2 : matMul F F = F := by
      funext i j; dsimp only [matMul, F]
      have hlin : finSum n (fun t => (matId n i t - E i t) * (matId n t j - E t j)) =
          finSum n (fun t => matId n i t * matId n t j) - finSum n (fun t => matId n i t * E t j) -
          finSum n (fun t => E i t * matId n t j) + finSum n (fun t => E i t * E t j) := by
        have hterm : finSum n (fun t => (matId n i t - E i t) * (matId n t j - E t j)) =
            finSum n (fun t => ((matId n i t * matId n t j + -(matId n i t * E t j)) + -(E i t * matId n t j)) + E i t * E t j) := by
          apply finSum_congr; intro t
          rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, mul_add, mul_add, neg_mul, mul_neg, mul_neg, neg_mul, neg_neg, ← add_assoc]
        rw [hterm, finSum_add, finSum_add, finSum_add, finSum_neg, finSum_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [hlin]
      change matMul (matId n) (matId n) i j - matMul (matId n) E i j - matMul E (matId n) i j + matMul E E i j = matId n i j - E i j
      rw [matMul_id_left, matMul_id_left, matMul_id_right, hE2]
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    have hFz := hstrict F hF0 hF2
    refine ⟨ha1, funext fun i => funext fun j => ?_⟩
    exact (sub_eq_zero_aux (congrFun (congrFun hFz i) j)).symm

private lemma comm_jordan2_props {K : Type} [Field K] (E : Fin 2 → Fin 2 → K)
    (hcomm : matMul E (jordanMat K 2) = matMul (jordanMat K 2) E) :
    E ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 ∧ E ⟨1, by omega⟩ ⟨1, by omega⟩ = E ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have h00 := congrFun (congrFun hcomm ⟨0, by omega⟩) ⟨0, by omega⟩
  have h10 := congrFun (congrFun hcomm ⟨1, by omega⟩) ⟨0, by omega⟩
  dsimp only [matMul, jordanMat] at h00 h10
  rw [finSum_2, finSum_2] at h00 h10
  simp at h00 h10
  exact ⟨h00, h10⟩

private lemma fin2_end_indec {K : Type} [Field K] {M : Rep K [2, 1] 2}
    (hpos : 0 < M.totalDim)
    (hstep : ∀ (e : RepHom M M), (∀ i, matMul (e.map i) (e.map i) = e.map i) →
      (e.map ⟨0, Nat.zero_lt_succ 1⟩ = matZero _ _ ∧ e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = matZero _ _) ∨
      (e.map ⟨0, Nat.zero_lt_succ 1⟩ = matId _ ∧ e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = matId _)) :
    IsIndecomposable M := by
  apply isIndecomposable_of_end_idemp M hpos
  intro e he2
  rcases hstep e he2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; intro i; revert i; exact fin2_cases h0 h1
  · right; intro i; revert i; exact fin2_cases h0 h1

private lemma repA2_0_indec (K : Type) [Field K] : IsIndecomposable (repA2_0 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_0, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 1 → Fin 1 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  have h0 : ∀ i j : Fin 1, i.val < j.val → E0 i j = 0 := fun i j h => by omega
  have hd : ∀ i : Fin 1, E0 i i = E0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega); rw [hi]
  rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E0 _ h0 hd (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨_, hE0⟩ | ⟨_, hE1⟩
  · left; exact ⟨hE0, funext fun i => Fin.elim0 i⟩
  · right; exact ⟨hE1, funext fun i => Fin.elim0 i⟩

private lemma repA2_1_indec (K : Type) [Field K] : IsIndecomposable (repA2_1 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_1, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E1 : Fin 1 → Fin 1 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have h0 : ∀ i j : Fin 1, i.val < j.val → E1 i j = 0 := fun i j h => by omega
  have hd : ∀ i : Fin 1, E1 i i = E1 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega); rw [hi]
  rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E1 _ h0 hd (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨_, hE0⟩ | ⟨_, hE1⟩
  · left; exact ⟨funext fun i => Fin.elim0 i, hE0⟩
  · right; exact ⟨funext fun i => Fin.elim0 i, hE1⟩

private lemma repA2_2_indec (K : Type) [Field K] : IsIndecomposable (repA2_2 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_2, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 2 → Fin 2 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  have hc := comm_jordan2_props E0 (e.commX ⟨0, Nat.zero_lt_succ 1⟩)
  have hup : ∀ i j : Fin 2, i.val < j.val → E0 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc.1
  have hd : ∀ i : Fin 2, E0 i i = E0 ⟨0, by omega⟩ ⟨0, by omega⟩ := fin2_cases rfl hc.2
  rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E0 _ hup hd (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨_, hE0⟩ | ⟨_, hE1⟩
  · left; exact ⟨hE0, funext fun i => Fin.elim0 i⟩
  · right; exact ⟨hE1, funext fun i => Fin.elim0 i⟩

private lemma repA2_3_indec (K : Type) [Field K] : IsIndecomposable (repA2_3 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_3, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E1 : Fin 2 → Fin 2 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hc := comm_jordan2_props E1 (e.commX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
  have hup : ∀ i j : Fin 2, i.val < j.val → E1 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc.1
  have hd : ∀ i : Fin 2, E1 i i = E1 ⟨0, by omega⟩ ⟨0, by omega⟩ := fin2_cases rfl hc.2
  rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E1 _ hup hd (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨_, hE0⟩ | ⟨_, hE1⟩
  · left; exact ⟨funext fun i => Fin.elim0 i, hE0⟩
  · right; exact ⟨funext fun i => Fin.elim0 i, hE1⟩

private lemma repA2_4_indec (K : Type) [Field K] : IsIndecomposable (repA2_4 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_4, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 1 → Fin 1 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  let E1 : Fin 1 → Fin 1 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hF : matMul E1 (matId 1) = matMul (matId 1) E0 := e.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have heq : E1 = E0 := by rw [matMul_id_right, matMul_id_left] at hF; exact hF
  have hup : ∀ i j : Fin 1, i.val < j.val → E0 i j = 0 := fun i j h => by omega
  have hd : ∀ i : Fin 1, E0 i i = E0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega); rw [hi]
  rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E0 _ hup hd (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨_, hE0⟩ | ⟨_, hE1⟩
  · left; exact ⟨hE0, heq.trans hE0⟩
  · right; exact ⟨hE1, heq.trans hE1⟩

private lemma repA2_5_indec (K : Type) [Field K] : IsIndecomposable (repA2_5 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_5, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 1 → Fin 1 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  let E1 : Fin 2 → Fin 2 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hc1 := comm_jordan2_props E1 (e.commX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
  have hFm : matMul E1 (matIota K) = matMul (matIota K) E0 := e.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have hF := congrFun (congrFun hFm ⟨1, by omega⟩) ⟨0, by omega⟩
  dsimp only [matMul, matIota] at hF
  rw [finSum_2, finSum_1] at hF
  simp at hF
  let a : K := E0 ⟨0, by omega⟩ ⟨0, by omega⟩
  have hup0 : ∀ i j : Fin 1, i.val < j.val → E0 i j = 0 := fun i j h => by omega
  have hd0 : ∀ i : Fin 1, E0 i i = a := by
    intro i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega); rw [hi]
  have hup1 : ∀ i j : Fin 2, i.val < j.val → E1 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc1.1
  have hd1 : ∀ i : Fin 2, E1 i i = a := fin2_cases (hc1.2.symm.trans hF) hF
  rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E0 a hup0 hd0 (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨ha0, hE0⟩ | ⟨ha1, hE0⟩
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E1 a hup1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨_, hE1⟩ | ⟨ha1, _⟩
    · left; exact ⟨hE0, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E1 a hup1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨ha0, _⟩ | ⟨_, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · right; exact ⟨hE0, hE1⟩

private lemma repA2_6_indec (K : Type) [Field K] : IsIndecomposable (repA2_6 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_6, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 2 → Fin 2 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  let E1 : Fin 1 → Fin 1 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hc0 := comm_jordan2_props E0 (e.commX ⟨0, Nat.zero_lt_succ 1⟩)
  have hFm : matMul E1 (matPi K) = matMul (matPi K) E0 := e.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have hF := congrFun (congrFun hFm ⟨0, by omega⟩) ⟨0, by omega⟩
  dsimp only [matMul, matPi] at hF
  rw [finSum_1, finSum_2] at hF
  simp at hF
  let a : K := E0 ⟨0, by omega⟩ ⟨0, by omega⟩
  have hup0 : ∀ i j : Fin 2, i.val < j.val → E0 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc0.1
  have hd0 : ∀ i : Fin 2, E0 i i = a := fin2_cases rfl hc0.2
  have hup1 : ∀ i j : Fin 1, i.val < j.val → E1 i j = 0 := fun i j h => by omega
  have hd1 : ∀ i : Fin 1, E1 i i = a := by
    intro i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega); rw [hi]; exact hF
  rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E0 a hup0 hd0 (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨ha0, hE0⟩ | ⟨ha1, hE0⟩
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E1 a hup1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨_, hE1⟩ | ⟨ha1, _⟩
    · left; exact ⟨hE0, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E1 a hup1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨ha0, _⟩ | ⟨_, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · right; exact ⟨hE0, hE1⟩

private lemma repA2_7_indec (K : Type) [Field K] : IsIndecomposable (repA2_7 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_7, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 2 → Fin 2 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  let E1 : Fin 2 → Fin 2 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hc0 := comm_jordan2_props E0 (e.commX ⟨0, Nat.zero_lt_succ 1⟩)
  have hF : matMul E1 (matId 2) = matMul (matId 2) E0 := e.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have heq : E1 = E0 := by rw [matMul_id_right, matMul_id_left] at hF; exact hF
  have hup : ∀ i j : Fin 2, i.val < j.val → E0 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc0.1
  have hd : ∀ i : Fin 2, E0 i i = E0 ⟨0, by omega⟩ ⟨0, by omega⟩ := fin2_cases rfl hc0.2
  rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E0 _ hup hd (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨_, hE0⟩ | ⟨_, hE1⟩
  · left; exact ⟨hE0, heq.trans hE0⟩
  · right; exact ⟨hE1, heq.trans hE1⟩

private lemma repA2_8_indec (K : Type) [Field K] : IsIndecomposable (repA2_8 K) := by
  apply fin2_end_indec (by dsimp only [Rep.totalDim, repA2_8, mkRep21, List.length_cons, List.length_nil, finSum]; simp)
  intro e he2
  let E0 : Fin 2 → Fin 2 → K := e.map ⟨0, Nat.zero_lt_succ 1⟩
  let E1 : Fin 2 → Fin 2 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hc0 := comm_jordan2_props E0 (e.commX ⟨0, Nat.zero_lt_succ 1⟩)
  have hc1 := comm_jordan2_props E1 (e.commX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
  have hFm : matMul E1 (jordanMat K 2) = matMul (jordanMat K 2) E0 := e.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have hF := congrFun (congrFun hFm ⟨1, by omega⟩) ⟨0, by omega⟩
  dsimp only [matMul, jordanMat] at hF
  rw [finSum_2, finSum_2] at hF
  simp at hF
  let a : K := E0 ⟨0, by omega⟩ ⟨0, by omega⟩
  have hup0 : ∀ i j : Fin 2, i.val < j.val → E0 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc0.1
  have hd0 : ∀ i : Fin 2, E0 i i = a := fin2_cases rfl hc0.2
  have hup1 : ∀ i j : Fin 2, i.val < j.val → E1 i j = 0 := by
    intro i j hij
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hc1.1
  have hd1 : ∀ i : Fin 2, E1 i i = a := fin2_cases (hc1.2.symm.trans hF) hF
  rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E0 a hup0 hd0 (he2 ⟨0, Nat.zero_lt_succ 1⟩) with ⟨ha0, hE0⟩ | ⟨ha1, hE0⟩
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E1 a hup1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨_, hE1⟩ | ⟨ha1, _⟩
    · left; exact ⟨hE0, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E1 a hup1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) with ⟨ha0, _⟩ | ⟨_, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · right; exact ⟨hE0, hE1⟩

private def repA2_list (K : Type) [Field K] : List (Rep K [2, 1] 2) :=
  [repA2_0 K, repA2_1 K, repA2_2 K, repA2_3 K, repA2_4 K, repA2_5 K, repA2_6 K, repA2_7 K, repA2_8 K]

private lemma repA2_not_iso_7_8 (K : Type) [Field K] :
    ¬ Nonempty (RepIso (repA2_7 K) (repA2_8 K)) := by
  rintro ⟨φ⟩
  let P0 : Fin 2 → Fin 2 → K := φ.toHom.map ⟨0, Nat.zero_lt_succ 1⟩
  let P1 : Fin 2 → Fin 2 → K := φ.toHom.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  let Q1 : Fin 2 → Fin 2 → K := φ.invHom.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hX1 : matMul P1 (jordanMat K 2) = matMul (jordanMat K 2) P1 := φ.toHom.commX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have hF : matMul P1 (matId 2) = matMul (jordanMat K 2) P0 := φ.toHom.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have h1 : matMul P1 (matMul (jordanMat K 2) (matId 2)) =
      matMul (matMul (jordanMat K 2) (jordanMat K 2)) P0 := by
    rw [← matMul_assoc, hX1, matMul_assoc, hF, ← matMul_assoc]
  rw [matMul_id_right, jordanMat2_sq, matMul_zero_left] at h1
  have hinv := congrArg (fun M => matMul Q1 M) h1
  have hQP : matMul Q1 P1 = matId 2 := φ.left_inv ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  rw [← matMul_assoc, hQP, matMul_id_left, matMul_zero_right] at hinv
  have h10 := congrFun (congrFun hinv ⟨1, by omega⟩) ⟨0, by omega⟩
  dsimp only [jordanMat, matZero] at h10
  simp at h10
  exact field_one_ne_zero h10

/-- Factoring a linear functional `α` vanishing on `ker A` through `A` (when `A^2 = 0`),
    normalized so `β(v) = 0`. -/
private lemma factor_through_J2 {K : Type} [Field K] {n : ℕ}
    (A : Fin n → Fin n → K) (hA2 : matMul A A = matZero n n)
    (α : Fin n → K) (v : Fin n → K)
    (hα_ker : ∀ x : Fin n → K, matVec A x = (fun _ => 0) → dotProd n α x = 0)
    (hα_v : dotProd n α v = 1) :
    ∃ β : Fin n → K, (∀ x : Fin n → K, dotProd n β (matVec A x) = dotProd n α x) ∧ dotProd n β v = 0 := by
  let S : Subspace K n := {
    mem := fun y => ∃ (x : Fin n → K) (c : K), dotProd n α x = 0 ∧ y = fun p => matVec A x p + c * v p
    zero_mem := ⟨fun _ => 0, 0, dotProd_zero_right n α, by funext p; rw [matVec_apply_zero, zero_mul, add_zero]⟩
    add_mem := fun y₁ y₂ ⟨x₁, c₁, hx₁, hy₁⟩ ⟨x₂, c₂, hx₂, hy₂⟩ =>
      ⟨fun p => x₁ p + x₂ p, c₁ + c₂,
       by rw [dotProd_add_right, hx₁, hx₂, add_zero],
       by funext p; rw [hy₁, hy₂, matVec_add, add_mul]
          rw [add_assoc, ← add_assoc (c₁ * v p), add_comm (c₁ * v p) (matVec A x₂ p), add_assoc, ← add_assoc]⟩
    smul_mem := fun s y ⟨x, c, hx, hy⟩ =>
      ⟨fun p => s * x p, s * c,
       by rw [dotProd_smul_right, hx, mul_zero],
       by funext p; rw [hy, matVec_smul, mul_add, mul_assoc]⟩
  }
  have hAv_ne : matVec A v ≠ fun _ => 0 := by
    intro h0; have h1 := hα_ker v h0; rw [hα_v] at h1; exact field_one_ne_zero h1
  have hAv_not_S : ¬ S.mem (matVec A v) := by
    rintro ⟨x, c, hx, hEq⟩
    have hA_eq : matVec A (matVec A v) = matVec A (fun p => matVec A x p + c * v p) := congrArg (matVec A) hEq
    rw [← matVec_matMul, hA2, matVec_zero] at hA_eq
    rw [matVec_add, matVec_smul, ← matVec_matMul, hA2, matVec_zero] at hA_eq
    have hcAv : (fun p => c * matVec A v p) = fun _ => 0 := by
      funext p; have h1 := congrFun hA_eq p; dsimp only at h1; rw [zero_add] at h1; exact h1.symm
    have hc0 : c = 0 := by
      apply Classical.byContradiction; intro hcne
      apply hAv_ne; funext p
      have h1 := congrFun hcAv p
      calc matVec A v p = 1 * matVec A v p := (one_mul _).symm
        _ = (c⁻¹ * c) * matVec A v p := by rw [field_inv_mul_cancel hcne]
        _ = c⁻¹ * (c * matVec A v p) := mul_assoc _ _ _
        _ = c⁻¹ * 0 := by rw [h1]
        _ = 0 := mul_zero _
    have hA_vx : matVec A (fun p => v p - x p) = fun _ => 0 := by
      funext p
      have hsub : (fun q => v q - x q) = fun q => v q + (-1 : K) * x q := by
        funext q; rw [sub_eq_add_neg, neg_one_mul]
      rw [hsub, matVec_add, matVec_smul]; dsimp only; rw [neg_one_mul]
      have h1 := congrFun hEq p
      rw [hc0, zero_mul, add_zero] at h1
      rw [h1, add_neg_cancel]
    have hα_vx := hα_ker (fun p => v p - x p) hA_vx
    rw [dotProd_sub_right, hα_v, hx, sub_eq_add_neg, neg_zero_aux, add_zero] at hα_vx
    exact field_one_ne_zero hα_vx
  rcases exists_functional_sep n S (matVec A v) hAv_not_S with ⟨β, hβ_Av, hβ_S⟩
  refine ⟨β, ?_, ?_⟩
  · intro x
    let y : Fin n → K := fun p => x p - dotProd n α x * v p
    have hαy : dotProd n α y = 0 := by
      dsimp only [y]; rw [dotProd_sub_right, dotProd_smul_right, hα_v, mul_one, sub_self]
    have hAy_S : S.mem (matVec A y) := ⟨y, 0, hαy, by funext p; rw [zero_mul, add_zero]⟩
    have hβAy : dotProd n β (matVec A y) = 0 := hβ_S (matVec A y) hAy_S
    have hAy_eq : matVec A y = fun p => matVec A x p - dotProd n α x * matVec A v p := by
      funext p
      have h1 : y = fun q => x q + (-dotProd n α x) * v q := by
        funext q; dsimp only [y]; rw [sub_eq_add_neg, neg_mul]
      rw [h1, matVec_add, matVec_smul]; dsimp only; rw [neg_mul, ← sub_eq_add_neg]
    rw [hAy_eq, dotProd_sub_right, dotProd_smul_right, hβ_Av, mul_one] at hβAy
    exact sub_eq_zero_aux hβAy
  · exact hβ_S v ⟨fun _ => 0, 1, dotProd_zero_right n α, by funext p; rw [matVec_apply_zero, zero_add, one_mul]⟩

/-- Helper to split a `Rep K [2, 1] 2` along explicit vertex-0 and vertex-1 bases and complements,
    producing an isomorphism `M ≅ U` whenever `M` is indecomposable and `U` has positive dim. -/
private lemma rep21_iso_of_split {K : Type} [Field K]
    (M : Rep K [2, 1] 2) {d0 d1 : ℕ}
    {UX0 : Fin d0 → Fin d0 → K} {UX1 : Fin d1 → Fin d1 → K} {UF : Fin d1 → Fin d0 → K}
    {hUX0 : matMul UX0 UX0 = matZero d0 d0} {hUX1 : matMul UX1 UX1 = matZero d1 d1}
    {hUcomm : matMul UX1 UF = matMul UF UX0}
    (U : Rep K [2, 1] 2) (hUeq : U = mkRep21 d0 d1 UX0 UX1 UF hUX0 hUX1 hUcomm)
    (hM : IsIndecomposable M) (hUpos : 0 < d0 + d1)
    (u0 : Fin d0 → Fin (M.dim ⟨0, Nat.zero_lt_succ 1⟩) → K)
    (u1 : Fin d1 → Fin (M.dim ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) → K)
    (W0 : Subspace K (M.dim ⟨0, Nat.zero_lt_succ 1⟩))
    (W1 : Subspace K (M.dim ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩))
    (hInd0 : LinIndep u0) (hInd1 : LinIndep u1)
    (hX0 : ∀ a, matVec (M.opX ⟨0, Nat.zero_lt_succ 1⟩) (u0 a) = fun x => finSum d0 (fun b => UX0 b a * u0 b x))
    (hX1 : ∀ a, matVec (M.opX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) (u1 a) = fun x => finSum d1 (fun b => UX1 b a * u1 b x))
    (hF : ∀ a, matVec (M.opF 0 (by dsimp only [List.length_cons, List.length_nil]; omega)) (u0 a) =
      fun x => finSum d1 (fun b => UF b a * u1 b x))
    (hWX0 : ∀ x, W0.mem x → W0.mem (matVec (M.opX ⟨0, Nat.zero_lt_succ 1⟩) x))
    (hWX1 : ∀ y, W1.mem y → W1.mem (matVec (M.opX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) y))
    (hWF : ∀ x, W0.mem x → W1.mem (matVec (M.opF 0 (by dsimp only [List.length_cons, List.length_nil]; omega)) x))
    (hDisj0 : ∀ x, InSpan u0 x → W0.mem x → x = fun _ => 0)
    (hDisj1 : ∀ y, InSpan u1 y → W1.mem y → y = fun _ => 0)
    (hSum0 : ∀ x, ∃ v₁ v₂, InSpan u0 v₁ ∧ W0.mem v₂ ∧ x = fun p => v₁ p + v₂ p)
    (hSum1 : ∀ y, ∃ v₁ v₂, InSpan u1 v₁ ∧ W1.mem v₂ ∧ y = fun p => v₁ p + v₂ p) :
    Nonempty (RepIso M U) := by
  subst hUeq
  have hUpos' : 0 < (mkRep21 d0 d1 UX0 UX1 UF hUX0 hUX1 hUcomm).totalDim := by
    change 0 < 0 + d0 + d1
    omega
  have hidx_cases : ∀ {P : Fin ([2, 1] : List ℕ).length → Prop},
      P ⟨0, Nat.zero_lt_succ 1⟩ → P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ → ∀ i, P i := by
    intro P h0 h1 i
    by_cases hi : i.val = 0
    · exact (Fin.ext hi : i = ⟨0, Nat.zero_lt_succ 1⟩) ▸ h0
    · have hi1 : i.val = 1 := by have := i.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega
      exact (Fin.ext hi1 : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) ▸ h1
  let U0 := mkRep21 d0 d1 UX0 UX1 UF hUX0 hUX1 hUcomm
  let u : (i : Fin ([2, 1] : List ℕ).length) → Fin (U0.dim i) → Fin (M.dim i) → K :=
    fun i => if hi : i.val = 0 then
      (Fin.ext hi : i = ⟨0, Nat.zero_lt_succ 1⟩) ▸ u0
    else
      (Fin.ext (by dsimp only; have := i.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega) : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) ▸ u1
  let W : (i : Fin ([2, 1] : List ℕ).length) → Subspace K (M.dim i) :=
    fun i => if hi : i.val = 0 then
      (Fin.ext hi : i = ⟨0, Nat.zero_lt_succ 1⟩) ▸ W0
    else
      (Fin.ext (by dsimp only; have := i.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega) : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) ▸ W1
  have hu0 : u ⟨0, Nat.zero_lt_succ 1⟩ = u0 := dif_pos rfl
  have hu1 : u ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = u1 := dif_neg (by decide)
  have hW0 : W ⟨0, Nat.zero_lt_succ 1⟩ = W0 := dif_pos rfl
  have hW1 : W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = W1 := dif_neg (by decide)
  rcases rep_split_of_complementary M U0 u
    (hidx_cases (by rw [hu0]; exact hInd0) (by rw [hu1]; exact hInd1))
    (hidx_cases (by rw [hu0]; exact hX0) (by rw [hu1]; exact hX1))
    (fun i h a => by
      have hi0 : i = 0 := by dsimp only [List.length_cons, List.length_nil] at h; omega
      subst hi0; rw [hu0, hu1]; exact hF a)
    W
    (hidx_cases (by rw [hW0]; exact hWX0) (by rw [hW1]; exact hWX1))
    (fun i h x hx => by
      have hi0 : i = 0 := by dsimp only [List.length_cons, List.length_nil] at h; omega
      subst hi0; rw [hW0] at hx; rw [hW1]; exact hWF x hx)
    (hidx_cases (by rw [hu0, hW0]; exact hDisj0) (by rw [hu1, hW1]; exact hDisj1))
    (hidx_cases (by rw [hu0, hW0]; exact hSum0) (by rw [hu1, hW1]; exact hSum1))
    with ⟨Wrep, ⟨iso⟩⟩
  exact rep_iso_of_indec_split hM hUpos' iso

/-- Complete 6-step peeling classification of indecomposable representations of `C([2, 1], 2)`. -/
private lemma repA2_indec_classify (K : Type) [Field K] (M : Rep K [2, 1] 2) (hM : IsIndecomposable M) :
    ∃ U ∈ repA2_list K, Nonempty (RepIso M U) := by
  let idx0 : Fin ([2, 1] : List ℕ).length := ⟨0, by decide⟩
  let idx1 : Fin ([2, 1] : List ℕ).length := ⟨1, by decide⟩
  let n0 : ℕ := M.dim idx0
  let n1 : ℕ := M.dim idx1
  let X0 : Fin n0 → Fin n0 → K := M.opX idx0
  let X1 : Fin n1 → Fin n1 → K := M.opX idx1
  let F : Fin n1 → Fin n0 → K := M.opF 0 (by dsimp only [List.length_cons, List.length_nil]; omega)
  have hX0_eq : M.opX ⟨0, Nat.zero_lt_succ 1⟩ = X0 := rfl
  have hX1_eq : M.opX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = X1 := rfl
  have hF_eq : M.opF 0 (by dsimp only [List.length_cons, List.length_nil]; omega) = F := rfl
  have hX0_sq : matMul X0 X0 = matZero n0 n0 := by
    have h := M.nilpX idx0; dsimp only [matPow] at h; rw [matMul_id_right] at h; exact h
  have hX1_sq : matMul X1 X1 = matZero n1 n1 := by
    have h := M.nilpX idx1; dsimp only [matPow] at h; rw [matMul_id_right] at h; exact h
  have hcommF : matMul X1 F = matMul F X0 := (M.comm 0 (by dsimp only [List.length_cons, List.length_nil]; omega)).symm
  have hX0_vec : ∀ x, matVec X0 (matVec X0 x) = fun _ => 0 := fun x => by
    rw [← matVec_matMul, hX0_sq, matVec_zero]
  have hX1_vec : ∀ y, matVec X1 (matVec X1 y) = fun _ => 0 := fun y => by
    rw [← matVec_matMul, hX1_sq, matVec_zero]
  have hcomm_vec : ∀ x, matVec X1 (matVec F x) = matVec F (matVec X0 x) := fun x => by
    rw [← matVec_matMul, hcommF, matVec_matMul]
  -- Helper: zero subspace
  let Z0 : Subspace K n0 := {
    mem := fun x => x = fun _ => 0
    zero_mem := rfl
    add_mem := fun _ _ h1 h2 => by rw [h1, h2]; funext _; exact add_zero (0 : K)
    smul_mem := fun s _ h => by rw [h]; funext _; exact mul_zero s
  }
  let Z1 : Subspace K n1 := {
    mem := fun y => y = fun _ => 0
    zero_mem := rfl
    add_mem := fun _ _ h1 h2 => by rw [h1, h2]; funext _; exact add_zero (0 : K)
    smul_mem := fun s _ h => by rw [h]; funext _; exact mul_zero s
  }
  let T0 : Subspace K n0 := {
    mem := fun _ => True, zero_mem := trivial, add_mem := fun _ _ _ _ => trivial, smul_mem := fun _ _ _ => trivial
  }
  let T1 : Subspace K n1 := {
    mem := fun _ => True, zero_mem := trivial, add_mem := fun _ _ _ _ => trivial, smul_mem := fun _ _ _ => trivial
  }
  -- Step 1: ∃ v, X1 (F v) ≠ 0 -> peel repA2_7 = (J2, J2, id)
  by_cases hS1 : ∃ v : Fin n0 → K, matVec X1 (matVec F v) ≠ fun _ => 0
  · rcases hS1 with ⟨v, hv⟩
    let S1 : Subspace K n1 := {
      mem := fun y => ∃ c : K, y = fun p => c * matVec F v p
      zero_mem := ⟨0, by funext p; exact (zero_mul _).symm⟩
      add_mem := fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by funext p; rw [h1, h2, add_mul]⟩
      smul_mem := fun s _ ⟨c, h⟩ => ⟨s * c, by funext p; rw [h, mul_assoc]⟩
    }
    have hnotS1 : ¬ S1.mem (matVec X1 (matVec F v)) := by
      rintro ⟨c, hc⟩
      have h1 := congrArg (matVec X1) hc
      rw [hX1_vec, matVec_smul] at h1
      have hc0 : c = 0 := by
        apply Classical.byContradiction; intro hcne
        apply hv; funext p
        have hp := (congrFun h1 p).symm
        calc matVec X1 (matVec F v) p = 1 * matVec X1 (matVec F v) p := (one_mul _).symm
          _ = (c⁻¹ * c) * matVec X1 (matVec F v) p := by rw [field_inv_mul_cancel hcne]
          _ = c⁻¹ * (c * matVec X1 (matVec F v) p) := mul_assoc _ _ _
          _ = c⁻¹ * 0 := by rw [hp]
          _ = 0 := mul_zero _
      apply hv; rw [hc]; funext p; rw [hc0, zero_mul]
    rcases exists_functional_sep n1 S1 (matVec X1 (matVec F v)) hnotS1 with ⟨lam, hlam1, hlamS⟩
    have hlam0 : dotProd n1 lam (matVec F v) = 0 :=
      hlamS (matVec F v) ⟨1, by funext p; exact (one_mul _).symm⟩
    let u0 : Fin 2 → Fin n0 → K := fun a => if a.val = 0 then v else matVec X0 v
    let u1 : Fin 2 → Fin n1 → K := fun a => if a.val = 0 then matVec F v else matVec X1 (matVec F v)
    let W0 : Subspace K n0 := {
      mem := fun x => dotProd n1 lam (matVec F x) = 0 ∧ dotProd n1 lam (matVec X1 (matVec F x)) = 0
      zero_mem := ⟨by rw [matVec_apply_zero, dotProd_zero_right], by rw [matVec_apply_zero, matVec_apply_zero, dotProd_zero_right]⟩
      add_mem := fun _ _ h1 h2 =>
        ⟨by rw [matVec_add, dotProd_add_right, h1.1, h2.1, add_zero],
         by rw [matVec_add, matVec_add, dotProd_add_right, h1.2, h2.2, add_zero]⟩
      smul_mem := fun s _ h =>
        ⟨by rw [matVec_smul, dotProd_smul_right, h.1, mul_zero],
         by rw [matVec_smul, matVec_smul, dotProd_smul_right, h.2, mul_zero]⟩
    }
    let W1 : Subspace K n1 := {
      mem := fun y => dotProd n1 lam y = 0 ∧ dotProd n1 lam (matVec X1 y) = 0
      zero_mem := ⟨dotProd_zero_right n1 lam, by rw [matVec_apply_zero, dotProd_zero_right]⟩
      add_mem := fun _ _ h1 h2 =>
        ⟨by rw [dotProd_add_right, h1.1, h2.1, add_zero],
         by rw [matVec_add, dotProd_add_right, h1.2, h2.2, add_zero]⟩
      smul_mem := fun s _ h =>
        ⟨by rw [dotProd_smul_right, h.1, mul_zero],
         by rw [matVec_smul, dotProd_smul_right, h.2, mul_zero]⟩
    }
    refine ⟨repA2_7 K, by simp [repA2_list], ?_⟩
    apply rep21_iso_of_split M (repA2_7 K) rfl hM (by omega) u0 u1 W0 W1
    · intro coef hc
      have h0 : dotProd n1 lam (matVec X1 (matVec F (fun p => finSum 2 (fun a => coef a * u0 a p)))) = 0 := by
        rw [hc, matVec_apply_zero, matVec_apply_zero, dotProd_zero_right]
      have h1 : dotProd n1 lam (matVec F (fun p => finSum 2 (fun a => coef a * u0 a p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have hvec : (fun p => finSum 2 (fun a => coef a * u0 a p)) =
          fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
        funext p; rw [finSum_2]; dsimp only [u0]; simp
      rw [hvec, matVec_add, matVec_smul, matVec_smul, matVec_add, matVec_smul, matVec_smul,
          ← hcomm_vec, hX1_vec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, matVec_add, matVec_smul, matVec_smul, ← hcomm_vec,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam0, hlam1, mul_zero, zero_add, mul_one] at h1
      exact fin2_cases h0 h1
    · intro coef hc
      have h0 : dotProd n1 lam (matVec X1 (fun p => finSum 2 (fun a => coef a * u1 a p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have h1 : dotProd n1 lam (fun p => finSum 2 (fun a => coef a * u1 a p)) = 0 := by
        rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 2 (fun a => coef a * u1 a p)) =
          fun p => coef ⟨0, by omega⟩ * matVec F v p + coef ⟨1, by omega⟩ * matVec X1 (matVec F v) p := by
        funext p; rw [finSum_2]; dsimp only [u1]; simp
      rw [hvec, matVec_add, matVec_smul, matVec_smul, hX1_vec,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam0, hlam1, mul_zero, zero_add, mul_one] at h1
      exact fin2_cases h0 h1
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp
      · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp [hX0_vec]
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp
      · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp [hX1_vec]
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hF_eq]; dsimp only [u0, u1, matId]; simp
      · funext p; rw [finSum_2]; rw [hF_eq]; dsimp only [u0, u1, matId]; simp [← hcomm_vec]
    · intro x hx
      dsimp only [W0] at hx ⊢; rw [hX0_eq]
      refine ⟨by rw [← hcomm_vec]; exact hx.2, by rw [← hcomm_vec, hX1_vec, dotProd_zero_right]⟩
    · intro y hy
      exact ⟨hy.2, by rw [hX1_vec, dotProd_zero_right]⟩
    · intro x hx; dsimp only [W0] at hx; dsimp only [W1]; rw [hF_eq]; exact hx
    · rintro x ⟨coef, hx⟩ hW
      have hvec : x = fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
        rw [hx]; funext p; rw [finSum_2]; dsimp only [u0]; simp
      have h0 := hW.2; have h1 := hW.1
      rw [hvec, matVec_add, matVec_smul, matVec_smul, matVec_add, matVec_smul, matVec_smul,
          ← hcomm_vec, hX1_vec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, matVec_add, matVec_smul, matVec_smul, ← hcomm_vec,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam0, hlam1, mul_zero, zero_add, mul_one] at h1
      rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
    · rintro y ⟨coef, hy⟩ hW
      have hvec : y = fun p => coef ⟨0, by omega⟩ * matVec F v p + coef ⟨1, by omega⟩ * matVec X1 (matVec F v) p := by
        rw [hy]; funext p; rw [finSum_2]; dsimp only [u1]; simp
      have h0 := hW.2; have h1 := hW.1
      rw [hvec, matVec_add, matVec_smul, matVec_smul, hX1_vec,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam0, hlam1, mul_zero, zero_add, mul_one] at h1
      rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
    · intro x
      let c0 : K := dotProd n1 lam (matVec X1 (matVec F x))
      let c1 : K := dotProd n1 lam (matVec F x)
      let v1 : Fin n0 → K := fun p => c0 * v p + c1 * matVec X0 v p
      refine ⟨v1, fun p => x p - v1 p,
        ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u0, v1]; simp⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (x p) (v1 p)).symm⟩
      have hv1_sub : (fun p => x p - v1 p) = fun p => x p + (-1 : K) * v1 p := by
        funext p; rw [sub_eq_add_neg, neg_one_mul]
      refine ⟨?_, ?_⟩
      · rw [hv1_sub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
        have hF1 : matVec F v1 = fun p => c0 * matVec F v p + c1 * matVec X1 (matVec F v) p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, ← hcomm_vec]
        have hneg : dotProd n1 lam (fun p => -(matVec F v1 p)) = -dotProd n1 lam (matVec F v1) := by
          have : (fun p => -(matVec F v1 p)) = fun p => (-1 : K) * matVec F v1 p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg, hF1, dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam0, hlam1, mul_zero, zero_add, mul_one]
        exact add_neg_cancel c1
      · rw [hv1_sub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [matVec_add]
        have hneg1 : matVec X1 (fun p => -(matVec F v1 p)) = fun p => -(matVec X1 (matVec F v1) p) := by
          have : (fun p => -(matVec F v1 p)) = fun p => (-1 : K) * matVec F v1 p := by funext p; rw [neg_one_mul]
          rw [this, matVec_smul]; funext p; rw [neg_one_mul]
        rw [hneg1, dotProd_add_right]
        have hneg2 : dotProd n1 lam (fun p => -(matVec X1 (matVec F v1) p)) = -dotProd n1 lam (matVec X1 (matVec F v1)) := by
          have : (fun p => -(matVec X1 (matVec F v1) p)) = fun p => (-1 : K) * matVec X1 (matVec F v1) p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg2]
        have hXF1 : matVec X1 (matVec F v1) = fun p => c0 * matVec X1 (matVec F v) p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, matVec_add, matVec_smul, matVec_smul, ← hcomm_vec, hX1_vec]
          funext p; dsimp only; rw [mul_zero, add_zero]
        rw [hXF1, dotProd_smul_right, hlam1, mul_one]
        exact add_neg_cancel c0
    · intro y
      let c0 : K := dotProd n1 lam (matVec X1 y)
      let c1 : K := dotProd n1 lam y
      let v1 : Fin n1 → K := fun p => c0 * matVec F v p + c1 * matVec X1 (matVec F v) p
      refine ⟨v1, fun p => y p - v1 p,
        ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u1, v1]; simp⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (y p) (v1 p)).symm⟩
      refine ⟨?_, ?_⟩
      · rw [dotProd_sub_right]
        dsimp only [v1]
        rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam0, hlam1, mul_zero, zero_add, mul_one, sub_self]
      · have hsub : (fun p => y p - v1 p) = fun p => y p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
        rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
        have hneg : dotProd n1 lam (fun p => -(matVec X1 v1 p)) = -dotProd n1 lam (matVec X1 v1) := by
          have : (fun p => -(matVec X1 v1 p)) = fun p => (-1 : K) * matVec X1 v1 p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg]
        have hXv1 : matVec X1 v1 = fun p => c0 * matVec X1 (matVec F v) p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, hX1_vec]; funext p; dsimp only; rw [mul_zero, add_zero]
        rw [hXv1, dotProd_smul_right, hlam1, mul_one]
        exact add_neg_cancel c0
  -- Henceforth: ∀ v, X1 (F v) = 0
  have hXF0 : ∀ v : Fin n0 → K, matVec X1 (matVec F v) = fun _ => 0 := by
    intro v; apply Classical.byContradiction; intro h; exact hS1 ⟨v, h⟩
  -- Step 2: ∃ u w, X0 u = 0 ∧ F u = X1 w ∧ F u ≠ 0 -> peel repA2_5 = (J1, J2, ι)
  by_cases hS2 : ∃ (u : Fin n0 → K) (w : Fin n1 → K),
      matVec X0 u = (fun _ => 0) ∧ matVec F u = matVec X1 w ∧ matVec F u ≠ (fun _ => 0)
  · rcases hS2 with ⟨u, w, hX0u, hFu_eq, hFu_ne⟩
    let Sw : Subspace K n1 := {
      mem := fun y => ∃ c : K, y = fun p => c * w p
      zero_mem := ⟨0, by funext p; exact (zero_mul _).symm⟩
      add_mem := fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by funext p; rw [h1, h2, add_mul]⟩
      smul_mem := fun s _ ⟨c, h⟩ => ⟨s * c, by funext p; rw [h, mul_assoc]⟩
    }
    have hnotSw : ¬ Sw.mem (matVec F u) := by
      rintro ⟨c, hc⟩
      have h1 := congrArg (matVec X1) hc
      rw [hXF0, matVec_smul, ← hFu_eq] at h1
      have hc0 : c = 0 := by
        apply Classical.byContradiction; intro hcne
        apply hFu_ne; funext p
        have hp := (congrFun h1 p).symm
        calc matVec F u p = 1 * matVec F u p := (one_mul _).symm
          _ = (c⁻¹ * c) * matVec F u p := by rw [field_inv_mul_cancel hcne]
          _ = c⁻¹ * (c * matVec F u p) := mul_assoc _ _ _
          _ = c⁻¹ * 0 := by rw [hp]
          _ = 0 := mul_zero _
      apply hFu_ne; rw [hc]; funext p; rw [hc0, zero_mul]
    rcases exists_functional_sep n1 Sw (matVec F u) hnotSw with ⟨lam, hlam1, hlamS⟩
    have hlam_w : dotProd n1 lam w = 0 := hlamS w ⟨1, by funext p; exact (one_mul _).symm⟩
    have hlam_X1w : dotProd n1 lam (matVec X1 w) = 1 := by rw [← hFu_eq]; exact hlam1
    let u0 : Fin 1 → Fin n0 → K := fun _ => u
    let u1 : Fin 2 → Fin n1 → K := fun a => if a.val = 0 then w else matVec F u
    let W0 : Subspace K n0 := {
      mem := fun x => dotProd n1 lam (matVec F x) = 0
      zero_mem := by rw [matVec_apply_zero, dotProd_zero_right]
      add_mem := fun _ _ h1 h2 => by rw [matVec_add, dotProd_add_right, h1, h2, add_zero]
      smul_mem := fun s _ h => by rw [matVec_smul, dotProd_smul_right, h, mul_zero]
    }
    let W1 : Subspace K n1 := {
      mem := fun y => dotProd n1 lam y = 0 ∧ dotProd n1 lam (matVec X1 y) = 0
      zero_mem := ⟨dotProd_zero_right n1 lam, by rw [matVec_apply_zero, dotProd_zero_right]⟩
      add_mem := fun _ _ h1 h2 =>
        ⟨by rw [dotProd_add_right, h1.1, h2.1, add_zero],
         by rw [matVec_add, dotProd_add_right, h1.2, h2.2, add_zero]⟩
      smul_mem := fun s _ h =>
        ⟨by rw [dotProd_smul_right, h.1, mul_zero],
         by rw [matVec_smul, dotProd_smul_right, h.2, mul_zero]⟩
    }
    refine ⟨repA2_5 K, by simp [repA2_list], ?_⟩
    apply rep21_iso_of_split M (repA2_5 K) rfl hM (by omega) u0 u1 W0 W1
    · intro coef hc a
      have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); rw [ha]
      have h1 : dotProd n1 lam (matVec F (fun p => finSum 1 (fun b => coef b * u0 b p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have hvec : (fun p => finSum 1 (fun b => coef b * u0 b p)) = fun p => coef ⟨0, by omega⟩ * u p := by
        funext p; rw [finSum_1]
      rw [hvec, matVec_smul, dotProd_smul_right, hlam1, mul_one] at h1; exact h1
    · intro coef hc
      have h0 : dotProd n1 lam (matVec X1 (fun p => finSum 2 (fun a => coef a * u1 a p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have h1 : dotProd n1 lam (fun p => finSum 2 (fun a => coef a * u1 a p)) = 0 := by
        rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 2 (fun a => coef a * u1 a p)) =
          fun p => coef ⟨0, by omega⟩ * w p + coef ⟨1, by omega⟩ * matVec F u p := by
        funext p; rw [finSum_2]; dsimp only [u1]; simp
      rw [hvec, matVec_add, matVec_smul, matVec_smul, hXF0,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_X1w, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_w, hlam1, mul_zero, zero_add, mul_one] at h1
      exact fin2_cases h0 h1
    · intro _; funext p; rw [finSum_1]; rw [hX0_eq]; dsimp only [u0, matZero]; simp [hX0u]
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp [← hFu_eq]
      · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp [hXF0]
    · intro _; funext p; rw [finSum_2]; rw [hF_eq]; dsimp only [u0, u1, matIota]; simp
    · intro x _; dsimp only [W0]; rw [hX0_eq, ← hcomm_vec, hXF0, dotProd_zero_right]
    · intro y hy; dsimp only [W1] at hy ⊢; rw [hX1_eq]; exact ⟨hy.2, by rw [hX1_vec, dotProd_zero_right]⟩
    · intro x hx; dsimp only [W0] at hx; dsimp only [W1]; rw [hF_eq]; exact ⟨hx, by rw [hXF0, dotProd_zero_right]⟩
    · rintro x ⟨coef, hx⟩ hW
      have hvec : x = fun p => coef ⟨0, by omega⟩ * u p := by rw [hx]; funext p; rw [finSum_1]
      dsimp only [W0] at hW; rw [hvec, matVec_smul, dotProd_smul_right, hlam1, mul_one] at hW
      rw [hvec, hW]; funext p; exact zero_mul _
    · rintro y ⟨coef, hy⟩ hW
      have hvec : y = fun p => coef ⟨0, by omega⟩ * w p + coef ⟨1, by omega⟩ * matVec F u p := by
        rw [hy]; funext p; rw [finSum_2]; dsimp only [u1]; simp
      have h0 := hW.2; have h1 := hW.1
      rw [hvec, matVec_add, matVec_smul, matVec_smul, hXF0,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_X1w, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_w, hlam1, mul_zero, zero_add, mul_one] at h1
      rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
    · intro x
      let c0 : K := dotProd n1 lam (matVec F x)
      refine ⟨fun p => c0 * u p, fun p => x p - c0 * u p,
        ⟨fun _ => c0, by funext p; rw [finSum_1]⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (x p) (c0 * u p)).symm⟩
      have hsub : (fun p => x p - c0 * u p) = fun p => x p + (-c0) * u p := by funext p; rw [sub_eq_add_neg, neg_mul]
      dsimp only [W0]; rw [hsub, matVec_add, matVec_smul, dotProd_add_right, dotProd_smul_right, hlam1, mul_one]
      dsimp only [c0]; rw [← sub_eq_add_neg]; exact sub_self _
    · intro y
      let c0 : K := dotProd n1 lam (matVec X1 y)
      let c1 : K := dotProd n1 lam y
      let v1 : Fin n1 → K := fun p => c0 * w p + c1 * matVec F u p
      refine ⟨v1, fun p => y p - v1 p,
        ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u1, v1]; simp⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (y p) (v1 p)).symm⟩
      refine ⟨?_, ?_⟩
      · rw [dotProd_sub_right]; dsimp only [v1]
        rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_w, hlam1, mul_zero, zero_add, mul_one, sub_self]
      · have hsub : (fun p => y p - v1 p) = fun p => y p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
        rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
        have hneg : dotProd n1 lam (fun p => -(matVec X1 v1 p)) = -dotProd n1 lam (matVec X1 v1) := by
          have : (fun p => -(matVec X1 v1 p)) = fun p => (-1 : K) * matVec X1 v1 p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg]
        have hXv1 : matVec X1 v1 = fun p => c0 * matVec X1 w p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, hXF0]; funext p; dsimp only; rw [mul_zero, add_zero]
        rw [hXv1, dotProd_smul_right, hlam_X1w, mul_one]
        exact add_neg_cancel c0
  -- Step 3: ∃ v w, F v = X1 w ∧ F v ≠ 0 -> peel repA2_8 = (J2, J2, X)
  by_cases hS3 : ∃ (v : Fin n0 → K) (w : Fin n1 → K), matVec F v = matVec X1 w ∧ matVec F v ≠ (fun _ => 0)
  · rcases hS3 with ⟨v, w, hFv_eq, hFv_ne⟩
    let S3 : Subspace K n1 := {
      mem := fun y => ∃ (u : Fin n0 → K) (c : K), matVec X0 u = (fun _ => 0) ∧ y = fun p => matVec F u p + c * w p
      zero_mem := ⟨fun _ => 0, 0, matVec_apply_zero X0, by funext p; rw [matVec_apply_zero, zero_mul, add_zero]⟩
      add_mem := fun _ _ ⟨u₁, c₁, hu₁, h1⟩ ⟨u₂, c₂, hu₂, h2⟩ =>
        ⟨fun p => u₁ p + u₂ p, c₁ + c₂,
         by rw [matVec_add, hu₁, hu₂]; funext _; exact add_zero (0 : K),
         by funext p; rw [h1, h2, matVec_add, add_mul]
            rw [add_assoc, ← add_assoc (c₁ * w p), add_comm (c₁ * w p) (matVec F u₂ p), add_assoc, ← add_assoc]⟩
      smul_mem := fun s _ ⟨u, c, hu, h⟩ =>
        ⟨fun p => s * u p, s * c,
         by rw [matVec_smul, hu]; funext _; exact mul_zero s,
         by funext p; rw [h, matVec_smul, mul_add, mul_assoc]⟩
    }
    have hnotS3 : ¬ S3.mem (matVec F v) := by
      rintro ⟨u, c, hX0u, hc⟩
      have h1 := congrArg (matVec X1) hc
      rw [hXF0, matVec_add, matVec_smul, hXF0, ← hFv_eq] at h1
      have hc0 : c = 0 := by
        apply Classical.byContradiction; intro hcne
        apply hFv_ne; funext p
        have hp := (congrFun h1 p).symm
        dsimp only at hp; rw [zero_add] at hp
        calc matVec F v p = 1 * matVec F v p := (one_mul _).symm
          _ = (c⁻¹ * c) * matVec F v p := by rw [field_inv_mul_cancel hcne]
          _ = c⁻¹ * (c * matVec F v p) := mul_assoc _ _ _
          _ = c⁻¹ * 0 := by rw [hp]
          _ = 0 := mul_zero _
      have hFeq : matVec F u = matVec F v := by
        funext p; have hp := congrFun hc p; rw [hc0, zero_mul, add_zero] at hp; exact hp.symm
      exact hS2 ⟨u, w, hX0u, hFeq.trans hFv_eq, by rw [hFeq]; exact hFv_ne⟩
    rcases exists_functional_sep n1 S3 (matVec F v) hnotS3 with ⟨lam, hlam1, hlamS⟩
    have hlam_w : dotProd n1 lam w = 0 :=
      hlamS w ⟨fun _ => 0, 1, matVec_apply_zero X0, by funext p; rw [matVec_apply_zero, zero_add, one_mul]⟩
    have hlam_X1w : dotProd n1 lam (matVec X1 w) = 1 := by rw [← hFv_eq]; exact hlam1
    let α : Fin n0 → K := fun j => finSum n1 (fun i => lam i * F i j)
    have hα_eq : ∀ x : Fin n0 → K, dotProd n0 α x = dotProd n1 lam (matVec F x) := fun x =>
      (dotProd_matVec lam F x).symm
    have hα_ker : ∀ x : Fin n0 → K, matVec X0 x = (fun _ => 0) → dotProd n0 α x = 0 := fun x hx => by
      rw [hα_eq]; exact hlamS (matVec F x) ⟨x, 0, hx, by funext p; rw [zero_mul, add_zero]⟩
    have hα_v : dotProd n0 α v = 1 := by rw [hα_eq]; exact hlam1
    rcases factor_through_J2 X0 hX0_sq α v hα_ker hα_v with ⟨β, hβ_X0, hβ_v⟩
    have hβ_X0v : dotProd n0 β (matVec X0 v) = 1 := by rw [hβ_X0, hα_v]
    have hlam_FX0v : dotProd n1 lam (matVec F (matVec X0 v)) = 0 := by
      rw [← hcomm_vec, hXF0, dotProd_zero_right]
    let u0 : Fin 2 → Fin n0 → K := fun a => if a.val = 0 then v else matVec X0 v
    let u1 : Fin 2 → Fin n1 → K := fun a => if a.val = 0 then w else matVec F v
    let W0 : Subspace K n0 := {
      mem := fun x => dotProd n1 lam (matVec F x) = 0 ∧ dotProd n0 β x = 0
      zero_mem := ⟨by rw [matVec_apply_zero, dotProd_zero_right], dotProd_zero_right n0 β⟩
      add_mem := fun _ _ h1 h2 =>
        ⟨by rw [matVec_add, dotProd_add_right, h1.1, h2.1, add_zero],
         by rw [dotProd_add_right, h1.2, h2.2, add_zero]⟩
      smul_mem := fun s _ h =>
        ⟨by rw [matVec_smul, dotProd_smul_right, h.1, mul_zero],
         by rw [dotProd_smul_right, h.2, mul_zero]⟩
    }
    let W1 : Subspace K n1 := {
      mem := fun y => dotProd n1 lam y = 0 ∧ dotProd n1 lam (matVec X1 y) = 0
      zero_mem := ⟨dotProd_zero_right n1 lam, by rw [matVec_apply_zero, dotProd_zero_right]⟩
      add_mem := fun _ _ h1 h2 =>
        ⟨by rw [dotProd_add_right, h1.1, h2.1, add_zero],
         by rw [matVec_add, dotProd_add_right, h1.2, h2.2, add_zero]⟩
      smul_mem := fun s _ h =>
        ⟨by rw [dotProd_smul_right, h.1, mul_zero],
         by rw [matVec_smul, dotProd_smul_right, h.2, mul_zero]⟩
    }
    refine ⟨repA2_8 K, by simp [repA2_list], ?_⟩
    apply rep21_iso_of_split M (repA2_8 K) rfl hM (by omega) u0 u1 W0 W1
    · intro coef hc
      have h0 : dotProd n1 lam (matVec F (fun p => finSum 2 (fun a => coef a * u0 a p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have h1 : dotProd n0 β (fun p => finSum 2 (fun a => coef a * u0 a p)) = 0 := by
        rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 2 (fun a => coef a * u0 a p)) =
          fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
        funext p; rw [finSum_2]; dsimp only [u0]; simp
      rw [hvec, matVec_add, matVec_smul, matVec_smul, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, hlam_FX0v, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hβ_v, hβ_X0v, mul_zero, zero_add, mul_one] at h1
      exact fin2_cases h0 h1
    · intro coef hc
      have h0 : dotProd n1 lam (matVec X1 (fun p => finSum 2 (fun a => coef a * u1 a p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have h1 : dotProd n1 lam (fun p => finSum 2 (fun a => coef a * u1 a p)) = 0 := by
        rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 2 (fun a => coef a * u1 a p)) =
          fun p => coef ⟨0, by omega⟩ * w p + coef ⟨1, by omega⟩ * matVec F v p := by
        funext p; rw [finSum_2]; dsimp only [u1]; simp
      rw [hvec, matVec_add, matVec_smul, matVec_smul, hXF0,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_X1w, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_w, hlam1, mul_zero, zero_add, mul_one] at h1
      exact fin2_cases h0 h1
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp
      · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp [hX0_vec]
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp [← hFv_eq]
      · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp [hXF0]
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hF_eq]; dsimp only [u0, u1, jordanMat]; simp
      · funext p; rw [finSum_2]; rw [hF_eq]; dsimp only [u0, u1, jordanMat]; simp [← hcomm_vec, hXF0]
    · intro x hx
      dsimp only [W0] at hx ⊢; rw [hX0_eq]
      refine ⟨by rw [← hcomm_vec, hXF0, dotProd_zero_right], by rw [hβ_X0, hα_eq]; exact hx.1⟩
    · intro y hy; dsimp only [W1] at hy ⊢; rw [hX1_eq]; exact ⟨hy.2, by rw [hX1_vec, dotProd_zero_right]⟩
    · intro x hx; dsimp only [W0] at hx; dsimp only [W1]; rw [hF_eq]; exact ⟨hx.1, by rw [hXF0, dotProd_zero_right]⟩
    · rintro x ⟨coef, hx⟩ hW
      have hvec : x = fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
        rw [hx]; funext p; rw [finSum_2]; dsimp only [u0]; simp
      have h0 := hW.1; have h1 := hW.2
      rw [hvec, matVec_add, matVec_smul, matVec_smul, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, hlam_FX0v, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hβ_v, hβ_X0v, mul_zero, zero_add, mul_one] at h1
      rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
    · rintro y ⟨coef, hy⟩ hW
      have hvec : y = fun p => coef ⟨0, by omega⟩ * w p + coef ⟨1, by omega⟩ * matVec F v p := by
        rw [hy]; funext p; rw [finSum_2]; dsimp only [u1]; simp
      have h0 := hW.2; have h1 := hW.1
      rw [hvec, matVec_add, matVec_smul, matVec_smul, hXF0,
          dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_X1w, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam_w, hlam1, mul_zero, zero_add, mul_one] at h1
      rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
    · intro x
      let c0 : K := dotProd n1 lam (matVec F x)
      let c1 : K := dotProd n0 β x
      let v1 : Fin n0 → K := fun p => c0 * v p + c1 * matVec X0 v p
      refine ⟨v1, fun p => x p - v1 p,
        ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u0, v1]; simp⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (x p) (v1 p)).symm⟩
      refine ⟨?_, ?_⟩
      · have hsub : (fun p => x p - v1 p) = fun p => x p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
        rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
        have hneg : dotProd n1 lam (fun p => -(matVec F v1 p)) = -dotProd n1 lam (matVec F v1) := by
          have : (fun p => -(matVec F v1 p)) = fun p => (-1 : K) * matVec F v1 p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg]
        have hFv1 : matVec F v1 = fun p => c0 * matVec F v p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, ← hcomm_vec, hXF0]; funext p; dsimp only; rw [mul_zero, add_zero]
        rw [hFv1, dotProd_smul_right, hlam1, mul_one]
        exact add_neg_cancel c0
      · rw [dotProd_sub_right]; dsimp only [v1]
        rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hβ_v, hβ_X0v, mul_zero, zero_add, mul_one, sub_self]
    · intro y
      let c0 : K := dotProd n1 lam (matVec X1 y)
      let c1 : K := dotProd n1 lam y
      let v1 : Fin n1 → K := fun p => c0 * w p + c1 * matVec F v p
      refine ⟨v1, fun p => y p - v1 p,
        ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u1, v1]; simp⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (y p) (v1 p)).symm⟩
      refine ⟨?_, ?_⟩
      · rw [dotProd_sub_right]; dsimp only [v1]
        rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_w, hlam1, mul_zero, zero_add, mul_one, sub_self]
      · have hsub : (fun p => y p - v1 p) = fun p => y p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
        rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
        have hneg : dotProd n1 lam (fun p => -(matVec X1 v1 p)) = -dotProd n1 lam (matVec X1 v1) := by
          have : (fun p => -(matVec X1 v1 p)) = fun p => (-1 : K) * matVec X1 v1 p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg]
        have hXv1 : matVec X1 v1 = fun p => c0 * matVec X1 w p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, hXF0]; funext p; dsimp only; rw [mul_zero, add_zero]
        rw [hXv1, dotProd_smul_right, hlam_X1w, mul_one]
        exact add_neg_cancel c0
  -- Henceforth: im F ∩ im X1 = {0}
  let ImX1 : Subspace K n1 := {
    mem := fun y => ∃ w : Fin n1 → K, y = matVec X1 w
    zero_mem := ⟨fun _ => 0, (matVec_apply_zero X1).symm⟩
    add_mem := fun _ _ ⟨w₁, h1⟩ ⟨w₂, h2⟩ => ⟨fun p => w₁ p + w₂ p, by rw [h1, h2, matVec_add]⟩
    smul_mem := fun s _ ⟨w, h⟩ => ⟨fun p => s * w p, by rw [h, matVec_smul]⟩
  }
  -- Step 4: ∃ u, X0 u = 0 ∧ F u ≠ 0 -> peel repA2_4 = (J1, J1, id)
  by_cases hS4 : ∃ u : Fin n0 → K, matVec X0 u = (fun _ => 0) ∧ matVec F u ≠ (fun _ => 0)
  · rcases hS4 with ⟨u, hX0u, hFu_ne⟩
    have hnotIm : ¬ ImX1.mem (matVec F u) := by
      rintro ⟨w, hw⟩; exact hS3 ⟨u, w, hw, hFu_ne⟩
    rcases exists_functional_sep n1 ImX1 (matVec F u) hnotIm with ⟨lam, hlam1, hlamIm⟩
    let u0 : Fin 1 → Fin n0 → K := fun _ => u
    let u1 : Fin 1 → Fin n1 → K := fun _ => matVec F u
    let W0 : Subspace K n0 := {
      mem := fun x => dotProd n1 lam (matVec F x) = 0
      zero_mem := by rw [matVec_apply_zero, dotProd_zero_right]
      add_mem := fun _ _ h1 h2 => by rw [matVec_add, dotProd_add_right, h1, h2, add_zero]
      smul_mem := fun s _ h => by rw [matVec_smul, dotProd_smul_right, h, mul_zero]
    }
    let W1 : Subspace K n1 := {
      mem := fun y => dotProd n1 lam y = 0
      zero_mem := dotProd_zero_right n1 lam
      add_mem := fun _ _ h1 h2 => by rw [dotProd_add_right, h1, h2, add_zero]
      smul_mem := fun s _ h => by rw [dotProd_smul_right, h, mul_zero]
    }
    refine ⟨repA2_4 K, by simp [repA2_list], ?_⟩
    apply rep21_iso_of_split M (repA2_4 K) rfl hM (by omega) u0 u1 W0 W1
    · intro coef hc a
      have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); rw [ha]
      have h1 : dotProd n1 lam (matVec F (fun p => finSum 1 (fun b => coef b * u0 b p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have hvec : (fun p => finSum 1 (fun b => coef b * u0 b p)) = fun p => coef ⟨0, by omega⟩ * u p := by funext p; rw [finSum_1]
      rw [hvec, matVec_smul, dotProd_smul_right, hlam1, mul_one] at h1; exact h1
    · intro coef hc a
      have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); rw [ha]
      have h1 : dotProd n1 lam (fun p => finSum 1 (fun b => coef b * u1 b p)) = 0 := by rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 1 (fun b => coef b * u1 b p)) = fun p => coef ⟨0, by omega⟩ * matVec F u p := by funext p; rw [finSum_1]
      rw [hvec, dotProd_smul_right, hlam1, mul_one] at h1; exact h1
    · intro _; funext p; rw [finSum_1]; rw [hX0_eq]; dsimp only [u0, matZero]; simp [hX0u]
    · intro _; funext p; rw [finSum_1]; rw [hX1_eq]; dsimp only [u1, matZero]; simp [hXF0]
    · intro a; have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); subst ha; funext p; rw [finSum_1]; rw [hF_eq]; dsimp only [u0, u1, matId]; simp
    · intro x _; dsimp only [W0]; rw [hX0_eq, ← hcomm_vec, hXF0, dotProd_zero_right]
    · intro y _; dsimp only [W1]; rw [hX1_eq]; exact hlamIm (matVec X1 y) ⟨y, rfl⟩
    · intro x hx; dsimp only [W0] at hx; dsimp only [W1]; rw [hF_eq]; exact hx
    · rintro x ⟨coef, hx⟩ hW
      have hvec : x = fun p => coef ⟨0, by omega⟩ * u p := by rw [hx]; funext p; rw [finSum_1]
      dsimp only [W0] at hW; rw [hvec, matVec_smul, dotProd_smul_right, hlam1, mul_one] at hW
      rw [hvec, hW]; funext p; exact zero_mul _
    · rintro y ⟨coef, hy⟩ hW
      have hvec : y = fun p => coef ⟨0, by omega⟩ * matVec F u p := by rw [hy]; funext p; rw [finSum_1]
      dsimp only [W1] at hW; rw [hvec, dotProd_smul_right, hlam1, mul_one] at hW
      rw [hvec, hW]; funext p; exact zero_mul _
    · intro x
      let c0 : K := dotProd n1 lam (matVec F x)
      refine ⟨fun p => c0 * u p, fun p => x p - c0 * u p,
        ⟨fun _ => c0, by funext p; rw [finSum_1]⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (x p) (c0 * u p)).symm⟩
      have hsub : (fun p => x p - c0 * u p) = fun p => x p + (-c0) * u p := by funext p; rw [sub_eq_add_neg, neg_mul]
      dsimp only [W0]; rw [hsub, matVec_add, matVec_smul, dotProd_add_right, dotProd_smul_right, hlam1, mul_one]
      dsimp only [c0]; rw [← sub_eq_add_neg]; exact sub_self _
    · intro y
      let c0 : K := dotProd n1 lam y
      refine ⟨fun p => c0 * matVec F u p, fun p => y p - c0 * matVec F u p,
        ⟨fun _ => c0, by funext p; rw [finSum_1]⟩,
        by change dotProd _ lam _ = 0; rw [dotProd_sub_right, dotProd_smul_right, hlam1, mul_one, sub_self],
        by funext p; exact (add_sub_cancel_left_aux (y p) (c0 * matVec F u p)).symm⟩
  -- Step 5: ∃ v, F v ≠ 0 -> peel repA2_6 = (J2, J1, π)
  by_cases hS5 : ∃ v : Fin n0 → K, matVec F v ≠ (fun _ => 0)
  · rcases hS5 with ⟨v, hFv_ne⟩
    have hnotIm : ¬ ImX1.mem (matVec F v) := by rintro ⟨w, hw⟩; exact hS3 ⟨v, w, hw, hFv_ne⟩
    rcases exists_functional_sep n1 ImX1 (matVec F v) hnotIm with ⟨lam, hlam1, hlamIm⟩
    let α : Fin n0 → K := fun j => finSum n1 (fun i => lam i * F i j)
    have hα_eq : ∀ x : Fin n0 → K, dotProd n0 α x = dotProd n1 lam (matVec F x) := fun x =>
      (dotProd_matVec lam F x).symm
    have hα_ker : ∀ x : Fin n0 → K, matVec X0 x = (fun _ => 0) → dotProd n0 α x = 0 := fun x hx => by
      have hFx0 : matVec F x = fun _ => 0 := by
        apply Classical.byContradiction; intro hne; exact hS4 ⟨x, hx, hne⟩
      rw [hα_eq, hFx0, dotProd_zero_right]
    have hα_v : dotProd n0 α v = 1 := by rw [hα_eq]; exact hlam1
    rcases factor_through_J2 X0 hX0_sq α v hα_ker hα_v with ⟨β, hβ_X0, hβ_v⟩
    have hβ_X0v : dotProd n0 β (matVec X0 v) = 1 := by rw [hβ_X0, hα_v]
    have hlam_FX0v : dotProd n1 lam (matVec F (matVec X0 v)) = 0 := by
      rw [← hcomm_vec, hXF0, dotProd_zero_right]
    let u0 : Fin 2 → Fin n0 → K := fun a => if a.val = 0 then v else matVec X0 v
    let u1 : Fin 1 → Fin n1 → K := fun _ => matVec F v
    let W0 : Subspace K n0 := {
      mem := fun x => dotProd n1 lam (matVec F x) = 0 ∧ dotProd n0 β x = 0
      zero_mem := ⟨by rw [matVec_apply_zero, dotProd_zero_right], dotProd_zero_right n0 β⟩
      add_mem := fun _ _ h1 h2 =>
        ⟨by rw [matVec_add, dotProd_add_right, h1.1, h2.1, add_zero],
         by rw [dotProd_add_right, h1.2, h2.2, add_zero]⟩
      smul_mem := fun s _ h =>
        ⟨by rw [matVec_smul, dotProd_smul_right, h.1, mul_zero],
         by rw [dotProd_smul_right, h.2, mul_zero]⟩
    }
    let W1 : Subspace K n1 := {
      mem := fun y => dotProd n1 lam y = 0
      zero_mem := dotProd_zero_right n1 lam
      add_mem := fun _ _ h1 h2 => by rw [dotProd_add_right, h1, h2, add_zero]
      smul_mem := fun s _ h => by rw [dotProd_smul_right, h, mul_zero]
    }
    refine ⟨repA2_6 K, by simp [repA2_list], ?_⟩
    apply rep21_iso_of_split M (repA2_6 K) rfl hM (by omega) u0 u1 W0 W1
    · intro coef hc
      have h0 : dotProd n1 lam (matVec F (fun p => finSum 2 (fun a => coef a * u0 a p))) = 0 := by
        rw [hc, matVec_apply_zero, dotProd_zero_right]
      have h1 : dotProd n0 β (fun p => finSum 2 (fun a => coef a * u0 a p)) = 0 := by
        rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 2 (fun a => coef a * u0 a p)) =
          fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
        funext p; rw [finSum_2]; dsimp only [u0]; simp
      rw [hvec, matVec_add, matVec_smul, matVec_smul, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, hlam_FX0v, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hβ_v, hβ_X0v, mul_zero, zero_add, mul_one] at h1
      exact fin2_cases h0 h1
    · intro coef hc a
      have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); rw [ha]
      have h1 : dotProd n1 lam (fun p => finSum 1 (fun b => coef b * u1 b p)) = 0 := by rw [hc, dotProd_zero_right]
      have hvec : (fun p => finSum 1 (fun b => coef b * u1 b p)) = fun p => coef ⟨0, by omega⟩ * matVec F v p := by funext p; rw [finSum_1]
      rw [hvec, dotProd_smul_right, hlam1, mul_one] at h1; exact h1
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp
      · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp [hX0_vec]
    · intro _; funext p; rw [finSum_1]; rw [hX1_eq]; dsimp only [u1, matZero]; simp [hXF0]
    · refine fin2_cases ?_ ?_
      · funext p; rw [finSum_1]; rw [hF_eq]; dsimp only [u0, u1, matPi]; simp
      · funext p; rw [finSum_1]; rw [hF_eq]; dsimp only [u0, u1, matPi]; simp [← hcomm_vec, hXF0]
    · intro x hx
      dsimp only [W0] at hx ⊢; rw [hX0_eq]
      refine ⟨by rw [← hcomm_vec, hXF0, dotProd_zero_right], by rw [hβ_X0, hα_eq]; exact hx.1⟩
    · intro y _; dsimp only [W1]; rw [hX1_eq]; exact hlamIm (matVec X1 y) ⟨y, rfl⟩
    · intro x hx; dsimp only [W0] at hx; dsimp only [W1]; rw [hF_eq]; exact hx.1
    · rintro x ⟨coef, hx⟩ hW
      have hvec : x = fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
        rw [hx]; funext p; rw [finSum_2]; dsimp only [u0]; simp
      have h0 := hW.1; have h1 := hW.2
      rw [hvec, matVec_add, matVec_smul, matVec_smul, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hlam1, hlam_FX0v, mul_one, mul_zero, add_zero] at h0
      rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right,
          hβ_v, hβ_X0v, mul_zero, zero_add, mul_one] at h1
      rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
    · rintro y ⟨coef, hy⟩ hW
      have hvec : y = fun p => coef ⟨0, by omega⟩ * matVec F v p := by rw [hy]; funext p; rw [finSum_1]
      dsimp only [W1] at hW; rw [hvec, dotProd_smul_right, hlam1, mul_one] at hW
      rw [hvec, hW]; funext p; exact zero_mul _
    · intro x
      let c0 : K := dotProd n1 lam (matVec F x)
      let c1 : K := dotProd n0 β x
      let v1 : Fin n0 → K := fun p => c0 * v p + c1 * matVec X0 v p
      refine ⟨v1, fun p => x p - v1 p,
        ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u0, v1]; simp⟩,
        ?_, by funext p; exact (add_sub_cancel_left_aux (x p) (v1 p)).symm⟩
      refine ⟨?_, ?_⟩
      · have hsub : (fun p => x p - v1 p) = fun p => x p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
        rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
        have hneg : dotProd n1 lam (fun p => -(matVec F v1 p)) = -dotProd n1 lam (matVec F v1) := by
          have : (fun p => -(matVec F v1 p)) = fun p => (-1 : K) * matVec F v1 p := by funext p; rw [neg_one_mul]
          rw [this, dotProd_smul_right, neg_one_mul]
        rw [hneg]
        have hFv1 : matVec F v1 = fun p => c0 * matVec F v p := by
          dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, ← hcomm_vec, hXF0]; funext p; dsimp only; rw [mul_zero, add_zero]
        rw [hFv1, dotProd_smul_right, hlam1, mul_one]
        exact add_neg_cancel c0
      · rw [dotProd_sub_right]; dsimp only [v1]
        rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hβ_v, hβ_X0v, mul_zero, zero_add, mul_one, sub_self]
    · intro y
      let c0 : K := dotProd n1 lam y
      refine ⟨fun p => c0 * matVec F v p, fun p => y p - c0 * matVec F v p,
        ⟨fun _ => c0, by funext p; rw [finSum_1]⟩,
        by change dotProd _ lam _ = 0; rw [dotProd_sub_right, dotProd_smul_right, hlam1, mul_one, sub_self],
        by funext p; exact (add_sub_cancel_left_aux (y p) (c0 * matVec F v p)).symm⟩
  -- Step 6: F = 0
  have hF0 : ∀ v : Fin n0 → K, matVec F v = fun _ => 0 := by
    intro v; apply Classical.byContradiction; intro h; exact hS5 ⟨v, h⟩
  by_cases hn0 : 0 < n0
  · by_cases hX0_nz : ∃ v : Fin n0 → K, matVec X0 v ≠ (fun _ => 0)
    · -- Peel repA2_2 = (J2, 0)
      rcases hX0_nz with ⟨v, hv⟩
      let Sv : Subspace K n0 := {
        mem := fun x => ∃ c : K, x = fun p => c * v p
        zero_mem := ⟨0, by funext p; exact (zero_mul _).symm⟩
        add_mem := fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by funext p; rw [h1, h2, add_mul]⟩
        smul_mem := fun s _ ⟨c, h⟩ => ⟨s * c, by funext p; rw [h, mul_assoc]⟩
      }
      have hnotSv : ¬ Sv.mem (matVec X0 v) := by
        rintro ⟨c, hc⟩
        have h1 := congrArg (matVec X0) hc
        rw [hX0_vec, matVec_smul] at h1
        have hc0 : c = 0 := by
          apply Classical.byContradiction; intro hcne
          apply hv; funext p
          have hp := (congrFun h1 p).symm
          calc matVec X0 v p = 1 * matVec X0 v p := (one_mul _).symm
            _ = (c⁻¹ * c) * matVec X0 v p := by rw [field_inv_mul_cancel hcne]
            _ = c⁻¹ * (c * matVec X0 v p) := mul_assoc _ _ _
            _ = c⁻¹ * 0 := by rw [hp]
            _ = 0 := mul_zero _
        apply hv; rw [hc]; funext p; rw [hc0, zero_mul]
      rcases exists_functional_sep n0 Sv (matVec X0 v) hnotSv with ⟨lam, hlam1, hlamS⟩
      have hlam_v : dotProd n0 lam v = 0 := hlamS v ⟨1, by funext p; exact (one_mul _).symm⟩
      let u0 : Fin 2 → Fin n0 → K := fun a => if a.val = 0 then v else matVec X0 v
      let W0 : Subspace K n0 := {
        mem := fun x => dotProd n0 lam x = 0 ∧ dotProd n0 lam (matVec X0 x) = 0
        zero_mem := ⟨dotProd_zero_right n0 lam, by rw [matVec_apply_zero, dotProd_zero_right]⟩
        add_mem := fun _ _ h1 h2 =>
          ⟨by rw [dotProd_add_right, h1.1, h2.1, add_zero],
           by rw [matVec_add, dotProd_add_right, h1.2, h2.2, add_zero]⟩
        smul_mem := fun s _ h =>
          ⟨by rw [dotProd_smul_right, h.1, mul_zero],
           by rw [matVec_smul, dotProd_smul_right, h.2, mul_zero]⟩
      }
      refine ⟨repA2_2 K, by simp [repA2_list], ?_⟩
      apply rep21_iso_of_split M (repA2_2 K) rfl hM (by omega)
        u0 (fun a => Fin.elim0 a) W0 T1
      · intro coef hc
        have h0 : dotProd n0 lam (matVec X0 (fun p => finSum 2 (fun a => coef a * u0 a p))) = 0 := by
          rw [hc, matVec_apply_zero, dotProd_zero_right]
        have h1 : dotProd n0 lam (fun p => finSum 2 (fun a => coef a * u0 a p)) = 0 := by rw [hc, dotProd_zero_right]
        have hvec : (fun p => finSum 2 (fun a => coef a * u0 a p)) =
            fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
          funext p; rw [finSum_2]; dsimp only [u0]; simp
        rw [hvec, matVec_add, matVec_smul, matVec_smul, hX0_vec,
            dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
        rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_v, hlam1, mul_zero, zero_add, mul_one] at h1
        exact fin2_cases h0 h1
      · intro _ _ a; exact Fin.elim0 a
      · refine fin2_cases ?_ ?_
        · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp
        · funext p; rw [finSum_2]; rw [hX0_eq]; dsimp only [u0, jordanMat]; simp [hX0_vec]
      · intro a; exact Fin.elim0 a
      · intro a; funext p; dsimp only [finSum]; change matVec F (u0 a) p = 0; rw [hF0]
      · intro x hx; dsimp only [W0] at hx ⊢; rw [hX0_eq]; exact ⟨hx.2, by rw [hX0_vec, dotProd_zero_right]⟩
      · intro _ _; trivial
      · intro _ _; trivial
      · rintro x ⟨coef, hx⟩ hW
        have hvec : x = fun p => coef ⟨0, by omega⟩ * v p + coef ⟨1, by omega⟩ * matVec X0 v p := by
          rw [hx]; funext p; rw [finSum_2]; dsimp only [u0]; simp
        have h0 := hW.2; have h1 := hW.1
        rw [hvec, matVec_add, matVec_smul, matVec_smul, hX0_vec,
            dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
        rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_v, hlam1, mul_zero, zero_add, mul_one] at h1
        rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
      · rintro y ⟨coef, hy⟩ _; rw [hy]; funext p; rfl
      · intro x
        let c0 : K := dotProd n0 lam (matVec X0 x)
        let c1 : K := dotProd n0 lam x
        let v1 : Fin n0 → K := fun p => c0 * v p + c1 * matVec X0 v p
        refine ⟨v1, fun p => x p - v1 p,
          ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u0, v1]; simp⟩,
          ?_, by funext p; exact (add_sub_cancel_left_aux (x p) (v1 p)).symm⟩
        refine ⟨?_, ?_⟩
        · rw [dotProd_sub_right]; dsimp only [v1]
          rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_v, hlam1, mul_zero, zero_add, mul_one, sub_self]
        · have hsub : (fun p => x p - v1 p) = fun p => x p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
          rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
          have hneg : dotProd n0 lam (fun p => -(matVec X0 v1 p)) = -dotProd n0 lam (matVec X0 v1) := by
            have : (fun p => -(matVec X0 v1 p)) = fun p => (-1 : K) * matVec X0 v1 p := by funext p; rw [neg_one_mul]
            rw [this, dotProd_smul_right, neg_one_mul]
          rw [hneg]
          have hXv1 : matVec X0 v1 = fun p => c0 * matVec X0 v p := by
            dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, hX0_vec]; funext p; dsimp only; rw [mul_zero, add_zero]
          rw [hXv1, dotProd_smul_right, hlam1, mul_one]
          exact add_neg_cancel c0
      · intro y
        refine ⟨fun _ => 0, y, ⟨fun a => Fin.elim0 a, rfl⟩, trivial, by funext p; exact (zero_add _).symm⟩
    · -- Peel repA2_0 = (J1, 0)
      have hX0_all : ∀ x : Fin n0 → K, matVec X0 x = fun _ => 0 := fun x => by
        apply Classical.byContradiction; intro h; exact hX0_nz ⟨x, h⟩
      let v : Fin n0 → K := stdBasis n0 ⟨0, hn0⟩
      have hv_ne : v ≠ fun _ => 0 := by
        intro h; have h1 := congrFun h ⟨0, hn0⟩; dsimp only [v, stdBasis] at h1; rw [if_pos rfl] at h1; exact field_one_ne_zero h1
      rcases exists_functional_sep n0 Z0 v hv_ne with ⟨lam, hlam1, _⟩
      let u0 : Fin 1 → Fin n0 → K := fun _ => v
      let W0 : Subspace K n0 := {
        mem := fun x => dotProd n0 lam x = 0
        zero_mem := dotProd_zero_right n0 lam
        add_mem := fun _ _ h1 h2 => by rw [dotProd_add_right, h1, h2, add_zero]
        smul_mem := fun s _ h => by rw [dotProd_smul_right, h, mul_zero]
      }
      refine ⟨repA2_0 K, by simp [repA2_list], ?_⟩
      apply rep21_iso_of_split M (repA2_0 K) rfl hM (by omega)
        u0 (fun a => Fin.elim0 a) W0 T1
      · intro coef hc a
        have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); rw [ha]
        have h1 : dotProd n0 lam (fun p => finSum 1 (fun b => coef b * u0 b p)) = 0 := by rw [hc, dotProd_zero_right]
        have hvec : (fun p => finSum 1 (fun b => coef b * u0 b p)) = fun p => coef ⟨0, by omega⟩ * v p := by funext p; rw [finSum_1]
        rw [hvec, dotProd_smul_right, hlam1, mul_one] at h1; exact h1
      · intro _ _ a; exact Fin.elim0 a
      · intro _; funext p; rw [finSum_1]; rw [hX0_eq]; dsimp only [u0, matZero]; simp [hX0_all]
      · intro a; exact Fin.elim0 a
      · intro a; funext p; dsimp only [finSum]; change matVec F (u0 a) p = 0; rw [hF0]
      · intro x _; dsimp only [W0]; rw [hX0_eq, hX0_all, dotProd_zero_right]
      · intro _ _; trivial
      · intro _ _; trivial
      · rintro x ⟨coef, hx⟩ hW
        have hvec : x = fun p => coef ⟨0, by omega⟩ * v p := by rw [hx]; funext p; rw [finSum_1]
        change dotProd _ lam _ = 0 at hW; rw [hvec, dotProd_smul_right, hlam1, mul_one] at hW; rw [hvec, hW]; funext p; exact zero_mul _
      · rintro y ⟨_, hy⟩ _; rw [hy]; funext p; rfl
      · intro x
        let c0 : K := dotProd n0 lam x
        refine ⟨fun p => c0 * v p, fun p => x p - c0 * v p,
          ⟨fun _ => c0, by funext p; rw [finSum_1]⟩,
          by change dotProd _ lam _ = 0; rw [dotProd_sub_right, dotProd_smul_right, hlam1, mul_one, sub_self],
          by funext p; exact (add_sub_cancel_left_aux (x p) (c0 * v p)).symm⟩
      · intro y; refine ⟨fun _ => 0, y, ⟨fun a => Fin.elim0 a, rfl⟩, trivial, by funext p; exact (zero_add _).symm⟩
  · -- n0 = 0, so 0 < n1
    have hn1 : 0 < n1 := by
      have h := hM.1; dsimp only [Rep.totalDim, List.length_cons, List.length_nil, finSum] at h
      change 0 < 0 + n0 + n1 at h; omega
    by_cases hX1_nz : ∃ w : Fin n1 → K, matVec X1 w ≠ (fun _ => 0)
    · -- Peel repA2_3 = (0, J2)
      rcases hX1_nz with ⟨w, hw⟩
      let Sw : Subspace K n1 := {
        mem := fun y => ∃ c : K, y = fun p => c * w p
        zero_mem := ⟨0, by funext p; exact (zero_mul _).symm⟩
        add_mem := fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by funext p; rw [h1, h2, add_mul]⟩
        smul_mem := fun s _ ⟨c, h⟩ => ⟨s * c, by funext p; rw [h, mul_assoc]⟩
      }
      have hnotSw : ¬ Sw.mem (matVec X1 w) := by
        rintro ⟨c, hc⟩
        have h1 := congrArg (matVec X1) hc
        rw [hX1_vec, matVec_smul] at h1
        have hc0 : c = 0 := by
          apply Classical.byContradiction; intro hcne
          apply hw; funext p
          have hp := (congrFun h1 p).symm
          calc matVec X1 w p = 1 * matVec X1 w p := (one_mul _).symm
            _ = (c⁻¹ * c) * matVec X1 w p := by rw [field_inv_mul_cancel hcne]
            _ = c⁻¹ * (c * matVec X1 w p) := mul_assoc _ _ _
            _ = c⁻¹ * 0 := by rw [hp]
            _ = 0 := mul_zero _
        apply hw; rw [hc]; funext p; rw [hc0, zero_mul]
      rcases exists_functional_sep n1 Sw (matVec X1 w) hnotSw with ⟨lam, hlam1, hlamS⟩
      have hlam_w : dotProd n1 lam w = 0 := hlamS w ⟨1, by funext p; exact (one_mul _).symm⟩
      let u1 : Fin 2 → Fin n1 → K := fun a => if a.val = 0 then w else matVec X1 w
      let W1 : Subspace K n1 := {
        mem := fun y => dotProd n1 lam y = 0 ∧ dotProd n1 lam (matVec X1 y) = 0
        zero_mem := ⟨dotProd_zero_right n1 lam, by rw [matVec_apply_zero, dotProd_zero_right]⟩
        add_mem := fun _ _ h1 h2 =>
          ⟨by rw [dotProd_add_right, h1.1, h2.1, add_zero],
           by rw [matVec_add, dotProd_add_right, h1.2, h2.2, add_zero]⟩
        smul_mem := fun s _ h =>
          ⟨by rw [dotProd_smul_right, h.1, mul_zero],
           by rw [matVec_smul, dotProd_smul_right, h.2, mul_zero]⟩
      }
      refine ⟨repA2_3 K, by simp [repA2_list], ?_⟩
      apply rep21_iso_of_split M (repA2_3 K) rfl hM (by omega)
        (fun a => Fin.elim0 a) u1 T0 W1
      · intro _ _ a; exact Fin.elim0 a
      · intro coef hc
        have h0 : dotProd n1 lam (matVec X1 (fun p => finSum 2 (fun a => coef a * u1 a p))) = 0 := by
          rw [hc, matVec_apply_zero, dotProd_zero_right]
        have h1 : dotProd n1 lam (fun p => finSum 2 (fun a => coef a * u1 a p)) = 0 := by rw [hc, dotProd_zero_right]
        have hvec : (fun p => finSum 2 (fun a => coef a * u1 a p)) =
            fun p => coef ⟨0, by omega⟩ * w p + coef ⟨1, by omega⟩ * matVec X1 w p := by
          funext p; rw [finSum_2]; dsimp only [u1]; simp
        rw [hvec, matVec_add, matVec_smul, matVec_smul, hX1_vec,
            dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
        rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_w, hlam1, mul_zero, zero_add, mul_one] at h1
        exact fin2_cases h0 h1
      · intro a; exact Fin.elim0 a
      · refine fin2_cases ?_ ?_
        · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp
        · funext p; rw [finSum_2]; rw [hX1_eq]; dsimp only [u1, jordanMat]; simp [hX1_vec]
      · intro a; exact Fin.elim0 a
      · intro _ _; trivial
      · intro y hy; dsimp only [W1] at hy ⊢; rw [hX1_eq]; exact ⟨hy.2, by rw [hX1_vec, dotProd_zero_right]⟩
      · intro x _; rw [hF_eq, hF0]; exact W1.zero_mem
      · rintro x ⟨_, hx⟩ _; rw [hx]; funext p; rfl
      · rintro y ⟨coef, hy⟩ hW
        have hvec : y = fun p => coef ⟨0, by omega⟩ * w p + coef ⟨1, by omega⟩ * matVec X1 w p := by
          rw [hy]; funext p; rw [finSum_2]; dsimp only [u1]; simp
        have h0 := hW.2; have h1 := hW.1
        rw [hvec, matVec_add, matVec_smul, matVec_smul, hX1_vec,
            dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam1, dotProd_zero_right, mul_one, mul_zero, add_zero] at h0
        rw [hvec, dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_w, hlam1, mul_zero, zero_add, mul_one] at h1
        rw [hvec, h0, h1]; funext p; rw [zero_mul, zero_mul, add_zero]
      · intro x; refine ⟨fun _ => 0, x, ⟨fun a => Fin.elim0 a, rfl⟩, trivial, by funext p; exact (zero_add _).symm⟩
      · intro y
        let c0 : K := dotProd n1 lam (matVec X1 y)
        let c1 : K := dotProd n1 lam y
        let v1 : Fin n1 → K := fun p => c0 * w p + c1 * matVec X1 w p
        refine ⟨v1, fun p => y p - v1 p,
          ⟨fun a => if a.val = 0 then c0 else c1, by funext p; rw [finSum_2]; dsimp only [u1, v1]; simp⟩,
          ?_, by funext p; exact (add_sub_cancel_left_aux (y p) (v1 p)).symm⟩
        refine ⟨?_, ?_⟩
        · rw [dotProd_sub_right]; dsimp only [v1]
          rw [dotProd_add_right, dotProd_smul_right, dotProd_smul_right, hlam_w, hlam1, mul_zero, zero_add, mul_one, sub_self]
        · have hsub : (fun p => y p - v1 p) = fun p => y p + (-1 : K) * v1 p := by funext p; rw [sub_eq_add_neg, neg_one_mul]
          rw [hsub, matVec_add, matVec_smul]; simp only [neg_one_mul]; rw [dotProd_add_right]
          have hneg : dotProd n1 lam (fun p => -(matVec X1 v1 p)) = -dotProd n1 lam (matVec X1 v1) := by
            have : (fun p => -(matVec X1 v1 p)) = fun p => (-1 : K) * matVec X1 v1 p := by funext p; rw [neg_one_mul]
            rw [this, dotProd_smul_right, neg_one_mul]
          rw [hneg]
          have hXv1 : matVec X1 v1 = fun p => c0 * matVec X1 w p := by
            dsimp only [v1]; rw [matVec_add, matVec_smul, matVec_smul, hX1_vec]; funext p; dsimp only; rw [mul_zero, add_zero]
          rw [hXv1, dotProd_smul_right, hlam1, mul_one]
          exact add_neg_cancel c0
    · -- Peel repA2_1 = (0, J1)
      have hX1_all : ∀ y : Fin n1 → K, matVec X1 y = fun _ => 0 := fun y => by
        apply Classical.byContradiction; intro h; exact hX1_nz ⟨y, h⟩
      let w : Fin n1 → K := stdBasis n1 ⟨0, hn1⟩
      have hw_ne : w ≠ fun _ => 0 := by
        intro h; have h1 := congrFun h ⟨0, hn1⟩; dsimp only [w, stdBasis] at h1; rw [if_pos rfl] at h1; exact field_one_ne_zero h1
      rcases exists_functional_sep n1 Z1 w hw_ne with ⟨lam, hlam1, _⟩
      let u1 : Fin 1 → Fin n1 → K := fun _ => w
      let W1 : Subspace K n1 := {
        mem := fun y => dotProd n1 lam y = 0
        zero_mem := dotProd_zero_right n1 lam
        add_mem := fun _ _ h1 h2 => by rw [dotProd_add_right, h1, h2, add_zero]
        smul_mem := fun s _ h => by rw [dotProd_smul_right, h, mul_zero]
      }
      refine ⟨repA2_1 K, by simp [repA2_list], ?_⟩
      apply rep21_iso_of_split M (repA2_1 K) rfl hM (by omega)
        (fun a => Fin.elim0 a) u1 T0 W1
      · intro _ _ a; exact Fin.elim0 a
      · intro coef hc a
        have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega); rw [ha]
        have h1 : dotProd n1 lam (fun p => finSum 1 (fun b => coef b * u1 b p)) = 0 := by rw [hc, dotProd_zero_right]
        have hvec : (fun p => finSum 1 (fun b => coef b * u1 b p)) = fun p => coef ⟨0, by omega⟩ * w p := by funext p; rw [finSum_1]
        rw [hvec, dotProd_smul_right, hlam1, mul_one] at h1; exact h1
      · intro a; exact Fin.elim0 a
      · intro _; funext p; rw [finSum_1]; rw [hX1_eq]; dsimp only [u1, matZero]; simp [hX1_all]
      · intro a; exact Fin.elim0 a
      · intro _ _; trivial
      · intro y _; dsimp only [W1]; rw [hX1_eq, hX1_all, dotProd_zero_right]
      · intro x _; rw [hF_eq, hF0]; exact W1.zero_mem
      · rintro x ⟨_, hx⟩ _; rw [hx]; funext p; rfl
      · rintro y ⟨coef, hy⟩ hW
        have hvec : y = fun p => coef ⟨0, by omega⟩ * w p := by rw [hy]; funext p; rw [finSum_1]
        change dotProd _ lam _ = 0 at hW; rw [hvec, dotProd_smul_right, hlam1, mul_one] at hW; rw [hvec, hW]; funext p; exact zero_mul _
      · intro x; refine ⟨fun _ => 0, x, ⟨fun a => Fin.elim0 a, rfl⟩, trivial, by funext p; exact (zero_add _).symm⟩
      · intro y
        let c0 : K := dotProd n1 lam y
        refine ⟨fun p => c0 * w p, fun p => y p - c0 * w p,
          ⟨fun _ => c0, by funext p; rw [finSum_1]⟩,
          by change dotProd _ lam _ = 0; rw [dotProd_sub_right, dotProd_smul_right, hlam1, mul_one, sub_self],
          by funext p; exact (add_sub_cancel_left_aux (y p) (c0 * w p)).symm⟩

private lemma part4_c21_r2 (K : Type) [Field K] :
    IsRepFinite K [2, 1] 2 ∧
    ∃ L : List (Rep K [2, 1] 2),
      L.length = 9 ∧
      (∀ M ∈ L, IsIndecomposable M) ∧
      (∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a ≠ b → ¬ Nonempty (RepIso (L[a]'ha) (L[b]'hb))) ∧
      (∀ M : Rep K [2, 1] 2, IsIndecomposable M → ∃ N ∈ L, Nonempty (RepIso M N)) := by
  refine ⟨⟨repA2_list K, fun M hM => repA2_indec_classify K M hM⟩, repA2_list K, rfl, ?_, ?_, ?_⟩
  · intro M hM
    simp only [repA2_list, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact repA2_0_indec K
    · exact repA2_1_indec K
    · exact repA2_2_indec K
    · exact repA2_3_indec K
    · exact repA2_4_indec K
    · exact repA2_5_indec K
    · exact repA2_6_indec K
    · exact repA2_7_indec K
    · exact repA2_8_indec K
  · intro a b ha hb hab ⟨φ⟩
    have hdim0 := repIso_dim_eq φ ⟨0, by decide⟩
    have hdim1 := repIso_dim_eq φ ⟨1, by decide⟩
    dsimp only [repA2_list, List.length_cons, List.length_nil] at ha hb
    -- Case split on a, b ∈ {0..8}
    match a, b with
    | 7, 8 => exact repA2_not_iso_7_8 K ⟨φ⟩
    | 8, 7 => exact repA2_not_iso_7_8 K ⟨repIsoSymm φ⟩
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 => exact hab rfl
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8
    | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6
    | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 =>
      simp [repA2_list, repA2_0, repA2_1, repA2_2, repA2_3, repA2_4, repA2_5, repA2_6, repA2_7, repA2_8,
        mkRep21] at hdim0 hdim1
    | a + 9, _ => omega
    | _, b + 9 => omega
  · exact fun M hM => repA2_indec_classify K M hM


-- ============================================================================
-- Section 7: Part 5 — Sharp Representation-Infiniteness (3x3 Grid & 5x2 Ladder)
-- ============================================================================

private lemma fin_pigeonhole : ∀ (n : ℕ) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro f; exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ n ih =>
    intro f
    by_cases hlast : ∃ i : Fin (n + 1), f ⟨i.val, by omega⟩ = f ⟨n + 1, by omega⟩
    · rcases hlast with ⟨i, hi⟩
      exact ⟨⟨i.val, by omega⟩, ⟨n + 1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, hi⟩
    · -- Map every i : Fin (n + 1) into Fin n by skipping f (n + 1)
      let c : Fin (n + 1) := f ⟨n + 1, by omega⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hy : y.val < c.val then ⟨y.val, by have := c.isLt; omega⟩
        else ⟨y.val - 1, by
          have hne : y ≠ c := fun heq => hlast ⟨i, heq⟩
          have hvne : y.val ≠ c.val := fun hv => hne (Fin.ext hv)
          have := y.isLt; omega⟩
      rcases ih g with ⟨i, j, hij, hge⟩
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, fun h => hij (Fin.ext (by injection h)), ?_⟩
      have hne_i : f ⟨i.val, by omega⟩ ≠ c := fun heq => hlast ⟨i, heq⟩
      have hne_j : f ⟨j.val, by omega⟩ ≠ c := fun heq => hlast ⟨j, heq⟩
      have hval := congrArg Fin.val hge
      dsimp only [g] at hval
      by_cases hi : (f ⟨i.val, by omega⟩).val < c.val <;> by_cases hj : (f ⟨j.val, by omega⟩).val < c.val
      · rw [dif_pos hi, dif_pos hj] at hval; exact Fin.ext hval
      · rw [dif_pos hi, dif_neg hj] at hval
        have : (f ⟨j.val, by omega⟩).val ≠ c.val := fun hv => hne_j (Fin.ext hv)
        dsimp only at hval; omega
      · rw [dif_neg hi, dif_pos hj] at hval
        have : (f ⟨i.val, by omega⟩).val ≠ c.val := fun hv => hne_i (Fin.ext hv)
        dsimp only at hval; omega
      · rw [dif_neg hi, dif_neg hj] at hval
        have h1 : (f ⟨i.val, by omega⟩).val ≠ c.val := fun hv => hne_i (Fin.ext hv)
        have h2 : (f ⟨j.val, by omega⟩).val ≠ c.val := fun hv => hne_j (Fin.ext hv)
        dsimp only at hval; exact Fin.ext (by omega)

private lemma not_repFinite_of_family {K : Type} [Field K] {c : List ℕ} {r : ℕ}
    (enum : ℕ → K) (henum : ∀ m n : ℕ, enum m = enum n → m = n)
    (fam : K → Rep K c r)
    (hindec : ∀ l : K, IsIndecomposable (fam l))
    (hnoniso : ∀ l₁ l₂ : K, l₁ ≠ l₂ → ¬ Nonempty (RepIso (fam l₁) (fam l₂))) :
    ¬ IsRepFinite K c r := by
  rintro ⟨L, hL⟩
  have hmem : ∀ m : Fin (L.length + 1), ∃ k : Fin L.length, Nonempty (RepIso (fam (enum m.val)) (L[k.val]'k.isLt)) := by
    intro m
    rcases hL (fam (enum m.val)) (hindec (enum m.val)) with ⟨N, hN, hiso⟩
    rcases List.getElem_of_mem hN with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, hiso⟩
  let idx : Fin (L.length + 1) → Fin L.length := fun m => Classical.choose (hmem m)
  have hidx : ∀ m, Nonempty (RepIso (fam (enum m.val)) (L[(idx m).val]'(idx m).isLt)) :=
    fun m => Classical.choose_spec (hmem m)
  rcases fin_pigeonhole L.length idx with ⟨i, j, hij, heq⟩
  rcases hidx i with ⟨φi⟩
  rcases hidx j with ⟨φj⟩
  have hL_eq : L[(idx i).val]'(idx i).isLt = L[(idx j).val]'(idx j).isLt := by rw [heq]
  have hiso : RepIso (fam (enum i.val)) (fam (enum j.val)) :=
    repIsoTrans φi (repIsoTrans (hL_eq ▸ repIsoRefl _) (repIsoSymm φj))
  have hne : enum i.val ≠ enum j.val := fun h => hij (Fin.ext (henum i.val j.val h))
  exact hnoniso (enum i.val) (enum j.val) hne ⟨hiso⟩

-- ---------- 7A: 3x3 Grid Family for C([3, 2, 1], 3) ----------

private def gridDim (i : Fin 3) : ℕ :=
  if i.val = 0 then 2 else if i.val = 1 then 4 else 2

private def gridX0 (K : Type) [Field K] : Fin 2 → Fin 2 → K :=
  fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0

private def gridX1 (K : Type) [Field K] : Fin 4 → Fin 4 → K :=
  fun i j =>
    if i.val = 1 ∧ j.val = 0 then 1
    else if i.val = 3 ∧ j.val = 1 then 1
    else if i.val = 3 ∧ j.val = 2 then -1
    else 0

private def gridF0 (K : Type) [Field K] : Fin 4 → Fin 2 → K :=
  fun i j =>
    if i.val = 2 ∧ j.val = 0 then 1
    else if i.val = 3 ∧ j.val = 1 then -1
    else 0

private def gridF1 {K : Type} [Field K] (lam : K) : Fin 2 → Fin 4 → K :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 2 then lam
    else 0

private lemma gridX0_cube (K : Type) [Field K] :
    matPow (gridX0 K) 3 = matZero 2 2 := by
  have hsq : matMul (gridX0 K) (gridX0 K) = matZero 2 2 := by
    funext a b; dsimp only [matMul, gridX0, matZero]; rw [finSum_2]
    revert a b; refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;> simp
  dsimp only [matPow]; rw [matMul_id_right, hsq, matMul_zero_right]

private lemma gridX1_cube (K : Type) [Field K] :
    matPow (gridX1 K) 3 = matZero 4 4 := by
  have hsq : matMul (gridX1 K) (gridX1 K) = fun i j => if i.val = 3 ∧ j.val = 0 then (1 : K) else 0 := by
    funext a b; dsimp only [matMul, gridX1]; rw [finSum_4]
    revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  dsimp only [matPow]; rw [matMul_id_right, hsq]
  funext a b; dsimp only [matMul, gridX1, matZero]; rw [finSum_4]
  revert a b
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

private lemma grid_comm0 (K : Type) [Field K] :
    matMul (gridX1 K) (gridF0 K) = matMul (gridF0 K) (gridX0 K) := by
  funext a b; dsimp only [matMul, gridX1, gridF0, gridX0]; rw [finSum_4, finSum_2]
  revert a b
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin2_cases ?_ ?_ <;> simp

private lemma grid_comm1 {K : Type} [Field K] (lam : K) :
    matMul (gridX0 K) (gridF1 lam) = matMul (gridF1 lam) (gridX1 K) := by
  funext a b; dsimp only [matMul, gridX0, gridF1, gridX1]; rw [finSum_2, finSum_4]
  revert a b
  refine fin2_cases ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

private def grid3x3 {K : Type} [Field K] (lam : K) : Rep K [3, 2, 1] 3 where
  dim i := gridDim ⟨i.val, by have := i.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega⟩
  opX i :=
    if h0 : i.val = 0 then matCast (by simp [gridDim, h0]) (by simp [gridDim, h0]) (gridX0 K)
    else if h1 : i.val = 1 then matCast (by simp [gridDim, h1]) (by simp [gridDim, h1]) (gridX1 K)
    else matCast (by simp [gridDim, h0, h1]) (by simp [gridDim, h0, h1]) (gridX0 K)
  opF i h :=
    if h0 : i = 0 then matCast (by simp [gridDim, h0]) (by simp [gridDim, h0]) (gridF0 K)
    else matCast (by simp [gridDim,
        show i = 1 by dsimp only [List.length_cons, List.length_nil] at h; omega])
      (by simp [gridDim, show i = 1 by dsimp only [List.length_cons, List.length_nil] at h; omega]) (gridF1 lam)
  nilpX i := by
    by_cases h0 : i.val = 0
    · rw [dif_pos h0, matCast_pow, gridX0_cube, matCast_zero]
    · by_cases h1 : i.val = 1
      · rw [dif_neg h0, dif_pos h1, matCast_pow, gridX1_cube, matCast_zero]
      · rw [dif_neg h0, dif_neg h1, matCast_pow, gridX0_cube, matCast_zero]
  comm i h := by
    dsimp only [List.length_cons, List.length_nil] at h
    by_cases h0 : i = 0
    · subst h0
      have h1 : (⟨0 + 1, h⟩ : Fin ([3, 2, 1] : List ℕ).length).val ≠ 0 := by dsimp only; omega
      have h1' : (⟨0 + 1, h⟩ : Fin ([3, 2, 1] : List ℕ).length).val = 1 := rfl
      have h0' : (⟨0, Nat.lt_of_succ_lt h⟩ : Fin ([3, 2, 1] : List ℕ).length).val = 0 := rfl
      rw [dif_pos rfl, dif_neg h1, dif_pos h1', dif_pos h0', matCast_mul, matCast_mul, grid_comm0]
    · have hi1 : i = 1 := by omega
      subst hi1
      have h2a : (⟨1 + 1, h⟩ : Fin ([3, 2, 1] : List ℕ).length).val ≠ 0 := by dsimp only; omega
      have h2b : (⟨1 + 1, h⟩ : Fin ([3, 2, 1] : List ℕ).length).val ≠ 1 := by dsimp only; omega
      have h1a : (⟨1, Nat.lt_of_succ_lt h⟩ : Fin ([3, 2, 1] : List ℕ).length).val ≠ 0 := by dsimp only; omega
      have h1b : (⟨1, Nat.lt_of_succ_lt h⟩ : Fin ([3, 2, 1] : List ℕ).length).val = 1 := rfl
      rw [dif_neg (by omega), dif_neg h2a, dif_neg h2b, dif_neg h1a, dif_pos h1b, matCast_mul, matCast_mul, grid_comm1]
  kupischRel i hi hEnd := by
    dsimp only [List.length_cons, List.length_nil] at hi hEnd
    by_cases h0 : i = 0
    · subst h0; dsimp only [List.getElem_cons_zero] at hEnd; omega
    · by_cases h1 : i = 1
      · subst h1; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega
      · have h2 : i = 2 := by omega
        subst h2; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega

private lemma grid3x3_hom_struct {K : Type} [Field K] {lam mu : K}
    (φ : RepHom (grid3x3 lam) (grid3x3 mu)) :
    let p0 : Fin 2 → Fin 2 → K := φ.map ⟨0, Nat.zero_lt_succ 2⟩
    let p1 : Fin 4 → Fin 4 → K := φ.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    let p2 : Fin 2 → Fin 2 → K := φ.map ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    let a : K := p0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
    (∀ i j : Fin 2, i.val < j.val → p0 i j = 0) ∧
    (∀ i : Fin 2, p0 i i = a) ∧
    (∀ i j : Fin 4, i.val < j.val → p1 i j = 0) ∧
    (∀ i : Fin 4, p1 i i = a) ∧
    (∀ i j : Fin 2, i.val < j.val → p2 i j = 0) ∧
    (∀ i : Fin 2, p2 i i = a) ∧
    a * lam = mu * a := by
  let p0 : Fin 2 → Fin 2 → K := φ.map ⟨0, Nat.zero_lt_succ 2⟩
  let p1 : Fin 4 → Fin 4 → K := φ.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let p2 : Fin 2 → Fin 2 → K := φ.map ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  let a : K := p0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
  have hX0 : matMul p0 (gridX0 K) = matMul (gridX0 K) p0 := φ.commX ⟨0, Nat.zero_lt_succ 2⟩
  have hX1 : matMul p1 (gridX1 K) = matMul (gridX1 K) p1 := φ.commX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  have hX2 : matMul p2 (gridX0 K) = matMul (gridX0 K) p2 := φ.commX ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  have hF0 : matMul p1 (gridF0 K) = matMul (gridF0 K) p0 := φ.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  have hF1 : matMul p2 (gridF1 lam) = matMul (gridF1 mu) p1 := φ.commF 1 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))
  -- Helper to extract entries cleanly
  have hp0_01 : p0 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hX0 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX0] at h; rw [finSum_2, finSum_2] at h; simpa using h
  have hp0_11 : p0 ⟨1, by decide⟩ ⟨1, by decide⟩ = a := by
    have h := congrFun (congrFun hX0 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX0] at h; rw [finSum_2, finSum_2] at h; simpa [a] using h
  have hp2_01 : p2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hX2 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX0] at h; rw [finSum_2, finSum_2] at h; simpa using h
  have hp2_11 : p2 ⟨1, by decide⟩ ⟨1, by decide⟩ = p2 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    have h := congrFun (congrFun hX2 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX0] at h; rw [finSum_2, finSum_2] at h; simpa using h
  -- From hF0:
  have hp1_02 : p1 ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h; simpa using h
  have hp1_12 : p1 ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h; simpa using h
  have hp1_22 : p1 ⟨2, by decide⟩ ⟨2, by decide⟩ = a := by
    have h := congrFun (congrFun hF0 ⟨2, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h; simpa [a] using h
  have hp1_03 : p1 ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨0, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one] at h
    have h' := congrArg Neg.neg h; rw [neg_neg, neg_zero_aux] at h'; exact h'
  have hp1_13 : p1 ⟨1, by decide⟩ ⟨3, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨1, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one] at h
    have h' := congrArg Neg.neg h; rw [neg_neg, neg_zero_aux] at h'; exact h'
  have hp1_23 : p1 ⟨2, by decide⟩ ⟨3, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨2, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, one_mul] at h
    rw [hp0_01] at h
    have h' := congrArg Neg.neg h; rw [neg_neg, neg_zero_aux] at h'; exact h'
  have hp1_33 : p1 ⟨3, by decide⟩ ⟨3, by decide⟩ = a := by
    have h := congrFun (congrFun hF0 ⟨3, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, gridF0] at h; rw [finSum_4, finSum_2] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, mul_one, one_mul] at h
    have h' := congrArg Neg.neg h; rw [neg_neg, neg_neg] at h'; exact h'.trans hp0_11
  -- From hX1:
  have hp1_01 : p1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hX1 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX1] at h; rw [finSum_4, finSum_4] at h; simpa using h
  have hp1_11_00 : p1 ⟨1, by decide⟩ ⟨1, by decide⟩ = p1 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    have h := congrFun (congrFun hX1 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX1] at h; rw [finSum_4, finSum_4] at h; simpa using h
  have hp1_21 : p1 ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hX1 ⟨2, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridX1] at h; rw [finSum_4, finSum_4] at h; simpa using h
  have hp1_11 : p1 ⟨1, by decide⟩ ⟨1, by decide⟩ = a := by
    have h := congrFun (congrFun hX1 ⟨3, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, gridX1] at h; rw [finSum_4, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_one_mul] at h
    rw [hp1_33, hp1_21, neg_zero_aux, add_zero] at h
    exact h.symm
  have hp1_00 : p1 ⟨0, by decide⟩ ⟨0, by decide⟩ = a := hp1_11_00.symm.trans hp1_11
  -- From hF1:
  have hp2_00 : p2 ⟨0, by decide⟩ ⟨0, by decide⟩ = a := by
    have h := congrFun (congrFun hF1 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, gridF1] at h; rw [finSum_2, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one, one_mul] at h
    exact h.trans hp1_00
  have hp2_11_a : p2 ⟨1, by decide⟩ ⟨1, by decide⟩ = a := hp2_11.trans hp2_00
  have hlam : a * lam = mu * a := by
    have h := congrFun (congrFun hF1 ⟨1, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, gridF1] at h; rw [finSum_2, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
    rw [hp2_11_a, hp1_12, hp1_22, zero_add] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlam⟩
  · intro i j hij
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by decide⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hp0_01
  · exact fin2_cases rfl hp0_11
  · intro i j hij
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; dsimp only at hij
    match iv, jv with
    | 0, 1 => exact hp1_01
    | 0, 2 => exact hp1_02
    | 0, 3 => exact hp1_03
    | 1, 2 => exact hp1_12
    | 1, 3 => exact hp1_13
    | 2, 3 => exact hp1_23
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
    | _ + 4, _ | _, _ + 4 => omega
  · exact fin4_cases hp1_00 hp1_11 hp1_22 hp1_33
  · intro i j hij
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    have hj : j = ⟨1, by decide⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hi, hj]; exact hp2_01
  · exact fin2_cases hp2_00 hp2_11_a

private lemma grid3x3_indec {K : Type} [Field K] (lam : K) :
    IsIndecomposable (grid3x3 lam) := by
  apply isIndecomposable_of_end_idemp (grid3x3 lam)
    (by simp [Rep.totalDim, grid3x3, gridDim, finSum])
  intro e he2
  rcases grid3x3_hom_struct e with ⟨hu0, hd0, hu1, hd1, hu2, hd2, _⟩
  let E0 : Fin 2 → Fin 2 → K := e.map ⟨0, Nat.zero_lt_succ 2⟩
  let E1 : Fin 4 → Fin 4 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let E2 : Fin 2 → Fin 2 → K := e.map ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  let a : K := E0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
  rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E0 a hu0 hd0 (he2 ⟨0, Nat.zero_lt_succ 2⟩) with ⟨ha0, hE0⟩ | ⟨ha1, hE0⟩
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 4) E1 a hu1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) with ⟨_, hE1⟩ | ⟨ha1, _⟩
    · rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E2 a hu2 hd2 (he2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) with ⟨_, hE2⟩ | ⟨ha1, _⟩
      · left; intro i; revert i; exact fin3_cases hE0 hE1 hE2
      · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 4) E1 a hu1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) with ⟨ha0, _⟩ | ⟨_, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · rcases lower_const_diag_idemp_pos (by omega : 0 < 2) E2 a hu2 hd2 (he2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) with ⟨ha0, _⟩ | ⟨_, hE2⟩
      · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
      · right; intro i; revert i; exact fin3_cases hE0 hE1 hE2

private lemma grid3x3_noniso {K : Type} [Field K] {lam mu : K} (hne : lam ≠ mu) :
    ¬ Nonempty (RepIso (grid3x3 lam) (grid3x3 mu)) := by
  rintro ⟨φ⟩
  rcases grid3x3_hom_struct φ.toHom with ⟨hu0, hd0, _, _, _, _, hlam⟩
  let P0 : Fin 2 → Fin 2 → K := φ.toHom.map ⟨0, Nat.zero_lt_succ 2⟩
  let a : K := P0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
  have ha0 : a = 0 := by
    have hdiff : (lam - mu) * a = 0 := by
      rw [sub_mul, mul_comm lam a, hlam, sub_self]
    have hne' : lam - mu ≠ 0 := fun h => hne (sub_eq_zero_aux h)
    calc a = 1 * a := (one_mul a).symm
      _ = ((lam - mu)⁻¹ * (lam - mu)) * a := by rw [field_inv_mul_cancel hne']
      _ = (lam - mu)⁻¹ * ((lam - mu) * a) := mul_assoc _ _ _
      _ = (lam - mu)⁻¹ * 0 := by rw [hdiff]
      _ = 0 := mul_zero _
  have hRI : matMul P0 (φ.invHom.map ⟨0, Nat.zero_lt_succ 2⟩) = matId 2 := φ.right_inv ⟨0, Nat.zero_lt_succ 2⟩
  have h1 := congrFun (congrFun hRI ⟨0, Nat.zero_lt_succ 1⟩) ⟨0, Nat.zero_lt_succ 1⟩
  dsimp only [matMul, matId] at h1
  rw [finSum_2] at h1
  have h00 : P0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩ = 0 := ha0
  have h01 : P0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = 0 := hu0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (by decide)
  rw [h00, h01, zero_mul, zero_mul, add_zero] at h1
  change (0 : K) = 1 at h1
  exact field_zero_ne_one h1

-- ---------- 7B: 5x2 Ladder Family for C([4, 4, 3, 2, 1], 2) ----------

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) :
    ∀ x : Fin 5, P x := by
  intro x
  by_cases hx0 : x.val = 0
  · exact (Fin.ext hx0 : x = ⟨0, by decide⟩) ▸ h0
  · by_cases hx1 : x.val = 1
    · exact (Fin.ext hx1 : x = ⟨1, by decide⟩) ▸ h1
    · by_cases hx2 : x.val = 2
      · exact (Fin.ext hx2 : x = ⟨2, by decide⟩) ▸ h2
      · by_cases hx3 : x.val = 3
        · exact (Fin.ext hx3 : x = ⟨3, by decide⟩) ▸ h3
        · have hx4 : x.val = 4 := by have := x.isLt; omega
          exact (Fin.ext hx4 : x = ⟨4, by decide⟩) ▸ h4

private def ladDim (i : Fin 5) : ℕ :=
  if i.val = 0 then 1
  else if i.val = 1 then 3
  else if i.val = 2 then 4
  else if i.val = 3 then 3
  else 1

private def ladX1 (K : Type) [Field K] : Fin 3 → Fin 3 → K :=
  fun i j => if i.val = 2 ∧ j.val = 0 then 1 else 0

private def ladX2 (K : Type) [Field K] : Fin 4 → Fin 4 → K :=
  fun i j =>
    if i.val = 2 ∧ j.val = 1 then 1
    else if i.val = 3 ∧ j.val = 0 then 1
    else if i.val = 3 ∧ j.val = 1 then 1
    else 0

private def ladX3 {K : Type} [Field K] (lam : K) : Fin 3 → Fin 3 → K :=
  fun i j =>
    if i.val = 2 ∧ j.val = 0 then lam
    else if i.val = 2 ∧ j.val = 1 then 1 + lam
    else 0

private def ladF0 (K : Type) [Field K] : Fin 3 → Fin 1 → K :=
  fun i _ => if i.val = 1 then 1 else 0

private def ladF1 (K : Type) [Field K] : Fin 4 → Fin 3 → K :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 2 ∧ j.val = 1 then 1
    else if i.val = 3 ∧ j.val = 2 then 1
    else 0

private def ladF2 {K : Type} [Field K] (lam : K) : Fin 3 → Fin 4 → K :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then 1
    else if i.val = 2 ∧ j.val = 2 then 1
    else if i.val = 2 ∧ j.val = 3 then lam
    else 0

private def ladF3 (K : Type) [Field K] : Fin 1 → Fin 3 → K :=
  fun _ j => if j.val = 0 then 1 else 0

private lemma ladX1_sq (K : Type) [Field K] : matMul (ladX1 K) (ladX1 K) = matZero 3 3 := by
  funext a b; dsimp only [matMul, ladX1, matZero]; rw [finSum_3]
  revert a b; refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> simp

private lemma ladX2_sq (K : Type) [Field K] : matMul (ladX2 K) (ladX2 K) = matZero 4 4 := by
  funext a b; dsimp only [matMul, ladX2, matZero]; rw [finSum_4]
  revert a b; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

private lemma ladX3_sq {K : Type} [Field K] (lam : K) : matMul (ladX3 lam) (ladX3 lam) = matZero 3 3 := by
  funext a b; dsimp only [matMul, ladX3, matZero]; rw [finSum_3]
  revert a b; refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> simp

private lemma lad_comm0 (K : Type) [Field K] : matMul (ladX1 K) (ladF0 K) = matMul (ladF0 K) (matZero 1 1) := by
  rw [matMul_zero_right]
  funext a b; dsimp only [matMul, ladX1, ladF0, matZero]; rw [finSum_3]
  revert a; refine fin3_cases ?_ ?_ ?_ <;> simp

private lemma lad_comm1 (K : Type) [Field K] : matMul (ladX2 K) (ladF1 K) = matMul (ladF1 K) (ladX1 K) := by
  funext a b; dsimp only [matMul, ladX2, ladF1, ladX1]; rw [finSum_4, finSum_3]
  revert a b; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> simp

private lemma lad_comm2 {K : Type} [Field K] (lam : K) : matMul (ladX3 lam) (ladF2 lam) = matMul (ladF2 lam) (ladX2 K) := by
  funext a b; dsimp only [matMul, ladX3, ladF2, ladX2]; rw [finSum_3, finSum_4]
  revert a b; refine fin3_cases ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

private lemma lad_comm3 {K : Type} [Field K] (lam : K) : matMul (matZero 1 1) (ladF3 K) = matMul (ladF3 K) (ladX3 lam) := by
  rw [matMul_zero_left]
  funext a b; dsimp only [matMul, ladF3, ladX3, matZero]; rw [finSum_3]
  revert b; refine fin3_cases ?_ ?_ ?_ <;> simp

private lemma lad_F3_F2_F1_F0 {K : Type} [Field K] (lam : K) :
    matMul (ladF3 K) (matMul (ladF2 lam) (matMul (ladF1 K) (ladF0 K))) = matZero 1 1 := by
  have h1 : matMul (ladF1 K) (ladF0 K) = fun i _ => if i.val = 2 then (1 : K) else 0 := by
    funext a b; dsimp only [matMul, ladF1, ladF0]; rw [finSum_3]
    revert a; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  rw [h1]
  have h2 : matMul (ladF2 lam) (fun i _ => if i.val = 2 then (1 : K) else 0) = fun i (_ : Fin 1) => if i.val = 2 then (1 : K) else 0 := by
    funext a b; dsimp only [matMul, ladF2]; rw [finSum_4]
    revert a; refine fin3_cases ?_ ?_ ?_ <;> simp
  rw [h2]
  funext a b; dsimp only [matMul, ladF3, matZero]; rw [finSum_3]; simp

private def ladder5x2 {K : Type} [Field K] (lam : K) : Rep K [4, 4, 3, 2, 1] 2 where
  dim i := ladDim ⟨i.val, by have := i.isLt; dsimp only [List.length_cons, List.length_nil] at this; omega⟩
  opX i :=
    if h0 : i.val = 0 then matCast (by simp [ladDim, h0]) (by simp [ladDim, h0]) (matZero 1 1)
    else if h1 : i.val = 1 then matCast (by simp [ladDim, h1]) (by simp [ladDim, h1]) (ladX1 K)
    else if h2 : i.val = 2 then matCast (by simp [ladDim, h2]) (by simp [ladDim, h2]) (ladX2 K)
    else if h3 : i.val = 3 then matCast (by simp [ladDim, h3]) (by simp [ladDim, h3]) (ladX3 lam)
    else matCast (by simp [ladDim, h0, h1, h2, h3]) (by simp [ladDim, h0, h1, h2, h3]) (matZero 1 1)
  opF i h :=
    if h0 : i = 0 then matCast (by simp [ladDim, h0]) (by simp [ladDim, h0]) (ladF0 K)
    else if h1 : i = 1 then matCast (by simp [ladDim, h1]) (by simp [ladDim, h1]) (ladF1 K)
    else if h2 : i = 2 then matCast (by simp [ladDim, h2]) (by simp [ladDim, h2]) (ladF2 lam)
    else
      have h3 : i = 3 := by dsimp only [List.length_cons, List.length_nil] at h; omega
      matCast (by simp [ladDim, h3]) (by simp [ladDim, h3]) (ladF3 K)
  nilpX i := by
    dsimp only [matPow]; rw [matMul_id_right]
    by_cases h0 : i.val = 0
    · rw [dif_pos h0, matCast_mul, matMul_zero_left, matCast_zero]
    · by_cases h1 : i.val = 1
      · rw [dif_neg h0, dif_pos h1, matCast_mul, ladX1_sq, matCast_zero]
      · by_cases h2 : i.val = 2
        · rw [dif_neg h0, dif_neg h1, dif_pos h2, matCast_mul, ladX2_sq, matCast_zero]
        · by_cases h3 : i.val = 3
          · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3, matCast_mul, ladX3_sq, matCast_zero]
          · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, matCast_mul, matMul_zero_left, matCast_zero]
  comm i h := by
    dsimp only [List.length_cons, List.length_nil] at h
    by_cases h0 : i = 0
    · subst h0
      rw [dif_pos rfl,
          dif_pos (by change 0 = 0; rfl),
          dif_neg (by change 0 + 1 ≠ 0; omega), dif_pos (by change 0 + 1 = 1; rfl),
          matCast_mul, matCast_mul, lad_comm0]
    · by_cases h1 : i = 1
      · subst h1
        rw [dif_neg (by omega), dif_pos rfl,
            dif_neg (by change 1 ≠ 0; omega), dif_pos (by change 1 = 1; rfl),
            dif_neg (by change 1 + 1 ≠ 0; omega), dif_neg (by change 1 + 1 ≠ 1; omega), dif_pos (by change 1 + 1 = 2; rfl),
            matCast_mul, matCast_mul, lad_comm1]
      · by_cases h2 : i = 2
        · subst h2
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl,
              dif_neg (by change 2 ≠ 0; omega), dif_neg (by change 2 ≠ 1; omega), dif_pos (by change 2 = 2; rfl),
              dif_neg (by change 2 + 1 ≠ 0; omega), dif_neg (by change 2 + 1 ≠ 1; omega), dif_neg (by change 2 + 1 ≠ 2; omega), dif_pos (by change 2 + 1 = 3; rfl),
              matCast_mul, matCast_mul, lad_comm2]
        · have h3 : i = 3 := by omega
          subst h3
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by change 3 ≠ 0; omega), dif_neg (by change 3 ≠ 1; omega), dif_neg (by change 3 ≠ 2; omega), dif_pos (by change 3 = 3; rfl),
              dif_neg (by change 3 + 1 ≠ 0; omega), dif_neg (by change 3 + 1 ≠ 1; omega), dif_neg (by change 3 + 1 ≠ 2; omega), dif_neg (by change 3 + 1 ≠ 3; omega),
              matCast_mul, matCast_mul, lad_comm3]
  kupischRel i hi hEnd := by
    dsimp only [List.length_cons, List.length_nil] at hi hEnd
    by_cases h0 : i = 0
    · subst h0
      have hc0 : ([4, 4, 3, 2, 1] : List ℕ)[0]'hi = 4 := rfl
      have hcast : ∀ {d : Fin ([4, 4, 3, 2, 1] : List ℕ).length → ℕ}
          (f : (j : ℕ) → (hj : j + 1 < ([4, 4, 3, 2, 1] : List ℕ).length) →
            Fin (d ⟨j + 1, hj⟩) → Fin (d ⟨j, Nat.lt_of_succ_lt hj⟩) → K)
          (l₁ l₂ : ℕ)
          (h1 : 0 + l₁ < ([4, 4, 3, 2, 1] : List ℕ).length)
          (h2 : 0 + l₂ < ([4, 4, 3, 2, 1] : List ℕ).length) (hl : l₁ = l₂),
          pathComp f 0 l₁ h1 = matZero _ _ ↔ pathComp f 0 l₂ h2 = matZero _ _ := by
        intro _ _ l₁ l₂ h1 h2 hl; subst hl; rfl
      rw [hcast _ _ 4 hEnd (by decide) hc0]
      dsimp only [pathComp]
      rw [matMul_id_right]
      rw [dif_neg (show (3 : ℕ) ≠ 0 by omega), dif_neg (show (3 : ℕ) ≠ 1 by omega),
        dif_neg (show (3 : ℕ) ≠ 2 by omega), dif_neg (show (2 : ℕ) ≠ 0 by omega),
        dif_neg (show (2 : ℕ) ≠ 1 by omega), dif_pos (show (2 : ℕ) = 2 by rfl),
        dif_neg (show (1 : ℕ) ≠ 0 by omega), dif_pos (show (1 : ℕ) = 1 by rfl),
        dif_pos (show (0 : ℕ) = 0 by rfl)]
      rw [matCast_mul, matCast_mul, matCast_mul, lad_F3_F2_F1_F0, matCast_zero]
    · by_cases h1 : i = 1
      · subst h1; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega
      · by_cases h2 : i = 2
        · subst h2; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega
        · by_cases h3 : i = 3
          · subst h3; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega
          · have h4 : i = 4 := by omega
            subst h4; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEnd; omega

private lemma ladder5x2_hom_struct {K : Type} [Field K] {lam mu : K}
    (φ : RepHom (ladder5x2 lam) (ladder5x2 mu)) :
    let p0 : Fin 1 → Fin 1 → K := φ.map ⟨0, Nat.zero_lt_succ 4⟩
    let p1 : Fin 3 → Fin 3 → K := φ.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
    let p2 : Fin 4 → Fin 4 → K := φ.map ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
    let p3 : Fin 3 → Fin 3 → K := φ.map ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩
    let p4 : Fin 1 → Fin 1 → K := φ.map ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩
    let a : K := p0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
    (∀ i j : Fin 1, i.val < j.val → p0 i j = 0) ∧
    (∀ i : Fin 1, p0 i i = a) ∧
    (∀ i j : Fin 3, i.val < j.val → p1 i j = 0) ∧
    (∀ i : Fin 3, p1 i i = a) ∧
    (∀ i j : Fin 4, i.val < j.val → p2 i j = 0) ∧
    (∀ i : Fin 4, p2 i i = a) ∧
    (∀ i j : Fin 3, i.val < j.val → p3 i j = 0) ∧
    (∀ i : Fin 3, p3 i i = a) ∧
    (∀ i j : Fin 1, i.val < j.val → p4 i j = 0) ∧
    (∀ i : Fin 1, p4 i i = a) ∧
    a * lam = mu * a := by
  let p0 : Fin 1 → Fin 1 → K := φ.map ⟨0, Nat.zero_lt_succ 4⟩
  let p1 : Fin 3 → Fin 3 → K := φ.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
  let p2 : Fin 4 → Fin 4 → K := φ.map ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
  let p3 : Fin 3 → Fin 3 → K := φ.map ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩
  let p4 : Fin 1 → Fin 1 → K := φ.map ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩
  let a : K := p0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
  have hX1 : matMul p1 (ladX1 K) = matMul (ladX1 K) p1 := φ.commX ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
  have hX2 : matMul p2 (ladX2 K) = matMul (ladX2 K) p2 := φ.commX ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
  have hF0 : matMul p1 (ladF0 K) = matMul (ladF0 K) p0 := φ.commF 0 (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
  have hF1 : matMul p2 (ladF1 K) = matMul (ladF1 K) p1 := φ.commF 1 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))
  have hF2 : matMul p3 (ladF2 lam) = matMul (ladF2 mu) p2 := φ.commF 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
  have hF3 : matMul p4 (ladF3 K) = matMul (ladF3 K) p3 := φ.commF 3 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))))
  -- From hF0:
  have hp1_01 : p1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladF0] at h; rw [finSum_3, finSum_1] at h; simpa using h
  have hp1_11 : p1 ⟨1, by decide⟩ ⟨1, by decide⟩ = a := by
    have h := congrFun (congrFun hF0 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladF0] at h; rw [finSum_3, finSum_1] at h; simpa [a] using h
  have hp1_21 : p1 ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF0 ⟨2, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladF0] at h; rw [finSum_3, finSum_1] at h; simpa using h
  -- From hX1:
  have hp1_02 : p1 ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hX1 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladX1] at h; rw [finSum_3, finSum_3] at h; simpa using h
  have hp1_12 : p1 ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hX1 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladX1] at h; rw [finSum_3, finSum_3] at h; simpa using h
  have hp1_22_00 : p1 ⟨2, by decide⟩ ⟨2, by decide⟩ = p1 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    have h := congrFun (congrFun hX1 ⟨2, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladX1] at h; rw [finSum_3, finSum_3] at h; simpa using h
  -- From hF1:
  have hp2_00_1 : p2 ⟨0, by decide⟩ ⟨0, by decide⟩ = p1 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    have h := congrFun (congrFun hF1 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h; simpa using h
  have hp2_02 : p2 ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF1 ⟨0, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h
    have h' : p2 ⟨0, by decide⟩ ⟨2, by decide⟩ = p1 ⟨0, by decide⟩ ⟨1, by decide⟩ := by simpa using h
    exact h'.trans hp1_01
  have hp2_12 : p2 ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF1 ⟨1, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h; simpa using h
  have hp2_22 : p2 ⟨2, by decide⟩ ⟨2, by decide⟩ = a := by
    have h := congrFun (congrFun hF1 ⟨2, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h
    have h' : p2 ⟨2, by decide⟩ ⟨2, by decide⟩ = p1 ⟨1, by decide⟩ ⟨1, by decide⟩ := by simpa using h
    exact h'.trans hp1_11
  have hp2_32 : p2 ⟨3, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF1 ⟨3, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h
    have h' : p2 ⟨3, by decide⟩ ⟨2, by decide⟩ = p1 ⟨2, by decide⟩ ⟨1, by decide⟩ := by simpa using h
    exact h'.trans hp1_21
  have hp2_03 : p2 ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF1 ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h
    have h' : p2 ⟨0, by decide⟩ ⟨3, by decide⟩ = p1 ⟨0, by decide⟩ ⟨2, by decide⟩ := by simpa using h
    exact h'.trans hp1_02
  have hp2_13 : p2 ⟨1, by decide⟩ ⟨3, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF1 ⟨1, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h; simpa using h
  have hp2_23 : p2 ⟨2, by decide⟩ ⟨3, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF1 ⟨2, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h
    have h' : p2 ⟨2, by decide⟩ ⟨3, by decide⟩ = p1 ⟨1, by decide⟩ ⟨2, by decide⟩ := by simpa using h
    exact h'.trans hp1_12
  have hp2_33_1 : p2 ⟨3, by decide⟩ ⟨3, by decide⟩ = p1 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    have h := congrFun (congrFun hF1 ⟨3, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF1] at h; rw [finSum_4, finSum_3] at h
    have h' : p2 ⟨3, by decide⟩ ⟨3, by decide⟩ = p1 ⟨2, by decide⟩ ⟨2, by decide⟩ := by simpa using h
    exact h'.trans hp1_22_00
  -- From hX2:
  have hp2_11 : p2 ⟨1, by decide⟩ ⟨1, by decide⟩ = a := by
    have h := congrFun (congrFun hX2 ⟨2, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladX2] at h; rw [finSum_4, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    rw [hp2_22, hp2_23, add_zero] at h; exact h.symm
  have hp2_01_rel : p1 ⟨0, by decide⟩ ⟨0, by decide⟩ = p2 ⟨0, by decide⟩ ⟨1, by decide⟩ + a := by
    have h := congrFun (congrFun hX2 ⟨3, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladX2] at h; rw [finSum_4, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    rw [hp2_32, hp2_33_1, hp2_11, zero_add] at h; exact h
  -- From hF3:
  have hp3_01 : p3 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF3 ⟨0, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF3] at h; rw [finSum_1, finSum_3] at h; simpa using h.symm
  have hp4_00_3 : p4 ⟨0, by decide⟩ ⟨0, by decide⟩ = p3 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    have h := congrFun (congrFun hF3 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladF3] at h; rw [finSum_1, finSum_3] at h; simpa using h
  -- From hF2:
  have hp2_01 : p2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF2 ⟨0, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    rw [hp3_01] at h; exact h.symm
  have hp1_00 : p1 ⟨0, by decide⟩ ⟨0, by decide⟩ = a := by
    rw [hp2_01_rel, hp2_01, zero_add]
  have hp1_22 : p1 ⟨2, by decide⟩ ⟨2, by decide⟩ = a := hp1_22_00.trans hp1_00
  have hp2_00 : p2 ⟨0, by decide⟩ ⟨0, by decide⟩ = a := hp2_00_1.trans hp1_00
  have hp2_33 : p2 ⟨3, by decide⟩ ⟨3, by decide⟩ = a := hp2_33_1.trans hp1_00
  have hp3_00 : p3 ⟨0, by decide⟩ ⟨0, by decide⟩ = a := by
    have h := congrFun (congrFun hF2 ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one, one_mul] at h
    exact h.trans hp2_00
  have hp3_02 : p3 ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF2 ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    exact h.trans hp2_02
  have hp3_11 : p3 ⟨1, by decide⟩ ⟨1, by decide⟩ = a := by
    have h := congrFun (congrFun hF2 ⟨1, by decide⟩) ⟨1, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    exact h.trans hp2_11
  have hp3_12 : p3 ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
    have h := congrFun (congrFun hF2 ⟨1, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    exact h.trans hp2_12
  have hp3_22 : p3 ⟨2, by decide⟩ ⟨2, by decide⟩ = a := by
    have h := congrFun (congrFun hF2 ⟨2, by decide⟩) ⟨2, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
    rw [hp2_22, hp2_32, mul_zero, add_zero] at h; exact h
  have hp4_00 : p4 ⟨0, by decide⟩ ⟨0, by decide⟩ = a := hp4_00_3.trans hp3_00
  have hlam : a * lam = mu * a := by
    have h := congrFun (congrFun hF2 ⟨2, by decide⟩) ⟨3, by decide⟩
    dsimp only [matMul, ladF2] at h; rw [finSum_3, finSum_4] at h
    simp only [Nat.reduceEqDiff, and_false, and_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
    rw [hp3_22, hp2_23, hp2_33, zero_add] at h; exact h
  refine ⟨fun i j h => by omega, fun i => by rw [(Fin.ext (by dsimp only; have := i.isLt; omega) : i = ⟨0, by decide⟩)],
    ?_, fin3_cases hp1_00 hp1_11 hp1_22,
    ?_, fin4_cases hp2_00 hp2_11 hp2_22 hp2_33,
    ?_, fin3_cases hp3_00 hp3_11 hp3_22,
    fun i j h => by omega, fun i => by rw [(Fin.ext (by dsimp only; have := i.isLt; omega) : i = ⟨0, by decide⟩)]; exact hp4_00,
    hlam⟩
  · intro i j hij
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; dsimp only at hij
    match iv, jv with
    | 0, 1 => exact hp1_01
    | 0, 2 => exact hp1_02
    | 1, 2 => exact hp1_12
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega
    | _ + 3, _ | _, _ + 3 => omega
  · intro i j hij
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; dsimp only at hij
    match iv, jv with
    | 0, 1 => exact hp2_01
    | 0, 2 => exact hp2_02
    | 0, 3 => exact hp2_03
    | 1, 2 => exact hp2_12
    | 1, 3 => exact hp2_13
    | 2, 3 => exact hp2_23
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
    | _ + 4, _ | _, _ + 4 => omega
  · intro i j hij
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; dsimp only at hij
    match iv, jv with
    | 0, 1 => exact hp3_01
    | 0, 2 => exact hp3_02
    | 1, 2 => exact hp3_12
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega
    | _ + 3, _ | _, _ + 3 => omega

private lemma ladder5x2_indec {K : Type} [Field K] (lam : K) :
    IsIndecomposable (ladder5x2 lam) := by
  apply isIndecomposable_of_end_idemp (ladder5x2 lam)
    (by simp [Rep.totalDim, ladder5x2, ladDim, finSum])
  intro e he2
  rcases ladder5x2_hom_struct e with ⟨hu0, hd0, hu1, hd1, hu2, hd2, hu3, hd3, hu4, hd4, _⟩
  let E0 : Fin 1 → Fin 1 → K := e.map ⟨0, Nat.zero_lt_succ 4⟩
  let E1 : Fin 3 → Fin 3 → K := e.map ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩
  let E2 : Fin 4 → Fin 4 → K := e.map ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩
  let E3 : Fin 3 → Fin 3 → K := e.map ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩
  let E4 : Fin 1 → Fin 1 → K := e.map ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩
  let a : K := E0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
  rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E0 a hu0 hd0 (he2 ⟨0, Nat.zero_lt_succ 4⟩) with ⟨ha0, hE0⟩ | ⟨ha1, hE0⟩
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 3) E1 a hu1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩) with ⟨_, hE1⟩ | ⟨ha1, _⟩
    · rcases lower_const_diag_idemp_pos (by omega : 0 < 4) E2 a hu2 hd2 (he2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩) with ⟨_, hE2⟩ | ⟨ha1, _⟩
      · rcases lower_const_diag_idemp_pos (by omega : 0 < 3) E3 a hu3 hd3 (he2 ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩) with ⟨_, hE3⟩ | ⟨ha1, _⟩
        · rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E4 a hu4 hd4 (he2 ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩) with ⟨_, hE4⟩ | ⟨ha1, _⟩
          · left; intro i; revert i; exact fin5_cases hE0 hE1 hE2 hE3 hE4
          · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
        · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
      · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
  · rcases lower_const_diag_idemp_pos (by omega : 0 < 3) E1 a hu1 hd1 (he2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩) with ⟨ha0, _⟩ | ⟨_, hE1⟩
    · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
    · rcases lower_const_diag_idemp_pos (by omega : 0 < 4) E2 a hu2 hd2 (he2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))⟩) with ⟨ha0, _⟩ | ⟨_, hE2⟩
      · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
      · rcases lower_const_diag_idemp_pos (by omega : 0 < 3) E3 a hu3 hd3 (he2 ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))⟩) with ⟨ha0, _⟩ | ⟨_, hE3⟩
        · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
        · rcases lower_const_diag_idemp_pos (by omega : 0 < 1) E4 a hu4 hd4 (he2 ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))⟩) with ⟨ha0, _⟩ | ⟨_, hE4⟩
          · exact False.elim (field_one_ne_zero (ha1.symm.trans ha0))
          · right; intro i; revert i; exact fin5_cases hE0 hE1 hE2 hE3 hE4

private lemma ladder5x2_noniso {K : Type} [Field K] {lam mu : K} (hne : lam ≠ mu) :
    ¬ Nonempty (RepIso (ladder5x2 lam) (ladder5x2 mu)) := by
  rintro ⟨φ⟩
  rcases ladder5x2_hom_struct φ.toHom with ⟨_, _, _, _, _, _, _, _, _, _, hlam⟩
  let P0 : Fin 1 → Fin 1 → K := φ.toHom.map ⟨0, Nat.zero_lt_succ 4⟩
  let a : K := P0 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
  have ha0 : a = 0 := by
    have hdiff : (lam - mu) * a = 0 := by
      rw [sub_mul, mul_comm lam a, hlam, sub_self]
    have hne' : lam - mu ≠ 0 := fun h => hne (sub_eq_zero_aux h)
    calc a = 1 * a := (one_mul a).symm
      _ = ((lam - mu)⁻¹ * (lam - mu)) * a := by rw [field_inv_mul_cancel hne']
      _ = (lam - mu)⁻¹ * ((lam - mu) * a) := mul_assoc _ _ _
      _ = (lam - mu)⁻¹ * 0 := by rw [hdiff]
      _ = 0 := mul_zero _
  have hRI : matMul P0 (φ.invHom.map ⟨0, Nat.zero_lt_succ 4⟩) = matId 1 := φ.right_inv ⟨0, Nat.zero_lt_succ 4⟩
  have h1 := congrFun (congrFun hRI ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩
  dsimp only [matMul, matId] at h1
  rw [finSum_1] at h1
  change a * _ = _ at h1
  rw [ha0, zero_mul] at h1
  change (0 : K) = 1 at h1
  exact field_zero_ne_one h1

-- ---------- 7C: Lifting Representation-Infiniteness to Arbitrary (c, r) ----------

private lemma truncKupisch_getElem (c : List ℕ) (a m i : ℕ) (hi : i < (truncKupisch c a m).length) :
    (truncKupisch c a m)[i]'hi = min (c.getD (a + i) 1) (m - i) := by
  simp only [truncKupisch, List.getElem_ofFn]

private lemma list_getD_eq_getElem (c : List ℕ) (k : ℕ) (hk : k < c.length) :
    c.getD k 1 = c[k]'hk := by
  simp [List.getD, hk]

private lemma kupisch_entry_pos {c : List ℕ} (hkup : IsLinearKupisch c) (k : ℕ) (hk : k < c.length) :
    1 ≤ c[k]'hk := by
  by_cases hlast : k + 1 < c.length
  · have := (hkup.2.2 k hlast).1; omega
  · have hkeq : k = c.length - 1 := by omega
    have h1 := hkup.2.1 hkup.1
    subst hkeq; omega

private lemma part5_repInf_r3 (K : Type) [Field K]
    (enum : ℕ → K) (henum : ∀ m n : ℕ, enum m = enum n → m = n)
    (c : List ℕ) (r : ℕ) (hkup : IsLinearKupisch c) (hr : 3 ≤ r)
    (ha_ex : ∃ (a : ℕ) (ha : a < c.length), 3 ≤ c[a]'ha) :
    ¬ IsRepFinite K c r := by
  intro hfin
  rcases ha_ex with ⟨a, ha, hca⟩
  have hlast := hkup.2.1 hkup.1
  have ha1 : a + 1 < c.length := by
    by_cases h : a + 1 < c.length
    · exact h
    · have haeq : a = c.length - 1 := by omega
      have : c[a]'ha = 1 := by simpa [haeq] using hlast
      omega
  have hca1 : 2 ≤ c[a + 1]'ha1 := by
    have hstep := (hkup.2.2 a ha1).2; omega
  have ha2 : a + 2 < c.length := by
    by_cases h : a + 2 < c.length
    · exact h
    · have haeq : a + 1 = c.length - 1 := by omega
      have : c[a + 1]'ha1 = 1 := by simpa [haeq] using hlast
      omega
  have ha3 : a + 3 ≤ c.length := by omega
  have hfin_trunc : IsRepFinite K (truncKupisch c a 3) r :=
    part1_trunc_mono K c r a 3 ha3 hfin
  have hlen : ([3, 2, 1] : List ℕ).length = (truncKupisch c a 3).length := by
    rw [truncKupisch_length]; rfl
  have hle : ∀ (i : ℕ) (hi : i < (truncKupisch c a 3).length),
      ([3, 2, 1] : List ℕ)[i]'(by omega) ≤ (truncKupisch c a 3)[i]'hi := by
    intro i hi
    have hi3 : i < 3 := by rw [truncKupisch_length] at hi; exact hi
    rw [truncKupisch_getElem, list_getD_eq_getElem c (a + i) (by omega)]
    by_cases h0 : i = 0
    · subst h0; dsimp only [List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
    · by_cases h1 : i = 1
      · subst h1; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      · have h2 : i = 2 := by omega
        subst h2
        have hge1 := kupisch_entry_pos hkup (a + 2) ha2
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have hfin_grid : IsRepFinite K [3, 2, 1] 3 :=
    part1_quotient_mono K (truncKupisch c a 3) [3, 2, 1] r 3 hlen hle hr hfin_trunc
  exact not_repFinite_of_family enum henum grid3x3 grid3x3_indec (fun _ _ hne => grid3x3_noniso hne) hfin_grid

private lemma part5_repInf_r2 (K : Type) [Field K]
    (enum : ℕ → K) (henum : ∀ m n : ℕ, enum m = enum n → m = n)
    (c : List ℕ) (r : ℕ) (hkup : IsLinearKupisch c) (hr : 2 ≤ r)
    (ha_ex : ∃ (a : ℕ) (h5 : a + 5 ≤ c.length), 4 ≤ c[a]'(by omega) ∧ 4 ≤ c[a + 1]'(by omega)) :
    ¬ IsRepFinite K c r := by
  intro hfin
  rcases ha_ex with ⟨a, h5, hca0, hca1⟩
  have hfin_trunc : IsRepFinite K (truncKupisch c a 5) r :=
    part1_trunc_mono K c r a 5 h5 hfin
  have hlen : ([4, 4, 3, 2, 1] : List ℕ).length = (truncKupisch c a 5).length := by
    rw [truncKupisch_length]; rfl
  have hle : ∀ (i : ℕ) (hi : i < (truncKupisch c a 5).length),
      ([4, 4, 3, 2, 1] : List ℕ)[i]'(by omega) ≤ (truncKupisch c a 5)[i]'hi := by
    intro i hi
    have hi5 : i < 5 := by rw [truncKupisch_length] at hi; exact hi
    rw [truncKupisch_getElem, list_getD_eq_getElem c (a + i) (by omega)]
    have hstep1 : c[a + 1]'(by omega) ≤ c[a + 2]'(by omega) + 1 := (hkup.2.2 (a + 1) (by omega)).2
    have hstep2 : c[a + 2]'(by omega) ≤ c[a + 3]'(by omega) + 1 := (hkup.2.2 (a + 2) (by omega)).2
    have hge4 := kupisch_entry_pos hkup (a + 4) (by omega)
    by_cases h0 : i = 0
    · subst h0; dsimp only [List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
    · by_cases h1 : i = 1
      · subst h1; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      · by_cases h2 : i = 2
        · subst h2; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
        · by_cases h3 : i = 3
          · subst h3; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
          · have h4 : i = 4 := by omega
            subst h4; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have hfin_lad : IsRepFinite K [4, 4, 3, 2, 1] 2 :=
    part1_quotient_mono K (truncKupisch c a 5) [4, 4, 3, 2, 1] r 2 hlen hle hr hfin_trunc
  exact not_repFinite_of_family enum henum ladder5x2 ladder5x2_indec (fun _ _ hne => ladder5x2_noniso hne) hfin_lad

end OMA.P_mo_260427

open OMA.S_mo_260427 OMA.P_mo_260427 in
theorem OMA.solution : type_of% @OMA.S_mo_260427.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ c c' r r' hlen hle _ hrr hfin
    exact part1_quotient_mono K c c' r r' hlen hle hrr hfin
  · intro K _ c r a m _ _ ham hfin
    exact part1_trunc_mono K c r a m ham hfin
  · intro K _ c hkup
    refine ⟨nakayama_repFinite K c hkup, ?_, ?_, ?_, ?_⟩
    · intro i j hi hij hj hrel
      exact ⟨intervalRep K c hkup i j (fun _ _ => hrel),
        isIntervalRep_intervalRep K c hkup i j (fun _ _ => hrel),
        intervalRep_indec K c hkup i j hi hij hj hrel⟩
    · exact fun M hM => nakayama_indec_classify K c hkup M hM
    · exact fun i₁ j₁ i₂ j₂ M₁ M₂ h1 h2 h3 h4 hI1 hI2 hiso =>
        nakayama_interval_unique K c i₁ j₁ i₂ j₂ M₁ M₂ h1 h2 h3 h4 hI1 hI2 hiso
    · exact fun i j hi hj hij hrel => nakayama_ar_mesh K c hkup i j hi hj hij hrel
  · intro K _ r hr
    refine ⟨jordan_repFinite K r, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hkr
      exact ⟨jordanRep K k hkr, isJordanRep_jordanRep K k hkr, jordanRep_indec K k hk1 hkr⟩
    · exact fun M hM => jordan_indec_classify K M hM
    · exact fun k₁ k₂ M₁ M₂ h1 h2 hiso => jordan_unique K k₁ k₂ M₁ M₂ h1 h2 hiso
    · exact fun k hk1 hkr => jordan_ar_mesh K k hk1 hkr
  · intro K _
    rcases part4_c21_r2 K with ⟨hfin, L, hlen, hind, hnoniso, hclass⟩
    refine ⟨hfin, L, hlen, hind, ?_, hclass⟩
    intro i j hiso
    apply Classical.byContradiction
    intro hne
    exact hnoniso i.val j.val i.isLt j.isLt (fun hv => hne (Fin.ext hv)) hiso
  · intro K _ ⟨enum, henum⟩
    exact ⟨fun c r hkup hr ha => part5_repInf_r3 K enum henum c r hkup hr ha,
           fun c r hkup hr ha => part5_repInf_r2 K enum henum c r hkup hr ha⟩

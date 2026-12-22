import OMAStatements.S_mo_396213
import Mathlib.Init

/-!
# Proof of MathOverflow 396213

Complete first-principles proof of `OMA.S_mo_396213.main` over an arbitrary field `F : FieldObj`.
-/

namespace OMA.P_mo_396213

open OMA.S_mo_396213

/-! ## Section 1: Finite Index Elimination, Field Arithmetic, and Vector Space Lemmas -/

private theorem fin1_forall {P : Fin 1 → Prop} (h0 : P (0 : Fin 1)) : ∀ i, P i := by
  rintro ⟨i, hi⟩; match i with | 0 => exact h0

private theorem fin2_forall {P : Fin 2 → Prop}
    (h0 : P (0 : Fin 2)) (h1 : P (1 : Fin 2)) : ∀ i, P i := by
  rintro ⟨i, hi⟩; match i with | 0 => exact h0 | 1 => exact h1

private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P (0 : Fin 3)) (h1 : P (1 : Fin 3)) (h2 : P (2 : Fin 3)) : ∀ i, P i := by
  rintro ⟨i, hi⟩; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2

private theorem fin4_forall {P : Fin 4 → Prop}
    (h0 : P (0 : Fin 4)) (h1 : P (1 : Fin 4)) (h2 : P (2 : Fin 4)) (h3 : P (3 : Fin 4)) :
    ∀ i, P i := by
  rintro ⟨i, hi⟩; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3

private theorem fin6_forall {P : Fin 6 → Prop}
    (h0 : P (0 : Fin 6)) (h1 : P (1 : Fin 6)) (h2 : P (2 : Fin 6))
    (h3 : P (3 : Fin 6)) (h4 : P (4 : Fin 6)) (h5 : P (5 : Fin 6)) : ∀ i, P i := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5

private theorem fin12_forall {P : Fin 12 → Prop}
    (h0 : P (0 : Fin 12)) (h1 : P (1 : Fin 12)) (h2 : P (2 : Fin 12)) (h3 : P (3 : Fin 12))
    (h4 : P (4 : Fin 12)) (h5 : P (5 : Fin 12)) (h6 : P (6 : Fin 12)) (h7 : P (7 : Fin 12))
    (h8 : P (8 : Fin 12)) (h9 : P (9 : Fin 12)) (h10 : P (10 : Fin 12)) (h11 : P (11 : Fin 12)) :
    ∀ i, P i := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11

private theorem fin6_val_eq :
    ((0 : Fin 6) : Nat) = 0 ∧ ((1 : Fin 6) : Nat) = 1 ∧ ((2 : Fin 6) : Nat) = 2 ∧
    ((3 : Fin 6) : Nat) = 3 ∧ ((4 : Fin 6) : Nat) = 4 ∧ ((5 : Fin 6) : Nat) = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fin12_val_eq :
    ((0 : Fin 12) : Nat) = 0 ∧ ((1 : Fin 12) : Nat) = 1 ∧ ((2 : Fin 12) : Nat) = 2 ∧
    ((3 : Fin 12) : Nat) = 3 ∧ ((4 : Fin 12) : Nat) = 4 ∧ ((5 : Fin 12) : Nat) = 5 ∧
    ((6 : Fin 12) : Nat) = 6 ∧ ((7 : Fin 12) : Nat) = 7 ∧ ((8 : Fin 12) : Nat) = 8 ∧
    ((9 : Fin 12) : Nat) = 9 ∧ ((10 : Fin 12) : Nat) = 10 ∧ ((11 : Fin 12) : Nat) = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem f_add_zero (F : FieldObj) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (F : FieldObj) (a : F.K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_add_left_cancel (F : FieldObj) {a b c : F.K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_neg_unique (F : FieldObj) {a b : F.K}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply f_add_left_cancel F (a := a)
  rw [h, f_add_right_neg]

private theorem f_neg_zero (F : FieldObj) : F.neg F.zero = F.zero := by
  symm
  apply f_neg_unique F
  exact F.zero_add F.zero

private theorem f_neg_neg (F : FieldObj) (a : F.K) : F.neg (F.neg a) = a := by
  symm
  apply f_neg_unique F
  exact F.add_left_neg a

private theorem f_neg_add (F : FieldObj) (a b : F.K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_unique F
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
    _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
          rw [← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc]
    _ = F.add a (F.add (F.neg a) F.zero) := by rw [f_add_right_neg]
    _ = F.add a (F.neg a) := by rw [f_add_zero]
    _ = F.zero := f_add_right_neg F a

private theorem f_mul_one (F : FieldObj) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : FieldObj) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (F : FieldObj) (a : F.K) : F.mul a F.zero = F.zero := by
  apply f_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, f_add_zero]

private theorem f_zero_mul (F : FieldObj) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (F : FieldObj) (a b : F.K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (F : FieldObj) (a b : F.K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_inv_mul_cancel (F : FieldObj) {a : F.K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem f_sub_self (F : FieldObj) (a : F.K) : fSub F a a = F.zero :=
  f_add_right_neg F a

private theorem f_sub_zero (F : FieldObj) (a : F.K) : fSub F a F.zero = a := by
  unfold fSub
  rw [f_neg_zero, f_add_zero]

private theorem f_zero_sub (F : FieldObj) (a : F.K) : fSub F F.zero a = F.neg a := by
  unfold fSub
  exact F.zero_add (F.neg a)

private theorem f_eq_of_sub_eq_zero (F : FieldObj) {a b : F.K} (h : fSub F a b = F.zero) :
    a = b := by
  unfold fSub at h
  have h1 := congrArg (fun x => F.add x b) h
  rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h1
  exact h1

private theorem f_add_neg_cancel_right (F : FieldObj) (a b : F.K) :
    F.add (F.add a b) (F.neg b) = a := by
  rw [F.add_assoc, f_add_right_neg, f_add_zero]

private theorem f_sub_eq_iff (F : FieldObj) (a b c : F.K) :
    fSub F a b = c ↔ a = F.add c b := by
  constructor
  · intro h
    rw [← h]
    unfold fSub
    rw [F.add_assoc, F.add_left_neg, f_add_zero]
  · intro h
    rw [h]
    unfold fSub
    exact f_add_neg_cancel_right F c b

private theorem f_sub_add_cancel (F : FieldObj) (a b : F.K) :
    F.add (fSub F a b) b = a := by
  unfold fSub
  rw [F.add_assoc, F.add_left_neg, f_add_zero]

private theorem f_add_four (F : FieldObj) (a b c d : F.K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private theorem isLinearOp_map_zero (F : FieldObj) {d1 d2 : Nat}
    {T : (Fin d1 → F.K) → (Fin d2 → F.K)} (hT : IsLinearOp F T) :
    T (vecZero F d1) = vecZero F d2 := by
  have h0 : vecSmul F F.zero (vecZero F d1) = vecZero F d1 := by
    funext i; exact f_zero_mul F F.zero
  rw [← h0, hT.2]
  funext i; exact f_zero_mul F _

private theorem isLinearOp_map_sub (F : FieldObj) {d1 d2 : Nat}
    {T : (Fin d1 → F.K) → (Fin d2 → F.K)} (hT : IsLinearOp F T) (u v : Fin d1 → F.K) :
    T (vecSub F u v) = vecSub F (T u) (T v) := by
  have hneg : ∀ {d : Nat} (w : Fin d → F.K), vecSmul F (F.neg F.one) w = fun i => F.neg (w i) := by
    intro d w; funext i; unfold vecSmul; rw [f_neg_mul, F.one_mul]
  have hsub : vecSub F u v = vecAdd F u (vecSmul F (F.neg F.one) v) := by
    funext i; unfold vecSub vecAdd fSub; rw [hneg]
  rw [hsub, hT.1, hT.2]
  funext i; unfold vecSub vecAdd fSub; rw [hneg]

private theorem zero_vecAdd (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    vecAdd F (vecZero F d) u = u := by
  funext i; exact F.zero_add (u i)

private theorem vecSub_zero (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    vecSub F u (vecZero F d) = u := by
  funext i; exact f_sub_zero F (u i)

private theorem vecSub_self (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    vecSub F u u = vecZero F d := by
  funext i; exact f_sub_self F (u i)

private theorem vecSmul_one (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    vecSmul F F.one u = u := by
  funext i; exact F.one_mul (u i)

private theorem vecSmul_zero_scalar (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    vecSmul F F.zero u = vecZero F d := by
  funext i; exact f_zero_mul F (u i)

private theorem vecSmul_zero_vec (F : FieldObj) {d : Nat} (c : F.K) :
    vecSmul F c (vecZero F d) = vecZero F d := by
  funext i; exact f_mul_zero F c

private theorem vecSmul_smul (F : FieldObj) {d : Nat} (a b : F.K) (u : Fin d → F.K) :
    vecSmul F a (vecSmul F b u) = vecSmul F (F.mul a b) u := by
  funext i; unfold vecSmul; exact (F.mul_assoc a b (u i)).symm

private theorem submod_sub_mem {F : FieldObj} {n : Nat} {M : KLRMod F n}
    (U : KLRSubmod M) {u v : Fin M.dim → F.K} (hu : U.mem u) (hv : U.mem v) :
    U.mem (vecSub F u v) := by
  have h : vecSub F u v = vecAdd F u (vecSmul F (F.neg F.one) v) := by
    funext i; unfold vecSub vecAdd vecSmul fSub; rw [f_neg_mul, F.one_mul]
  rw [h]
  exact U.add_mem u _ hu (U.smul_mem _ v hv)

private theorem submod_neg_mem {F : FieldObj} {n : Nat} {M : KLRMod F n}
    (U : KLRSubmod M) {u : Fin M.dim → F.K} (hu : U.mem u) :
    U.mem (vecSub F (vecZero F M.dim) u) :=
  submod_sub_mem U U.zero_mem hu

/-- Standard basis vector `e_k` in `Fin d → F.K`. -/
private def basisVec (F : FieldObj) (d : Nat) (k : Fin d) : Fin d → F.K :=
  fun i => if i = k then F.one else F.zero

/-! ## Section 2: Finite Sums, Integer Matrices, and KLR Module Construction -/

private def finSum (F : FieldObj) : (m : Nat) → (Fin m → F.K) → F.K
  | 0, _ => F.zero
  | m + 1, f => F.add (finSum F m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨m, Nat.lt_succ_self m⟩)

private theorem finSum_zero (F : FieldObj) :
    ∀ m, finSum F m (fun _ => F.zero) = F.zero
  | 0 => rfl
  | m + 1 => by
      simp only [finSum]
      rw [finSum_zero F m, F.zero_add]

private theorem finSum_congr (F : FieldObj) :
    ∀ {m : Nat} {f g : Fin m → F.K}, (∀ i, f i = g i) → finSum F m f = finSum F m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr F (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_add (F : FieldObj) :
    ∀ (m : Nat) (f g : Fin m → F.K),
      finSum F m (fun i => F.add (f i) (g i)) = F.add (finSum F m f) (finSum F m g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | m + 1, f, g => by
      simp only [finSum]
      rw [finSum_add F m, f_add_four]

private theorem finSum_smul (F : FieldObj) :
    ∀ (m : Nat) (c : F.K) (f : Fin m → F.K),
      finSum F m (fun i => F.mul c (f i)) = F.mul c (finSum F m f)
  | 0, c, _ => (f_mul_zero F c).symm
  | m + 1, c, f => by
      simp only [finSum]
      rw [finSum_smul F m, F.left_distrib]

private theorem finSum_mul_right (F : FieldObj) (m : Nat) (f : Fin m → F.K) (c : F.K) :
    finSum F m (fun i => F.mul (f i) c) = F.mul (finSum F m f) c := by
  calc finSum F m (fun i => F.mul (f i) c)
      = finSum F m (fun i => F.mul c (f i)) := finSum_congr F (fun i => F.mul_comm _ _)
    _ = F.mul c (finSum F m f) := finSum_smul F m c f
    _ = F.mul (finSum F m f) c := F.mul_comm _ _

private theorem finSum_comm (F : FieldObj) :
    ∀ (m n : Nat) (f : Fin m → Fin n → F.K),
      finSum F m (fun i => finSum F n (fun j => f i j)) =
      finSum F n (fun j => finSum F m (fun i => f i j))
  | 0, n, _ => (finSum_zero F n).symm
  | m + 1, n, f => by
      simp only [finSum]
      rw [finSum_comm F m n, ← finSum_add F n]

private theorem finSum_single (F : FieldObj) :
    ∀ (m : Nat) (k : Fin m) (f : Fin m → F.K),
      (∀ i, i ≠ k → f i = F.zero) → finSum F m f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, h => by
      simp only [finSum]
      by_cases hk : k.val = m
      · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
        subst hkeq
        have hprev : finSum F m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = F.zero := by
          rw [finSum_congr F (g := fun _ => F.zero)]
          · exact finSum_zero F m
          · intro i
            apply h
            intro heq
            have hlt : i.val < m := i.isLt
            have hval : i.val = m := congrArg Fin.val heq
            omega
        rw [hprev, F.zero_add]
      · have hklt : k.val < m := by omega
        have hlast : f ⟨m, Nat.lt_succ_self m⟩ = F.zero := by
          apply h
          intro heq
          exact hk (congrArg Fin.val heq).symm
        rw [hlast, f_add_zero]
        have hrec := finSum_single F m ⟨k.val, hklt⟩
          (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i hi => by
            apply h
            intro heq
            apply hi
            have hv : i.val = k.val := congrArg Fin.val heq; exact Fin.ext hv)
        exact hrec

private def vecFinSum (F : FieldObj) {d : Nat} (m : Nat) (f : Fin m → (Fin d → F.K)) : Fin d → F.K :=
  fun i => finSum F m (fun j => f j i)

private theorem vecFinSum_mem {F : FieldObj} {n : Nat} {M : KLRMod F n} (U : KLRSubmod M) :
    ∀ (m : Nat) (f : Fin m → (Fin M.dim → F.K)),
      (∀ j, U.mem (f j)) → U.mem (vecFinSum F m f)
  | 0, _, _ => U.zero_mem
  | m + 1, f, hf => by
      have heq : vecFinSum F (m + 1) f =
          vecAdd F (vecFinSum F m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                   (f ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [heq]
      exact U.add_mem _ _ (vecFinSum_mem U m _ (fun j => hf _)) (hf _)

private theorem vec_eq_basis_sum (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    u = vecFinSum F d (fun j => vecSmul F (u j) (basisVec F d j)) := by
  funext i
  unfold vecFinSum
  symm
  rw [finSum_single F d i]
  · unfold vecSmul basisVec
    simp [f_mul_one]
  · intro j hji
    unfold vecSmul basisVec
    have hne : i ≠ j := fun h => hji h.symm
    simp [hne, f_mul_zero]

private theorem submod_all_of_basis {F : FieldObj} {n : Nat} {M : KLRMod F n}
    (U : KLRSubmod M) (hb : ∀ j : Fin M.dim, U.mem (basisVec F M.dim j)) :
    ∀ u, U.mem u := by
  intro u
  rw [vec_eq_basis_sum F u]
  exact vecFinSum_mem U M.dim _ (fun j => U.smul_mem (u j) _ (hb j))

private theorem linearOp_vecFinSum (F : FieldObj) {d1 d2 : Nat}
    {T : (Fin d1 → F.K) → (Fin d2 → F.K)} (hT : IsLinearOp F T) :
    ∀ (m : Nat) (f : Fin m → (Fin d1 → F.K)),
      T (vecFinSum F m f) = vecFinSum F m (fun j => T (f j))
  | 0, _ => isLinearOp_map_zero F hT
  | m + 1, f => by
      have h1 : vecFinSum F (m + 1) f =
          vecAdd F (vecFinSum F m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                   (f ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [h1, hT.1, linearOp_vecFinSum F hT m]
      rfl

private theorem linearOp_eq_on_basis (F : FieldObj) {d1 d2 : Nat}
    {T1 T2 : (Fin d1 → F.K) → (Fin d2 → F.K)}
    (h1 : IsLinearOp F T1) (h2 : IsLinearOp F T2)
    (hb : ∀ j : Fin d1, T1 (basisVec F d1 j) = T2 (basisVec F d1 j)) :
    ∀ u, T1 u = T2 u := by
  intro u
  rw [vec_eq_basis_sum F u, linearOp_vecFinSum F h1, linearOp_vecFinSum F h2]
  funext i
  unfold vecFinSum
  apply finSum_congr F
  intro j
  dsimp only
  rw [h1.2, h2.2, hb j]

private def evalNat (F : FieldObj) : Nat → F.K
  | 0 => F.zero
  | n + 1 => F.add (evalNat F n) F.one

private theorem evalNat_add (F : FieldObj) (a : Nat) :
    ∀ b, evalNat F (a + b) = F.add (evalNat F a) (evalNat F b)
  | 0 => (f_add_zero F (evalNat F a)).symm
  | b + 1 => by
      change evalNat F ((a + b) + 1) = F.add (evalNat F a) (F.add (evalNat F b) F.one)
      simp only [evalNat]
      rw [evalNat_add F a b, F.add_assoc]

private theorem evalNat_mul (F : FieldObj) (a : Nat) :
    ∀ b, evalNat F (a * b) = F.mul (evalNat F a) (evalNat F b)
  | 0 => (f_mul_zero F (evalNat F a)).symm
  | b + 1 => by
      change evalNat F (a * b + a) = F.mul (evalNat F a) (F.add (evalNat F b) F.one)
      rw [evalNat_add F (a * b) a, evalNat_mul F a b, F.left_distrib, f_mul_one]

private def evalInt (F : FieldObj) : Int → F.K
  | Int.ofNat n => evalNat F n
  | Int.negSucc n => F.neg (evalNat F (n + 1))

private theorem evalInt_zero (F : FieldObj) : evalInt F 0 = F.zero := rfl

private theorem evalInt_one (F : FieldObj) : evalInt F 1 = F.one := F.zero_add F.one

private theorem evalInt_neg (F : FieldObj) : ∀ a : Int, evalInt F (-a) = F.neg (evalInt F a)
  | Int.ofNat 0 => (f_neg_zero F).symm
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc n => (f_neg_neg F (evalNat F (n + 1))).symm

private theorem evalInt_sub_nat (F : FieldObj) (a b : Nat) :
    evalInt F ((a : Int) - (b : Int)) = fSub F (evalNat F a) (evalNat F b) := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((b + k : Nat) : Int) - (b : Int) = (k : Int) := by omega
    rw [hsub]
    change evalNat F k = fSub F (evalNat F (b + k)) (evalNat F b)
    rw [evalNat_add F b k, F.add_comm]
    exact (f_add_neg_cancel_right F (evalNat F k) (evalNat F b)).symm
  · have hlt : a < b := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hsub : (a : Int) - ((a + 1 + k : Nat) : Int) = Int.negSucc k := by omega
    rw [hsub]
    change F.neg (evalNat F (k + 1)) = fSub F (evalNat F a) (evalNat F (a + 1 + k))
    have hnat : a + 1 + k = a + (k + 1) := by omega
    rw [hnat, evalNat_add F a (k + 1)]
    unfold fSub
    rw [f_neg_add, ← F.add_assoc, f_add_right_neg, F.zero_add]

private theorem evalInt_add (F : FieldObj) (a b : Int) :
    evalInt F (a + b) = F.add (evalInt F a) (evalInt F b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact evalNat_add F m n
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by change (m : Int) + Int.negSucc n = _; omega
      rw [h1, evalInt_sub_nat F m (n + 1)]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by change Int.negSucc m + (n : Int) = _; omega
      rw [h1, evalInt_sub_nat F n (m + 1), F.add_comm]; rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      change F.neg (evalNat F (m + n + 2)) = F.add (F.neg (evalNat F (m + 1))) (F.neg (evalNat F (n + 1)))
      have hnat : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hnat, evalNat_add F (m + 1) (n + 1), f_neg_add]

private theorem evalInt_sub (F : FieldObj) (a b : Int) :
    evalInt F (a - b) = fSub F (evalInt F a) (evalInt F b) := by
  have h : a - b = a + (-b) := Int.sub_eq_add_neg
  rw [h, evalInt_add, evalInt_neg]
  rfl

private theorem evalInt_mul (F : FieldObj) (a b : Int) :
    evalInt F (a * b) = F.mul (evalInt F a) (evalInt F b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact evalNat_mul F m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * (-(Int.ofNat (n + 1))) = -(Int.ofNat (m * (n + 1)))
        rw [Int.mul_neg]; rfl
      rw [h1, evalInt_neg]
      change F.neg (evalNat F (m * (n + 1))) = F.mul (evalNat F m) (F.neg (evalNat F (n + 1)))
      rw [f_mul_neg, evalNat_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change (-(Int.ofNat (m + 1))) * Int.ofNat n = -(Int.ofNat ((m + 1) * n))
        rw [Int.neg_mul]; rfl
      rw [h1, evalInt_neg]
      change F.neg (evalNat F ((m + 1) * n)) = F.mul (F.neg (evalNat F (m + 1))) (evalNat F n)
      rw [f_neg_mul, evalNat_mul]
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(Int.ofNat (m + 1))) * (-(Int.ofNat (n + 1))) = Int.ofNat ((m + 1) * (n + 1))
        rw [Int.neg_mul_neg]; rfl
      rw [h1]
      change evalNat F ((m + 1) * (n + 1)) = F.mul (F.neg (evalNat F (m + 1))) (F.neg (evalNat F (n + 1)))
      rw [f_neg_mul, f_mul_neg, f_neg_neg, evalNat_mul]

private def intFinSum : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => intFinSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

private theorem evalInt_intFinSum (F : FieldObj) :
    ∀ (m : Nat) (f : Fin m → Int),
      evalInt F (intFinSum m f) = finSum F m (fun i => evalInt F (f i))
  | 0, _ => rfl
  | m + 1, f => by
      simp only [intFinSum, finSum]
      rw [evalInt_add, evalInt_intFinSum F m]

private def matApply (F : FieldObj) {d1 d2 : Nat} (A : Fin d2 → Fin d1 → Int)
    (u : Fin d1 → F.K) : Fin d2 → F.K :=
  fun i => finSum F d1 (fun j => F.mul (evalInt F (A i j)) (u j))

private def matMul {d1 d2 d3 : Nat} (A : Fin d3 → Fin d2 → Int) (B : Fin d2 → Fin d1 → Int) :
    Fin d3 → Fin d1 → Int :=
  fun i k => intFinSum d2 (fun j => A i j * B j k)

private def matSub {d1 d2 : Nat} (A B : Fin d2 → Fin d1 → Int) : Fin d2 → Fin d1 → Int :=
  fun i j => A i j - B i j

private def matId (d : Nat) : Fin d → Fin d → Int :=
  fun i j => if i = j then 1 else 0

private def matZero (d1 d2 : Nat) : Fin d2 → Fin d1 → Int :=
  fun _ _ => 0

private def matNeg {d1 d2 : Nat} (A : Fin d2 → Fin d1 → Int) : Fin d2 → Fin d1 → Int :=
  fun i j => -(A i j)

private theorem matApply_lin (F : FieldObj) {d1 d2 : Nat} (A : Fin d2 → Fin d1 → Int) :
    IsLinearOp F (matApply F A) := by
  constructor
  · intro u v; funext i; unfold matApply vecAdd
    rw [← finSum_add]; apply finSum_congr F; intro j; exact F.left_distrib _ _ _
  · intro c u; funext i; unfold matApply vecSmul
    rw [← finSum_smul]; apply finSum_congr F; intro j
    rw [← F.mul_assoc, F.mul_comm (evalInt F (A i j)) c, F.mul_assoc]

private theorem matApply_comp (F : FieldObj) {d1 d2 d3 : Nat}
    (A : Fin d3 → Fin d2 → Int) (B : Fin d2 → Fin d1 → Int) (u : Fin d1 → F.K) :
    matApply F A (matApply F B u) = matApply F (matMul A B) u := by
  funext i; unfold matApply matMul
  calc finSum F d2 (fun j => F.mul (evalInt F (A i j)) (finSum F d1 (fun k => F.mul (evalInt F (B j k)) (u k))))
      = finSum F d2 (fun j => finSum F d1 (fun k => F.mul (evalInt F (A i j)) (F.mul (evalInt F (B j k)) (u k)))) := by
          apply finSum_congr F; intro j; exact (finSum_smul F d1 _ _).symm
    _ = finSum F d1 (fun k => finSum F d2 (fun j => F.mul (evalInt F (A i j)) (F.mul (evalInt F (B j k)) (u k)))) :=
          finSum_comm F d2 d1 _
    _ = finSum F d1 (fun k => F.mul (finSum F d2 (fun j => F.mul (evalInt F (A i j)) (evalInt F (B j k)))) (u k)) := by
          apply finSum_congr F; intro k; rw [← finSum_mul_right]
          apply finSum_congr F; intro j; exact (F.mul_assoc _ _ _).symm
    _ = finSum F d1 (fun k => F.mul (evalInt F (intFinSum d2 (fun j => A i j * B j k))) (u k)) := by
          apply finSum_congr F; intro k; rw [evalInt_intFinSum]; congr 1
          apply finSum_congr F; intro j; exact (evalInt_mul F _ _).symm

private theorem matApply_sub (F : FieldObj) {d1 d2 : Nat}
    (A B : Fin d2 → Fin d1 → Int) (u : Fin d1 → F.K) :
    vecSub F (matApply F A u) (matApply F B u) = matApply F (matSub A B) u := by
  funext i; unfold vecSub matApply matSub fSub
  have hneg : F.neg (finSum F d1 (fun j => F.mul (evalInt F (B i j)) (u j))) =
      finSum F d1 (fun j => F.mul (F.neg (evalInt F (B i j))) (u j)) := by
    have h1 : F.neg (finSum F d1 (fun j => F.mul (evalInt F (B i j)) (u j))) =
        F.mul (F.neg F.one) (finSum F d1 (fun j => F.mul (evalInt F (B i j)) (u j))) := by
      rw [f_neg_mul, F.one_mul]
    rw [h1, ← finSum_smul]; apply finSum_congr F; intro j
    rw [← F.mul_assoc, f_neg_mul, F.one_mul]
  rw [hneg, ← finSum_add]; apply finSum_congr F; intro j
  rw [← f_right_distrib, evalInt_sub]; rfl

private theorem matApply_id (F : FieldObj) {d : Nat} (u : Fin d → F.K) :
    matApply F (matId d) u = u := by
  funext i; unfold matApply matId
  rw [finSum_single F d i]
  · simp [evalInt_one, F.one_mul]
  · intro j hji; have hne : i ≠ j := fun h => hji h.symm; simp [hne, evalInt_zero, f_zero_mul]

private theorem matApply_zero (F : FieldObj) {d1 d2 : Nat} (u : Fin d1 → F.K) :
    matApply F (matZero d1 d2) u = vecZero F d2 := by
  funext i; unfold matApply matZero vecZero
  rw [finSum_congr F (g := fun _ => F.zero)]
  · exact finSum_zero F d1
  · intro j; exact f_zero_mul F (u j)

private theorem matApply_neg (F : FieldObj) {d1 d2 : Nat}
    (A : Fin d2 → Fin d1 → Int) (u : Fin d1 → F.K) :
    vecSub F (vecZero F d2) (matApply F A u) = matApply F (matNeg A) u := by
  rw [← matApply_zero F (d1 := d1) (d2 := d2) u, matApply_sub]
  funext i; unfold matApply matSub matZero matNeg
  apply finSum_congr F; intro j; simp

private theorem matApply_basis (F : FieldObj) {d1 d2 : Nat}
    (A : Fin d2 → Fin d1 → Int) (k : Fin d1) :
    matApply F A (basisVec F d1 k) = fun i => evalInt F (A i k) := by
  funext i; unfold matApply
  rw [finSum_single F d1 k]
  · unfold basisVec; simp [f_mul_one]
  · intro j hjk; unfold basisVec; simp [hjk, f_mul_zero]

private theorem wordToList_eq_iff :
    ∀ {n : Nat} (w1 w2 : Fin n → Bool),
      wordToList w1 = wordToList w2 ↔ ∀ i : Fin n, w1 i = w2 i
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, w1, w2 => by
      simp only [wordToList, List.cons.injEq]
      rw [wordToList_eq_iff]
      constructor
      · rintro ⟨h0, htl⟩ i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact htl j
      · intro h
        exact ⟨h ⟨0, Nat.succ_pos n⟩, fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩

private theorem matApply_wt_preserve (F : FieldObj) {n d : Nat}
    (wt : Fin d → (Fin n → Bool)) (A : Fin d → Fin d → Int)
    (hA : ∀ i j : Fin d, A i j ≠ 0 → wordToList (wt i) = wordToList (wt j))
    (w : Fin n → Bool) (u : Fin d → F.K) :
    matApply F A (wtProj F wt w u) = wtProj F wt w (matApply F A u) := by
  funext i; unfold matApply wtProj
  by_cases hi : wordToList (wt i) = wordToList w
  · simp only [hi, ↓reduceIte]
    apply finSum_congr F; intro j
    by_cases hij : A i j = 0
    · simp [hij, evalInt_zero, f_zero_mul]
    · have hwj : wordToList (wt j) = wordToList w := (hA i j hij).symm.trans hi
      simp [hwj]
  · simp only [hi, ↓reduceIte]
    rw [finSum_congr F (g := fun _ => F.zero)]
    · exact finSum_zero F d
    · intro j
      by_cases hij : A i j = 0
      · simp [hij, evalInt_zero, f_zero_mul]
      · have hwj : wordToList (wt j) ≠ wordToList w := fun h => hi ((hA i j hij).trans h)
        simp [hwj, f_mul_zero]

private theorem swapWord_invol {n : Nat} (r : Fin (n - 1)) (w : Fin n → Bool) :
    swapWord r (swapWord r w) = w := by
  funext k; unfold swapWord
  by_cases h1 : k.val = r.val
  · simp only [h1, ↓reduceIte]
    have hne : r.val + 1 ≠ r.val := by omega
    simp only [hne, ↓reduceIte]
    have hk : (⟨r.val, by omega⟩ : Fin n) = k := Fin.ext h1.symm
    rw [hk]
  · by_cases h2 : k.val = r.val + 1
    · simp only [h2, ↓reduceIte]
      have hne : r.val + 1 ≠ r.val := by omega
      simp only [hne, ↓reduceIte]
      have hk : (⟨r.val + 1, by omega⟩ : Fin n) = k := Fin.ext h2.symm
      rw [hk]
    · simp only [h1, h2, ↓reduceIte]

private theorem matApply_wt_swap (F : FieldObj) {n d : Nat}
    (wt : Fin d → (Fin n → Bool)) (r : Fin (n - 1)) (A : Fin d → Fin d → Int)
    (hA : ∀ i j : Fin d, A i j ≠ 0 → wordToList (wt i) = wordToList (swapWord r (wt j)))
    (w : Fin n → Bool) (u : Fin d → F.K) :
    matApply F A (wtProj F wt w u) = wtProj F wt (swapWord r w) (matApply F A u) := by
  funext i; unfold matApply wtProj
  by_cases hi : wordToList (wt i) = wordToList (swapWord r w)
  · simp only [hi, ↓reduceIte]
    apply finSum_congr F; intro j
    by_cases hij : A i j = 0
    · simp [hij, evalInt_zero, f_zero_mul]
    · have h1 : wordToList (swapWord r (wt j)) = wordToList (swapWord r w) := (hA i j hij).symm.trans hi
      have h3 : swapWord r (wt j) = swapWord r w := funext ((wordToList_eq_iff _ _).mp h1)
      have h4 : wt j = w := by rw [← swapWord_invol r (wt j), h3, swapWord_invol]
      have hwj : wordToList (wt j) = wordToList w := by rw [h4]
      simp [hwj]
  · simp only [hi, ↓reduceIte]
    rw [finSum_congr F (g := fun _ => F.zero)]
    · exact finSum_zero F d
    · intro j
      by_cases hij : A i j = 0
      · simp [hij, evalInt_zero, f_zero_mul]
      · have hwj : wordToList (wt j) ≠ wordToList w := by
          intro h
          have h2 : wt j = w := funext ((wordToList_eq_iff _ _).mp h)
          apply hi; rw [hA i j hij, h2]
        simp [hwj, f_mul_zero]

private theorem matApply_eq_on_wtProj (F : FieldObj) {n d : Nat}
    (wt : Fin d → (Fin n → Bool)) (w : Fin n → Bool)
    (A B : Fin d → Fin d → Int)
    (hAB : ∀ i j : Fin d, wt j = w → A i j = B i j)
    (u : Fin d → F.K) :
    matApply F A (wtProj F wt w u) = matApply F B (wtProj F wt w u) := by
  funext i; unfold matApply wtProj
  apply finSum_congr F; intro j
  by_cases hj : wordToList (wt j) = wordToList w
  · simp only [hj, ↓reduceIte]
    have hweq : wt j = w := funext ((wordToList_eq_iff _ _).mp hj)
    rw [hAB i j hweq]
  · simp [hj, f_mul_zero]

private def rhs5Mat {n d : Nat} (r : Fin (n - 1)) (s : Fin n) (w : Fin n → Bool) :
    Fin d → Fin d → Int :=
  if w ⟨r.val, by omega⟩ = w ⟨r.val + 1, by omega⟩ then
    if s.val = r.val then matNeg (matId d)
    else if s.val = r.val + 1 then matId d
    else matZero d d
  else matZero d d

private def rhs6Mat {n d : Nat} (X : Fin n → Fin d → Fin d → Int)
    (r : Fin (n - 1)) (w : Fin n → Bool) : Fin d → Fin d → Int :=
  if w ⟨r.val, by omega⟩ = w ⟨r.val + 1, by omega⟩ then
    matZero d d
  else if w ⟨r.val, by omega⟩ = false then
    matSub (X ⟨r.val, by omega⟩) (X ⟨r.val + 1, by omega⟩)
  else
    matSub (X ⟨r.val + 1, by omega⟩) (X ⟨r.val, by omega⟩)

private def rhs7Mat {n d : Nat} (r : Nat) (hr : r + 2 < n) (w : Fin n → Bool) :
    Fin d → Fin d → Int :=
  if w ⟨r, by omega⟩ = false ∧ w ⟨r + 1, by omega⟩ = true ∧ w ⟨r + 2, hr⟩ = false then
    matId d
  else if w ⟨r, by omega⟩ = true ∧ w ⟨r + 1, by omega⟩ = false ∧ w ⟨r + 2, hr⟩ = true then
    matNeg (matId d)
  else matZero d d

private abbrev mkIntKLRMod (F : FieldObj) {n d : Nat}
    (wt : Fin d → (Fin n → Bool))
    (X : Fin n → Fin d → Fin d → Int)
    (T : Fin (n - 1) → Fin d → Fin d → Int)
    (h1 : ∀ (r s : Fin n) (i j : Fin d), matMul (X r) (X s) i j = matMul (X s) (X r) i j)
    (h2 : ∀ (r : Fin n) (i j : Fin d), X r i j ≠ 0 → wordToList (wt i) = wordToList (wt j))
    (h3 : ∀ (r : Fin (n - 1)) (i j : Fin d), T r i j ≠ 0 → wordToList (wt i) = wordToList (swapWord r (wt j)))
    (h4 : ∀ (r s : Fin (n - 1)) (i j : Fin d), (r.val + 1 < s.val ∨ s.val + 1 < r.val) →
      matMul (T r) (T s) i j = matMul (T s) (T r) i j)
    (h5 : ∀ (r : Fin (n - 1)) (s : Fin n) (i j : Fin d),
      matSub (matMul (T r) (X s)) (matMul (X (swapIdx r s)) (T r)) i j = rhs5Mat r s (wt j) i j)
    (h6 : ∀ (r : Fin (n - 1)) (i j : Fin d),
      matMul (T r) (T r) i j = rhs6Mat X r (wt j) i j)
    (h7 : ∀ (r : Fin n) (hr : r.val + 2 < n) (i j : Fin d),
      let r0 : Fin (n - 1) := ⟨r.val, by omega⟩
      let r1 : Fin (n - 1) := ⟨r.val + 1, by omega⟩
      matSub (matMul (matMul (T r1) (T r0)) (T r1))
             (matMul (matMul (T r0) (T r1)) (T r0)) i j = rhs7Mat r.val hr (wt j) i j) :
    KLRMod F n where
  dim := d
  wt := wt
  xOp := fun r => matApply F (X r)
  tauOp := fun r => matApply F (T r)
  x_lin := fun r => matApply_lin F (X r)
  tau_lin := fun r => matApply_lin F (T r)
  x_comm := fun r s u => by
    rw [matApply_comp, matApply_comp]
    have hm : matMul (X r) (X s) = matMul (X s) (X r) := funext fun i => funext fun j => h1 r s i j
    rw [hm]
  x_wt := fun r w u => matApply_wt_preserve F wt (X r) (h2 r) w u
  tau_wt := fun r w u => matApply_wt_swap F wt r (T r) (h3 r) w u
  tau_far_comm := fun r s u hfar => by
    rw [matApply_comp, matApply_comp]
    have hm : matMul (T r) (T s) = matMul (T s) (T r) :=
      funext fun i => funext fun j => h4 r s i j hfar
    rw [hm]
  tau_x_comm := fun r s w u => by
    rw [matApply_comp, matApply_comp, matApply_sub]
    rw [matApply_eq_on_wtProj F wt w _ (rhs5Mat r s w) (fun i j hw => by rw [← hw]; exact h5 r s i j)]
    unfold rhs5Mat
    by_cases hc1 : w ⟨r.val, by omega⟩ = w ⟨r.val + 1, by omega⟩
    · simp only [hc1, ↓reduceIte]
      by_cases hc2 : s.val = r.val
      · simp only [hc2, ↓reduceIte]; rw [← matApply_neg, matApply_id]
      · simp only [hc2, ↓reduceIte]
        by_cases hc3 : s.val = r.val + 1
        · simp only [hc3, ↓reduceIte]; rw [matApply_id]
        · simp only [hc3, ↓reduceIte]; rw [matApply_zero]
    · simp only [hc1, ↓reduceIte]; rw [matApply_zero]
  tau_sq := fun r w u => by
    rw [matApply_comp]
    rw [matApply_eq_on_wtProj F wt w _ (rhs6Mat X r w) (fun i j hw => by rw [← hw]; exact h6 r i j)]
    unfold rhs6Mat
    by_cases hc1 : w ⟨r.val, by omega⟩ = w ⟨r.val + 1, by omega⟩
    · simp only [hc1, ↓reduceIte]; exact matApply_zero F _
    · simp only [hc1, ↓reduceIte]
      split
      · exact (matApply_sub F _ _ _).symm
      · exact (matApply_sub F _ _ _).symm
  tau_braid := fun r hr w u => by
    dsimp only
    rw [matApply_comp, matApply_comp, matApply_comp, matApply_comp, matApply_sub]
    rw [matApply_eq_on_wtProj F wt w _ (rhs7Mat r hr w)
      (fun i j hw => by rw [← hw]; exact h7 ⟨r, by omega⟩ hr i j)]
    unfold rhs7Mat
    split
    · exact matApply_id F _
    · split
      · rw [← matApply_neg, matApply_id]
      · exact matApply_zero F _

private def mkIntKLRHom (F : FieldObj) {n d1 d2 : Nat}
    (M : KLRMod F n) (N : KLRMod F n)
    (wtM : Fin d1 → (Fin n → Bool)) (wtN : Fin d2 → (Fin n → Bool))
    (XM : Fin n → Fin d1 → Fin d1 → Int)
    (TM : Fin (n - 1) → Fin d1 → Fin d1 → Int)
    (XN : Fin n → Fin d2 → Fin d2 → Int)
    (TN : Fin (n - 1) → Fin d2 → Fin d2 → Int)
    (hd1 : M.dim = d1) (hd2 : N.dim = d2)
    (hwtM : ∀ i, M.wt (hd1 ▸ i) = wtM i)
    (hwtN : ∀ i, N.wt (hd2 ▸ i) = wtN i)
    (hXM : ∀ r u, M.xOp r (hd1 ▸ u) = hd1 ▸ matApply F (XM r) u)
    (hTM : ∀ r u, M.tauOp r (hd1 ▸ u) = hd1 ▸ matApply F (TM r) u)
    (hXN : ∀ r u, N.xOp r (hd2 ▸ u) = hd2 ▸ matApply F (XN r) u)
    (hTN : ∀ r u, N.tauOp r (hd2 ▸ u) = hd2 ▸ matApply F (TN r) u)
    (A : Fin d2 → Fin d1 → Int)
    (hwt : ∀ (i : Fin d2) (j : Fin d1), A i j ≠ 0 → wordToList (wtN i) = wordToList (wtM j))
    (hx : ∀ (r : Fin n) (i : Fin d2) (j : Fin d1),
      matMul A (XM r) i j = matMul (XN r) A i j)
    (htau : ∀ (r : Fin (n - 1)) (i : Fin d2) (j : Fin d1),
      matMul A (TM r) i j = matMul (TN r) A i j) :
    KLRHom M N := by
  subst hd1; subst hd2
  exact {
    toFun := matApply F A
    lin := matApply_lin F A
    map_wt := fun w u => by
      funext i; unfold matApply wtProj
      rw [hwtN i]
      by_cases hi : wordToList (wtN i) = wordToList w
      · simp only [hi, ↓reduceIte]
        apply finSum_congr F; intro j
        rw [hwtM j]
        by_cases hij : A i j = 0
        · simp [hij, evalInt_zero, f_zero_mul]
        · have hwj : wordToList (wtM j) = wordToList w := (hwt i j hij).symm.trans hi
          simp [hwj]
      · simp only [hi, ↓reduceIte]
        rw [finSum_congr F (g := fun _ => F.zero)]
        · exact finSum_zero F _
        · intro j
          rw [hwtM j]
          by_cases hij : A i j = 0
          · simp [hij, evalInt_zero, f_zero_mul]
          · have hwj : wordToList (wtM j) ≠ wordToList w := fun h => hi ((hwt i j hij).trans h)
            simp [hwj, f_mul_zero]
    map_x := fun r u => by
      rw [hXM r u, hXN r, matApply_comp, matApply_comp]
      have hm : matMul A (XM r) = matMul (XN r) A := funext fun i => funext fun j => hx r i j
      rw [hm]
    map_tau := fun r u => by
      rw [hTM r u, hTN r, matApply_comp, matApply_comp]
      have hm : matMul A (TM r) = matMul (TN r) A := funext fun i => funext fun j => htau r i j
      rw [hm]
  }

private theorem matApply_basis_single_pos (F : FieldObj) {d1 d2 : Nat}
    (A : Fin d2 → Fin d1 → Int) (k : Fin d1) (r : Fin d2)
    (hA : ∀ i : Fin d2, A i k = if i = r then 1 else 0) :
    matApply F A (basisVec F d1 k) = basisVec F d2 r := by
  rw [matApply_basis]; funext i; rw [hA i]; unfold basisVec
  by_cases h : i = r
  · simp [h, evalInt_one]
  · simp [h, evalInt_zero]

private theorem matApply_basis_single_neg (F : FieldObj) {d1 d2 : Nat}
    (A : Fin d2 → Fin d1 → Int) (k : Fin d1) (r : Fin d2)
    (hA : ∀ i : Fin d2, A i k = if i = r then -1 else 0) :
    matApply F A (basisVec F d1 k) = vecSub F (vecZero F d2) (basisVec F d2 r) := by
  rw [matApply_basis]; funext i; rw [hA i]; unfold vecSub vecZero basisVec
  by_cases h : i = r
  · simp [h, f_zero_sub, evalInt_neg, evalInt_one]
  · simp [h, f_sub_zero, evalInt_zero]

/-! ## Section 3: Concrete Field `F_2` and General Simple Modules -/

private def fieldF2 : FieldObj where
  K := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private theorem isSimple_dim_one {F : FieldObj} {n : Nat} (M : KLRMod F n) (hd : M.dim = 1) :
    IsSimpleKLRMod M := by
  refine ⟨by omega, fun U => ?_⟩
  cases Classical.em (∀ u, U.mem u → u = vecZero F M.dim) with
  | inl hzero => exact Or.inl hzero
  | inr hnz =>
    right
    have hex : ∃ u, U.mem u ∧ u ≠ vecZero F M.dim := by
      cases Classical.em (∃ u, U.mem u ∧ u ≠ vecZero F M.dim) with
      | inl h => exact h
      | inr hno =>
        exfalso; apply hnz; intro u hu
        cases Classical.em (u = vecZero F M.dim) with
        | inl heq => exact heq
        | inr hne => exact False.elim (hno ⟨u, hu, hne⟩)
    obtain ⟨u, hu, hne⟩ := hex
    have hu0 : u ⟨0, by omega⟩ ≠ F.zero := by
      intro h0; apply hne; funext i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi, h0]; rfl
    intro v
    have hv : v = vecSmul F (F.mul (v ⟨0, by omega⟩) (F.inv (u ⟨0, by omega⟩))) u := by
      funext i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi]; unfold vecSmul; rw [F.mul_assoc, f_inv_mul_cancel F hu0, f_mul_one]
    rw [hv]; exact U.smul_mem _ u hu

private def wtL1 (b : Bool) : Fin 1 → (Fin 1 → Bool) := fun _ _ => b
private def xL1 : Fin 1 → Fin 1 → Fin 1 → Int := fun _ => matZero 1 1
private def tL1 : Fin 0 → Fin 1 → Fin 1 → Int := fun r => Fin.elim0 r

private abbrev modL1 (F : FieldObj) (b : Bool) : KLRMod F 1 :=
  mkIntKLRMod F (wtL1 b) xL1 tL1
    (by decide) (by cases b <;> decide) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
    (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r hr => by omega)

private theorem isSimple_modL1 (F : FieldObj) (b : Bool) : IsSimpleKLRMod (modL1 F b) :=
  isSimple_dim_one (modL1 F b) rfl

private def wtL2 (b : Bool) : Fin 2 → (Fin 2 → Bool) := fun _ _ => b
private def xL2 : Fin 2 → Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 1, 0 => -1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with | 1, 0 => 1 | _, _ => 0
private def tL2 : Fin 1 → Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 0, 1 => 1 | _, _ => 0

private abbrev modL2 (F : FieldObj) (b : Bool) : KLRMod F (1 + 1) :=
  mkIntKLRMod F (wtL2 b) xL2 tL2
    (by decide) (by cases b <;> decide) (by cases b <;> decide) (by decide)
    (by cases b <;> decide) (by cases b <;> decide) (fun r hr => by omega)

private theorem modL2_x1_e0 (F : FieldObj) (b : Bool) :
    (modL2 F b).xOp (1 : Fin 2) (basisVec F 2 (0 : Fin 2)) = basisVec F 2 (1 : Fin 2) :=
  matApply_basis_single_pos F (xL2 (1 : Fin 2)) (0 : Fin 2) (1 : Fin 2) (by decide)

private theorem modL2_t0_e1 (F : FieldObj) (b : Bool) :
    (modL2 F b).tauOp (0 : Fin 1) (basisVec F 2 (1 : Fin 2)) = basisVec F 2 (0 : Fin 2) :=
  matApply_basis_single_pos F (tL2 (0 : Fin 1)) (1 : Fin 2) (0 : Fin 2) (by decide)

private theorem isSimple_modL2 (F : FieldObj) (b : Bool) : IsSimpleKLRMod (modL2 F b) := by
  refine ⟨Nat.zero_lt_succ _, fun U => ?_⟩
  cases Classical.em (∀ u, U.mem u → u = vecZero F 2) with
  | inl hz => exact Or.inl hz
  | inr hnz =>
    right
    have hex : ∃ u, U.mem u ∧ u ≠ vecZero F 2 := by
      cases Classical.em (∃ u, U.mem u ∧ u ≠ vecZero F 2) with
      | inl h => exact h
      | inr hno =>
        exfalso; apply hnz; intro u hu
        cases Classical.em (u = vecZero F 2) with
        | inl heq => exact heq
        | inr hne => exact False.elim (hno ⟨u, hu, hne⟩)
    obtain ⟨u, hu, hne⟩ := hex
    have he1 : U.mem (basisVec F 2 (1 : Fin 2)) := by
      cases Classical.em (u (0 : Fin 2) = F.zero) with
      | inl h0 =>
        have h1 : u (1 : Fin 2) ≠ F.zero := by
          intro h1; apply hne; funext i
          revert i; exact fin2_forall h0 h1
        have hu_eq : u = vecSmul F (u (1 : Fin 2)) (basisVec F 2 (1 : Fin 2)) := by
          funext i; apply fin2_forall _ _ i
          · rw [h0]; unfold vecSmul basisVec; simp [f_mul_zero]
          · unfold vecSmul basisVec; simp [f_mul_one]
        have hsm := U.smul_mem (F.inv (u (1 : Fin 2))) _ (hu_eq ▸ hu)
        rw [vecSmul_smul, f_inv_mul_cancel F h1, vecSmul_one] at hsm
        exact hsm
      | inr h0 =>
        have hx := U.x_mem (1 : Fin 2) u hu
        have hxu : (modL2 F b).xOp (1 : Fin 2) u =
            vecSmul F (u (0 : Fin 2)) (basisVec F 2 (1 : Fin 2)) := by
          funext i; apply fin2_forall _ _ i
          · change finSum F 2 (fun j => F.mul (evalInt F (xL2 (1 : Fin 2) (0 : Fin 2) j)) (u j)) = _
            simp [finSum, xL2, evalInt_zero, f_zero_mul, F.zero_add, vecSmul, basisVec, f_mul_zero]
          · change finSum F 2 (fun j => F.mul (evalInt F (xL2 (1 : Fin 2) (1 : Fin 2) j)) (u j)) = _
            simp [finSum, xL2, evalInt_zero, evalInt_one, f_zero_mul, F.one_mul,
                  F.zero_add, f_add_zero, vecSmul, basisVec, f_mul_one]
        rw [hxu] at hx
        have hsm := U.smul_mem (F.inv (u (0 : Fin 2))) _ hx
        rw [vecSmul_smul, f_inv_mul_cancel F h0, vecSmul_one] at hsm
        exact hsm
    have he0 : U.mem (basisVec F 2 (0 : Fin 2)) := by
      have ht := U.tau_mem (0 : Fin 1) _ he1
      rw [modL2_t0_e1] at ht; exact ht
    exact submod_all_of_basis U (fin2_forall he0 he1)

private theorem isConv_modL2 (F : FieldObj) (b : Bool) :
    IsConvolutionProduct (modL1 F b) (modL1 F b) (modL2 F b) := by
  let univ : ParabolicBilinear (modL1 F b) (modL1 F b) (modL2 F b) := {
    toFun := fun u v => vecSmul F (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) (basisVec F 2 (1 : Fin 2))
    lin_left := fun v =>
      ⟨fun u1 u2 => by funext i; dsimp only; unfold vecSmul vecAdd; rw [f_right_distrib, f_right_distrib],
       fun c u => by funext i; dsimp only; unfold vecSmul; rw [F.mul_assoc c (u (0 : Fin 1)), F.mul_assoc c]⟩
    lin_right := fun u =>
      ⟨fun v1 v2 => by funext i; dsimp only; unfold vecSmul vecAdd; rw [F.left_distrib, f_right_distrib],
       fun c v => by funext i; dsimp only; unfold vecSmul; rw [← F.mul_assoc (u (0 : Fin 1)) c (v (0 : Fin 1)), F.mul_comm (u (0 : Fin 1)) c, F.mul_assoc c (u (0 : Fin 1)) (v (0 : Fin 1)), F.mul_assoc c]⟩
    map_wt := fun w1 w2 u v => by
      funext i; unfold wtProj vecSmul basisVec
      change F.mul (F.mul (if wordToList (wtL1 b (0 : Fin 1)) = wordToList w1 then u (0 : Fin 1) else F.zero)
                          (if wordToList (wtL1 b (0 : Fin 1)) = wordToList w2 then v (0 : Fin 1) else F.zero))
                   (if i = (1 : Fin 2) then F.one else F.zero) =
             if wordToList (wtL2 b i) = wordToList (concatWord w1 w2) then
               F.mul (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) (if i = (1 : Fin 2) then F.one else F.zero)
             else F.zero
      have hw : wordToList (concatWord w1 w2) = wordToList (wtL2 b i) ↔
          wordToList (wtL1 b (0 : Fin 1)) = wordToList w1 ∧
          wordToList (wtL1 b (0 : Fin 1)) = wordToList w2 := by
        simp only [wordToList, concatWord, wtL2, wtL1, List.cons.injEq, and_true]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
      by_cases h1 : wordToList (wtL1 b (0 : Fin 1)) = wordToList w1
      · by_cases h2 : wordToList (wtL1 b (0 : Fin 1)) = wordToList w2
        · have hc : wordToList (wtL2 b i) = wordToList (concatWord w1 w2) := (hw.mpr ⟨h1, h2⟩).symm
          rw [if_pos h1, if_pos h2, if_pos hc]
        · have hc : wordToList (wtL2 b i) ≠ wordToList (concatWord w1 w2) :=
            fun h => h2 (hw.mp h.symm).2
          rw [if_pos h1, if_neg h2, if_neg hc, f_mul_zero, f_zero_mul]
      · have hc : wordToList (wtL2 b i) ≠ wordToList (concatWord w1 w2) :=
          fun h => h1 (hw.mp h.symm).1
        rw [if_neg h1, if_neg hc, f_zero_mul, f_zero_mul]
    map_x_left := fun r u v => by
      apply fin1_forall (P := fun r => _) _ r
      have h0 : (modL1 F b).xOp (0 : Fin 1) u = vecZero F 1 := matApply_zero F u
      rw [h0]
      change vecSmul F (F.mul F.zero (v (0 : Fin 1))) _ =
        (modL2 F b).xOp (0 : Fin 2) (vecSmul F _ (basisVec F 2 (1 : Fin 2)))
      rw [f_zero_mul, vecSmul_zero_scalar, ((modL2 F b).x_lin (0 : Fin 2)).2]
      have hx0 : (modL2 F b).xOp (0 : Fin 2) (basisVec F 2 (1 : Fin 2)) = vecZero F 2 := by
        change matApply F (xL2 (0 : Fin 2)) (basisVec F 2 (1 : Fin 2)) = vecZero F 2
        rw [matApply_basis]; funext i; revert i; exact fin2_forall (evalInt_zero F) (evalInt_zero F)
      rw [hx0, vecSmul_zero_vec]
    map_x_right := fun r u v => by
      apply fin1_forall (P := fun r => _) _ r
      have h0 : (modL1 F b).xOp (0 : Fin 1) v = vecZero F 1 := matApply_zero F v
      rw [h0]
      change vecSmul F (F.mul (u (0 : Fin 1)) F.zero) _ =
        (modL2 F b).xOp (1 : Fin 2) (vecSmul F _ (basisVec F 2 (1 : Fin 2)))
      rw [f_mul_zero, vecSmul_zero_scalar, ((modL2 F b).x_lin (1 : Fin 2)).2]
      have hx1 : (modL2 F b).xOp (1 : Fin 2) (basisVec F 2 (1 : Fin 2)) = vecZero F 2 := by
        change matApply F (xL2 (1 : Fin 2)) (basisVec F 2 (1 : Fin 2)) = vecZero F 2
        rw [matApply_basis]; funext i; revert i; exact fin2_forall (evalInt_zero F) (evalInt_zero F)
      rw [hx1, vecSmul_zero_vec]
    map_tau_left := fun r => Fin.elim0 r
    map_tau_right := fun r => Fin.elim0 r
  }
  refine ⟨univ, fun N f => ?_⟩
  let e1 : Fin 1 → F.K := basisVec F 1 (0 : Fin 1)
  let b1 : Fin N.dim → F.K := f.toFun e1 e1
  let b0 : Fin N.dim → F.K := N.tauOp (0 : Fin 1) b1
  let wbb : Fin (1 + 1) → Bool := fun _ => b
  have hb1_wt : wtProj F N.wt wbb b1 = b1 := by
    have hc : concatWord (fun _ : Fin 1 => b) (fun _ : Fin 1 => b) = wbb := by
      funext k; unfold concatWord wbb; by_cases h : k.val < 1 <;> simp [h]
    have h1 : wtProj F (modL1 F b).wt (fun _ => b) e1 = e1 := by
      funext i; apply fin1_forall _ i; unfold wtProj
      change (if wordToList (fun _ : Fin 1 => b) = wordToList (fun _ : Fin 1 => b) then e1 (0 : Fin 1) else F.zero) = e1 (0 : Fin 1)
      simp
    have hm := f.map_wt (fun _ => b) (fun _ => b) e1 e1
    rw [h1, hc] at hm; exact hm.symm
  have hb0_wt : wtProj F N.wt wbb b0 = b0 := by
    have hsw : swapWord (0 : Fin 1) wbb = wbb := by
      funext k; unfold swapWord wbb
      by_cases h1 : k.val = 0
      · simp [h1]
      · by_cases h2 : k.val = 1 <;> simp [h1, h2]
    have ht := N.tau_wt (0 : Fin 1) wbb b1
    rw [hb1_wt, hsw] at ht; exact ht.symm
  have hb1_x0 : N.xOp (0 : Fin 2) b1 = vecZero F N.dim := by
    have hm : N.xOp (0 : Fin 2) b1 = f.toFun ((modL1 F b).xOp (0 : Fin 1) e1) e1 := (f.map_x_left (0 : Fin 1) e1 e1).symm
    have hx : (modL1 F b).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, hx]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb1_x1 : N.xOp (1 : Fin 2) b1 = vecZero F N.dim := by
    have hm : N.xOp (1 : Fin 2) b1 = f.toFun e1 ((modL1 F b).xOp (0 : Fin 1) e1) := (f.map_x_right (0 : Fin 1) e1 e1).symm
    have hx : (modL1 F b).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, hx]; exact isLinearOp_map_zero F (f.lin_right e1)
  have hb0_x0 : N.xOp (0 : Fin 2) b0 = vecSub F (vecZero F N.dim) b1 := by
    have h := N.tau_x_comm (0 : Fin 1) (1 : Fin 2) wbb b1
    rw [hb1_wt, hb1_x1, isLinearOp_map_zero F (N.tau_lin (0 : Fin 1))] at h
    have hsw : swapIdx (0 : Fin 1) (1 : Fin 2) = (0 : Fin 2) := rfl
    rw [hsw] at h
    simp only [wbb, ↓reduceIte] at h
    change vecSub F (vecZero F N.dim) (N.xOp (0 : Fin 2) b0) = b1 at h
    funext i; have hi := congrFun h i
    unfold vecSub vecZero at hi ⊢; rw [f_zero_sub] at hi ⊢; rw [← hi, f_neg_neg]
  have hb0_x1 : N.xOp (1 : Fin 2) b0 = b1 := by
    have h := N.tau_x_comm (0 : Fin 1) (0 : Fin 2) wbb b1
    rw [hb1_wt, hb1_x0, isLinearOp_map_zero F (N.tau_lin (0 : Fin 1))] at h
    have hsw : swapIdx (0 : Fin 1) (0 : Fin 2) = (1 : Fin 2) := rfl
    rw [hsw] at h
    simp only [wbb, ↓reduceIte] at h
    change vecSub F (vecZero F N.dim) (N.xOp (1 : Fin 2) b0) = vecSub F (vecZero F N.dim) b1 at h
    funext i; have hi := congrFun h i
    unfold vecSub vecZero at hi; rw [f_zero_sub, f_zero_sub] at hi
    rw [← f_neg_neg F (N.xOp (1 : Fin 2) b0 i), hi, f_neg_neg]
  have hb0_t0 : N.tauOp (0 : Fin 1) b0 = vecZero F N.dim := by
    have h := N.tau_sq (0 : Fin 1) wbb b1
    rw [hb1_wt] at h; simp only [wbb, ↓reduceIte] at h; exact h
  let phiFun : (Fin 2 → F.K) → (Fin N.dim → F.K) :=
    fun u => vecAdd F (vecSmul F (u (0 : Fin 2)) b0) (vecSmul F (u (1 : Fin 2)) b1)
  have hphi_lin : IsLinearOp F phiFun :=
    ⟨fun u v => by funext i; unfold phiFun vecAdd vecSmul; rw [f_right_distrib, f_right_distrib, f_add_four],
     fun c u => by funext i; unfold phiFun vecAdd vecSmul; rw [F.left_distrib, F.mul_assoc, F.mul_assoc]⟩
  have hphi_e0 : phiFun (basisVec F 2 (0 : Fin 2)) = b0 := by
    funext i; unfold phiFun basisVec vecAdd vecSmul; simp [F.one_mul, f_zero_mul, f_add_zero]
  have hphi_e1 : phiFun (basisVec F 2 (1 : Fin 2)) = b1 := by
    funext i; unfold phiFun basisVec vecAdd vecSmul; simp [F.one_mul, f_zero_mul, F.zero_add]
  let phi : KLRHom (modL2 F b) N := {
    toFun := phiFun
    lin := hphi_lin
    map_wt := fun w u => by
      have hlin1 : IsLinearOp F (fun x => phiFun (wtProj F (modL2 F b).wt w x)) :=
        ⟨fun x y => by
          dsimp only
          have hwt : wtProj F (modL2 F b).wt w (vecAdd F x y) =
              vecAdd F (wtProj F (modL2 F b).wt w x) (wtProj F (modL2 F b).wt w y) := by
            funext i; unfold wtProj vecAdd
            by_cases h : wordToList ((modL2 F b).wt i) = wordToList w <;> simp [h, F.zero_add]
          rw [hwt, hphi_lin.1],
         fun c x => by
          dsimp only
          have hwt : wtProj F (modL2 F b).wt w (vecSmul F c x) =
              vecSmul F c (wtProj F (modL2 F b).wt w x) := by
            funext i; unfold wtProj vecSmul
            by_cases h : wordToList ((modL2 F b).wt i) = wordToList w <;> simp [h, f_mul_zero]
          rw [hwt, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => wtProj F N.wt w (phiFun x)) :=
        ⟨fun x y => by
          dsimp only
          rw [hphi_lin.1]; funext i; unfold wtProj vecAdd
          by_cases h : wordToList (N.wt i) = wordToList w <;> simp [h, F.zero_add],
         fun c x => by
          dsimp only
          rw [hphi_lin.2]; funext i; unfold wtProj vecSmul
          by_cases h : wordToList (N.wt i) = wordToList w <;> simp [h, f_mul_zero]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      intro j
      by_cases hw : wordToList wbb = wordToList w
      · have hwtj : wtProj F (modL2 F b).wt w (basisVec F 2 j) = basisVec F 2 j := by
          funext i; unfold wtProj; have hi : wordToList ((modL2 F b).wt i) = wordToList w := hw; simp [hi]
        rw [hwtj]
        have hweq : wbb = w := funext ((wordToList_eq_iff _ _).mp hw)
        rw [← hweq]
        clear hwtj; revert j; exact fin2_forall (by rw [hphi_e0, hb0_wt]) (by rw [hphi_e1, hb1_wt])
      · have hwtj : wtProj F (modL2 F b).wt w (basisVec F 2 j) = vecZero F 2 := by
          funext i; unfold wtProj; have hi : wordToList ((modL2 F b).wt i) ≠ wordToList w := hw; simp [hi]; rfl
        rw [hwtj, isLinearOp_map_zero F hphi_lin]
        have hproj : ∀ v, wtProj F N.wt wbb v = v → wtProj F N.wt w v = vecZero F N.dim := by
          intro v hv; funext i; have hvi := congrFun hv i; unfold wtProj at hvi ⊢
          by_cases h1 : wordToList (N.wt i) = wordToList wbb
          · have h2 : wordToList (N.wt i) ≠ wordToList w := fun h => hw (h1.symm.trans h)
            simp [h2]; rfl
          · simp only [h1, ↓reduceIte] at hvi
            by_cases h2 : wordToList (N.wt i) = wordToList w
            · simp only [h2, ↓reduceIte]; exact hvi.symm
            · simp only [h2, ↓reduceIte]; rfl
        clear hwtj; revert j; exact fin2_forall (by rw [hphi_e0, hproj b0 hb0_wt]) (by rw [hphi_e1, hproj b1 hb1_wt])
    map_x := fun r u => by
      have hlin1 : IsLinearOp F (fun x => phiFun ((modL2 F b).xOp r x)) :=
        ⟨fun x y => by dsimp only; rw [(matApply_lin F (xL2 r)).1, hphi_lin.1],
         fun c x => by dsimp only; rw [(matApply_lin F (xL2 r)).2, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => N.xOp r (phiFun x)) :=
        ⟨fun x y => by dsimp only; rw [hphi_lin.1, (N.x_lin r).1],
         fun c x => by dsimp only; rw [hphi_lin.2, (N.x_lin r).2]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      intro j
      apply fin2_forall (P := fun r => _) _ _ r
      · apply fin2_forall (P := fun j => _) _ _ j
        · have h0 : (modL2 F b).xOp (0 : Fin 2) (basisVec F 2 (0 : Fin 2)) =
              vecSub F (vecZero F 2) (basisVec F 2 (1 : Fin 2)) :=
            matApply_basis_single_neg F (xL2 (0 : Fin 2)) (0 : Fin 2) (1 : Fin 2) (by decide)
          rw [h0, isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_e1, hphi_e0, hb0_x0]
        · have h0 : (modL2 F b).xOp (0 : Fin 2) (basisVec F 2 (1 : Fin 2)) = vecZero F 2 := by
            change matApply F (xL2 (0 : Fin 2)) _ = _; rw [matApply_basis]
            funext i; revert i; exact fin2_forall (evalInt_zero F) (evalInt_zero F)
          rw [h0, isLinearOp_map_zero F hphi_lin, hphi_e1, hb1_x0]
      · apply fin2_forall (P := fun j => _) _ _ j
        · rw [modL2_x1_e0, hphi_e1, hphi_e0, hb0_x1]
        · have h0 : (modL2 F b).xOp (1 : Fin 2) (basisVec F 2 (1 : Fin 2)) = vecZero F 2 := by
            change matApply F (xL2 (1 : Fin 2)) _ = _; rw [matApply_basis]
            funext i; revert i; exact fin2_forall (evalInt_zero F) (evalInt_zero F)
          rw [h0, isLinearOp_map_zero F hphi_lin, hphi_e1, hb1_x1]
    map_tau := fun r u => by
      apply fin1_forall (P := fun r => _) _ r
      have hlin1 : IsLinearOp F (fun x => phiFun ((modL2 F b).tauOp (0 : Fin 1) x)) :=
        ⟨fun x y => by dsimp only; rw [(matApply_lin F (tL2 (0 : Fin 1))).1, hphi_lin.1],
         fun c x => by dsimp only; rw [(matApply_lin F (tL2 (0 : Fin 1))).2, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => N.tauOp (0 : Fin 1) (phiFun x)) :=
        ⟨fun x y => by dsimp only; rw [hphi_lin.1, (N.tau_lin (0 : Fin 1)).1],
         fun c x => by dsimp only; rw [hphi_lin.2, (N.tau_lin (0 : Fin 1)).2]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      apply fin2_forall
      · have h0 : (modL2 F b).tauOp (0 : Fin 1) (basisVec F 2 (0 : Fin 2)) = vecZero F 2 := by
          change matApply F (tL2 (0 : Fin 1)) _ = _; rw [matApply_basis]
          funext i; revert i; exact fin2_forall (evalInt_zero F) (evalInt_zero F)
        rw [h0, isLinearOp_map_zero F hphi_lin, hphi_e0, hb0_t0]
      · rw [modL2_t0_e1, hphi_e0, hphi_e1]
  }
  refine ⟨phi, ?_, ?_⟩
  · intro u v
    have hu : u = vecSmul F (u (0 : Fin 1)) e1 := by
      funext i; apply fin1_forall _ i; unfold vecSmul e1 basisVec; simp [f_mul_one]
    have hv : v = vecSmul F (v (0 : Fin 1)) e1 := by
      funext i; apply fin1_forall _ i; unfold vecSmul e1 basisVec; simp [f_mul_one]
    change phiFun (vecSmul F (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) (basisVec F 2 (1 : Fin 2))) = f.toFun u v
    rw [hphi_lin.2, hphi_e1]
    symm
    calc f.toFun u v = f.toFun (vecSmul F (u (0 : Fin 1)) e1) (vecSmul F (v (0 : Fin 1)) e1) := by rw [← hu, ← hv]
      _ = vecSmul F (u (0 : Fin 1)) (f.toFun e1 (vecSmul F (v (0 : Fin 1)) e1)) := (f.lin_left _).2 _ _
      _ = vecSmul F (u (0 : Fin 1)) (vecSmul F (v (0 : Fin 1)) (f.toFun e1 e1)) := by congr 1; exact (f.lin_right e1).2 _ _
      _ = vecSmul F (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) b1 := vecSmul_smul F _ _ _
  · intro psi hpsi m
    apply linearOp_eq_on_basis F psi.lin phi.lin _ m
    have hpsi_e1 : psi.toFun (basisVec F 2 (1 : Fin 2)) = b1 := by
      have h := hpsi e1 e1
      have hu1 : univ.toFun e1 e1 = basisVec F 2 (1 : Fin 2) := by
        change vecSmul F (F.mul F.one F.one) (basisVec F 2 (1 : Fin 2)) = _
        rw [F.one_mul, vecSmul_one]
      rw [hu1] at h; exact h
    apply fin2_forall
    · rw [show phi.toFun (basisVec F 2 (0 : Fin 2)) = b0 from hphi_e0, ← modL2_t0_e1 F b, psi.map_tau, hpsi_e1]
    · rw [hpsi_e1, show phi.toFun (basisVec F 2 (1 : Fin 2)) = b1 from hphi_e1]

private theorem isRealSimple_modL1 (F : FieldObj) (b : Bool) : IsRealSimple (modL1 F b) :=
  ⟨isSimple_modL1 F b, modL2 F b, isConv_modL2 F b, isSimple_modL2 F b⟩

/-! ## Section 4: Part (1) Positive Baseline `L(alpha_2) o L(alpha_1)` -/

private def wtPos : Fin 2 → (Fin 2 → Bool)
  | ⟨0, _⟩ => fun k => if k.val = 0 then true else false
  | ⟨1, _⟩ => fun k => if k.val = 0 then false else true

private def xPos : Fin 2 → Fin 2 → Fin 2 → Int := fun _ => matZero 2 2
private def tPos : Fin 1 → Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 1, 0 => 1 | _, _ => 0

private abbrev modPos (F : FieldObj) : KLRMod F (1 + 1) :=
  mkIntKLRMod F wtPos xPos tPos
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun r hr => by omega)

private def wtA12 : Fin 1 → (Fin 2 → Bool) := fun _ k => if k.val = 0 then false else true
private def wtA21 : Fin 1 → (Fin 2 → Bool) := fun _ k => if k.val = 0 then true else false
private def xOne2 : Fin 2 → Fin 1 → Fin 1 → Int := fun _ => matZero 1 1
private def tOne2 : Fin 1 → Fin 1 → Fin 1 → Int := fun _ => matZero 1 1

private abbrev modA12 (F : FieldObj) : KLRMod F (1 + 1) :=
  mkIntKLRMod F wtA12 xOne2 tOne2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun r hr => by omega)

private abbrev modA21 (F : FieldObj) : KLRMod F (1 + 1) :=
  mkIntKLRMod F wtA21 xOne2 tOne2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun r hr => by omega)

private def iotaPosMat : Fin 2 → Fin 1 → Int := fun i j => match i.val, j.val with | 1, 0 => 1 | _, _ => 0
private def piPosMat : Fin 1 → Fin 2 → Int := fun i j => match i.val, j.val with | 0, 0 => 1 | _, _ => 0

private def iotaPos (F : FieldObj) : KLRHom (modA12 F) (modPos F) :=
  mkIntKLRHom F (modA12 F) (modPos F) wtA12 wtPos xOne2 tOne2 xPos tPos
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    iotaPosMat (by decide) (by decide) (by decide)

private def piPos (F : FieldObj) : KLRHom (modPos F) (modA21 F) :=
  mkIntKLRHom F (modPos F) (modA21 F) wtPos wtA21 xPos tPos xOne2 tOne2
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    piPosMat (by decide) (by decide) (by decide)

private theorem isConv_modPos (F : FieldObj) :
    IsConvolutionProduct (modL1 F true) (modL1 F false) (modPos F) := by
  let univ : ParabolicBilinear (modL1 F true) (modL1 F false) (modPos F) := {
    toFun := fun u v => vecSmul F (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) (basisVec F 2 (0 : Fin 2))
    lin_left := fun v =>
      ⟨fun u1 u2 => by funext i; dsimp only; unfold vecSmul vecAdd; rw [f_right_distrib, f_right_distrib],
       fun c u => by funext i; dsimp only; unfold vecSmul; rw [F.mul_assoc c (u (0 : Fin 1)), F.mul_assoc c]⟩
    lin_right := fun u =>
      ⟨fun v1 v2 => by funext i; dsimp only; unfold vecSmul vecAdd; rw [F.left_distrib, f_right_distrib],
       fun c v => by funext i; dsimp only; unfold vecSmul; rw [← F.mul_assoc (u (0 : Fin 1)) c (v (0 : Fin 1)), F.mul_comm (u (0 : Fin 1)) c, F.mul_assoc c (u (0 : Fin 1)) (v (0 : Fin 1)), F.mul_assoc c]⟩
    map_wt := fun w1 w2 u v => by
      funext i; apply fin2_forall _ _ i
      · change F.mul (F.mul (if wordToList (wtL1 true (0 : Fin 1)) = wordToList w1 then u (0 : Fin 1) else F.zero)
                            (if wordToList (wtL1 false (0 : Fin 1)) = wordToList w2 then v (0 : Fin 1) else F.zero)) F.one =
               if wordToList (wtPos (0 : Fin 2)) = wordToList (concatWord w1 w2) then
                 F.mul (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) F.one
               else F.zero
        have hw : wordToList (concatWord w1 w2) = wordToList (wtPos (0 : Fin 2)) ↔
            wordToList (wtL1 true (0 : Fin 1)) = wordToList w1 ∧
            wordToList (wtL1 false (0 : Fin 1)) = wordToList w2 := by
          simp only [wordToList, concatWord, wtPos, wtL1, List.cons.injEq, and_true]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
        by_cases h1 : wordToList (wtL1 true (0 : Fin 1)) = wordToList w1
        · by_cases h2 : wordToList (wtL1 false (0 : Fin 1)) = wordToList w2
          · have hc : wordToList (wtPos (0 : Fin 2)) = wordToList (concatWord w1 w2) := (hw.mpr ⟨h1, h2⟩).symm
            simp [h1, h2, hc]
          · have hc : wordToList (wtPos (0 : Fin 2)) ≠ wordToList (concatWord w1 w2) :=
              fun h => h2 (hw.mp h.symm).2
            simp [h1, h2, hc, f_mul_zero, f_zero_mul]
        · have hc : wordToList (wtPos (0 : Fin 2)) ≠ wordToList (concatWord w1 w2) :=
            fun h => h1 (hw.mp h.symm).1
          simp [h1, hc, f_zero_mul]
      · unfold wtProj vecSmul basisVec
        by_cases h : wordToList ((modPos F).wt (1 : Fin 2)) = wordToList (concatWord w1 w2) <;>
          simp [h, f_mul_zero]
    map_x_left := fun r u v => by
      apply fin1_forall (P := fun r => _) _ r
      have h0 : (modL1 F true).xOp (0 : Fin 1) u = vecZero F 1 := matApply_zero F u
      rw [h0]
      change vecSmul F (F.mul F.zero (v (0 : Fin 1))) _ = matApply F (matZero 2 2) _
      rw [f_zero_mul, vecSmul_zero_scalar, matApply_zero]
    map_x_right := fun r u v => by
      apply fin1_forall (P := fun r => _) _ r
      have h0 : (modL1 F false).xOp (0 : Fin 1) v = vecZero F 1 := matApply_zero F v
      rw [h0]
      change vecSmul F (F.mul (u (0 : Fin 1)) F.zero) _ = matApply F (matZero 2 2) _
      rw [f_mul_zero, vecSmul_zero_scalar, matApply_zero]
    map_tau_left := fun r => Fin.elim0 r
    map_tau_right := fun r => Fin.elim0 r
  }
  refine ⟨univ, fun N f => ?_⟩
  let e1 : Fin 1 → F.K := basisVec F 1 (0 : Fin 1)
  let b0 : Fin N.dim → F.K := f.toFun e1 e1
  let b1 : Fin N.dim → F.K := N.tauOp (0 : Fin 1) b0
  let w21 : Fin (1 + 1) → Bool := wtPos (0 : Fin 2)
  let w12 : Fin (1 + 1) → Bool := wtPos (1 : Fin 2)
  have hb0_wt : wtProj F N.wt w21 b0 = b0 := by
    have hc : concatWord (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) = w21 := by
      funext k; revert k; exact fin2_forall rfl rfl
    have h1 : wtProj F (modL1 F true).wt (fun _ => true) e1 = e1 := by
      funext i; apply fin1_forall _ i; unfold wtProj
      change (if wordToList (fun _ : Fin 1 => true) = wordToList (fun _ : Fin 1 => true) then e1 (0 : Fin 1) else F.zero) = e1 (0 : Fin 1)
      simp
    have h2 : wtProj F (modL1 F false).wt (fun _ => false) e1 = e1 := by
      funext i; apply fin1_forall _ i; unfold wtProj
      change (if wordToList (fun _ : Fin 1 => false) = wordToList (fun _ : Fin 1 => false) then e1 (0 : Fin 1) else F.zero) = e1 (0 : Fin 1)
      simp
    have hm := f.map_wt (fun _ => true) (fun _ => false) e1 e1
    rw [h1, h2, hc] at hm; exact hm.symm
  have hb1_wt : wtProj F N.wt w12 b1 = b1 := by
    have hsw : swapWord (0 : Fin 1) w21 = w12 := by funext k; revert k; exact fin2_forall rfl rfl
    have ht := N.tau_wt (0 : Fin 1) w21 b0
    rw [hb0_wt, hsw] at ht; exact ht.symm
  have hb0_x0 : N.xOp (0 : Fin 2) b0 = vecZero F N.dim := by
    have hm : N.xOp (0 : Fin 2) b0 = f.toFun ((modL1 F true).xOp (0 : Fin 1) e1) e1 := (f.map_x_left (0 : Fin 1) e1 e1).symm
    have hx : (modL1 F true).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, hx]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb0_x1 : N.xOp (1 : Fin 2) b0 = vecZero F N.dim := by
    have hm : N.xOp (1 : Fin 2) b0 = f.toFun e1 ((modL1 F false).xOp (0 : Fin 1) e1) := (f.map_x_right (0 : Fin 1) e1 e1).symm
    have hx : (modL1 F false).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, hx]; exact isLinearOp_map_zero F (f.lin_right e1)
  have hb1_x0 : N.xOp (0 : Fin 2) b1 = vecZero F N.dim := by
    have h := N.tau_x_comm (0 : Fin 1) (1 : Fin 2) w21 b0
    rw [hb0_wt, hb0_x1, isLinearOp_map_zero F (N.tau_lin (0 : Fin 1))] at h
    have hsw : swapIdx (0 : Fin 1) (1 : Fin 2) = (0 : Fin 2) := rfl
    rw [hsw] at h
    have hne : w21 ⟨(0 : Fin 1).val, by omega⟩ ≠ w21 ⟨(0 : Fin 1).val + 1, by omega⟩ := by decide
    simp only [hne, ↓reduceIte] at h
    funext i; exact (f_eq_of_sub_eq_zero F (congrFun h i)).symm
  have hb1_x1 : N.xOp (1 : Fin 2) b1 = vecZero F N.dim := by
    have h := N.tau_x_comm (0 : Fin 1) (0 : Fin 2) w21 b0
    rw [hb0_wt, hb0_x0, isLinearOp_map_zero F (N.tau_lin (0 : Fin 1))] at h
    have hsw : swapIdx (0 : Fin 1) (0 : Fin 2) = (1 : Fin 2) := rfl
    rw [hsw] at h
    have hne : w21 ⟨(0 : Fin 1).val, by omega⟩ ≠ w21 ⟨(0 : Fin 1).val + 1, by omega⟩ := by decide
    simp only [hne, ↓reduceIte] at h
    funext i; exact (f_eq_of_sub_eq_zero F (congrFun h i)).symm
  have hb1_t0 : N.tauOp (0 : Fin 1) b1 = vecZero F N.dim := by
    have h := N.tau_sq (0 : Fin 1) w21 b0
    rw [hb0_wt] at h
    have hnf : w21 ⟨(0 : Fin 1).val, by omega⟩ = true := by decide
    have h1 : w21 ⟨(0 : Fin 1).val + 1, by omega⟩ = false := by decide
    rw [hnf, h1] at h; simp only [Bool.true_eq_false, ↓reduceIte] at h
    change N.tauOp (0 : Fin 1) b1 = vecSub F (N.xOp (1 : Fin 2) b0) (N.xOp (0 : Fin 2) b0) at h
    rw [hb0_x1, hb0_x0, vecSub_self] at h; exact h
  let phiFun : (Fin 2 → F.K) → (Fin N.dim → F.K) :=
    fun u => vecAdd F (vecSmul F (u (0 : Fin 2)) b0) (vecSmul F (u (1 : Fin 2)) b1)
  have hphi_lin : IsLinearOp F phiFun :=
    ⟨fun u v => by funext i; unfold phiFun vecAdd vecSmul; rw [f_right_distrib, f_right_distrib, f_add_four],
     fun c u => by funext i; unfold phiFun vecAdd vecSmul; rw [F.left_distrib, F.mul_assoc, F.mul_assoc]⟩
  have hphi_e0 : phiFun (basisVec F 2 (0 : Fin 2)) = b0 := by
    funext i; unfold phiFun basisVec vecAdd vecSmul; simp [F.one_mul, f_zero_mul, f_add_zero]
  have hphi_e1 : phiFun (basisVec F 2 (1 : Fin 2)) = b1 := by
    funext i; unfold phiFun basisVec vecAdd vecSmul; simp [F.one_mul, f_zero_mul, F.zero_add]
  have hwt_disj : ∀ w w' v, wtProj F N.wt w' v = v → wordToList w' ≠ wordToList w →
      wtProj F N.wt w v = vecZero F N.dim := by
    intro w w' v hv hne; funext i; have hvi := congrFun hv i; unfold wtProj at hvi ⊢
    by_cases h1 : wordToList (N.wt i) = wordToList w'
    · have h2 : wordToList (N.wt i) ≠ wordToList w := fun h => hne (h1.symm.trans h)
      simp [h2]; rfl
    · simp only [h1, ↓reduceIte] at hvi
      by_cases h2 : wordToList (N.wt i) = wordToList w
      · simp only [h2, ↓reduceIte]; exact hvi.symm
      · simp only [h2, ↓reduceIte]; rfl
  let phi : KLRHom (modPos F) N := {
    toFun := phiFun
    lin := hphi_lin
    map_wt := fun w u => by
      have hlin1 : IsLinearOp F (fun x => phiFun (wtProj F (modPos F).wt w x)) :=
        ⟨fun x y => by
          dsimp only
          have hwt : wtProj F (modPos F).wt w (vecAdd F x y) =
              vecAdd F (wtProj F (modPos F).wt w x) (wtProj F (modPos F).wt w y) := by
            funext i; unfold wtProj vecAdd
            by_cases h : wordToList ((modPos F).wt i) = wordToList w <;> simp [h, F.zero_add]
          rw [hwt, hphi_lin.1],
         fun c x => by
          dsimp only
          have hwt : wtProj F (modPos F).wt w (vecSmul F c x) =
              vecSmul F c (wtProj F (modPos F).wt w x) := by
            funext i; unfold wtProj vecSmul
            by_cases h : wordToList ((modPos F).wt i) = wordToList w <;> simp [h, f_mul_zero]
          rw [hwt, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => wtProj F N.wt w (phiFun x)) :=
        ⟨fun x y => by
          dsimp only
          rw [hphi_lin.1]; funext i; unfold wtProj vecAdd
          by_cases h : wordToList (N.wt i) = wordToList w <;> simp [h, F.zero_add],
         fun c x => by
          dsimp only
          rw [hphi_lin.2]; funext i; unfold wtProj vecSmul
          by_cases h : wordToList (N.wt i) = wordToList w <;> simp [h, f_mul_zero]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      apply fin2_forall
      · by_cases hw : wordToList w21 = wordToList w
        · have hwt0 : wtProj F (modPos F).wt w (basisVec F 2 (0 : Fin 2)) = basisVec F 2 (0 : Fin 2) := by
            funext i; apply fin2_forall _ _ i
            · unfold wtProj; change (if wordToList w21 = wordToList w then _ else _) = _; simp [hw]
            · unfold wtProj basisVec
              by_cases h : wordToList ((modPos F).wt (1 : Fin 2)) = wordToList w <;> simp [h]
          rw [hwt0, hphi_e0]
          have hweq : w21 = w := funext ((wordToList_eq_iff _ _).mp hw)
          rw [← hweq, hb0_wt]
        · have hwt0 : wtProj F (modPos F).wt w (basisVec F 2 (0 : Fin 2)) = vecZero F 2 := by
            funext i; apply fin2_forall _ _ i
            · unfold wtProj; change (if wordToList w21 = wordToList w then _ else _) = _; simp [hw]; rfl
            · unfold wtProj basisVec
              by_cases h : wordToList ((modPos F).wt (1 : Fin 2)) = wordToList w <;> simp [h] <;> rfl
          rw [hwt0, isLinearOp_map_zero F hphi_lin, hphi_e0, hwt_disj w w21 b0 hb0_wt hw]
      · by_cases hw : wordToList w12 = wordToList w
        · have hwt1 : wtProj F (modPos F).wt w (basisVec F 2 (1 : Fin 2)) = basisVec F 2 (1 : Fin 2) := by
            funext i; apply fin2_forall _ _ i
            · unfold wtProj basisVec
              by_cases h : wordToList ((modPos F).wt (0 : Fin 2)) = wordToList w <;> simp [h]
            · unfold wtProj; change (if wordToList w12 = wordToList w then _ else _) = _; simp [hw]
          rw [hwt1, hphi_e1]
          have hweq : w12 = w := funext ((wordToList_eq_iff _ _).mp hw)
          rw [← hweq, hb1_wt]
        · have hwt1 : wtProj F (modPos F).wt w (basisVec F 2 (1 : Fin 2)) = vecZero F 2 := by
            funext i; apply fin2_forall _ _ i
            · unfold wtProj basisVec
              by_cases h : wordToList ((modPos F).wt (0 : Fin 2)) = wordToList w <;> simp [h] <;> rfl
            · unfold wtProj; change (if wordToList w12 = wordToList w then _ else _) = _; simp [hw]; rfl
          rw [hwt1, isLinearOp_map_zero F hphi_lin, hphi_e1, hwt_disj w w12 b1 hb1_wt hw]
    map_x := fun r u => by
      have hlin1 : IsLinearOp F (fun x => phiFun ((modPos F).xOp r x)) :=
        ⟨fun x y => by dsimp only; rw [(matApply_lin F (xPos r)).1, hphi_lin.1],
         fun c x => by dsimp only; rw [(matApply_lin F (xPos r)).2, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => N.xOp r (phiFun x)) :=
        ⟨fun x y => by dsimp only; rw [hphi_lin.1, (N.x_lin r).1],
         fun c x => by dsimp only; rw [hphi_lin.2, (N.x_lin r).2]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      intro j
      have hx0 : (modPos F).xOp r (basisVec F 2 j) = vecZero F 2 := matApply_zero F _
      rw [hx0, isLinearOp_map_zero F hphi_lin]
      clear hx0
      apply fin2_forall (P := fun r => _) _ _ r
      · revert j; exact fin2_forall (by rw [hphi_e0, hb0_x0]) (by rw [hphi_e1, hb1_x0])
      · revert j; exact fin2_forall (by rw [hphi_e0, hb0_x1]) (by rw [hphi_e1, hb1_x1])
    map_tau := fun r u => by
      apply fin1_forall (P := fun r => _) _ r
      have hlin1 : IsLinearOp F (fun x => phiFun ((modPos F).tauOp (0 : Fin 1) x)) :=
        ⟨fun x y => by dsimp only; rw [(matApply_lin F (tPos (0 : Fin 1))).1, hphi_lin.1],
         fun c x => by dsimp only; rw [(matApply_lin F (tPos (0 : Fin 1))).2, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => N.tauOp (0 : Fin 1) (phiFun x)) :=
        ⟨fun x y => by dsimp only; rw [hphi_lin.1, (N.tau_lin (0 : Fin 1)).1],
         fun c x => by dsimp only; rw [hphi_lin.2, (N.tau_lin (0 : Fin 1)).2]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      apply fin2_forall
      · have ht0 : (modPos F).tauOp (0 : Fin 1) (basisVec F 2 (0 : Fin 2)) = basisVec F 2 (1 : Fin 2) :=
          matApply_basis_single_pos F (tPos (0 : Fin 1)) (0 : Fin 2) (1 : Fin 2) (by decide)
        rw [ht0, hphi_e1, hphi_e0]
      · have ht1 : (modPos F).tauOp (0 : Fin 1) (basisVec F 2 (1 : Fin 2)) = vecZero F 2 := by
          change matApply F (tPos (0 : Fin 1)) _ = _; rw [matApply_basis]
          funext i; revert i; exact fin2_forall (evalInt_zero F) (evalInt_zero F)
        rw [ht1, isLinearOp_map_zero F hphi_lin, hphi_e1, hb1_t0]
  }
  refine ⟨phi, ?_, ?_⟩
  · intro u v
    have hu : u = vecSmul F (u (0 : Fin 1)) e1 := by
      funext i; apply fin1_forall _ i; unfold vecSmul e1 basisVec; simp [f_mul_one]
    have hv : v = vecSmul F (v (0 : Fin 1)) e1 := by
      funext i; apply fin1_forall _ i; unfold vecSmul e1 basisVec; simp [f_mul_one]
    change phiFun (vecSmul F (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) (basisVec F 2 (0 : Fin 2))) = f.toFun u v
    rw [hphi_lin.2, hphi_e0]
    symm
    calc f.toFun u v = f.toFun (vecSmul F (u (0 : Fin 1)) e1) (vecSmul F (v (0 : Fin 1)) e1) := by rw [← hu, ← hv]
      _ = vecSmul F (u (0 : Fin 1)) (f.toFun e1 (vecSmul F (v (0 : Fin 1)) e1)) := (f.lin_left _).2 _ _
      _ = vecSmul F (u (0 : Fin 1)) (vecSmul F (v (0 : Fin 1)) (f.toFun e1 e1)) := by congr 1; exact (f.lin_right e1).2 _ _
      _ = vecSmul F (F.mul (u (0 : Fin 1)) (v (0 : Fin 1))) b0 := vecSmul_smul F _ _ _
  · intro psi hpsi m
    apply linearOp_eq_on_basis F psi.lin phi.lin _ m
    have hpsi_e0 : psi.toFun (basisVec F 2 (0 : Fin 2)) = b0 := by
      have h := hpsi e1 e1
      have hu0 : univ.toFun e1 e1 = basisVec F 2 (0 : Fin 2) := by
        change vecSmul F (F.mul F.one F.one) (basisVec F 2 (0 : Fin 2)) = _
        rw [F.one_mul, vecSmul_one]
      rw [hu0] at h; exact h
    apply fin2_forall
    · rw [hpsi_e0, show phi.toFun (basisVec F 2 (0 : Fin 2)) = b0 from hphi_e0]
    · have ht0 : (modPos F).tauOp (0 : Fin 1) (basisVec F 2 (0 : Fin 2)) = basisVec F 2 (1 : Fin 2) :=
        matApply_basis_single_pos F (tPos (0 : Fin 1)) (0 : Fin 2) (1 : Fin 2) (by decide)
      rw [show phi.toFun (basisVec F 2 (1 : Fin 2)) = b1 from hphi_e1, ← ht0, psi.map_tau, hpsi_e0]

private theorem filtration_and_head_pos (F : FieldObj) :
    HasLengthTwoFiltration (modPos F) (modA12 F) (modA21 F) ∧
    IsSimpleHeadOf (modA21 F) (modPos F) := by
  have hpi_eval : ∀ (m : Fin 2 → F.K), (piPos F).toFun m (0 : Fin 1) = m (0 : Fin 2) := by
    intro m
    change finSum F 2 (fun j => F.mul (evalInt F (piPosMat (0 : Fin 1) j)) (m j)) = m (0 : Fin 2)
    simp [finSum, piPosMat, evalInt_one, evalInt_zero, F.one_mul, f_zero_mul, F.zero_add, f_add_zero]
  have hiota_eval : ∀ (s : Fin 1 → F.K),
      (iotaPos F).toFun s (0 : Fin 2) = F.zero ∧
      (iotaPos F).toFun s (1 : Fin 2) = s (0 : Fin 1) := by
    intro s
    constructor
    · change finSum F 1 (fun j => F.mul (evalInt F (iotaPosMat (0 : Fin 2) j)) (s j)) = F.zero
      simp [finSum, iotaPosMat, evalInt_zero, f_zero_mul, F.zero_add]
    · change finSum F 1 (fun j => F.mul (evalInt F (iotaPosMat (1 : Fin 2) j)) (s j)) = s (0 : Fin 1)
      simp [finSum, iotaPosMat, evalInt_one, F.one_mul, F.zero_add]
  have hsurj : ∀ q : Fin 1 → F.K, ∃ m, (piPos F).toFun m = q := by
    intro q
    refine ⟨vecSmul F (q (0 : Fin 1)) (basisVec F 2 (0 : Fin 2)), ?_⟩
    funext i; apply fin1_forall _ i
    rw [hpi_eval]; unfold vecSmul basisVec; simp [f_mul_one]
  have hfilt : HasLengthTwoFiltration (modPos F) (modA12 F) (modA21 F) := by
    refine ⟨isSimple_dim_one (modA12 F) rfl, isSimple_dim_one (modA21 F) rfl,
            iotaPos F, piPos F, ?_, hsurj, ?_⟩
    · intro s1 s2 h; funext i; apply fin1_forall _ i
      have h1 := congrFun h (1 : Fin 2)
      rw [(hiota_eval s1).2, (hiota_eval s2).2] at h1; exact h1
    · intro m; constructor
      · intro hm
        have hm0 : m (0 : Fin 2) = F.zero := by
          have h0 := congrFun hm (0 : Fin 1); rw [hpi_eval] at h0; exact h0
        refine ⟨fun _ => m (1 : Fin 2), ?_⟩
        funext i; revert i; exact fin2_forall (by rw [(hiota_eval _).1, hm0]) (by rw [(hiota_eval _).2])
      · rintro ⟨s, rfl⟩; funext i; apply fin1_forall _ i
        rw [hpi_eval, (hiota_eval s).1]; rfl
  have hhead : IsSimpleHeadOf (modA21 F) (modPos F) := by
    refine ⟨isSimple_dim_one (modA21 F) rfl, piPos F, hsurj, ?_⟩
    intro U ⟨m, hm⟩ u hu
    funext i; apply fin1_forall _ i; rw [hpi_eval]
    cases Classical.em (u (0 : Fin 2) = F.zero) with
    | inl h0 => exact h0
    | inr h0 =>
      exfalso; apply hm
      have hw0 : wtProj F (modPos F).wt (wtPos (0 : Fin 2)) u =
          vecSmul F (u (0 : Fin 2)) (basisVec F 2 (0 : Fin 2)) := by
        funext k; apply fin2_forall _ _ k
        · unfold wtProj vecSmul basisVec; simp [f_mul_one]
        · unfold wtProj vecSmul basisVec
          have hne : wordToList (wtPos (1 : Fin 2)) ≠ wordToList (wtPos (0 : Fin 2)) := by decide
          change (if wordToList (wtPos (1 : Fin 2)) = wordToList (wtPos (0 : Fin 2)) then _ else _) = _
          simp [hne, f_mul_zero]
      have he0 : U.mem (basisVec F 2 (0 : Fin 2)) := by
        have h1 := U.wt_mem (wtPos (0 : Fin 2)) u hu
        rw [hw0] at h1
        have h2 := U.smul_mem (F.inv (u (0 : Fin 2))) _ h1
        rw [vecSmul_smul, f_inv_mul_cancel F h0, vecSmul_one] at h2; exact h2
      have he1 : U.mem (basisVec F 2 (1 : Fin 2)) := by
        have h1 := U.tau_mem (0 : Fin 1) _ he0
        have ht0 : (modPos F).tauOp (0 : Fin 1) (basisVec F 2 (0 : Fin 2)) = basisVec F 2 (1 : Fin 2) :=
          matApply_basis_single_pos F (tPos (0 : Fin 1)) (0 : Fin 2) (1 : Fin 2) (by decide)
        rw [ht0] at h1; exact h1
      exact submod_all_of_basis U (fin2_forall he0 he1) m
  exact ⟨hfilt, hhead⟩

/-! ## Section 5: Part (2) Counterexample Modules `V`, `M`, `S`, `Q` -/

private def wordOfList {n : Nat} (l : List Bool) : Fin n → Bool :=
  fun k => l.getD k.val false

private def wtV : Fin 3 → (Fin 3 → Bool)
  | ⟨0, _⟩ => wordOfList [true, false, false]
  | ⟨1, _⟩ => wordOfList [true, false, false]
  | ⟨2, _⟩ => wordOfList [false, true, false]

private def xV : Fin 3 → Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with | 1, 0 => -1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with | 1, 0 => 1 | _, _ => 0

private def tV : Fin 2 → Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 2, 0 => 1 | 1, 2 => -1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with | 0, 1 => 1 | _, _ => 0

private abbrev modV (F : FieldObj) : KLRMod F 3 :=
  mkIntKLRMod F wtV xV tV
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem isSimple_modV (F : FieldObj) : IsSimpleKLRMod (modV F) := by
  refine ⟨Nat.zero_lt_succ _, fun U => ?_⟩
  cases Classical.em (∀ u, U.mem u → u = vecZero F 3) with
  | inl hz => exact Or.inl hz
  | inr hnz =>
    right
    have hex : ∃ u, U.mem u ∧ u ≠ vecZero F 3 := by
      cases Classical.em (∃ u, U.mem u ∧ u ≠ vecZero F 3) with
      | inl h => exact h
      | inr hno =>
        exfalso; apply hnz; intro u hu
        cases Classical.em (u = vecZero F 3) with
        | inl heq => exact heq
        | inr hne => exact False.elim (hno ⟨u, hu, hne⟩)
    obtain ⟨u, hu, hne⟩ := hex
    have he1 : U.mem (basisVec F 3 (1 : Fin 3)) := by
      cases Classical.em (u (2 : Fin 3) = F.zero) with
      | inr h2 =>
        have hw := U.wt_mem (wtV (2 : Fin 3)) u hu
        have hweq : wtProj F wtV (wtV (2 : Fin 3)) u =
            vecSmul F (u (2 : Fin 3)) (basisVec F 3 (2 : Fin 3)) := by
          funext i; apply fin3_forall _ _ _ i
          · unfold wtProj vecSmul basisVec
            have hne' : wordToList (wtV (0 : Fin 3)) ≠ wordToList (wtV (2 : Fin 3)) := by decide
            simp [hne', f_mul_zero]
          · unfold wtProj vecSmul basisVec
            have hne' : wordToList (wtV (1 : Fin 3)) ≠ wordToList (wtV (2 : Fin 3)) := by decide
            simp [hne', f_mul_zero]
          · unfold wtProj vecSmul basisVec; simp [f_mul_one]
        rw [hweq] at hw
        have he2 := U.smul_mem (F.inv (u (2 : Fin 3))) _ hw
        rw [vecSmul_smul, f_inv_mul_cancel F h2, vecSmul_one] at he2
        have ht := U.tau_mem (0 : Fin 2) _ he2
        change U.mem (matApply F (tV (0 : Fin 2)) (basisVec F 3 (2 : Fin 3))) at ht
        rw [matApply_basis_single_neg F (tV (0 : Fin 2)) (2 : Fin 3) (1 : Fin 3) (by decide)] at ht
        have hneg := submod_neg_mem U ht
        have hnn : vecSub F (vecZero F 3) (vecSub F (vecZero F 3) (basisVec F 3 (1 : Fin 3))) =
            basisVec F 3 (1 : Fin 3) := by
          funext i; unfold vecSub vecZero; rw [f_zero_sub, f_zero_sub, f_neg_neg]
        rw [hnn] at hneg; exact hneg
      | inl h2 =>
        cases Classical.em (u (0 : Fin 3) = F.zero) with
        | inr h0 =>
          have hx := U.x_mem (2 : Fin 3) u hu
          have hxu : (modV F).xOp (2 : Fin 3) u =
              vecSmul F (u (0 : Fin 3)) (basisVec F 3 (1 : Fin 3)) := by
            funext i; apply fin3_forall _ _ _ i
            · change finSum F 3 (fun j => F.mul (evalInt F (xV (2 : Fin 3) (0 : Fin 3) j)) (u j)) = _
              simp [finSum, xV, evalInt_zero, f_zero_mul, F.zero_add, vecSmul, basisVec, f_mul_zero]
            · change finSum F 3 (fun j => F.mul (evalInt F (xV (2 : Fin 3) (1 : Fin 3) j)) (u j)) = _
              simp [finSum, xV, evalInt_zero, evalInt_one, f_zero_mul, F.one_mul,
                    F.zero_add, f_add_zero, vecSmul, basisVec, f_mul_one]
            · change finSum F 3 (fun j => F.mul (evalInt F (xV (2 : Fin 3) (2 : Fin 3) j)) (u j)) = _
              simp [finSum, xV, evalInt_zero, f_zero_mul, F.zero_add, vecSmul, basisVec, f_mul_zero]
          rw [hxu] at hx
          have hsm := U.smul_mem (F.inv (u (0 : Fin 3))) _ hx
          rw [vecSmul_smul, f_inv_mul_cancel F h0, vecSmul_one] at hsm; exact hsm
        | inl h0 =>
          have h1 : u (1 : Fin 3) ≠ F.zero := by
            intro h1; apply hne; funext i; revert i; exact fin3_forall h0 h1 h2
          have hu_eq : u = vecSmul F (u (1 : Fin 3)) (basisVec F 3 (1 : Fin 3)) := by
            funext i; apply fin3_forall _ _ _ i
            · rw [h0]; unfold vecSmul basisVec; simp [f_mul_zero]
            · unfold vecSmul basisVec; simp [f_mul_one]
            · rw [h2]; unfold vecSmul basisVec; simp [f_mul_zero]
          have hsm := U.smul_mem (F.inv (u (1 : Fin 3))) _ (hu_eq ▸ hu)
          rw [vecSmul_smul, f_inv_mul_cancel F h1, vecSmul_one] at hsm; exact hsm
    have he0 : U.mem (basisVec F 3 (0 : Fin 3)) := by
      have ht := U.tau_mem (1 : Fin 2) _ he1
      change U.mem (matApply F (tV (1 : Fin 2)) (basisVec F 3 (1 : Fin 3))) at ht
      rw [matApply_basis_single_pos F (tV (1 : Fin 2)) (1 : Fin 3) (0 : Fin 3) (by decide)] at ht
      exact ht
    have he2 : U.mem (basisVec F 3 (2 : Fin 3)) := by
      have ht := U.tau_mem (0 : Fin 2) _ he0
      change U.mem (matApply F (tV (0 : Fin 2)) (basisVec F 3 (0 : Fin 3))) at ht
      rw [matApply_basis_single_pos F (tV (0 : Fin 2)) (0 : Fin 3) (2 : Fin 3) (by decide)] at ht
      exact ht
    exact submod_all_of_basis U (fin3_forall he0 he1 he2)

private def wtM : Fin 12 → (Fin 4 → Bool)
  | ⟨0, _⟩ => wordOfList [true, false, false, true]
  | ⟨1, _⟩ => wordOfList [true, false, false, true]
  | ⟨2, _⟩ => wordOfList [false, true, false, true]
  | ⟨3, _⟩ => wordOfList [true, false, true, false]
  | ⟨4, _⟩ => wordOfList [true, false, true, false]
  | ⟨5, _⟩ => wordOfList [false, true, true, false]
  | ⟨6, _⟩ => wordOfList [true, true, false, false]
  | ⟨7, _⟩ => wordOfList [true, true, false, false]
  | ⟨8, _⟩ => wordOfList [false, true, true, false]
  | ⟨9, _⟩ => wordOfList [true, true, false, false]
  | ⟨10, _⟩ => wordOfList [true, true, false, false]
  | ⟨11, _⟩ => wordOfList [true, false, true, false]

private def xM : Fin 4 → Fin 12 → Fin 12 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with
    | 6, 9 => -1 | 7, 10 => -1 | 4, 11 => 1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with
    | 1, 0 => -1 | 4, 3 => -1 | 5, 8 => -1 | 6, 9 => 1 | 7, 10 => 1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with
    | 1, 0 => 1 | 7, 6 => -1 | 5, 8 => 1 | 10, 9 => -1 | 4, 11 => -1 | _, _ => 0
  | ⟨3, _⟩, i, j => match i.val, j.val with
    | 4, 3 => 1 | 7, 6 => 1 | 10, 9 => 1 | _, _ => 0

private def tM : Fin 3 → Fin 12 → Fin 12 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with
    | 2, 0 => 1 | 1, 2 => -1 | 5, 3 => 1 | 4, 5 => -1
    | 9, 6 => 1 | 10, 7 => 1 | 11, 8 => 1 | 5, 11 => 1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with
    | 0, 1 => 1 | 6, 3 => 1 | 7, 4 => 1 | 8, 5 => 1 | 4, 6 => -1
    | 3, 9 => -1 | 11, 9 => 1 | 4, 10 => -1 | 10, 11 => -1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with
    | 3, 0 => 1 | 4, 1 => 1 | 5, 2 => 1 | 1, 3 => 1
    | 6, 7 => 1 | 2, 8 => -1 | 9, 10 => 1 | 1, 11 => 1 | _, _ => 0

private abbrev modM (F : FieldObj) : KLRMod F (3 + 1) :=
  mkIntKLRMod F wtM xM tM
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def wtS : Fin 6 → (Fin 4 → Bool)
  | ⟨0, _⟩ => wordOfList [true, true, false, false]
  | ⟨1, _⟩ => wordOfList [true, true, false, false]
  | ⟨2, _⟩ => wordOfList [true, true, false, false]
  | ⟨3, _⟩ => wordOfList [true, true, false, false]
  | ⟨4, _⟩ => wordOfList [true, false, true, false]
  | ⟨5, _⟩ => wordOfList [true, false, true, false]

private def xS : Fin 4 → Fin 6 → Fin 6 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 0, 2 => -1 | 1, 3 => -1 | 4, 5 => 1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with | 0, 2 => 1 | 1, 3 => 1 | 4, 5 => 1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with | 1, 0 => -1 | 3, 2 => -1 | 4, 5 => -1 | _, _ => 0
  | ⟨3, _⟩, i, j => match i.val, j.val with | 1, 0 => 1 | 3, 2 => 1 | 4, 5 => -1 | _, _ => 0

private def tS : Fin 3 → Fin 6 → Fin 6 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with
    | 4, 0 => -1 | 5, 2 => 1 | 4, 3 => -1 | 1, 4 => 1 | 0, 5 => -1 | 3, 5 => -1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with | 0, 1 => 1 | 2, 3 => 1 | _, _ => 0

private abbrev modS (F : FieldObj) : KLRMod F (3 + 1) :=
  mkIntKLRMod F wtS xS tS
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def wtQ : Fin 6 → (Fin 4 → Bool)
  | ⟨0, _⟩ => wordOfList [true, false, false, true]
  | ⟨1, _⟩ => wordOfList [true, false, false, true]
  | ⟨2, _⟩ => wordOfList [false, true, false, true]
  | ⟨3, _⟩ => wordOfList [true, false, true, false]
  | ⟨4, _⟩ => wordOfList [false, true, true, false]
  | ⟨5, _⟩ => wordOfList [false, true, true, false]

private def xQ : Fin 4 → Fin 6 → Fin 6 → Int
  | ⟨0, _⟩, _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with | 1, 0 => -1 | 4, 5 => -1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with | 1, 0 => 1 | 4, 5 => 1 | _, _ => 0
  | ⟨3, _⟩, _, _ => 0

private def tQ : Fin 3 → Fin 6 → Fin 6 → Int
  | ⟨0, _⟩, i, j => match i.val, j.val with | 2, 0 => 1 | 1, 2 => -1 | 4, 3 => 1 | 3, 5 => 1 | _, _ => 0
  | ⟨1, _⟩, i, j => match i.val, j.val with | 0, 1 => 1 | 5, 4 => 1 | _, _ => 0
  | ⟨2, _⟩, i, j => match i.val, j.val with | 3, 0 => 1 | 4, 2 => 1 | 1, 3 => 1 | 2, 5 => -1 | _, _ => 0

private abbrev modQ (F : FieldObj) : KLRMod F (3 + 1) :=
  mkIntKLRMod F wtQ xQ tQ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem isSimple_modS (F : FieldObj) : IsSimpleKLRMod (modS F) := by
  refine ⟨Nat.zero_lt_succ _, fun U => ?_⟩
  cases Classical.em (∀ u, U.mem u → u = vecZero F 6) with
  | inl hz => exact Or.inl hz
  | inr hnz =>
    right
    have hex : ∃ u, U.mem u ∧ u ≠ vecZero F 6 := by
      cases Classical.em (∃ u, U.mem u ∧ u ≠ vecZero F 6) with
      | inl h => exact h
      | inr hno =>
        exfalso; apply hnz; intro u hu
        cases Classical.em (u = vecZero F 6) with
        | inl heq => exact heq
        | inr hne => exact False.elim (hno ⟨u, hu, hne⟩)
    obtain ⟨u, hu, hne⟩ := hex
    have h_e4_to_e1 : U.mem (basisVec F 6 (4 : Fin 6)) → U.mem (basisVec F 6 (1 : Fin 6)) := by
      intro he4
      have ht := U.tau_mem (1 : Fin 3) _ he4
      rw [show (modS F).tauOp (1 : Fin 3) (basisVec F 6 (4 : Fin 6)) = basisVec F 6 (1 : Fin 6) from
        matApply_basis_single_pos F (tS (1 : Fin 3)) (4 : Fin 6) (1 : Fin 6) (by decide)] at ht
      exact ht
    have he1 : U.mem (basisVec F 6 (1 : Fin 6)) := by
      cases Classical.em (u (5 : Fin 6) = F.zero) with
      | inr h5 =>
        have hw := U.wt_mem (wtS (4 : Fin 6)) u hu
        have hx := U.x_mem (0 : Fin 4) _ hw
        have hxeq : (modS F).xOp (0 : Fin 4) (wtProj F wtS (wtS (4 : Fin 6)) u) =
            vecSmul F (u (5 : Fin 6)) (basisVec F 6 (4 : Fin 6)) := by
          funext i; apply fin6_forall _ _ _ _ _ _ i <;>
            (change finSum F 6 (fun j => F.mul (evalInt F (xS (0 : Fin 4) _ j)) (wtProj F wtS (wtS (4 : Fin 6)) u j)) = _;
             simp [finSum, xS, wtProj, wtS, wordToList, wordOfList, fin6_val_eq,
                   evalInt_zero, evalInt_one, evalInt_neg, f_zero_mul, f_mul_zero, F.one_mul,
                   F.zero_add, vecSmul, basisVec, f_mul_one])
        rw [hxeq] at hx
        have he4 := U.smul_mem (F.inv (u (5 : Fin 6))) _ hx
        rw [vecSmul_smul, f_inv_mul_cancel F h5, vecSmul_one] at he4
        exact h_e4_to_e1 he4
      | inl h5 =>
        cases Classical.em (u (4 : Fin 6) = F.zero) with
        | inr h4 =>
          have hw := U.wt_mem (wtS (4 : Fin 6)) u hu
          have hweq : wtProj F wtS (wtS (4 : Fin 6)) u =
              vecSmul F (u (4 : Fin 6)) (basisVec F 6 (4 : Fin 6)) := by
            funext i; apply fin6_forall _ _ _ _ _ _ i <;>
              simp [wtProj, wtS, wordToList, wordOfList, vecSmul, basisVec, f_mul_zero, f_mul_one, h5]
          rw [hweq] at hw
          have he4 := U.smul_mem (F.inv (u (4 : Fin 6))) _ hw
          rw [vecSmul_smul, f_inv_mul_cancel F h4, vecSmul_one] at he4
          exact h_e4_to_e1 he4
        | inl h4 =>
          have hv_mem := U.wt_mem (wtS (0 : Fin 6)) u hu
          let v := wtProj F wtS (wtS (0 : Fin 6)) u
          have hv_eval : ∀ k : Fin 6, v k = if k.val < 4 then u k else F.zero := by
            apply fin6_forall <;> simp [v, wtProj, wtS, wordToList, wordOfList, fin6_val_eq]
          cases Classical.em (u (2 : Fin 6) = F.zero) with
          | inr h2 =>
            have hx := U.x_mem (3 : Fin 4) _ (U.x_mem (1 : Fin 4) v hv_mem)
            have hxeq : (modS F).xOp (3 : Fin 4) ((modS F).xOp (1 : Fin 4) v) =
                vecSmul F (u (2 : Fin 6)) (basisVec F 6 (1 : Fin 6)) := by
              change matApply F (xS (3 : Fin 4)) (matApply F (xS (1 : Fin 4)) v) = _
              rw [matApply_comp]
              funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                (change finSum F 6 (fun j => F.mul (evalInt F (matMul (xS (3 : Fin 4)) (xS (1 : Fin 4)) _ j)) (v j)) = _;
                 simp [finSum, hv_eval, matMul, intFinSum, xS, evalInt_zero, evalInt_one,
                       f_zero_mul, f_mul_zero, F.one_mul, F.zero_add, f_add_zero, vecSmul, basisVec, f_mul_one])
            rw [hxeq] at hx
            have hsm := U.smul_mem (F.inv (u (2 : Fin 6))) _ hx
            rw [vecSmul_smul, f_inv_mul_cancel F h2, vecSmul_one] at hsm; exact hsm
          | inl h2 =>
            cases Classical.em (u (3 : Fin 6) = F.zero) with
            | inr h3 =>
              have hx := U.x_mem (1 : Fin 4) v hv_mem
              have hxeq : (modS F).xOp (1 : Fin 4) v =
                  vecSmul F (u (3 : Fin 6)) (basisVec F 6 (1 : Fin 6)) := by
                funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                  (change finSum F 6 (fun j => F.mul (evalInt F (xS (1 : Fin 4) _ j)) (v j)) = _;
                   simp [finSum, hv_eval, h2, xS, fin6_val_eq, evalInt_zero, evalInt_one,
                         f_zero_mul, f_mul_zero, F.one_mul, F.zero_add, f_add_zero, vecSmul, basisVec, f_mul_one])
              rw [hxeq] at hx
              have hsm := U.smul_mem (F.inv (u (3 : Fin 6))) _ hx
              rw [vecSmul_smul, f_inv_mul_cancel F h3, vecSmul_one] at hsm; exact hsm
            | inl h3 =>
              cases Classical.em (u (0 : Fin 6) = F.zero) with
              | inr h0 =>
                have hx := U.x_mem (3 : Fin 4) v hv_mem
                have hxeq : (modS F).xOp (3 : Fin 4) v =
                    vecSmul F (u (0 : Fin 6)) (basisVec F 6 (1 : Fin 6)) := by
                  funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                    (change finSum F 6 (fun j => F.mul (evalInt F (xS (3 : Fin 4) _ j)) (v j)) = _;
                     simp [finSum, hv_eval, h2, xS, fin6_val_eq, evalInt_zero, evalInt_one,
                           f_zero_mul, f_mul_zero, F.one_mul, F.zero_add, f_add_zero, vecSmul, basisVec, f_mul_one])
                rw [hxeq] at hx
                have hsm := U.smul_mem (F.inv (u (0 : Fin 6))) _ hx
                rw [vecSmul_smul, f_inv_mul_cancel F h0, vecSmul_one] at hsm; exact hsm
              | inl h0 =>
                have h1 : u (1 : Fin 6) ≠ F.zero := by
                  intro h1; apply hne; funext i; revert i; exact fin6_forall h0 h1 h2 h3 h4 h5
                have hveq : v = vecSmul F (u (1 : Fin 6)) (basisVec F 6 (1 : Fin 6)) := by
                  funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                    simp [hv_eval, h0, h2, h3, fin6_val_eq, vecSmul, basisVec, f_mul_zero, f_mul_one]
                change U.mem v at hv_mem
                rw [hveq] at hv_mem
                have hsm := U.smul_mem (F.inv (u (1 : Fin 6))) _ hv_mem
                rw [vecSmul_smul, f_inv_mul_cancel F h1, vecSmul_one] at hsm; exact hsm
    have he0 : U.mem (basisVec F 6 (0 : Fin 6)) := by
      have ht := U.tau_mem (2 : Fin 3) _ he1
      rw [show (modS F).tauOp (2 : Fin 3) (basisVec F 6 (1 : Fin 6)) = basisVec F 6 (0 : Fin 6) from
        matApply_basis_single_pos F (tS (2 : Fin 3)) (1 : Fin 6) (0 : Fin 6) (by decide)] at ht
      exact ht
    have he2 : U.mem (basisVec F 6 (2 : Fin 6)) := by
      have ht := U.tau_mem (0 : Fin 3) _ he0
      rw [show (modS F).tauOp (0 : Fin 3) (basisVec F 6 (0 : Fin 6)) = basisVec F 6 (2 : Fin 6) from
        matApply_basis_single_pos F (tS (0 : Fin 3)) (0 : Fin 6) (2 : Fin 6) (by decide)] at ht
      exact ht
    have he3 : U.mem (basisVec F 6 (3 : Fin 6)) := by
      have ht := U.tau_mem (0 : Fin 3) _ he1
      rw [show (modS F).tauOp (0 : Fin 3) (basisVec F 6 (1 : Fin 6)) = basisVec F 6 (3 : Fin 6) from
        matApply_basis_single_pos F (tS (0 : Fin 3)) (1 : Fin 6) (3 : Fin 6) (by decide)] at ht
      exact ht
    have he4 : U.mem (basisVec F 6 (4 : Fin 6)) := by
      have ht := U.tau_mem (1 : Fin 3) _ he0
      rw [show (modS F).tauOp (1 : Fin 3) (basisVec F 6 (0 : Fin 6)) = vecSub F (vecZero F 6) (basisVec F 6 (4 : Fin 6)) from
        matApply_basis_single_neg F (tS (1 : Fin 3)) (0 : Fin 6) (4 : Fin 6) (by decide)] at ht
      have hneg := submod_neg_mem U ht
      have hnn : vecSub F (vecZero F 6) (vecSub F (vecZero F 6) (basisVec F 6 (4 : Fin 6))) =
          basisVec F 6 (4 : Fin 6) := by
        funext i; unfold vecSub vecZero; rw [f_zero_sub, f_zero_sub, f_neg_neg]
      rw [hnn] at hneg; exact hneg
    have he5 : U.mem (basisVec F 6 (5 : Fin 6)) := by
      have ht := U.tau_mem (1 : Fin 3) _ he2
      rw [show (modS F).tauOp (1 : Fin 3) (basisVec F 6 (2 : Fin 6)) = basisVec F 6 (5 : Fin 6) from
        matApply_basis_single_pos F (tS (1 : Fin 3)) (2 : Fin 6) (5 : Fin 6) (by decide)] at ht
      exact ht
    exact submod_all_of_basis U (fin6_forall he0 he1 he2 he3 he4 he5)

private theorem isSimple_modQ (F : FieldObj) : IsSimpleKLRMod (modQ F) := by
  refine ⟨Nat.zero_lt_succ _, fun U => ?_⟩
  cases Classical.em (∀ u, U.mem u → u = vecZero F 6) with
  | inl hz => exact Or.inl hz
  | inr hnz =>
    right
    have hex : ∃ u, U.mem u ∧ u ≠ vecZero F 6 := by
      cases Classical.em (∃ u, U.mem u ∧ u ≠ vecZero F 6) with
      | inl h => exact h
      | inr hno =>
        exfalso; apply hnz; intro u hu
        cases Classical.em (u = vecZero F 6) with
        | inl heq => exact heq
        | inr hne => exact False.elim (hno ⟨u, hu, hne⟩)
    obtain ⟨u, hu, hne⟩ := hex
    have h_e3_to_e1 : U.mem (basisVec F 6 (3 : Fin 6)) → U.mem (basisVec F 6 (1 : Fin 6)) := by
      intro he3
      have ht := U.tau_mem (2 : Fin 3) _ he3
      rw [show (modQ F).tauOp (2 : Fin 3) (basisVec F 6 (3 : Fin 6)) = basisVec F 6 (1 : Fin 6) from
        matApply_basis_single_pos F (tQ (2 : Fin 3)) (3 : Fin 6) (1 : Fin 6) (by decide)] at ht
      exact ht
    have h_e4_to_e1 : U.mem (basisVec F 6 (4 : Fin 6)) → U.mem (basisVec F 6 (1 : Fin 6)) := by
      intro he4
      have he5 := U.tau_mem (1 : Fin 3) _ he4
      rw [show (modQ F).tauOp (1 : Fin 3) (basisVec F 6 (4 : Fin 6)) = basisVec F 6 (5 : Fin 6) from
        matApply_basis_single_pos F (tQ (1 : Fin 3)) (4 : Fin 6) (5 : Fin 6) (by decide)] at he5
      have he3 := U.tau_mem (0 : Fin 3) _ he5
      rw [show (modQ F).tauOp (0 : Fin 3) (basisVec F 6 (5 : Fin 6)) = basisVec F 6 (3 : Fin 6) from
        matApply_basis_single_pos F (tQ (0 : Fin 3)) (5 : Fin 6) (3 : Fin 6) (by decide)] at he3
      exact h_e3_to_e1 he3
    have he1 : U.mem (basisVec F 6 (1 : Fin 6)) := by
      cases Classical.em (u (3 : Fin 6) = F.zero) with
      | inr h3 =>
        have hw := U.wt_mem (wtQ (3 : Fin 6)) u hu
        have hweq : wtProj F wtQ (wtQ (3 : Fin 6)) u =
            vecSmul F (u (3 : Fin 6)) (basisVec F 6 (3 : Fin 6)) := by
          funext i; apply fin6_forall _ _ _ _ _ _ i <;>
            simp [wtProj, wtQ, wordToList, wordOfList, vecSmul, basisVec, f_mul_zero, f_mul_one]
        rw [hweq] at hw
        have he3 := U.smul_mem (F.inv (u (3 : Fin 6))) _ hw
        rw [vecSmul_smul, f_inv_mul_cancel F h3, vecSmul_one] at he3
        exact h_e3_to_e1 he3
      | inl h3 =>
        cases Classical.em (u (2 : Fin 6) = F.zero) with
        | inr h2 =>
          have hw := U.wt_mem (wtQ (2 : Fin 6)) u hu
          have hweq : wtProj F wtQ (wtQ (2 : Fin 6)) u =
              vecSmul F (u (2 : Fin 6)) (basisVec F 6 (2 : Fin 6)) := by
            funext i; apply fin6_forall _ _ _ _ _ _ i <;>
              simp [wtProj, wtQ, wordToList, wordOfList, vecSmul, basisVec, f_mul_zero, f_mul_one]
          rw [hweq] at hw
          have he2 := U.smul_mem (F.inv (u (2 : Fin 6))) _ hw
          rw [vecSmul_smul, f_inv_mul_cancel F h2, vecSmul_one] at he2
          have ht := U.tau_mem (0 : Fin 3) _ he2
          rw [show (modQ F).tauOp (0 : Fin 3) (basisVec F 6 (2 : Fin 6)) = vecSub F (vecZero F 6) (basisVec F 6 (1 : Fin 6)) from
            matApply_basis_single_neg F (tQ (0 : Fin 3)) (2 : Fin 6) (1 : Fin 6) (by decide)] at ht
          have hneg := submod_neg_mem U ht
          have hnn : vecSub F (vecZero F 6) (vecSub F (vecZero F 6) (basisVec F 6 (1 : Fin 6))) =
              basisVec F 6 (1 : Fin 6) := by
            funext i; unfold vecSub vecZero; rw [f_zero_sub, f_zero_sub, f_neg_neg]
          rw [hnn] at hneg; exact hneg
        | inl h2 =>
          cases Classical.em (u (5 : Fin 6) = F.zero) with
          | inr h5 =>
            have hw := U.wt_mem (wtQ (4 : Fin 6)) u hu
            have hx := U.x_mem (2 : Fin 4) _ hw
            have hxeq : (modQ F).xOp (2 : Fin 4) (wtProj F wtQ (wtQ (4 : Fin 6)) u) =
                vecSmul F (u (5 : Fin 6)) (basisVec F 6 (4 : Fin 6)) := by
              funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                (change finSum F 6 (fun j => F.mul (evalInt F (xQ (2 : Fin 4) _ j)) (wtProj F wtQ (wtQ (4 : Fin 6)) u j)) = _;
                 simp [finSum, xQ, wtProj, wtQ, wordToList, wordOfList, fin6_val_eq,
                       evalInt_zero, evalInt_one, f_zero_mul, f_mul_zero, F.one_mul,
                       F.zero_add, vecSmul, basisVec, f_mul_one])
            rw [hxeq] at hx
            have he4 := U.smul_mem (F.inv (u (5 : Fin 6))) _ hx
            rw [vecSmul_smul, f_inv_mul_cancel F h5, vecSmul_one] at he4
            exact h_e4_to_e1 he4
          | inl h5 =>
            cases Classical.em (u (4 : Fin 6) = F.zero) with
            | inr h4 =>
              have hw := U.wt_mem (wtQ (4 : Fin 6)) u hu
              have hweq : wtProj F wtQ (wtQ (4 : Fin 6)) u =
                  vecSmul F (u (4 : Fin 6)) (basisVec F 6 (4 : Fin 6)) := by
                funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                  simp [wtProj, wtQ, wordToList, wordOfList, vecSmul, basisVec, f_mul_zero, f_mul_one, h5]
              rw [hweq] at hw
              have he4 := U.smul_mem (F.inv (u (4 : Fin 6))) _ hw
              rw [vecSmul_smul, f_inv_mul_cancel F h4, vecSmul_one] at he4
              exact h_e4_to_e1 he4
            | inl h4 =>
              cases Classical.em (u (0 : Fin 6) = F.zero) with
              | inr h0 =>
                have hw := U.wt_mem (wtQ (0 : Fin 6)) u hu
                have hx := U.x_mem (2 : Fin 4) _ hw
                have hxeq : (modQ F).xOp (2 : Fin 4) (wtProj F wtQ (wtQ (0 : Fin 6)) u) =
                    vecSmul F (u (0 : Fin 6)) (basisVec F 6 (1 : Fin 6)) := by
                  funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                    (change finSum F 6 (fun j => F.mul (evalInt F (xQ (2 : Fin 4) _ j)) (wtProj F wtQ (wtQ (0 : Fin 6)) u j)) = _;
                     simp [finSum, xQ, wtProj, wtQ, wordToList, wordOfList,
                           evalInt_zero, evalInt_one, f_zero_mul, f_mul_zero, F.one_mul,
                           F.zero_add, f_add_zero, vecSmul, basisVec, f_mul_one])
                rw [hxeq] at hx
                have hsm := U.smul_mem (F.inv (u (0 : Fin 6))) _ hx
                rw [vecSmul_smul, f_inv_mul_cancel F h0, vecSmul_one] at hsm; exact hsm
              | inl h0 =>
                have h1 : u (1 : Fin 6) ≠ F.zero := by
                  intro h1; apply hne; funext i; revert i; exact fin6_forall h0 h1 h2 h3 h4 h5
                have hu_eq : u = vecSmul F (u (1 : Fin 6)) (basisVec F 6 (1 : Fin 6)) := by
                  funext i; apply fin6_forall _ _ _ _ _ _ i <;>
                    simp [h0, h2, h3, h4, h5, vecSmul, basisVec, f_mul_zero, f_mul_one]
                have hsm := U.smul_mem (F.inv (u (1 : Fin 6))) _ (hu_eq ▸ hu)
                rw [vecSmul_smul, f_inv_mul_cancel F h1, vecSmul_one] at hsm; exact hsm
    have he0 : U.mem (basisVec F 6 (0 : Fin 6)) := by
      have ht := U.tau_mem (1 : Fin 3) _ he1
      rw [show (modQ F).tauOp (1 : Fin 3) (basisVec F 6 (1 : Fin 6)) = basisVec F 6 (0 : Fin 6) from
        matApply_basis_single_pos F (tQ (1 : Fin 3)) (1 : Fin 6) (0 : Fin 6) (by decide)] at ht
      exact ht
    have he2 : U.mem (basisVec F 6 (2 : Fin 6)) := by
      have ht := U.tau_mem (0 : Fin 3) _ he0
      rw [show (modQ F).tauOp (0 : Fin 3) (basisVec F 6 (0 : Fin 6)) = basisVec F 6 (2 : Fin 6) from
        matApply_basis_single_pos F (tQ (0 : Fin 3)) (0 : Fin 6) (2 : Fin 6) (by decide)] at ht
      exact ht
    have he3 : U.mem (basisVec F 6 (3 : Fin 6)) := by
      have ht := U.tau_mem (2 : Fin 3) _ he0
      rw [show (modQ F).tauOp (2 : Fin 3) (basisVec F 6 (0 : Fin 6)) = basisVec F 6 (3 : Fin 6) from
        matApply_basis_single_pos F (tQ (2 : Fin 3)) (0 : Fin 6) (3 : Fin 6) (by decide)] at ht
      exact ht
    have he4 : U.mem (basisVec F 6 (4 : Fin 6)) := by
      have ht := U.tau_mem (0 : Fin 3) _ he3
      rw [show (modQ F).tauOp (0 : Fin 3) (basisVec F 6 (3 : Fin 6)) = basisVec F 6 (4 : Fin 6) from
        matApply_basis_single_pos F (tQ (0 : Fin 3)) (3 : Fin 6) (4 : Fin 6) (by decide)] at ht
      exact ht
    have he5 : U.mem (basisVec F 6 (5 : Fin 6)) := by
      have ht := U.tau_mem (1 : Fin 3) _ he4
      rw [show (modQ F).tauOp (1 : Fin 3) (basisVec F 6 (4 : Fin 6)) = basisVec F 6 (5 : Fin 6) from
        matApply_basis_single_pos F (tQ (1 : Fin 3)) (4 : Fin 6) (5 : Fin 6) (by decide)] at ht
      exact ht
    exact submod_all_of_basis U (fin6_forall he0 he1 he2 he3 he4 he5)

/-! ## Section 6: Exact Sequence `0 → S → M → Q → 0` and Unique Simple Head -/

private def iotaMMat : Fin 12 → Fin 6 → Int := fun i j =>
  match i.val, j.val with
  | 6, 0 => 1 | 7, 1 => 1 | 9, 2 => 1 | 10, 3 => 1 | 4, 4 => 1 | 11, 5 => 1 | 3, 5 => -1
  | _, _ => 0

private def piMMat : Fin 6 → Fin 12 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 3, 11 => 1 | 4, 5 => 1 | 5, 8 => 1
  | _, _ => 0

private def secQMat : Fin 12 → Fin 6 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 5, 4 => 1 | 8, 5 => 1
  | _, _ => 0

private def retSMat : Fin 6 → Fin 12 → Int := fun i j =>
  match i.val, j.val with
  | 0, 6 => 1 | 1, 7 => 1 | 2, 9 => 1 | 3, 10 => 1 | 4, 4 => 1 | 5, 11 => 1
  | _, _ => 0

private def iotaM (F : FieldObj) : KLRHom (modS F) (modM F) :=
  mkIntKLRHom F (modS F) (modM F) wtS wtM xS tS xM tM
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    iotaMMat (by decide) (by decide) (by decide)

private def piM (F : FieldObj) : KLRHom (modM F) (modQ F) :=
  mkIntKLRHom F (modM F) (modQ F) wtM wtQ xM tM xQ tQ
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    piMMat (by decide) (by decide) (by decide)

private theorem filtration_and_head_M (F : FieldObj) :
    HasLengthTwoFiltration (modM F) (modS F) (modQ F) ∧
    IsSimpleHeadOf (modQ F) (modM F) := by
  have hret : matMul retSMat iotaMMat = matId 6 := by
    funext i j; revert i j; decide
  have hsec : matMul piMMat secQMat = matId 6 := by
    funext i j; revert i j; decide
  have hcomp : matMul piMMat iotaMMat = matZero 6 6 := by
    funext i j; revert i j; decide
  have hsplit : matSub (matId 12) (matMul iotaMMat retSMat) = matMul secQMat piMMat := by
    funext i j; revert i j; decide
  have hinj : ∀ s1 s2, (iotaM F).toFun s1 = (iotaM F).toFun s2 → s1 = s2 := by
    intro s1 s2 h
    have h1 := congrArg (matApply F retSMat) h
    change matApply F retSMat (matApply F iotaMMat s1) = matApply F retSMat (matApply F iotaMMat s2) at h1
    rw [matApply_comp, matApply_comp, hret, matApply_id, matApply_id] at h1
    exact h1
  have hsurj : ∀ q, ∃ m, (piM F).toFun m = q := by
    intro q
    refine ⟨matApply F secQMat q, ?_⟩
    change matApply F piMMat (matApply F secQMat q) = q
    rw [matApply_comp, hsec, matApply_id]
  have hexact : ∀ m, (piM F).toFun m = vecZero F 6 ↔ ∃ s, (iotaM F).toFun s = m := by
    intro m; constructor
    · intro hm
      refine ⟨matApply F retSMat m, ?_⟩
      have h1 : vecSub F m ((iotaM F).toFun (matApply F retSMat m)) = vecZero F 12 := by
        have hstep : vecSub F (matApply F (matId 12) m) (matApply F iotaMMat (matApply F retSMat m)) = vecZero F 12 := by
          rw [matApply_comp, matApply_sub, hsplit, ← matApply_comp]
          change matApply F secQMat ((piM F).toFun m) = vecZero F 12
          rw [hm, isLinearOp_map_zero F (matApply_lin F secQMat)]
        rw [matApply_id] at hstep; exact hstep
      funext i; exact (f_eq_of_sub_eq_zero F (congrFun h1 i)).symm
    · rintro ⟨s, rfl⟩
      change matApply F piMMat (matApply F iotaMMat s) = vecZero F 6
      rw [matApply_comp, hcomp, matApply_zero]
  have hfilt : HasLengthTwoFiltration (modM F) (modS F) (modQ F) :=
    ⟨isSimple_modS F, isSimple_modQ F, iotaM F, piM F, hinj, hsurj, hexact⟩
  have hhead : IsSimpleHeadOf (modQ F) (modM F) := by
    refine ⟨isSimple_modQ F, piM F, hsurj, ?_⟩
    intro U ⟨m, hm⟩
    let imgU : KLRSubmod (modQ F) := {
      mem := fun q => ∃ u, U.mem u ∧ (piM F).toFun u = q
      zero_mem := ⟨vecZero F 12, U.zero_mem, isLinearOp_map_zero F (piM F).lin⟩
      add_mem := fun q1 q2 ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ =>
        ⟨vecAdd F u1 u2, U.add_mem u1 u2 hu1 hu2, by rw [(piM F).lin.1, h1, h2]⟩
      smul_mem := fun c q ⟨u, hu, h1⟩ =>
        ⟨vecSmul F c u, U.smul_mem c u hu, by rw [(piM F).lin.2, h1]⟩
      wt_mem := fun w q ⟨u, hu, h1⟩ =>
        ⟨wtProj F wtM w u, U.wt_mem w u hu, by rw [(piM F).map_wt, h1]⟩
      x_mem := fun r q ⟨u, hu, h1⟩ =>
        ⟨(modM F).xOp r u, U.x_mem r u hu, by rw [(piM F).map_x, h1]⟩
      tau_mem := fun r q ⟨u, hu, h1⟩ =>
        ⟨(modM F).tauOp r u, U.tau_mem r u hu, by rw [(piM F).map_tau, h1]⟩
    }
    cases (isSimple_modQ F).2 imgU with
    | inl hzero => intro u hu; exact hzero ((piM F).toFun u) ⟨u, hu, rfl⟩
    | inr hfull =>
      exfalso; apply hm
      obtain ⟨u, hu, hpiu⟩ := hfull (basisVec F 6 (2 : Fin 6))
      have hw := U.wt_mem (wtM (2 : Fin 12)) u hu
      have hpiw : (piM F).toFun (wtProj F wtM (wtM (2 : Fin 12)) u) = basisVec F 6 (2 : Fin 6) := by
        rw [(piM F).map_wt, hpiu]
        funext i; apply fin6_forall _ _ _ _ _ _ i <;>
          simp [wtProj, wtQ, wtM, wordToList, wordOfList, basisVec]
      have hw_eq : wtProj F wtM (wtM (2 : Fin 12)) u = basisVec F 12 (2 : Fin 12) := by
        have h2 : u (2 : Fin 12) = F.one := by
          have hpi2 := congrFun hpiw (2 : Fin 6)
          change finSum F 12 (fun j => F.mul (evalInt F (piMMat (2 : Fin 6) j)) (wtProj F wtM (wtM (2 : Fin 12)) u j)) = _ at hpi2
          simp [finSum, piMMat, wtProj, wtM, wordToList, wordOfList,
                evalInt_zero, evalInt_one, f_mul_zero, F.one_mul,
                F.zero_add, f_add_zero, basisVec] at hpi2
          exact hpi2
        funext i; apply fin12_forall _ _ _ _ _ _ _ _ _ _ _ _ i <;>
          simp [wtProj, wtM, wordToList, wordOfList, basisVec, h2]
      rw [hw_eq] at hw
      have he2 : U.mem (basisVec F 12 (2 : Fin 12)) := hw
      have he1 : U.mem (basisVec F 12 (1 : Fin 12)) := by
        have ht := U.tau_mem (0 : Fin 3) _ he2
        rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (2 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (1 : Fin 12)) from
          matApply_basis_single_neg F (tM (0 : Fin 3)) (2 : Fin 12) (1 : Fin 12) (by decide)] at ht
        have hneg := submod_neg_mem U ht
        have hnn : vecSub F (vecZero F 12) (vecSub F (vecZero F 12) (basisVec F 12 (1 : Fin 12))) =
            basisVec F 12 (1 : Fin 12) := by
          funext i; unfold vecSub vecZero; rw [f_zero_sub, f_zero_sub, f_neg_neg]
        rw [hnn] at hneg; exact hneg
      have he0 : U.mem (basisVec F 12 (0 : Fin 12)) := by
        have ht := U.tau_mem (1 : Fin 3) _ he1
        rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (1 : Fin 12)) = basisVec F 12 (0 : Fin 12) from
          matApply_basis_single_pos F (tM (1 : Fin 3)) (1 : Fin 12) (0 : Fin 12) (by decide)] at ht
        exact ht
      have he3 : U.mem (basisVec F 12 (3 : Fin 12)) := by
        have ht := U.tau_mem (2 : Fin 3) _ he0
        rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (0 : Fin 12)) = basisVec F 12 (3 : Fin 12) from
          matApply_basis_single_pos F (tM (2 : Fin 3)) (0 : Fin 12) (3 : Fin 12) (by decide)] at ht
        exact ht
      have he6 : U.mem (basisVec F 12 (6 : Fin 12)) := by
        have ht := U.tau_mem (1 : Fin 3) _ he3
        rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (3 : Fin 12)) = basisVec F 12 (6 : Fin 12) from
          matApply_basis_single_pos F (tM (1 : Fin 3)) (3 : Fin 12) (6 : Fin 12) (by decide)] at ht
        exact ht
      have hiota_s0 : (iotaM F).toFun (basisVec F 6 (0 : Fin 6)) = basisVec F 12 (6 : Fin 12) :=
        matApply_basis_single_pos F iotaMMat (0 : Fin 6) (6 : Fin 12) (by decide)
      let preS : KLRSubmod (modS F) := {
        mem := fun s => U.mem ((iotaM F).toFun s)
        zero_mem := by rw [isLinearOp_map_zero F (iotaM F).lin]; exact U.zero_mem
        add_mem := fun s1 s2 h1 h2 => by rw [(iotaM F).lin.1]; exact U.add_mem _ _ h1 h2
        smul_mem := fun c s h1 => by rw [(iotaM F).lin.2]; exact U.smul_mem _ _ h1
        wt_mem := fun w s h1 => by rw [(iotaM F).map_wt]; exact U.wt_mem _ _ h1
        x_mem := fun r s h1 => by rw [(iotaM F).map_x]; exact U.x_mem _ _ h1
        tau_mem := fun r s h1 => by rw [(iotaM F).map_tau]; exact U.tau_mem _ _ h1
      }
      have hS_in_U : ∀ s, U.mem ((iotaM F).toFun s) := by
        cases (isSimple_modS F).2 preS with
        | inr h => exact h
        | inl hz =>
          exfalso
          have hs0 : preS.mem (basisVec F 6 (0 : Fin 6)) := by
            change U.mem ((iotaM F).toFun (basisVec F 6 (0 : Fin 6)))
            rw [hiota_s0]; exact he6
          have h0 := congrFun (hz _ hs0) (0 : Fin 6)
          exact F.zero_ne_one h0.symm
      obtain ⟨um, hum, hpim⟩ := hfull ((piM F).toFun m)
      have hdiff_ker : (piM F).toFun (vecSub F m um) = vecZero F 6 := by
        rw [isLinearOp_map_sub F (piM F).lin, hpim, vecSub_self]
      obtain ⟨s, hs⟩ := (hexact (vecSub F m um)).mp hdiff_ker
      have hdiff_U : U.mem (vecSub F m um) := by rw [← hs]; exact hS_in_U s
      have hm_eq : m = vecAdd F (vecSub F m um) um := by
        funext i; exact (f_sub_add_cancel F (m i) (um i)).symm
      rw [hm_eq]
      exact U.add_mem _ _ hdiff_U hum
  exact ⟨hfilt, hhead⟩

/-! ## Section 7: Universal Property of `M ≅ V o L(a2)` -/

private def embVMat : Fin 12 → Fin 3 → Int := fun i j =>
  match i.val, j.val with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0

private theorem isConv_modM (F : FieldObj) :
    IsConvolutionProduct (modV F) (modL1 F true) (modM F) := by
  let univ : ParabolicBilinear (modV F) (modL1 F true) (modM F) := {
    toFun := fun u v => vecSmul F (v (0 : Fin 1)) (matApply F embVMat u)
    lin_left := fun v =>
      ⟨fun u1 u2 => by dsimp only; rw [(matApply_lin F embVMat).1]; funext i; unfold vecSmul vecAdd; exact F.left_distrib _ _ _,
       fun c u => by dsimp only; rw [(matApply_lin F embVMat).2, vecSmul_smul, vecSmul_smul, F.mul_comm]⟩
    lin_right := fun u =>
      ⟨fun v1 v2 => by dsimp only; funext i; unfold vecSmul vecAdd; exact f_right_distrib F _ _ _,
       fun c v => by dsimp only; funext i; unfold vecSmul; exact F.mul_assoc _ _ _⟩
    map_wt := fun w1 w2 u v => by
      have hlin : IsLinearOp F (fun x => vecSmul F (wtProj F (wtL1 true) w2 v (0 : Fin 1))
          (matApply F embVMat (wtProj F wtV w1 x))) :=
        ⟨fun x y => by
          dsimp only
          have hwt : wtProj F wtV w1 (vecAdd F x y) = vecAdd F (wtProj F wtV w1 x) (wtProj F wtV w1 y) := by
            funext i; unfold wtProj vecAdd
            by_cases h : wordToList (wtV i) = wordToList w1 <;> simp [h, F.zero_add]
          rw [hwt, (matApply_lin F embVMat).1]; funext i; unfold vecSmul vecAdd; exact F.left_distrib _ _ _,
         fun c x => by
          dsimp only
          have hwt : wtProj F wtV w1 (vecSmul F c x) = vecSmul F c (wtProj F wtV w1 x) := by
            funext i; unfold wtProj vecSmul
            by_cases h : wordToList (wtV i) = wordToList w1 <;> simp [h, f_mul_zero]
          rw [hwt, (matApply_lin F embVMat).2, vecSmul_smul, vecSmul_smul, F.mul_comm]⟩
      have hlin2 : IsLinearOp F (fun x => wtProj F wtM (concatWord w1 w2)
          (vecSmul F (v (0 : Fin 1)) (matApply F embVMat x))) :=
        ⟨fun x y => by
          dsimp only
          rw [(matApply_lin F embVMat).1]
          funext i; unfold wtProj vecSmul vecAdd
          by_cases h : wordToList (wtM i) = wordToList (concatWord w1 w2) <;>
            simp [h, F.left_distrib, F.zero_add],
         fun c x => by
          dsimp only
          rw [(matApply_lin F embVMat).2, vecSmul_smul, F.mul_comm (v (0 : Fin 1)) c, ← vecSmul_smul]
          funext i; unfold wtProj vecSmul
          by_cases h : wordToList (wtM i) = wordToList (concatWord w1 w2) <;> simp [h, f_mul_zero]⟩
      apply linearOp_eq_on_basis F hlin hlin2 _ u
      intro j
      have hemb : matApply F embVMat (basisVec F 3 j) = basisVec F 12 ⟨j.val, by omega⟩ := by
        apply fin3_forall (P := fun j => matApply F embVMat (basisVec F 3 j) = basisVec F 12 ⟨j.val, by omega⟩) _ _ _ j
        · exact matApply_basis_single_pos F embVMat (0 : Fin 3) (0 : Fin 12) (by decide)
        · exact matApply_basis_single_pos F embVMat (1 : Fin 3) (1 : Fin 12) (by decide)
        · exact matApply_basis_single_pos F embVMat (2 : Fin 3) (2 : Fin 12) (by decide)
      have hwc : wordToList (wtM ⟨j.val, by omega⟩) = wordToList (concatWord w1 w2) ↔
          wordToList (wtV j) = wordToList w1 ∧ wordToList (wtL1 true (0 : Fin 1)) = wordToList w2 := by
        apply fin3_forall (P := fun j => _) _ _ _ j <;>
          (simp only [wordToList, concatWord, wtM, wtV, wtL1, wordOfList, List.getD, List.cons.injEq, and_true]
           constructor
           · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
           · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩)
      by_cases h1 : wordToList (wtV j) = wordToList w1
      · have hwt1 : wtProj F wtV w1 (basisVec F 3 j) = basisVec F 3 j := by
          funext i; unfold wtProj basisVec
          by_cases hij : i = j
          · subst hij; simp [h1]
          · simp [hij]
        rw [hwt1, hemb]
        by_cases h2 : wordToList (wtL1 true (0 : Fin 1)) = wordToList w2
        · have hc : wordToList (wtM ⟨j.val, by omega⟩) = wordToList (concatWord w1 w2) := hwc.mpr ⟨h1, h2⟩
          funext i; unfold wtProj vecSmul basisVec
          simp only [h2, ↓reduceIte]
          by_cases hij : i = ⟨j.val, by omega⟩
          · subst hij; simp [hc]
          · simp [hij, f_mul_zero]
        · have hc : wordToList (wtM ⟨j.val, by omega⟩) ≠ wordToList (concatWord w1 w2) :=
            fun h => h2 (hwc.mp h).2
          funext i; unfold wtProj vecSmul basisVec
          simp only [h2, ↓reduceIte, f_zero_mul]
          by_cases hij : i = ⟨j.val, by omega⟩
          · subst hij; simp [hc]
          · simp [hij, f_mul_zero]
      · have hwt1 : wtProj F wtV w1 (basisVec F 3 j) = vecZero F 3 := by
          funext i; unfold wtProj basisVec
          by_cases hij : i = j
          · subst hij; simp [h1]; rfl
          · simp [hij]; rfl
        have hc : wordToList (wtM ⟨j.val, by omega⟩) ≠ wordToList (concatWord w1 w2) :=
          fun h => h1 (hwc.mp h).1
        rw [hwt1, isLinearOp_map_zero F (matApply_lin F embVMat), vecSmul_zero_vec, hemb]
        funext i; unfold wtProj vecSmul basisVec vecZero
        by_cases hij : i = ⟨j.val, by omega⟩
        · subst hij; simp [hc]
        · simp [hij, f_mul_zero]
    map_x_left := fun r u v => by
      change vecSmul F (v (0 : Fin 1)) (matApply F embVMat (matApply F (xV r) u)) =
        matApply F (xM ⟨r.val, by omega⟩) (vecSmul F (v (0 : Fin 1)) (matApply F embVMat u))
      rw [(matApply_lin F (xM ⟨r.val, by omega⟩)).2, matApply_comp, matApply_comp]
      have hm : matMul embVMat (xV r) = matMul (xM ⟨r.val, by omega⟩) embVMat := by
        funext i j; revert r i j; decide
      rw [hm]
    map_x_right := fun r u v => by
      apply fin1_forall (P := fun r => _) _ r
      have h0 : (modL1 F true).xOp (0 : Fin 1) v = vecZero F 1 := matApply_zero F v
      rw [h0]
      change vecSmul F F.zero _ = matApply F (xM (3 : Fin 4)) (vecSmul F (v (0 : Fin 1)) (matApply F embVMat u))
      rw [vecSmul_zero_scalar, (matApply_lin F (xM (3 : Fin 4))).2, matApply_comp]
      have hm : matMul (xM (3 : Fin 4)) embVMat = matZero 3 12 := by
        funext i j; revert i j; decide
      rw [hm, matApply_zero, vecSmul_zero_vec]
    map_tau_left := fun r u v => by
      change vecSmul F (v (0 : Fin 1)) (matApply F embVMat (matApply F (tV r) u)) =
        matApply F (tM ⟨r.val, by omega⟩) (vecSmul F (v (0 : Fin 1)) (matApply F embVMat u))
      rw [(matApply_lin F (tM ⟨r.val, by omega⟩)).2, matApply_comp, matApply_comp]
      have hm : matMul embVMat (tV r) = matMul (tM ⟨r.val, by omega⟩) embVMat := by
        funext i j; revert r i j; decide
      rw [hm]
    map_tau_right := fun r => Fin.elim0 r
  }
  refine ⟨univ, fun N f => ?_⟩
  let e1 : Fin 1 → F.K := basisVec F 1 (0 : Fin 1)
  let v0 : Fin 3 → F.K := basisVec F 3 (0 : Fin 3)
  let v1 : Fin 3 → F.K := basisVec F 3 (1 : Fin 3)
  let v2 : Fin 3 → F.K := basisVec F 3 (2 : Fin 3)
  let b : Fin 12 → (Fin N.dim → F.K)
    | ⟨0, _⟩ => f.toFun v0 e1
    | ⟨1, _⟩ => f.toFun v1 e1
    | ⟨2, _⟩ => f.toFun v2 e1
    | ⟨3, _⟩ => N.tauOp (2 : Fin 3) (f.toFun v0 e1)
    | ⟨4, _⟩ => N.tauOp (2 : Fin 3) (f.toFun v1 e1)
    | ⟨5, _⟩ => N.tauOp (2 : Fin 3) (f.toFun v2 e1)
    | ⟨6, _⟩ => N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (f.toFun v0 e1))
    | ⟨7, _⟩ => N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (f.toFun v1 e1))
    | ⟨8, _⟩ => N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (f.toFun v2 e1))
    | ⟨9, _⟩ => N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (f.toFun v0 e1)))
    | ⟨10, _⟩ => N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (f.toFun v1 e1)))
    | ⟨11, _⟩ => N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (f.toFun v2 e1)))
  have hN_t0 : ∀ r, N.tauOp r (vecZero F N.dim) = vecZero F N.dim :=
    fun r => isLinearOp_map_zero F (N.tau_lin r)
  have hN_t_neg : ∀ r u, N.tauOp r (vecSub F (vecZero F N.dim) u) = vecSub F (vecZero F N.dim) (N.tauOp r u) :=
    fun r u => by rw [isLinearOp_map_sub F (N.tau_lin r), hN_t0]
  have hneg_neg_vec : ∀ u : Fin N.dim → F.K,
      vecSub F (vecZero F N.dim) (vecSub F (vecZero F N.dim) u) = u := by
    intro u; funext i; unfold vecSub vecZero; rw [f_zero_sub, f_zero_sub, f_neg_neg]
  have hb_wt_base : ∀ (j : Fin 3), wtProj F N.wt (wtM ⟨j.val, by omega⟩) (b ⟨j.val, by omega⟩) = b ⟨j.val, by omega⟩ := by
    intro j
    have hc : concatWord (wtV j) (fun _ : Fin 1 => true) = wtM ⟨j.val, by omega⟩ := by
      apply fin3_forall (P := fun j => _) _ _ _ j <;> (funext k; revert k; exact fin4_forall rfl rfl rfl rfl)
    have hw1 : wtProj F wtV (wtV j) (basisVec F 3 j) = basisVec F 3 j := by
      funext i; unfold wtProj basisVec
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hw2 : wtProj F (wtL1 true) (fun _ => true) e1 = e1 := by
      funext i; unfold wtProj wtL1; simp
    have hm := f.map_wt (wtV j) (fun _ => true) (basisVec F 3 j) e1
    rw [hw1, hw2, hc] at hm
    have hbj : b ⟨j.val, by omega⟩ = f.toFun (basisVec F 3 j) e1 := by
      clear hc hw1 hw2 hm; revert j; exact fin3_forall rfl rfl rfl
    rw [hbj]; exact hm.symm
  have hb_wt : ∀ (k : Fin 12), wtProj F N.wt (wtM k) (b k) = b k := by
    have hstep : ∀ (r : Fin 3) (i j : Fin 12),
        swapWord r (wtM i) = wtM j →
        wtProj F N.wt (wtM i) (b i) = b i →
        b j = N.tauOp r (b i) →
        wtProj F N.wt (wtM j) (b j) = b j := by
      intro r i j hsw hi hbj
      have ht := N.tau_wt r (wtM i) (b i)
      rw [hi, hsw, ← hbj] at ht; exact ht.symm
    have h0 := hb_wt_base (0 : Fin 3)
    have h1 := hb_wt_base (1 : Fin 3)
    have h2 := hb_wt_base (2 : Fin 3)
    have h3 : wtProj F N.wt (wtM (3 : Fin 12)) (b (3 : Fin 12)) = b (3 : Fin 12) :=
      hstep (2 : Fin 3) (0 : Fin 12) (3 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h0 rfl
    have h4 : wtProj F N.wt (wtM (4 : Fin 12)) (b (4 : Fin 12)) = b (4 : Fin 12) :=
      hstep (2 : Fin 3) (1 : Fin 12) (4 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h1 rfl
    have h5 : wtProj F N.wt (wtM (5 : Fin 12)) (b (5 : Fin 12)) = b (5 : Fin 12) :=
      hstep (2 : Fin 3) (2 : Fin 12) (5 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h2 rfl
    have h6 : wtProj F N.wt (wtM (6 : Fin 12)) (b (6 : Fin 12)) = b (6 : Fin 12) :=
      hstep (1 : Fin 3) (3 : Fin 12) (6 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h3 rfl
    have h7 : wtProj F N.wt (wtM (7 : Fin 12)) (b (7 : Fin 12)) = b (7 : Fin 12) :=
      hstep (1 : Fin 3) (4 : Fin 12) (7 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h4 rfl
    have h8 : wtProj F N.wt (wtM (8 : Fin 12)) (b (8 : Fin 12)) = b (8 : Fin 12) :=
      hstep (1 : Fin 3) (5 : Fin 12) (8 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h5 rfl
    have h9 : wtProj F N.wt (wtM (9 : Fin 12)) (b (9 : Fin 12)) = b (9 : Fin 12) :=
      hstep (0 : Fin 3) (6 : Fin 12) (9 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h6 rfl
    have h10 : wtProj F N.wt (wtM (10 : Fin 12)) (b (10 : Fin 12)) = b (10 : Fin 12) :=
      hstep (0 : Fin 3) (7 : Fin 12) (10 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h7 rfl
    have h11 : wtProj F N.wt (wtM (11 : Fin 12)) (b (11 : Fin 12)) = b (11 : Fin 12) :=
      hstep (0 : Fin 3) (8 : Fin 12) (11 : Fin 12) (by funext i; revert i; exact fin4_forall rfl rfl rfl rfl) h8 rfl
    exact fin12_forall h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  -- Block 0
  have hb0_x0 : N.xOp (0 : Fin 4) (b (0 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (0 : Fin 4) (b (0 : Fin 12)) = f.toFun ((modV F).xOp (0 : Fin 3) v0) e1 := (f.map_x_left (0 : Fin 3) v0 e1).symm
    have h0 : (modV F).xOp (0 : Fin 3) v0 = vecZero F 3 := matApply_zero F v0
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb1_x0 : N.xOp (0 : Fin 4) (b (1 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (0 : Fin 4) (b (1 : Fin 12)) = f.toFun ((modV F).xOp (0 : Fin 3) v1) e1 := (f.map_x_left (0 : Fin 3) v1 e1).symm
    have h0 : (modV F).xOp (0 : Fin 3) v1 = vecZero F 3 := matApply_zero F v1
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb2_x0 : N.xOp (0 : Fin 4) (b (2 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (0 : Fin 4) (b (2 : Fin 12)) = f.toFun ((modV F).xOp (0 : Fin 3) v2) e1 := (f.map_x_left (0 : Fin 3) v2 e1).symm
    have h0 : (modV F).xOp (0 : Fin 3) v2 = vecZero F 3 := matApply_zero F v2
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb0_x1 : N.xOp (1 : Fin 4) (b (0 : Fin 12)) = vecSub F (vecZero F N.dim) (b (1 : Fin 12)) := by
    have hm : N.xOp (1 : Fin 4) (b (0 : Fin 12)) = f.toFun ((modV F).xOp (1 : Fin 3) v0) e1 := (f.map_x_left (1 : Fin 3) v0 e1).symm
    rw [hm, show (modV F).xOp (1 : Fin 3) v0 = vecSub F (vecZero F 3) v1 from
      matApply_basis_single_neg F (xV (1 : Fin 3)) (0 : Fin 3) (1 : Fin 3) (by decide)]
    rw [isLinearOp_map_sub F (f.lin_left e1), isLinearOp_map_zero F (f.lin_left e1)]
  have hb1_x1 : N.xOp (1 : Fin 4) (b (1 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (1 : Fin 4) (b (1 : Fin 12)) = f.toFun ((modV F).xOp (1 : Fin 3) v1) e1 := (f.map_x_left (1 : Fin 3) v1 e1).symm
    have h0 : (modV F).xOp (1 : Fin 3) v1 = vecZero F 3 := by
      change matApply F (xV (1 : Fin 3)) v1 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb2_x1 : N.xOp (1 : Fin 4) (b (2 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (1 : Fin 4) (b (2 : Fin 12)) = f.toFun ((modV F).xOp (1 : Fin 3) v2) e1 := (f.map_x_left (1 : Fin 3) v2 e1).symm
    have h0 : (modV F).xOp (1 : Fin 3) v2 = vecZero F 3 := by
      change matApply F (xV (1 : Fin 3)) v2 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb0_x2 : N.xOp (2 : Fin 4) (b (0 : Fin 12)) = b (1 : Fin 12) := by
    have hm : N.xOp (2 : Fin 4) (b (0 : Fin 12)) = f.toFun ((modV F).xOp (2 : Fin 3) v0) e1 := (f.map_x_left (2 : Fin 3) v0 e1).symm
    rw [hm, show (modV F).xOp (2 : Fin 3) v0 = v1 from
      matApply_basis_single_pos F (xV (2 : Fin 3)) (0 : Fin 3) (1 : Fin 3) (by decide)]
  have hb1_x2 : N.xOp (2 : Fin 4) (b (1 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (2 : Fin 4) (b (1 : Fin 12)) = f.toFun ((modV F).xOp (2 : Fin 3) v1) e1 := (f.map_x_left (2 : Fin 3) v1 e1).symm
    have h0 : (modV F).xOp (2 : Fin 3) v1 = vecZero F 3 := by
      change matApply F (xV (2 : Fin 3)) v1 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb2_x2 : N.xOp (2 : Fin 4) (b (2 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (2 : Fin 4) (b (2 : Fin 12)) = f.toFun ((modV F).xOp (2 : Fin 3) v2) e1 := (f.map_x_left (2 : Fin 3) v2 e1).symm
    have h0 : (modV F).xOp (2 : Fin 3) v2 = vecZero F 3 := by
      change matApply F (xV (2 : Fin 3)) v2 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb0_x3 : N.xOp (3 : Fin 4) (b (0 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (3 : Fin 4) (b (0 : Fin 12)) = f.toFun v0 ((modL1 F true).xOp (0 : Fin 1) e1) := (f.map_x_right (0 : Fin 1) v0 e1).symm
    have h0 : (modL1 F true).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_right v0)
  have hb1_x3 : N.xOp (3 : Fin 4) (b (1 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (3 : Fin 4) (b (1 : Fin 12)) = f.toFun v1 ((modL1 F true).xOp (0 : Fin 1) e1) := (f.map_x_right (0 : Fin 1) v1 e1).symm
    have h0 : (modL1 F true).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_right v1)
  have hb2_x3 : N.xOp (3 : Fin 4) (b (2 : Fin 12)) = vecZero F N.dim := by
    have hm : N.xOp (3 : Fin 4) (b (2 : Fin 12)) = f.toFun v2 ((modL1 F true).xOp (0 : Fin 1) e1) := (f.map_x_right (0 : Fin 1) v2 e1).symm
    have h0 : (modL1 F true).xOp (0 : Fin 1) e1 = vecZero F 1 := matApply_zero F e1
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_right v2)
  have hb0_t0 : N.tauOp (0 : Fin 3) (b (0 : Fin 12)) = b (2 : Fin 12) := by
    have hm : N.tauOp (0 : Fin 3) (b (0 : Fin 12)) = f.toFun ((modV F).tauOp (0 : Fin 2) v0) e1 := (f.map_tau_left (0 : Fin 2) v0 e1).symm
    rw [hm, show (modV F).tauOp (0 : Fin 2) v0 = v2 from
      matApply_basis_single_pos F (tV (0 : Fin 2)) (0 : Fin 3) (2 : Fin 3) (by decide)]
  have hb1_t0 : N.tauOp (0 : Fin 3) (b (1 : Fin 12)) = vecZero F N.dim := by
    have hm : N.tauOp (0 : Fin 3) (b (1 : Fin 12)) = f.toFun ((modV F).tauOp (0 : Fin 2) v1) e1 := (f.map_tau_left (0 : Fin 2) v1 e1).symm
    have h0 : (modV F).tauOp (0 : Fin 2) v1 = vecZero F 3 := by
      change matApply F (tV (0 : Fin 2)) v1 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb2_t0 : N.tauOp (0 : Fin 3) (b (2 : Fin 12)) = vecSub F (vecZero F N.dim) (b (1 : Fin 12)) := by
    have hm : N.tauOp (0 : Fin 3) (b (2 : Fin 12)) = f.toFun ((modV F).tauOp (0 : Fin 2) v2) e1 := (f.map_tau_left (0 : Fin 2) v2 e1).symm
    rw [hm, show (modV F).tauOp (0 : Fin 2) v2 = vecSub F (vecZero F 3) v1 from
      matApply_basis_single_neg F (tV (0 : Fin 2)) (2 : Fin 3) (1 : Fin 3) (by decide)]
    rw [isLinearOp_map_sub F (f.lin_left e1), isLinearOp_map_zero F (f.lin_left e1)]
  have hb0_t1 : N.tauOp (1 : Fin 3) (b (0 : Fin 12)) = vecZero F N.dim := by
    have hm : N.tauOp (1 : Fin 3) (b (0 : Fin 12)) = f.toFun ((modV F).tauOp (1 : Fin 2) v0) e1 := (f.map_tau_left (1 : Fin 2) v0 e1).symm
    have h0 : (modV F).tauOp (1 : Fin 2) v0 = vecZero F 3 := by
      change matApply F (tV (1 : Fin 2)) v0 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  have hb1_t1 : N.tauOp (1 : Fin 3) (b (1 : Fin 12)) = b (0 : Fin 12) := by
    have hm : N.tauOp (1 : Fin 3) (b (1 : Fin 12)) = f.toFun ((modV F).tauOp (1 : Fin 2) v1) e1 := (f.map_tau_left (1 : Fin 2) v1 e1).symm
    rw [hm, show (modV F).tauOp (1 : Fin 2) v1 = v0 from
      matApply_basis_single_pos F (tV (1 : Fin 2)) (1 : Fin 3) (0 : Fin 3) (by decide)]
  have hb2_t1 : N.tauOp (1 : Fin 3) (b (2 : Fin 12)) = vecZero F N.dim := by
    have hm : N.tauOp (1 : Fin 3) (b (2 : Fin 12)) = f.toFun ((modV F).tauOp (1 : Fin 2) v2) e1 := (f.map_tau_left (1 : Fin 2) v2 e1).symm
    have h0 : (modV F).tauOp (1 : Fin 2) v2 = vecZero F 3 := by
      change matApply F (tV (1 : Fin 2)) v2 = _; rw [matApply_basis]
      funext i; revert i; exact fin3_forall (evalInt_zero F) (evalInt_zero F) (evalInt_zero F)
    rw [hm, h0]; exact isLinearOp_map_zero F (f.lin_left e1)
  -- Commutation helpers
  have htx_comm : ∀ (r : Fin 3) (s : Fin 4) (k : Fin 12),
      (wtM k ⟨r.val, by omega⟩ ≠ wtM k ⟨r.val + 1, by omega⟩ ∨ (s.val ≠ r.val ∧ s.val ≠ r.val + 1)) →
      N.xOp (swapIdx r s) (N.tauOp r (b k)) = N.tauOp r (N.xOp s (b k)) := by
    intro r s k hcond
    have h := N.tau_x_comm r s (wtM k) (b k)
    rw [hb_wt k] at h
    have hrhs : (if wtM k ⟨r.val, by omega⟩ = wtM k ⟨r.val + 1, by omega⟩ then
        if s.val = r.val then vecSub F (vecZero F N.dim) (b k)
        else if s.val = r.val + 1 then b k
        else vecZero F N.dim
      else vecZero F N.dim) = vecZero F N.dim := by
      rcases hcond with hne | ⟨hs1, hs2⟩
      · simp [hne]
      · by_cases heq : wtM k ⟨r.val, by omega⟩ = wtM k ⟨r.val + 1, by omega⟩
        · simp [heq, hs1, hs2]
        · simp [heq]
    rw [hrhs] at h
    funext i; exact (f_eq_of_sub_eq_zero F (congrFun h i)).symm
  have htx_eq_r : ∀ (r : Fin 3) (k : Fin 12),
      wtM k ⟨r.val, by omega⟩ = wtM k ⟨r.val + 1, by omega⟩ →
      N.xOp ⟨r.val + 1, by omega⟩ (N.tauOp r (b k)) = vecAdd F (N.tauOp r (N.xOp ⟨r.val, by omega⟩ (b k))) (b k) := by
    intro r k heq
    have h := N.tau_x_comm r ⟨r.val, by omega⟩ (wtM k) (b k)
    rw [hb_wt k] at h
    have hsw : swapIdx r (⟨r.val, by omega⟩ : Fin 4) = (⟨r.val + 1, by omega⟩ : Fin 4) := by unfold swapIdx; simp
    rw [hsw] at h
    simp only [heq, ↓reduceIte] at h
    funext i; have hi := congrFun h i
    unfold vecSub vecZero at hi; unfold vecAdd; rw [f_zero_sub] at hi
    have h2 : F.add (fSub F (N.tauOp r (N.xOp ⟨r.val, by omega⟩ (b k)) i)
        (N.xOp ⟨r.val + 1, by omega⟩ (N.tauOp r (b k)) i)) (b k i) = F.zero := by
      rw [hi, F.add_left_neg]
    have h3 : fSub F (F.add (N.tauOp r (N.xOp ⟨r.val, by omega⟩ (b k)) i) (b k i))
        (N.xOp ⟨r.val + 1, by omega⟩ (N.tauOp r (b k)) i) = F.zero := by
      unfold fSub at h2 ⊢
      rw [F.add_assoc, F.add_comm (F.neg _) (b k i), ← F.add_assoc] at h2; exact h2
    exact (f_eq_of_sub_eq_zero F h3).symm
  have htx_eq_r1 : ∀ (r : Fin 3) (k : Fin 12),
      wtM k ⟨r.val, by omega⟩ = wtM k ⟨r.val + 1, by omega⟩ →
      N.xOp ⟨r.val, by omega⟩ (N.tauOp r (b k)) = vecSub F (N.tauOp r (N.xOp ⟨r.val + 1, by omega⟩ (b k))) (b k) := by
    intro r k heq
    have h := N.tau_x_comm r ⟨r.val + 1, by omega⟩ (wtM k) (b k)
    rw [hb_wt k] at h
    have hne : r.val + 1 ≠ r.val := by omega
    have hsw : swapIdx r (⟨r.val + 1, by omega⟩ : Fin 4) = (⟨r.val, by omega⟩ : Fin 4) := by unfold swapIdx; simp
    rw [hsw] at h
    simp only [heq, hne, ↓reduceIte] at h
    funext i; have hi := congrFun h i
    have h1 := (f_sub_eq_iff F _ _ _).mp hi
    exact ((f_sub_eq_iff F _ _ _).mpr (by rw [F.add_comm]; exact h1)).symm
  -- Block 1
  have hb3_x0 : N.xOp (0 : Fin 4) (b (3 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (0 : Fin 4) (0 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (3 : Fin 12)) = _ at h; rw [h, hb0_x0, hN_t0]
  have hb4_x0 : N.xOp (0 : Fin 4) (b (4 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (0 : Fin 4) (1 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (4 : Fin 12)) = _ at h; rw [h, hb1_x0, hN_t0]
  have hb5_x0 : N.xOp (0 : Fin 4) (b (5 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (0 : Fin 4) (2 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (5 : Fin 12)) = _ at h; rw [h, hb2_x0, hN_t0]
  have hb3_x1 : N.xOp (1 : Fin 4) (b (3 : Fin 12)) = vecSub F (vecZero F N.dim) (b (4 : Fin 12)) := by
    have h := htx_comm (2 : Fin 3) (1 : Fin 4) (0 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (3 : Fin 12)) = _ at h; rw [h, hb0_x1, hN_t_neg]
  have hb4_x1 : N.xOp (1 : Fin 4) (b (4 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (1 : Fin 4) (1 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (4 : Fin 12)) = _ at h; rw [h, hb1_x1, hN_t0]
  have hb5_x1 : N.xOp (1 : Fin 4) (b (5 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (1 : Fin 4) (2 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (5 : Fin 12)) = _ at h; rw [h, hb2_x1, hN_t0]
  have hb3_x2 : N.xOp (2 : Fin 4) (b (3 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (3 : Fin 4) (0 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (3 : Fin 12)) = _ at h; rw [h, hb0_x3, hN_t0]
  have hb4_x2 : N.xOp (2 : Fin 4) (b (4 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (3 : Fin 4) (1 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (4 : Fin 12)) = _ at h; rw [h, hb1_x3, hN_t0]
  have hb5_x2 : N.xOp (2 : Fin 4) (b (5 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (3 : Fin 4) (2 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (5 : Fin 12)) = _ at h; rw [h, hb2_x3, hN_t0]
  have hb3_x3 : N.xOp (3 : Fin 4) (b (3 : Fin 12)) = b (4 : Fin 12) := by
    have h := htx_comm (2 : Fin 3) (2 : Fin 4) (0 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (3 : Fin 12)) = _ at h; rw [h, hb0_x2]
  have hb4_x3 : N.xOp (3 : Fin 4) (b (4 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (2 : Fin 4) (1 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (4 : Fin 12)) = _ at h; rw [h, hb1_x2, hN_t0]
  have hb5_x3 : N.xOp (3 : Fin 4) (b (5 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (2 : Fin 3) (2 : Fin 4) (2 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (5 : Fin 12)) = _ at h; rw [h, hb2_x2, hN_t0]
  have hb3_t0 : N.tauOp (0 : Fin 3) (b (3 : Fin 12)) = b (5 : Fin 12) := by
    change N.tauOp (0 : Fin 3) (N.tauOp (2 : Fin 3) (b (0 : Fin 12))) = _
    rw [N.tau_far_comm (0 : Fin 3) (2 : Fin 3) _ (by decide), hb0_t0]
  have hb4_t0 : N.tauOp (0 : Fin 3) (b (4 : Fin 12)) = vecZero F N.dim := by
    change N.tauOp (0 : Fin 3) (N.tauOp (2 : Fin 3) (b (1 : Fin 12))) = _
    rw [N.tau_far_comm (0 : Fin 3) (2 : Fin 3) _ (by decide), hb1_t0, hN_t0]
  have hb5_t0 : N.tauOp (0 : Fin 3) (b (5 : Fin 12)) = vecSub F (vecZero F N.dim) (b (4 : Fin 12)) := by
    change N.tauOp (0 : Fin 3) (N.tauOp (2 : Fin 3) (b (2 : Fin 12))) = _
    rw [N.tau_far_comm (0 : Fin 3) (2 : Fin 3) _ (by decide), hb2_t0, hN_t_neg]
  have hb3_t2 : N.tauOp (2 : Fin 3) (b (3 : Fin 12)) = b (1 : Fin 12) := by
    have h := N.tau_sq (2 : Fin 3) (wtM (0 : Fin 12)) (b (0 : Fin 12))
    rw [hb_wt (0 : Fin 12)] at h
    have h1 : wtM (0 : Fin 12) ⟨(2 : Fin 3).val, by omega⟩ = false := by decide
    have h2 : wtM (0 : Fin 12) ⟨(2 : Fin 3).val + 1, by omega⟩ = true := by decide
    rw [h1, h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    change N.tauOp (2 : Fin 3) (b (3 : Fin 12)) = vecSub F (N.xOp (2 : Fin 4) (b (0 : Fin 12))) (N.xOp (3 : Fin 4) (b (0 : Fin 12))) at h
    rw [h, hb0_x2, hb0_x3, vecSub_zero]
  have hb4_t2 : N.tauOp (2 : Fin 3) (b (4 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_sq (2 : Fin 3) (wtM (1 : Fin 12)) (b (1 : Fin 12))
    rw [hb_wt (1 : Fin 12)] at h
    have h1 : wtM (1 : Fin 12) ⟨(2 : Fin 3).val, by omega⟩ = false := by decide
    have h2 : wtM (1 : Fin 12) ⟨(2 : Fin 3).val + 1, by omega⟩ = true := by decide
    rw [h1, h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    change N.tauOp (2 : Fin 3) (b (4 : Fin 12)) = vecSub F (N.xOp (2 : Fin 4) (b (1 : Fin 12))) (N.xOp (3 : Fin 4) (b (1 : Fin 12))) at h
    rw [h, hb1_x2, hb1_x3, vecSub_self]
  have hb5_t2 : N.tauOp (2 : Fin 3) (b (5 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_sq (2 : Fin 3) (wtM (2 : Fin 12)) (b (2 : Fin 12))
    rw [hb_wt (2 : Fin 12)] at h
    have h1 : wtM (2 : Fin 12) ⟨(2 : Fin 3).val, by omega⟩ = false := by decide
    have h2 : wtM (2 : Fin 12) ⟨(2 : Fin 3).val + 1, by omega⟩ = true := by decide
    rw [h1, h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    change N.tauOp (2 : Fin 3) (b (5 : Fin 12)) = vecSub F (N.xOp (2 : Fin 4) (b (2 : Fin 12))) (N.xOp (3 : Fin 4) (b (2 : Fin 12))) at h
    rw [h, hb2_x2, hb2_x3, vecSub_self]
  -- Block 2
  have hb6_x0 : N.xOp (0 : Fin 4) (b (6 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (0 : Fin 4) (3 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (6 : Fin 12)) = _ at h; rw [h, hb3_x0, hN_t0]
  have hb7_x0 : N.xOp (0 : Fin 4) (b (7 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (0 : Fin 4) (4 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (7 : Fin 12)) = _ at h; rw [h, hb4_x0, hN_t0]
  have hb8_x0 : N.xOp (0 : Fin 4) (b (8 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (0 : Fin 4) (5 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (8 : Fin 12)) = _ at h; rw [h, hb5_x0, hN_t0]
  have hb6_x1 : N.xOp (1 : Fin 4) (b (6 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (2 : Fin 4) (3 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (6 : Fin 12)) = _ at h; rw [h, hb3_x2, hN_t0]
  have hb7_x1 : N.xOp (1 : Fin 4) (b (7 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (2 : Fin 4) (4 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (7 : Fin 12)) = _ at h; rw [h, hb4_x2, hN_t0]
  have hb8_x1 : N.xOp (1 : Fin 4) (b (8 : Fin 12)) = vecSub F (vecZero F N.dim) (b (5 : Fin 12)) := by
    have h := htx_eq_r1 (1 : Fin 3) (5 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (8 : Fin 12)) = vecSub F (N.tauOp (1 : Fin 3) (N.xOp (2 : Fin 4) (b (5 : Fin 12)))) (b (5 : Fin 12)) at h
    rw [h, hb5_x2, hN_t0]
  have hb6_x2 : N.xOp (2 : Fin 4) (b (6 : Fin 12)) = vecSub F (vecZero F N.dim) (b (7 : Fin 12)) := by
    have h := htx_comm (1 : Fin 3) (1 : Fin 4) (3 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (6 : Fin 12)) = _ at h; rw [h, hb3_x1, hN_t_neg]
  have hb7_x2 : N.xOp (2 : Fin 4) (b (7 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (1 : Fin 4) (4 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (7 : Fin 12)) = _ at h; rw [h, hb4_x1, hN_t0]
  have hb8_x2 : N.xOp (2 : Fin 4) (b (8 : Fin 12)) = b (5 : Fin 12) := by
    have h := htx_eq_r (1 : Fin 3) (5 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (8 : Fin 12)) = vecAdd F (N.tauOp (1 : Fin 3) (N.xOp (1 : Fin 4) (b (5 : Fin 12)))) (b (5 : Fin 12)) at h
    rw [h, hb5_x1, hN_t0, zero_vecAdd]
  have hb6_x3 : N.xOp (3 : Fin 4) (b (6 : Fin 12)) = b (7 : Fin 12) := by
    have h := htx_comm (1 : Fin 3) (3 : Fin 4) (3 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (6 : Fin 12)) = _ at h; rw [h, hb3_x3]
  have hb7_x3 : N.xOp (3 : Fin 4) (b (7 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (3 : Fin 4) (4 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (7 : Fin 12)) = _ at h; rw [h, hb4_x3, hN_t0]
  have hb8_x3 : N.xOp (3 : Fin 4) (b (8 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (1 : Fin 3) (3 : Fin 4) (5 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (8 : Fin 12)) = _ at h; rw [h, hb5_x3, hN_t0]
  have hb6_t1 : N.tauOp (1 : Fin 3) (b (6 : Fin 12)) = vecSub F (vecZero F N.dim) (b (4 : Fin 12)) := by
    have h := N.tau_sq (1 : Fin 3) (wtM (3 : Fin 12)) (b (3 : Fin 12))
    rw [hb_wt (3 : Fin 12)] at h
    have h1 : wtM (3 : Fin 12) ⟨(1 : Fin 3).val, by omega⟩ = false := by decide
    have h2 : wtM (3 : Fin 12) ⟨(1 : Fin 3).val + 1, by omega⟩ = true := by decide
    rw [h1, h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    change N.tauOp (1 : Fin 3) (b (6 : Fin 12)) = vecSub F (N.xOp (1 : Fin 4) (b (3 : Fin 12))) (N.xOp (2 : Fin 4) (b (3 : Fin 12))) at h
    rw [h, hb3_x1, hb3_x2, vecSub_zero]
  have hb7_t1 : N.tauOp (1 : Fin 3) (b (7 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_sq (1 : Fin 3) (wtM (4 : Fin 12)) (b (4 : Fin 12))
    rw [hb_wt (4 : Fin 12)] at h
    have h1 : wtM (4 : Fin 12) ⟨(1 : Fin 3).val, by omega⟩ = false := by decide
    have h2 : wtM (4 : Fin 12) ⟨(1 : Fin 3).val + 1, by omega⟩ = true := by decide
    rw [h1, h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    change N.tauOp (1 : Fin 3) (b (7 : Fin 12)) = vecSub F (N.xOp (1 : Fin 4) (b (4 : Fin 12))) (N.xOp (2 : Fin 4) (b (4 : Fin 12))) at h
    rw [h, hb4_x1, hb4_x2, vecSub_self]
  have hb8_t1 : N.tauOp (1 : Fin 3) (b (8 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_sq (1 : Fin 3) (wtM (5 : Fin 12)) (b (5 : Fin 12))
    rw [hb_wt (5 : Fin 12)] at h
    have h1 : wtM (5 : Fin 12) ⟨(1 : Fin 3).val, by omega⟩ = wtM (5 : Fin 12) ⟨(1 : Fin 3).val + 1, by omega⟩ := by decide
    simp only [h1, ↓reduceIte] at h; exact h
  have hb6_t2 : N.tauOp (2 : Fin 3) (b (6 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_braid 1 (by decide) (wtM (0 : Fin 12)) (b (0 : Fin 12))
    dsimp only at h; rw [hb_wt (0 : Fin 12)] at h
    have h1 : ¬ (wtM (0 : Fin 12) ⟨1, by omega⟩ = false ∧ wtM (0 : Fin 12) ⟨1 + 1, by omega⟩ = true ∧ wtM (0 : Fin 12) ⟨1 + 2, by omega⟩ = false) := by decide
    have h2 : ¬ (wtM (0 : Fin 12) ⟨1, by omega⟩ = true ∧ wtM (0 : Fin 12) ⟨1 + 1, by omega⟩ = false ∧ wtM (0 : Fin 12) ⟨1 + 2, by omega⟩ = true) := by decide
    simp only [h1, h2, ↓reduceIte] at h
    change vecSub F (N.tauOp (2 : Fin 3) (b (6 : Fin 12))) (N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (N.tauOp (1 : Fin 3) (b (0 : Fin 12))))) = vecZero F N.dim at h
    rw [hb0_t1, hN_t0, hN_t0, vecSub_zero] at h; exact h
  have hb7_t2 : N.tauOp (2 : Fin 3) (b (7 : Fin 12)) = b (6 : Fin 12) := by
    have h := N.tau_braid 1 (by decide) (wtM (1 : Fin 12)) (b (1 : Fin 12))
    dsimp only at h; rw [hb_wt (1 : Fin 12)] at h
    have h1 : ¬ (wtM (1 : Fin 12) ⟨1, by omega⟩ = false ∧ wtM (1 : Fin 12) ⟨1 + 1, by omega⟩ = true ∧ wtM (1 : Fin 12) ⟨1 + 2, by omega⟩ = false) := by decide
    have h2 : ¬ (wtM (1 : Fin 12) ⟨1, by omega⟩ = true ∧ wtM (1 : Fin 12) ⟨1 + 1, by omega⟩ = false ∧ wtM (1 : Fin 12) ⟨1 + 2, by omega⟩ = true) := by decide
    simp only [h1, h2, ↓reduceIte] at h
    change vecSub F (N.tauOp (2 : Fin 3) (b (7 : Fin 12))) (N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (N.tauOp (1 : Fin 3) (b (1 : Fin 12))))) = vecZero F N.dim at h
    rw [hb1_t1] at h
    funext i; exact f_eq_of_sub_eq_zero F (congrFun h i)
  have hb8_t2 : N.tauOp (2 : Fin 3) (b (8 : Fin 12)) = vecSub F (vecZero F N.dim) (b (2 : Fin 12)) := by
    have h := N.tau_braid 1 (by decide) (wtM (2 : Fin 12)) (b (2 : Fin 12))
    dsimp only at h; rw [hb_wt (2 : Fin 12)] at h
    have h1 : wtM (2 : Fin 12) ⟨1, by omega⟩ = true := by decide
    have h2 : wtM (2 : Fin 12) ⟨1 + 1, by omega⟩ = false := by decide
    have h3 : wtM (2 : Fin 12) ⟨1 + 2, by omega⟩ = true := by decide
    rw [h1, h2, h3] at h; simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_self] at h
    change vecSub F (N.tauOp (2 : Fin 3) (b (8 : Fin 12))) (N.tauOp (1 : Fin 3) (N.tauOp (2 : Fin 3) (N.tauOp (1 : Fin 3) (b (2 : Fin 12))))) = vecSub F (vecZero F N.dim) (b (2 : Fin 12)) at h
    rw [hb2_t1, hN_t0, hN_t0, vecSub_zero] at h; exact h
  -- Block 3
  have hb9_x0 : N.xOp (0 : Fin 4) (b (9 : Fin 12)) = vecSub F (vecZero F N.dim) (b (6 : Fin 12)) := by
    have h := htx_eq_r1 (0 : Fin 3) (6 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (9 : Fin 12)) = vecSub F (N.tauOp (0 : Fin 3) (N.xOp (1 : Fin 4) (b (6 : Fin 12)))) (b (6 : Fin 12)) at h
    rw [h, hb6_x1, hN_t0]
  have hb10_x0 : N.xOp (0 : Fin 4) (b (10 : Fin 12)) = vecSub F (vecZero F N.dim) (b (7 : Fin 12)) := by
    have h := htx_eq_r1 (0 : Fin 3) (7 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (10 : Fin 12)) = vecSub F (N.tauOp (0 : Fin 3) (N.xOp (1 : Fin 4) (b (7 : Fin 12)))) (b (7 : Fin 12)) at h
    rw [h, hb7_x1, hN_t0]
  have hb11_x0 : N.xOp (0 : Fin 4) (b (11 : Fin 12)) = b (4 : Fin 12) := by
    have h := htx_comm (0 : Fin 3) (1 : Fin 4) (8 : Fin 12) (by decide)
    change N.xOp (0 : Fin 4) (b (11 : Fin 12)) = _ at h
    rw [h, hb8_x1, hN_t_neg, hb5_t0, hneg_neg_vec]
  have hb9_x1 : N.xOp (1 : Fin 4) (b (9 : Fin 12)) = b (6 : Fin 12) := by
    have h := htx_eq_r (0 : Fin 3) (6 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (9 : Fin 12)) = vecAdd F (N.tauOp (0 : Fin 3) (N.xOp (0 : Fin 4) (b (6 : Fin 12)))) (b (6 : Fin 12)) at h
    rw [h, hb6_x0, hN_t0, zero_vecAdd]
  have hb10_x1 : N.xOp (1 : Fin 4) (b (10 : Fin 12)) = b (7 : Fin 12) := by
    have h := htx_eq_r (0 : Fin 3) (7 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (10 : Fin 12)) = vecAdd F (N.tauOp (0 : Fin 3) (N.xOp (0 : Fin 4) (b (7 : Fin 12)))) (b (7 : Fin 12)) at h
    rw [h, hb7_x0, hN_t0, zero_vecAdd]
  have hb11_x1 : N.xOp (1 : Fin 4) (b (11 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (0 : Fin 3) (0 : Fin 4) (8 : Fin 12) (by decide)
    change N.xOp (1 : Fin 4) (b (11 : Fin 12)) = _ at h; rw [h, hb8_x0, hN_t0]
  have hb9_x2 : N.xOp (2 : Fin 4) (b (9 : Fin 12)) = vecSub F (vecZero F N.dim) (b (10 : Fin 12)) := by
    have h := htx_comm (0 : Fin 3) (2 : Fin 4) (6 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (9 : Fin 12)) = _ at h; rw [h, hb6_x2, hN_t_neg]
  have hb10_x2 : N.xOp (2 : Fin 4) (b (10 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (0 : Fin 3) (2 : Fin 4) (7 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (10 : Fin 12)) = _ at h; rw [h, hb7_x2, hN_t0]
  have hb11_x2 : N.xOp (2 : Fin 4) (b (11 : Fin 12)) = vecSub F (vecZero F N.dim) (b (4 : Fin 12)) := by
    have h := htx_comm (0 : Fin 3) (2 : Fin 4) (8 : Fin 12) (by decide)
    change N.xOp (2 : Fin 4) (b (11 : Fin 12)) = _ at h; rw [h, hb8_x2, hb5_t0]
  have hb9_x3 : N.xOp (3 : Fin 4) (b (9 : Fin 12)) = b (10 : Fin 12) := by
    have h := htx_comm (0 : Fin 3) (3 : Fin 4) (6 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (9 : Fin 12)) = _ at h; rw [h, hb6_x3]
  have hb10_x3 : N.xOp (3 : Fin 4) (b (10 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (0 : Fin 3) (3 : Fin 4) (7 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (10 : Fin 12)) = _ at h; rw [h, hb7_x3, hN_t0]
  have hb11_x3 : N.xOp (3 : Fin 4) (b (11 : Fin 12)) = vecZero F N.dim := by
    have h := htx_comm (0 : Fin 3) (3 : Fin 4) (8 : Fin 12) (by decide)
    change N.xOp (3 : Fin 4) (b (11 : Fin 12)) = _ at h; rw [h, hb8_x3, hN_t0]
  have hb9_t0 : N.tauOp (0 : Fin 3) (b (9 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_sq (0 : Fin 3) (wtM (6 : Fin 12)) (b (6 : Fin 12))
    rw [hb_wt (6 : Fin 12)] at h
    have h1 : wtM (6 : Fin 12) ⟨(0 : Fin 3).val, by omega⟩ = wtM (6 : Fin 12) ⟨(0 : Fin 3).val + 1, by omega⟩ := by decide
    simp only [h1, ↓reduceIte] at h; exact h
  have hb10_t0 : N.tauOp (0 : Fin 3) (b (10 : Fin 12)) = vecZero F N.dim := by
    have h := N.tau_sq (0 : Fin 3) (wtM (7 : Fin 12)) (b (7 : Fin 12))
    rw [hb_wt (7 : Fin 12)] at h
    have h1 : wtM (7 : Fin 12) ⟨(0 : Fin 3).val, by omega⟩ = wtM (7 : Fin 12) ⟨(0 : Fin 3).val + 1, by omega⟩ := by decide
    simp only [h1, ↓reduceIte] at h; exact h
  have hb11_t0 : N.tauOp (0 : Fin 3) (b (11 : Fin 12)) = b (5 : Fin 12) := by
    have h := N.tau_sq (0 : Fin 3) (wtM (8 : Fin 12)) (b (8 : Fin 12))
    rw [hb_wt (8 : Fin 12)] at h
    have h1 : wtM (8 : Fin 12) ⟨(0 : Fin 3).val, by omega⟩ = false := by decide
    have h2 : wtM (8 : Fin 12) ⟨(0 : Fin 3).val + 1, by omega⟩ = true := by decide
    rw [h1, h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    change N.tauOp (0 : Fin 3) (b (11 : Fin 12)) = vecSub F (N.xOp (0 : Fin 4) (b (8 : Fin 12))) (N.xOp (1 : Fin 4) (b (8 : Fin 12))) at h
    rw [h, hb8_x0, hb8_x1, hneg_neg_vec]
  have hb9_t1 : N.tauOp (1 : Fin 3) (b (9 : Fin 12)) = vecSub F (b (11 : Fin 12)) (b (3 : Fin 12)) := by
    have h := N.tau_braid 0 (by decide) (wtM (3 : Fin 12)) (b (3 : Fin 12))
    dsimp only at h; rw [hb_wt (3 : Fin 12)] at h
    have h1 : wtM (3 : Fin 12) ⟨0, by omega⟩ = true := by decide
    have h2 : wtM (3 : Fin 12) ⟨0 + 1, by omega⟩ = false := by decide
    have h3 : wtM (3 : Fin 12) ⟨0 + 2, by omega⟩ = true := by decide
    rw [h1, h2, h3] at h; simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_self] at h
    change vecSub F (N.tauOp (1 : Fin 3) (b (9 : Fin 12)))
                    (N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (N.tauOp (0 : Fin 3) (b (3 : Fin 12))))) =
           vecSub F (vecZero F N.dim) (b (3 : Fin 12)) at h
    rw [hb3_t0] at h
    have h11 : N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (b (5 : Fin 12))) = b (11 : Fin 12) := rfl
    rw [h11] at h
    funext i; have hi := congrFun h i
    have hadd := (f_sub_eq_iff F _ _ _).mp hi
    rw [hadd]; unfold vecSub vecZero fSub; rw [F.zero_add, F.add_comm]
  have hb10_t1 : N.tauOp (1 : Fin 3) (b (10 : Fin 12)) = vecSub F (vecZero F N.dim) (b (4 : Fin 12)) := by
    have h := N.tau_braid 0 (by decide) (wtM (4 : Fin 12)) (b (4 : Fin 12))
    dsimp only at h; rw [hb_wt (4 : Fin 12)] at h
    have h1 : wtM (4 : Fin 12) ⟨0, by omega⟩ = true := by decide
    have h2 : wtM (4 : Fin 12) ⟨0 + 1, by omega⟩ = false := by decide
    have h3 : wtM (4 : Fin 12) ⟨0 + 2, by omega⟩ = true := by decide
    rw [h1, h2, h3] at h; simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_self] at h
    change vecSub F (N.tauOp (1 : Fin 3) (b (10 : Fin 12)))
                    (N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (N.tauOp (0 : Fin 3) (b (4 : Fin 12))))) =
           vecSub F (vecZero F N.dim) (b (4 : Fin 12)) at h
    rw [hb4_t0, hN_t0, hN_t0, vecSub_zero] at h; exact h
  have hb11_t1 : N.tauOp (1 : Fin 3) (b (11 : Fin 12)) = vecSub F (vecZero F N.dim) (b (10 : Fin 12)) := by
    have h := N.tau_braid 0 (by decide) (wtM (5 : Fin 12)) (b (5 : Fin 12))
    dsimp only at h; rw [hb_wt (5 : Fin 12)] at h
    have h1 : ¬ (wtM (5 : Fin 12) ⟨0, by omega⟩ = false ∧ wtM (5 : Fin 12) ⟨0 + 1, by omega⟩ = true ∧ wtM (5 : Fin 12) ⟨0 + 2, by omega⟩ = false) := by decide
    have h2 : ¬ (wtM (5 : Fin 12) ⟨0, by omega⟩ = true ∧ wtM (5 : Fin 12) ⟨0 + 1, by omega⟩ = false ∧ wtM (5 : Fin 12) ⟨0 + 2, by omega⟩ = true) := by decide
    simp only [h1, h2, ↓reduceIte] at h
    change vecSub F (N.tauOp (1 : Fin 3) (b (11 : Fin 12)))
                    (N.tauOp (0 : Fin 3) (N.tauOp (1 : Fin 3) (N.tauOp (0 : Fin 3) (b (5 : Fin 12))))) =
           vecZero F N.dim at h
    rw [hb5_t0, hN_t_neg, hN_t_neg] at h
    funext i; exact f_eq_of_sub_eq_zero F (congrFun h i)
  have hb9_t2 : N.tauOp (2 : Fin 3) (b (9 : Fin 12)) = vecZero F N.dim := by
    change N.tauOp (2 : Fin 3) (N.tauOp (0 : Fin 3) (b (6 : Fin 12))) = _
    rw [N.tau_far_comm (2 : Fin 3) (0 : Fin 3) _ (by decide), hb6_t2, hN_t0]
  have hb10_t2 : N.tauOp (2 : Fin 3) (b (10 : Fin 12)) = b (9 : Fin 12) := by
    change N.tauOp (2 : Fin 3) (N.tauOp (0 : Fin 3) (b (7 : Fin 12))) = _
    rw [N.tau_far_comm (2 : Fin 3) (0 : Fin 3) _ (by decide), hb7_t2]
  have hb11_t2 : N.tauOp (2 : Fin 3) (b (11 : Fin 12)) = b (1 : Fin 12) := by
    change N.tauOp (2 : Fin 3) (N.tauOp (0 : Fin 3) (b (8 : Fin 12))) = _
    rw [N.tau_far_comm (2 : Fin 3) (0 : Fin 3) _ (by decide), hb8_t2, hN_t_neg, hb2_t0, hneg_neg_vec]
  -- Define phi : M -> N
  let phiFun : (Fin 12 → F.K) → (Fin N.dim → F.K) :=
    fun u => vecFinSum F 12 (fun k => vecSmul F (u k) (b k))
  have hphi_lin : IsLinearOp F phiFun :=
    ⟨fun u1 u2 => by funext i; unfold phiFun vecFinSum vecAdd vecSmul; rw [← finSum_add]; apply finSum_congr F; intro k; exact f_right_distrib F _ _ _,
     fun c u => by funext i; unfold phiFun vecFinSum vecSmul; rw [← finSum_smul]; apply finSum_congr F; intro k; exact F.mul_assoc _ _ _⟩
  have hphi_basis : ∀ k : Fin 12, phiFun (basisVec F 12 k) = b k := by
    intro k; funext i; unfold phiFun vecFinSum
    rw [finSum_single F 12 k]
    · unfold vecSmul basisVec; simp [F.one_mul]
    · intro j hjk; unfold vecSmul basisVec; simp [hjk, f_zero_mul]
  have hmat_zero_col : ∀ (A : Fin 12 → Fin 12 → Int) (k : Fin 12),
      (∀ i : Fin 12, A i k = 0) → matApply F A (basisVec F 12 k) = vecZero F 12 := by
    intro A k hA; rw [matApply_basis]; funext i; rw [hA i]; exact evalInt_zero F
  let phi : KLRHom (modM F) N := {
    toFun := phiFun
    lin := hphi_lin
    map_wt := fun w u => by
      have hlin1 : IsLinearOp F (fun x => phiFun (wtProj F wtM w x)) :=
        ⟨fun x y => by
          dsimp only
          have hwt : wtProj F wtM w (vecAdd F x y) = vecAdd F (wtProj F wtM w x) (wtProj F wtM w y) := by
            funext i; unfold wtProj vecAdd
            by_cases h : wordToList (wtM i) = wordToList w <;> simp [h, F.zero_add]
          rw [hwt, hphi_lin.1],
         fun c x => by
          dsimp only
          have hwt : wtProj F wtM w (vecSmul F c x) = vecSmul F c (wtProj F wtM w x) := by
            funext i; unfold wtProj vecSmul
            by_cases h : wordToList (wtM i) = wordToList w <;> simp [h, f_mul_zero]
          rw [hwt, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => wtProj F N.wt w (phiFun x)) :=
        ⟨fun x y => by
          dsimp only
          rw [hphi_lin.1]; funext i; unfold wtProj vecAdd
          by_cases h : wordToList (N.wt i) = wordToList w <;> simp [h, F.zero_add],
         fun c x => by
          dsimp only
          rw [hphi_lin.2]; funext i; unfold wtProj vecSmul
          by_cases h : wordToList (N.wt i) = wordToList w <;> simp [h, f_mul_zero]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      intro k
      by_cases hw : wordToList (wtM k) = wordToList w
      · have hwtk : wtProj F wtM w (basisVec F 12 k) = basisVec F 12 k := by
          funext i; unfold wtProj basisVec
          by_cases hik : i = k
          · subst hik; simp [hw]
          · simp [hik]
        rw [hwtk, hphi_basis]
        have hweq : wtM k = w := funext ((wordToList_eq_iff _ _).mp hw)
        rw [← hweq, hb_wt k]
      · have hwtk : wtProj F wtM w (basisVec F 12 k) = vecZero F 12 := by
          funext i; unfold wtProj basisVec
          by_cases hik : i = k
          · subst hik; simp [hw]; rfl
          · simp [hik]; rfl
        rw [hwtk, isLinearOp_map_zero F hphi_lin, hphi_basis]
        funext i; have hbi := congrFun (hb_wt k) i; unfold wtProj at hbi ⊢
        by_cases h1 : wordToList (N.wt i) = wordToList (wtM k)
        · have h2 : wordToList (N.wt i) ≠ wordToList w := fun h => hw (h1.symm.trans h)
          simp [h2]; rfl
        · simp only [h1, ↓reduceIte] at hbi
          by_cases h2 : wordToList (N.wt i) = wordToList w
          · simp only [h2, ↓reduceIte]; exact hbi
          · simp only [h2, ↓reduceIte]; rfl
    map_x := fun r u => by
      have hlin1 : IsLinearOp F (fun x => phiFun ((modM F).xOp r x)) :=
        ⟨fun x y => by dsimp only; rw [(matApply_lin F (xM r)).1, hphi_lin.1],
         fun c x => by dsimp only; rw [(matApply_lin F (xM r)).2, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => N.xOp r (phiFun x)) :=
        ⟨fun x y => by dsimp only; rw [hphi_lin.1, (N.x_lin r).1],
         fun c x => by dsimp only; rw [hphi_lin.2, (N.x_lin r).2]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      intro k; rw [hphi_basis]
      apply fin4_forall (P := fun r => _) _ _ _ _ r
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (0 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (0 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb0_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (1 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (1 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb1_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (2 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (2 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb2_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (3 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (3 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb3_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (4 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (4 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb4_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (5 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (5 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb5_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (6 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (6 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb6_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (7 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (7 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb7_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (8 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (0 : Fin 4)) (8 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb8_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (9 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (6 : Fin 12)) from matApply_basis_single_neg F (xM (0 : Fin 4)) (9 : Fin 12) (6 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb9_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (10 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (7 : Fin 12)) from matApply_basis_single_neg F (xM (0 : Fin 4)) (10 : Fin 12) (7 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb10_x0]
        · rw [show (modM F).xOp (0 : Fin 4) (basisVec F 12 (11 : Fin 12)) = basisVec F 12 (4 : Fin 12) from matApply_basis_single_pos F (xM (0 : Fin 4)) (11 : Fin 12) (4 : Fin 12) (by decide),
              hphi_basis, hb11_x0]
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (0 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (1 : Fin 12)) from matApply_basis_single_neg F (xM (1 : Fin 4)) (0 : Fin 12) (1 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb0_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (1 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (1 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb1_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (2 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (2 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb2_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (3 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (4 : Fin 12)) from matApply_basis_single_neg F (xM (1 : Fin 4)) (3 : Fin 12) (4 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb3_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (4 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (4 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb4_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (5 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (5 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb5_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (6 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (6 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb6_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (7 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (7 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb7_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (8 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (5 : Fin 12)) from matApply_basis_single_neg F (xM (1 : Fin 4)) (8 : Fin 12) (5 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb8_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (9 : Fin 12)) = basisVec F 12 (6 : Fin 12) from matApply_basis_single_pos F (xM (1 : Fin 4)) (9 : Fin 12) (6 : Fin 12) (by decide),
              hphi_basis, hb9_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (10 : Fin 12)) = basisVec F 12 (7 : Fin 12) from matApply_basis_single_pos F (xM (1 : Fin 4)) (10 : Fin 12) (7 : Fin 12) (by decide),
              hphi_basis, hb10_x1]
        · rw [show (modM F).xOp (1 : Fin 4) (basisVec F 12 (11 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (1 : Fin 4)) (11 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb11_x1]
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (0 : Fin 12)) = basisVec F 12 (1 : Fin 12) from matApply_basis_single_pos F (xM (2 : Fin 4)) (0 : Fin 12) (1 : Fin 12) (by decide),
              hphi_basis, hb0_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (1 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (1 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb1_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (2 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (2 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb2_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (3 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (3 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb3_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (4 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (4 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb4_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (5 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (5 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb5_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (6 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (7 : Fin 12)) from matApply_basis_single_neg F (xM (2 : Fin 4)) (6 : Fin 12) (7 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb6_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (7 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (7 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb7_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (8 : Fin 12)) = basisVec F 12 (5 : Fin 12) from matApply_basis_single_pos F (xM (2 : Fin 4)) (8 : Fin 12) (5 : Fin 12) (by decide),
              hphi_basis, hb8_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (9 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (10 : Fin 12)) from matApply_basis_single_neg F (xM (2 : Fin 4)) (9 : Fin 12) (10 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb9_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (10 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (2 : Fin 4)) (10 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb10_x2]
        · rw [show (modM F).xOp (2 : Fin 4) (basisVec F 12 (11 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (4 : Fin 12)) from matApply_basis_single_neg F (xM (2 : Fin 4)) (11 : Fin 12) (4 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb11_x2]
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (0 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (0 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb0_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (1 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (1 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb1_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (2 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (2 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb2_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (3 : Fin 12)) = basisVec F 12 (4 : Fin 12) from matApply_basis_single_pos F (xM (3 : Fin 4)) (3 : Fin 12) (4 : Fin 12) (by decide),
              hphi_basis, hb3_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (4 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (4 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb4_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (5 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (5 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb5_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (6 : Fin 12)) = basisVec F 12 (7 : Fin 12) from matApply_basis_single_pos F (xM (3 : Fin 4)) (6 : Fin 12) (7 : Fin 12) (by decide),
              hphi_basis, hb6_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (7 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (7 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb7_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (8 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (8 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb8_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (9 : Fin 12)) = basisVec F 12 (10 : Fin 12) from matApply_basis_single_pos F (xM (3 : Fin 4)) (9 : Fin 12) (10 : Fin 12) (by decide),
              hphi_basis, hb9_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (10 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (10 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb10_x3]
        · rw [show (modM F).xOp (3 : Fin 4) (basisVec F 12 (11 : Fin 12)) = vecZero F 12 from hmat_zero_col (xM (3 : Fin 4)) (11 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb11_x3]
    map_tau := fun r u => by
      have hlin1 : IsLinearOp F (fun x => phiFun ((modM F).tauOp r x)) :=
        ⟨fun x y => by dsimp only; rw [(matApply_lin F (tM r)).1, hphi_lin.1],
         fun c x => by dsimp only; rw [(matApply_lin F (tM r)).2, hphi_lin.2]⟩
      have hlin2 : IsLinearOp F (fun x => N.tauOp r (phiFun x)) :=
        ⟨fun x y => by dsimp only; rw [hphi_lin.1, (N.tau_lin r).1],
         fun c x => by dsimp only; rw [hphi_lin.2, (N.tau_lin r).2]⟩
      apply linearOp_eq_on_basis F hlin1 hlin2 _ u
      intro k; rw [hphi_basis]
      apply fin3_forall (P := fun r => _) _ _ _ r
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (0 : Fin 12)) = basisVec F 12 (2 : Fin 12) from matApply_basis_single_pos F (tM (0 : Fin 3)) (0 : Fin 12) (2 : Fin 12) (by decide), hphi_basis, hb0_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (1 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (0 : Fin 3)) (1 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb1_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (2 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (1 : Fin 12)) from matApply_basis_single_neg F (tM (0 : Fin 3)) (2 : Fin 12) (1 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb2_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (3 : Fin 12)) = basisVec F 12 (5 : Fin 12) from matApply_basis_single_pos F (tM (0 : Fin 3)) (3 : Fin 12) (5 : Fin 12) (by decide), hphi_basis, hb3_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (4 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (0 : Fin 3)) (4 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb4_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (5 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (4 : Fin 12)) from matApply_basis_single_neg F (tM (0 : Fin 3)) (5 : Fin 12) (4 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb5_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (6 : Fin 12)) = basisVec F 12 (9 : Fin 12) from matApply_basis_single_pos F (tM (0 : Fin 3)) (6 : Fin 12) (9 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (7 : Fin 12)) = basisVec F 12 (10 : Fin 12) from matApply_basis_single_pos F (tM (0 : Fin 3)) (7 : Fin 12) (10 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (8 : Fin 12)) = basisVec F 12 (11 : Fin 12) from matApply_basis_single_pos F (tM (0 : Fin 3)) (8 : Fin 12) (11 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (9 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (0 : Fin 3)) (9 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb9_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (10 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (0 : Fin 3)) (10 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb10_t0]
        · rw [show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (11 : Fin 12)) = basisVec F 12 (5 : Fin 12) from matApply_basis_single_pos F (tM (0 : Fin 3)) (11 : Fin 12) (5 : Fin 12) (by decide), hphi_basis, hb11_t0]
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (0 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (1 : Fin 3)) (0 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb0_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (1 : Fin 12)) = basisVec F 12 (0 : Fin 12) from matApply_basis_single_pos F (tM (1 : Fin 3)) (1 : Fin 12) (0 : Fin 12) (by decide), hphi_basis, hb1_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (2 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (1 : Fin 3)) (2 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb2_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (3 : Fin 12)) = basisVec F 12 (6 : Fin 12) from matApply_basis_single_pos F (tM (1 : Fin 3)) (3 : Fin 12) (6 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (4 : Fin 12)) = basisVec F 12 (7 : Fin 12) from matApply_basis_single_pos F (tM (1 : Fin 3)) (4 : Fin 12) (7 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (5 : Fin 12)) = basisVec F 12 (8 : Fin 12) from matApply_basis_single_pos F (tM (1 : Fin 3)) (5 : Fin 12) (8 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (6 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (4 : Fin 12)) from matApply_basis_single_neg F (tM (1 : Fin 3)) (6 : Fin 12) (4 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb6_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (7 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (1 : Fin 3)) (7 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb7_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (8 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (1 : Fin 3)) (8 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb8_t1]
        · have ht1_e9 : (modM F).tauOp (1 : Fin 3) (basisVec F 12 (9 : Fin 12)) =
              vecSub F (basisVec F 12 (11 : Fin 12)) (basisVec F 12 (3 : Fin 12)) := by
            change matApply F (tM (1 : Fin 3)) (basisVec F 12 (9 : Fin 12)) = _
            rw [matApply_basis]
            funext i; apply fin12_forall _ _ _ _ _ _ _ _ _ _ _ _ i <;>
              simp [tM, fin12_val_eq, evalInt_zero, evalInt_one, evalInt_neg,
                    vecSub, basisVec, f_sub_zero, f_zero_sub, f_sub_self]
          rw [ht1_e9, isLinearOp_map_sub F hphi_lin, hphi_basis, hphi_basis, hb9_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (10 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (4 : Fin 12)) from matApply_basis_single_neg F (tM (1 : Fin 3)) (10 : Fin 12) (4 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb10_t1]
        · rw [show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (11 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (10 : Fin 12)) from matApply_basis_single_neg F (tM (1 : Fin 3)) (11 : Fin 12) (10 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb11_t1]
      · apply fin12_forall (P := fun k => _) _ _ _ _ _ _ _ _ _ _ _ _ k
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (0 : Fin 12)) = basisVec F 12 (3 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (0 : Fin 12) (3 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (1 : Fin 12)) = basisVec F 12 (4 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (1 : Fin 12) (4 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (2 : Fin 12)) = basisVec F 12 (5 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (2 : Fin 12) (5 : Fin 12) (by decide), hphi_basis]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (3 : Fin 12)) = basisVec F 12 (1 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (3 : Fin 12) (1 : Fin 12) (by decide), hphi_basis, hb3_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (4 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (2 : Fin 3)) (4 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb4_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (5 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (2 : Fin 3)) (5 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb5_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (6 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (2 : Fin 3)) (6 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb6_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (7 : Fin 12)) = basisVec F 12 (6 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (7 : Fin 12) (6 : Fin 12) (by decide), hphi_basis, hb7_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (8 : Fin 12)) = vecSub F (vecZero F 12) (basisVec F 12 (2 : Fin 12)) from matApply_basis_single_neg F (tM (2 : Fin 3)) (8 : Fin 12) (2 : Fin 12) (by decide),
              isLinearOp_map_sub F hphi_lin, isLinearOp_map_zero F hphi_lin, hphi_basis, hb8_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (9 : Fin 12)) = vecZero F 12 from hmat_zero_col (tM (2 : Fin 3)) (9 : Fin 12) (by decide), isLinearOp_map_zero F hphi_lin, hb9_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (10 : Fin 12)) = basisVec F 12 (9 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (10 : Fin 12) (9 : Fin 12) (by decide), hphi_basis, hb10_t2]
        · rw [show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (11 : Fin 12)) = basisVec F 12 (1 : Fin 12) from matApply_basis_single_pos F (tM (2 : Fin 3)) (11 : Fin 12) (1 : Fin 12) (by decide), hphi_basis, hb11_t2]
  }
  refine ⟨phi, ?_, ?_⟩
  · intro u v
    have hv : v = vecSmul F (v (0 : Fin 1)) e1 := by
      funext i; apply fin1_forall _ i; unfold vecSmul e1 basisVec; simp [f_mul_one]
    change phiFun (vecSmul F (v (0 : Fin 1)) (matApply F embVMat u)) = f.toFun u v
    rw [hphi_lin.2]
    have hfv : f.toFun u v = vecSmul F (v (0 : Fin 1)) (f.toFun u e1) := by
      calc f.toFun u v = f.toFun u (vecSmul F (v (0 : Fin 1)) e1) := by rw [← hv]
        _ = vecSmul F (v (0 : Fin 1)) (f.toFun u e1) := (f.lin_right u).2 _ _
    rw [hfv]
    congr 1
    have hlinL : IsLinearOp F (fun x => phiFun (matApply F embVMat x)) :=
      ⟨fun x y => by dsimp only; rw [(matApply_lin F embVMat).1, hphi_lin.1],
       fun c x => by dsimp only; rw [(matApply_lin F embVMat).2, hphi_lin.2]⟩
    apply linearOp_eq_on_basis F hlinL (f.lin_left e1) _ u
    apply fin3_forall
    · rw [matApply_basis_single_pos F embVMat (0 : Fin 3) (0 : Fin 12) (by decide), hphi_basis]
    · rw [matApply_basis_single_pos F embVMat (1 : Fin 3) (1 : Fin 12) (by decide), hphi_basis]
    · rw [matApply_basis_single_pos F embVMat (2 : Fin 3) (2 : Fin 12) (by decide), hphi_basis]
  · intro psi hpsi m
    apply linearOp_eq_on_basis F psi.lin phi.lin _ m
    have hpsi0 : psi.toFun (basisVec F 12 (0 : Fin 12)) = b (0 : Fin 12) := by
      have h := hpsi v0 e1
      have hu : univ.toFun v0 e1 = basisVec F 12 (0 : Fin 12) := by
        change vecSmul F F.one (matApply F embVMat v0) = _
        rw [vecSmul_one]; exact matApply_basis_single_pos F embVMat (0 : Fin 3) (0 : Fin 12) (by decide)
      rw [hu] at h; exact h
    have hpsi1 : psi.toFun (basisVec F 12 (1 : Fin 12)) = b (1 : Fin 12) := by
      have h := hpsi v1 e1
      have hu : univ.toFun v1 e1 = basisVec F 12 (1 : Fin 12) := by
        change vecSmul F F.one (matApply F embVMat v1) = _
        rw [vecSmul_one]; exact matApply_basis_single_pos F embVMat (1 : Fin 3) (1 : Fin 12) (by decide)
      rw [hu] at h; exact h
    have hpsi2 : psi.toFun (basisVec F 12 (2 : Fin 12)) = b (2 : Fin 12) := by
      have h := hpsi v2 e1
      have hu : univ.toFun v2 e1 = basisVec F 12 (2 : Fin 12) := by
        change vecSmul F F.one (matApply F embVMat v2) = _
        rw [vecSmul_one]; exact matApply_basis_single_pos F embVMat (2 : Fin 3) (2 : Fin 12) (by decide)
      rw [hu] at h; exact h
    have hpsi3 : psi.toFun (basisVec F 12 (3 : Fin 12)) = b (3 : Fin 12) := by
      rw [← show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (0 : Fin 12)) = basisVec F 12 (3 : Fin 12) from
        matApply_basis_single_pos F (tM (2 : Fin 3)) (0 : Fin 12) (3 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi0]
    have hpsi4 : psi.toFun (basisVec F 12 (4 : Fin 12)) = b (4 : Fin 12) := by
      rw [← show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (1 : Fin 12)) = basisVec F 12 (4 : Fin 12) from
        matApply_basis_single_pos F (tM (2 : Fin 3)) (1 : Fin 12) (4 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi1]
    have hpsi5 : psi.toFun (basisVec F 12 (5 : Fin 12)) = b (5 : Fin 12) := by
      rw [← show (modM F).tauOp (2 : Fin 3) (basisVec F 12 (2 : Fin 12)) = basisVec F 12 (5 : Fin 12) from
        matApply_basis_single_pos F (tM (2 : Fin 3)) (2 : Fin 12) (5 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi2]
    have hpsi6 : psi.toFun (basisVec F 12 (6 : Fin 12)) = b (6 : Fin 12) := by
      rw [← show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (3 : Fin 12)) = basisVec F 12 (6 : Fin 12) from
        matApply_basis_single_pos F (tM (1 : Fin 3)) (3 : Fin 12) (6 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi3]
    have hpsi7 : psi.toFun (basisVec F 12 (7 : Fin 12)) = b (7 : Fin 12) := by
      rw [← show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (4 : Fin 12)) = basisVec F 12 (7 : Fin 12) from
        matApply_basis_single_pos F (tM (1 : Fin 3)) (4 : Fin 12) (7 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi4]
    have hpsi8 : psi.toFun (basisVec F 12 (8 : Fin 12)) = b (8 : Fin 12) := by
      rw [← show (modM F).tauOp (1 : Fin 3) (basisVec F 12 (5 : Fin 12)) = basisVec F 12 (8 : Fin 12) from
        matApply_basis_single_pos F (tM (1 : Fin 3)) (5 : Fin 12) (8 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi5]
    have hpsi9 : psi.toFun (basisVec F 12 (9 : Fin 12)) = b (9 : Fin 12) := by
      rw [← show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (6 : Fin 12)) = basisVec F 12 (9 : Fin 12) from
        matApply_basis_single_pos F (tM (0 : Fin 3)) (6 : Fin 12) (9 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi6]
    have hpsi10 : psi.toFun (basisVec F 12 (10 : Fin 12)) = b (10 : Fin 12) := by
      rw [← show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (7 : Fin 12)) = basisVec F 12 (10 : Fin 12) from
        matApply_basis_single_pos F (tM (0 : Fin 3)) (7 : Fin 12) (10 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi7]
    have hpsi11 : psi.toFun (basisVec F 12 (11 : Fin 12)) = b (11 : Fin 12) := by
      rw [← show (modM F).tauOp (0 : Fin 3) (basisVec F 12 (8 : Fin 12)) = basisVec F 12 (11 : Fin 12) from
        matApply_basis_single_pos F (tM (0 : Fin 3)) (8 : Fin 12) (11 : Fin 12) (by decide)]
      rw [psi.map_tau, hpsi8]
    intro k
    rw [show phi.toFun (basisVec F 12 k) = b k from hphi_basis k]
    revert k; exact fin12_forall hpsi0 hpsi1 hpsi2 hpsi3 hpsi4 hpsi5 hpsi6 hpsi7 hpsi8 hpsi9 hpsi10 hpsi11

/-! ## Section 8: Kostant Partitions and Final Assembly -/

private def kpA1 : KostantPartition := ⟨[.a1], trivial⟩
private def kpA2 : KostantPartition := ⟨[.a2], trivial⟩
private def kpA12 : KostantPartition := ⟨[.a12], trivial⟩
private def kpA2A1 : KostantPartition := ⟨[.a2, .a1], ⟨by decide, trivial⟩⟩
private def kpLam : KostantPartition := ⟨[.a2, .a1, .a1], ⟨by decide, ⟨by decide, trivial⟩⟩⟩
private def kpHead : KostantPartition := ⟨[.a2, .a12, .a1], ⟨by decide, ⟨by decide, trivial⟩⟩⟩
private def kpSoc : KostantPartition := ⟨[.a2, .a2, .a1, .a1], ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩

private theorem not_wordLexLt_of_eq : ∀ l : List Bool, ¬ wordLexLt l l
  | [] => fun h => h
  | _ :: ls => fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨_, htl⟩
      · rw [h1] at h2; cases h2
      · exact not_wordLexLt_of_eq ls htl

private theorem part1_proof (F : FieldObj) :
    ∃ (lam mu headK socK : KostantPartition)
      (Llam : KLRMod F 1) (Lmu : KLRMod F 1)
      (M : KLRMod F (1 + 1)) (Lhead Lsoc : KLRMod F (1 + 1)),
      kostantLexLt mu lam ∧
      HasKostantPartition Llam lam ∧
      IsRealSimple Lmu ∧
      HasKostantPartition Lmu mu ∧
      IsConvolutionProduct Llam Lmu M ∧
      HasLengthTwoFiltration M Lsoc Lhead ∧
      IsSimpleHeadOf Lhead M ∧
      HasKostantPartition Lhead headK ∧
      HasKostantPartition Lsoc socK ∧
      kostantLexLt socK headK ∧
      kostantBiLexLt socK headK := by
  refine ⟨kpA2, kpA1, kpA2A1, kpA12, modL1 F true, modL1 F false, modPos F, modA21 F, modA12 F,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inl (by decide)
  · refine ⟨isSimple_modL1 F true, rfl, ⟨(0 : Fin 1), rfl⟩, fin1_forall (not_wordLexLt_of_eq [true])⟩
  · exact isRealSimple_modL1 F false
  · refine ⟨isSimple_modL1 F false, rfl, ⟨(0 : Fin 1), rfl⟩, fin1_forall (not_wordLexLt_of_eq [false])⟩
  · exact isConv_modPos F
  · exact (filtration_and_head_pos F).1
  · exact (filtration_and_head_pos F).2
  · refine ⟨isSimple_dim_one (modA21 F) rfl, rfl, ⟨(0 : Fin 1), rfl⟩, fin1_forall (not_wordLexLt_of_eq [true, false])⟩
  · refine ⟨isSimple_dim_one (modA12 F) rfl, rfl, ⟨(0 : Fin 1), rfl⟩, fin1_forall (not_wordLexLt_of_eq [false, true])⟩
  · exact Or.inl (by decide)
  · exact ⟨rfl, Or.inl (by decide), Or.inl (by decide)⟩

private theorem part2_proof (F : FieldObj) :
    ∃ (lam mu headK socK : KostantPartition)
      (Llam : KLRMod F 3) (Lmu : KLRMod F 1)
      (M : KLRMod F (3 + 1)) (Lhead Lsoc : KLRMod F (3 + 1)),
      kostantLexLt mu lam ∧
      HasKostantPartition Llam lam ∧
      IsRealSimple Lmu ∧
      HasKostantPartition Lmu mu ∧
      IsConvolutionProduct Llam Lmu M ∧
      HasLengthTwoFiltration M Lsoc Lhead ∧
      IsSimpleHeadOf Lhead M ∧
      HasKostantPartition Lhead headK ∧
      HasKostantPartition Lsoc socK ∧
      kostantLexLt headK socK ∧
      kostantBiLexLt headK socK := by
  refine ⟨kpLam, kpA2, kpHead, kpSoc, modV F, modL1 F true, modM F, modQ F, modS F,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inr ⟨rfl, trivial⟩
  · refine ⟨isSimple_modV F, rfl, ⟨(0 : Fin 3), rfl⟩, fin3_forall
      (not_wordLexLt_of_eq [true, false, false])
      (not_wordLexLt_of_eq [true, false, false])
      (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)⟩
  · exact isRealSimple_modL1 F true
  · refine ⟨isSimple_modL1 F true, rfl, ⟨(0 : Fin 1), rfl⟩, fin1_forall (not_wordLexLt_of_eq [true])⟩
  · exact isConv_modM F
  · exact (filtration_and_head_M F).1
  · exact (filtration_and_head_M F).2
  · have hq0 : ¬ wordLexLt [true, false, true, false] [true, false, false, true] := by
      intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h⟩
      · cases h1
      · rcases h with ⟨_, h2⟩ | ⟨_, h⟩
        · cases h2
        · rcases h with ⟨h3, _⟩ | ⟨h3, _⟩ <;> cases h3
    have hq2 : ¬ wordLexLt [true, false, true, false] [false, true, false, true] := by
      intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    have hq4 : ¬ wordLexLt [true, false, true, false] [false, true, true, false] := by
      intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    refine ⟨isSimple_modQ F, rfl, ⟨(3 : Fin 6), rfl⟩,
      fin6_forall hq0 hq0 hq2 (not_wordLexLt_of_eq [true, false, true, false]) hq4 hq4⟩
  · have hs4 : ¬ wordLexLt [true, true, false, false] [true, false, true, false] := by
      intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h⟩
      · cases h1
      · rcases h with ⟨h2, _⟩ | ⟨h2, _⟩ <;> cases h2
    refine ⟨isSimple_modS F, rfl, ⟨(0 : Fin 6), rfl⟩,
      fin6_forall (not_wordLexLt_of_eq [true, true, false, false])
        (not_wordLexLt_of_eq [true, true, false, false])
        (not_wordLexLt_of_eq [true, true, false, false])
        (not_wordLexLt_of_eq [true, true, false, false]) hs4 hs4⟩
  · exact Or.inr ⟨rfl, Or.inl (by decide)⟩
  · exact ⟨rfl, Or.inr ⟨rfl, Or.inl (by decide)⟩, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩

end OMA.P_mo_396213

theorem OMA.solution : type_of% @OMA.S_mo_396213.main :=
  ⟨⟨OMA.P_mo_396213.fieldF2, trivial⟩,
   OMA.P_mo_396213.part1_proof,
   OMA.P_mo_396213.part2_proof⟩

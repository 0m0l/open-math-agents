import OMAStatements.S_mo_492612
import Mathlib

-- Problem: mo-492612
-- Upstream: https://mathoverflow.net/questions/492612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_492612
open OMA.S_mo_492612
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma cn (D : CartanDatum ι) : D.C * nakayama D = D.C.transpose := by
  rw [nakayama, ← mul_assoc, D.mul_inv, one_mul]

lemma equivH (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) :
    IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ := by
  have aux (k : ℕ) : (D.C.transpose * D.Cinv)^k * D.C.transpose =
      D.C * nakayama D ^ (k+1) := by
    induction k with
    | zero => simp [cn]
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_assoc D.C.transpose,
        D.inv_mul, mul_one, pow_succ' (nakayama D) (k+1), ← mul_assoc, cn]
  unfold IsNHomogeneous IsTwistedFracCY tauN
  rw [smul_pow, ← pow_mul, smul_mul_assoc, aux, ← mul_smul_comm]
  have cancel (A B : Matrix ι ι ℤ) : D.C * A = D.C * B ↔ A = B := by
    constructor
    · intro h
      simpa only [← mul_assoc, D.inv_mul, one_mul] using congrArg (D.Cinv * ·) h
    · exact congrArg _
  rw [cancel]
  have inv (A : Matrix ι ι ℤ) :
      (-1 : ℤ)^(n*l) • ((-1 : ℤ)^(n*l) • A) = A := by
    rw [smul_smul, ← mul_pow]
    simp
  constructor
  · intro h; rw [← h, inv]
  · intro h; rw [h, inv]

lemma obstruction (D : CartanDatum ι) (m : ℕ) (hm : 0 < m)
    (period : (-nakayama D)^m = 1)
    (pos : ∀ r : Fin m, ∃ i j, 0 < ((-nakayama D)^r.val) i j)
    (l : ℕ) (σ : Equiv.Perm ι) : ¬ IsNHomogeneous D 1 l σ := by
  intro h
  have e := (equivH D 1 l σ).mp h
  unfold IsTwistedFracCY at e
  rw [one_mul] at e
  have eq : (-nakayama D)^(l+1) = -permMatrix σ := by
    rw [← neg_one_smul ℤ (nakayama D), smul_pow, e, smul_smul,
      pow_succ, mul_right_comm, ← mul_pow]
    simp
  have red (k : ℕ) : (-nakayama D)^k = (-nakayama D)^(k%m) := by
    conv => lhs; arg 2; rw [← Nat.mod_add_div k m]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  obtain ⟨i,j,hij⟩ := pos ⟨_, Nat.mod_lt (l+1) hm⟩
  change 0 < ((-nakayama D)^((l+1)%m)) i j at hij
  rw [← red, eq, Matrix.neg_apply, permMatrix, Matrix.of_apply] at hij
  split at hij <;> norm_num at hij

omit [DecidableEq ι] [DecidableEq κ] in
lemma km (A B : Matrix ι ι ℤ) (X Y : Matrix κ κ ℤ) :
    kron A X * kron B Y = kron (A*B) (X*Y) :=
  (Matrix.mul_kronecker_mul A B X Y).symm

omit [Fintype ι] [Fintype κ] in
lemma ko : kron (1 : Matrix ι ι ℤ) (1 : Matrix κ κ ℤ) = 1 :=
  Matrix.one_kronecker_one

def tensor (A : CartanDatum ι) (B : CartanDatum κ) : CartanDatum (ι × κ) where
  C := kron A.C B.C
  Cinv := kron A.Cinv B.Cinv
  mul_inv := by rw [km, A.mul_inv, B.mul_inv, ko]
  inv_mul := by rw [km, A.inv_mul, B.inv_mul, ko]

lemma kn (A : CartanDatum ι) (B : CartanDatum κ) :
    nakayama (tensor A B) = kron (nakayama A) (nakayama B) :=
  km A.Cinv A.C.transpose B.Cinv B.C.transpose

lemma closure (A : CartanDatum ι) (B : CartanDatum κ)
    (a b l : ℕ) (s : Equiv.Perm ι) (t : Equiv.Perm κ)
    (ha : IsNHomogeneous A a l s) (hb : IsNHomogeneous B b l t) :
    IsNHomogeneous (tensor A B) (a+b) l (Equiv.prodCongr s t) := by
  rw [equivH] at ha hb ⊢
  unfold IsTwistedFracCY at ha hb ⊢
  have kp (k : ℕ) : (kron (nakayama A) (nakayama B))^k =
      kron (nakayama A ^ k) (nakayama B ^ k) := by
    induction k with
    | zero => simp only [pow_zero, ko]
    | succ k ih => rw [pow_succ, ih, km, pow_succ, pow_succ]
  rw [kn, kp, ha, hb, add_mul, pow_add]
  ext ⟨i,j⟩ ⟨u,v⟩
  simp [kron, permMatrix, Prod.mk.injEq, ite_and]
  split_ifs <;> rfl

def dA3Alt : CartanDatum (Fin 3) where
  C := cartanA3Alt
  Cinv := !![1, 0, 0; -1, 1, -1; 0, 0, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma hA3Alt : IsNHomogeneous dA3Alt 1 1 Fin.revPerm := by
  rw [equivH]
  unfold IsTwistedFracCY
  decide +kernel

lemma noA3Alt : IsNoProjInj dA3Alt := by
  have h : ∀ j k : Fin 3, ∃ i, cartanA3Alt.transpose i j ≠ cartanA3Alt i k := by
    decide +kernel
  intro j k e
  obtain ⟨i, hi⟩ := h j k
  exact hi (congrFun e i)

def dA5Sym : CartanDatum (Fin 5) where
  C := cartanA5Sym
  Cinv := !![1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, -1, 1, -1, 0; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma hA5Sym : IsNHomogeneous dA5Sym 1 2 Fin.revPerm := by
  rw [equivH]
  unfold IsTwistedFracCY
  decide +kernel

lemma noA5Sym : IsNoProjInj dA5Sym := by
  have h : ∀ j k : Fin 5, ∃ i, cartanA5Sym.transpose i j ≠ cartanA5Sym i k := by
    decide +kernel
  intro j k e
  obtain ⟨i, hi⟩ := h j k
  exact hi (congrFun e i)

def dD4Star : CartanDatum (Fin 4) where
  C := cartanD4Star
  Cinv := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -1, -1, -1, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma hD4Star : IsNHomogeneous dD4Star 1 2 (Equiv.refl _) := by
  rw [equivH]
  unfold IsTwistedFracCY
  decide +kernel

lemma noD4Star : IsNoProjInj dD4Star := by
  have h : ∀ j k : Fin 4, ∃ i, cartanD4Star.transpose i j ≠ cartanD4Star i k := by
    decide +kernel
  intro j k e
  obtain ⟨i, hi⟩ := h j k
  exact hi (congrFun e i)

def dCan2222 : CartanDatum (Fin 6) where
  C := cartanCan2222
  Cinv := !![1, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0; -1, 0, 0, 1, 0, 0; -1, 0, 0, 0, 1, 0; 2, -1, -1, -1, -1, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma hCan2222 : IsNHomogeneous dCan2222 2 1 (Equiv.refl _) := by
  rw [equivH]
  unfold IsTwistedFracCY
  decide +kernel

lemma noCan2222 : IsNoProjInj dCan2222 := by
  have h : ∀ j k : Fin 6, ∃ i, cartanCan2222.transpose i j ≠ cartanCan2222 i k := by
    decide +kernel
  intro j k e
  obtain ⟨i, hi⟩ := h j k
  exact hi (congrFun e i)

def dA2 : CartanDatum (Fin 2) where
  C := cartanA2
  Cinv := !![1, 0; -1, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma badA2 : ∀ l σ, ¬ IsNHomogeneous dA2 1 l σ := by
  apply obstruction dA2 3 (by decide)
  · decide +kernel
  · intro r
    fin_cases r
    · exact ⟨0, 0, by decide +kernel⟩
    · exact ⟨1, 0, by decide +kernel⟩
    · exact ⟨0, 1, by decide +kernel⟩

def dA3Lin : CartanDatum (Fin 3) where
  C := cartanA3Lin
  Cinv := !![1, 0, 0; -1, 1, 0; 0, -1, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma badA3Lin : ∀ l σ, ¬ IsNHomogeneous dA3Lin 1 l σ := by
  apply obstruction dA3Lin 4 (by decide)
  · decide +kernel
  · intro r
    fin_cases r
    · exact ⟨0, 0, by decide +kernel⟩
    · exact ⟨1, 0, by decide +kernel⟩
    · exact ⟨0, 2, by decide +kernel⟩
    · exact ⟨0, 1, by decide +kernel⟩

def dA4Alt : CartanDatum (Fin 4) where
  C := cartanA4Alt
  Cinv := !![1, 0, 0, 0; -1, 1, -1, 0; 0, 0, 1, 0; 0, 0, -1, 1]
  mul_inv := by decide +kernel
  inv_mul := by decide +kernel

lemma badA4Alt : ∀ l σ, ¬ IsNHomogeneous dA4Alt 1 l σ := by
  apply obstruction dA4Alt 5 (by decide)
  · decide +kernel
  · intro r
    fin_cases r
    · exact ⟨0, 0, by decide +kernel⟩
    · exact ⟨1, 0, by decide +kernel⟩
    · exact ⟨1, 2, by decide +kernel⟩
    · exact ⟨0, 3, by decide +kernel⟩
    · exact ⟨0, 1, by decide +kernel⟩

end OMA.Aux_mo_492612

open OMA.S_mo_492612 OMA.Aux_mo_492612

theorem OMA.solution : type_of% @OMA.S_mo_492612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ _ D n l σ
    exact ⟨cn D, equivH D n l σ⟩
  · intro ι κ _ _ _ _ A B
    exact ⟨tensor A B, rfl, rfl, kn A B, closure A B⟩
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨⟨Fin 3, inferInstance, inferInstance, dA3Alt, Fin.revPerm,
        by simp, hA3Alt⟩, ⟨Fin 4, inferInstance, inferInstance, dD4Star,
        by simp, hD4Star⟩⟩
    | succ n _ ih =>
      obtain ⟨⟨ι, fi, di, A, s, ca, ha⟩, ⟨κ, fk, dk, B, cb, hb⟩⟩ := ih
      exact ⟨⟨ι × Fin 3, inferInstance, inferInstance, tensor A dA3Alt,
        Equiv.prodCongr s Fin.revPerm, by simp [ca, pow_succ],
        closure A dA3Alt n 1 1 s Fin.revPerm ha hA3Alt⟩,
        ⟨κ × Fin 4, inferInstance, inferInstance, tensor B dD4Star,
        by simp [cb, pow_succ],
        closure B dD4Star n 1 2 (Equiv.refl _) (Equiv.refl _) hb hD4Star⟩⟩
  · exact ⟨⟨dA3Alt, Fin.revPerm, rfl, hA3Alt, noA3Alt⟩,
      ⟨dA5Sym, Fin.revPerm, rfl, hA5Sym, noA5Sym⟩,
      ⟨dD4Star, rfl, hD4Star, noD4Star⟩,
      ⟨dCan2222, rfl, hCan2222, noCan2222⟩⟩
  · exact ⟨⟨dA2, rfl, badA2⟩, ⟨dA3Lin, rfl, badA3Lin⟩, ⟨dA4Alt, rfl, badA4Alt⟩⟩

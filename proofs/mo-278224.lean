import OMAStatements.S_mo_278224
import Mathlib
open OMA.S_mo_278224
namespace Aux278

instance {m n} (A B : RectMat m n) : Decidable (matEq A B) :=
  inferInstanceAs (Decidable (∀ i j, A i j = B i j))

variable {m n : ℕ}

lemma fs (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    unfold finSum at *
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last n)) (ih fun i => f i.castSucc)

lemma kk (A : Mat m) (B : Mat n) (i j : Fin m × Fin n) :
    matKron A B (finProdFinEquiv i) (finProdFinEquiv j) = A i.1 j.1 * B i.2 j.2 := by
  have hn := Nat.zero_lt_of_lt i.2.isLt
  unfold matKron
  rw [dif_pos hn]
  conv => rhs; rw [← finProdFinEquiv.symm_apply_apply i, ← finProdFinEquiv.symm_apply_apply j]
  rfl

lemma km (A C : Mat m) (B D : Mat n) :
    matMul (matKron A B) (matKron C D) = matKron (matMul A C) (matMul B D) := by
  funext i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  rw [kk]
  simp only [matMul, fs]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [kk, kk]
  ring

lemma ma (A B C : Mat n) : matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp [matMul, matAdd, fs, add_mul, Finset.sum_add_distrib]

lemma am (A B C : Mat n) : matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp [matMul, matAdd, fs, mul_add, Finset.sum_add_distrib]

lemma mi (A : Mat n) : matMul A (matId n) = A := by
  funext i j
  simp [matMul, matId, fs]
lemma im (A : Mat n) : matMul (matId n) A = A := by
  funext i j
  simp [matMul, matId, fs]

lemma kl (A C : Mat m) (B : Mat n) :
    matComm (matKronSum A B) (matKron C (matId n)) = matKron (matComm A C) (matId n) := by
  simp only [matKronSum, matComm, ma, am, km, mi, im]
  funext i j
  simp only [matSub, matAdd, matKron]
  split <;> ring

lemma kr (A : Mat m) (B D : Mat n) :
    matComm (matKronSum A B) (matKron (matId m) D) = matKron (matId m) (matComm B D) := by
  simp only [matKronSum, matComm, ma, am, km, mi, im]
  funext i j
  simp only [matSub, matAdd, matKron]
  split <;> ring

lemma kc (A C : Mat m) (B D : Mat n) :
    matComm (matKronSum A B) (matKronSum C D) = matKronSum (matComm A C) (matComm B D) := by
  simp only [matKronSum, matComm, ma, am, km, mi, im]
  funext i j
  simp only [matSub, matAdd, matKron]
  split <;> ring

lemma ks (A : Mat m) (B : Mat n) (c : ℤ) :
    matKronSum (matScale c A) (matScale c B) = matScale c (matKronSum A B) := by
  funext i j
  simp only [matKronSum, matAdd, matKron, matScale]
  split <;> ring

lemma kz : matKronSum (matZero m m) (matZero n n) = matZero (m*n) (m*n) := by
  funext i j
  simp [matKronSum, matAdd, matKron, matZero]

lemma eqm {A B : Mat n} (h : matEq A B) : A = B := funext fun i => funext (h i)
lemma tensor (m n) (R : B2Rep m) (S : B2Rep n) (h : IsB2Rep R) (g : IsB2Rep S) :
    IsB2Rep (b2Tensor R S) := by
  constructor <;> simp only [b2Tensor, kc,
    eqm h.h1_h2, eqm g.h1_h2,
    eqm h.e1_f1, eqm g.e1_f1,
    eqm h.e2_f2, eqm g.e2_f2,
    eqm h.e1_f2, eqm g.e1_f2,
    eqm h.e2_f1, eqm g.e2_f1,
    eqm h.h1_e1, eqm g.h1_e1,
    eqm h.h1_f1, eqm g.h1_f1,
    eqm h.h1_e2, eqm g.h1_e2,
    eqm h.h1_f2, eqm g.h1_f2,
    eqm h.h2_e2, eqm g.h2_e2,
    eqm h.h2_f2, eqm g.h2_f2,
    eqm h.h2_e1, eqm g.h2_e1,
    eqm h.h2_f1, eqm g.h2_f1,
    eqm h.serre_e12, eqm g.serre_e12,
    eqm h.serre_f12, eqm g.serre_f12,
    eqm h.serre_e21, eqm g.serre_e21,
    eqm h.serre_f21, eqm g.serre_f21, ks, kz, matEq, implies_true]

def nz (f : Fin n → ℤ) := (List.finRange n).filter (fun i => f i != 0)

def fast {k} (A : RectMat m k) (B : RectMat k n) : RectMat m n :=
  fun i j => (nz (A i)).foldr (fun r t => A i r * B r j + t) 0

lemma mf {k} (A : RectMat m k) (B : RectMat k n) : matMul A B = fast A B := by
  funext i j
  unfold matMul fast nz
  rw [fs, ← List.sum_ofFn, List.ofFn_eq_map]
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : A i a = 0 <;> simp [h, ih]

def test (A B : RectMat m n) :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => A i j == B i j

lemma ok {A B : RectMat m n} (h : test A B = true) : matEq A B := by
  simpa [test, matEq] using h

lemma assoc (A B C : Mat n) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, fs, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma sand (X P A : Mat n) (h : matEq (matMul P X) (matMul X P)) :
    matComm X (matMul (matMul P A) P) = matMul (matMul P (matComm X A)) P := by
  unfold matComm matSub
  have sm (B C D : Mat n) : matMul B (matSub C D) = matSub (matMul B C) (matMul B D) := by
    funext i j
    simp [matMul, matSub, fs, mul_sub, Finset.sum_sub_distrib]
  have ms (B C D : Mat n) : matMul (matSub C D) B = matSub (matMul C B) (matMul D B) := by
    funext i j
    simp [matMul, matSub, fs, sub_mul, Finset.sum_sub_distrib]
  unfold matSub at sm ms
  rw [sm, ms, ← assoc X, ← assoc X, ← eqm h, assoc P X, assoc (matMul P A) P, eqm h]
  simp only [assoc]

lemma idem (P A : Mat n) (h : matEq (matMul P P) (matScale 20 P)) :
    matEq (matMul P (matMul (matMul P A) P)) (matScale 20 (matMul (matMul P A) P)) ∧
    matEq (matMul (matMul (matMul P A) P) P) (matScale 20 (matMul (matMul P A) P)) := by
  have l (B C : Mat n) : matMul (matScale 20 B) C = matScale 20 (matMul B C) := by
    funext i j
    simp [matMul, matScale, fs, Finset.mul_sum, mul_assoc]
  have r (B C : Mat n) : matMul B (matScale 20 C) = matScale 20 (matMul B C) := by
    funext i j
    simp only [matMul, matScale, fs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [← assoc P, ← assoc P, eqm h, l, l, assoc (matMul P A), eqm h, r]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def law (R : B2Rep n) (X : Mat n) (Y : Mat 10) :=
  ∀ k : Fin 10, matEq (matComm X (b2AdjBasisX2 R k))
    (b2AdjActionX2 R (fun l => Y l k))

lemma extendLaw {R : B2Rep n} {X : Mat n} {Y : Mat 10} (h : law R X Y)
    (v : Fin 10 → ℤ) :
    matComm X (b2AdjActionX2 R v) = b2AdjActionX2 R (matVec Y v) := by
  funext i j
  calc
    _ = ∑ k, v k * matComm X (b2AdjBasisX2 R k) i j := by
      simp only [matComm, matSub, matMul, b2AdjActionX2, fs, Finset.mul_sum,
        Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;>
        intros <;> apply Finset.sum_congr rfl <;> intros <;> ring
    _ = _ := by
      simp only [fun k => h k i j, b2AdjActionX2, matVec, fs, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intros
      apply Finset.sum_congr rfl
      intros
      ring

lemma wt (v : Fin 10 → ℤ) :
    (∀ i, matVec so5AdjRep.h1 v i = 0 ∧ matVec so5AdjRep.h2 v i = 0) ↔
      ∃ a b : ℤ, ∀ i, v i = a * basisVec (4 : Fin 10) i + b * basisVec (5 : Fin 10) i := by
  have d (i : Fin 10) :
      matVec so5AdjRep.h1 v i = so5AdjRep.h1 i i * v i ∧
      matVec so5AdjRep.h2 v i = so5AdjRep.h2 i i * v i := by
    simp [matVec, so5AdjRep, fs, ite_mul]
  simp only [fun i => (d i).1, fun i => (d i).2]
  constructor
  · intro h
    refine ⟨v 4, v 5, fun i => ?_⟩
    specialize h i
    fin_cases i <;> simp +decide [so5AdjRep, basisVec] at h ⊢ <;> tauto
  · rintro ⟨a,b,h⟩ i
    rw [h]
    fin_cases i <;> simp +decide [so5AdjRep, basisVec]

def Q : Mat 20 := fun i j =>
  match i.val, j.val with
  | 2,5 | 5,2 | 2,8 | 3,9 | 7,10 | 12,9 | 14,17 | 17,14 | 16,10 | 17,11 => 8
  | 3,12 | 12,3 | 5,8 | 7,16 | 16,7 | 14,11 => -8
  | 8,2 | 9,3 | 9,12 | 10,7 | 10,16 | 11,17 => 4
  | 8,5 | 11,14 => -4
  | a,b => if a == b then
      match a with
      | 2 | 3 | 5 | 7 | 12 | 14 | 16 | 17 => 12
      | 8 | 9 | 10 | 11 => 16
      | _ => 20
    else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma pq : projV11 = Q := by
  apply eqm
  simp only [projV11, b2Casimir2, b2Tensor, matComm, mf]
  apply ok
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma pp : matEq (matMul projV11 projV11) (matScale 20 projV11) := by
  rw [pq, mf]
  apply ok
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma pi : IsB2Intertwiner (b2Tensor so5VecRep sp4Rep) (b2Tensor so5VecRep sp4Rep) projV11 := by
  rw [pq]
  constructor <;> simp only [mf] <;> apply ok <;> decide +kernel

lemma action (R : B2Rep n) (v : Fin 10 → ℤ) :
    b2AdjActionX2 R v = fun i j =>
      fast (fun _ : Fin 1 => v) (fun k => b2AdjBasisX2 R k i) 0 j := by
  simp only [← mf]
  rfl

lemma checkLaw {R : B2Rep n} {X : Mat n} {Y : Mat 10}
    (h : ((List.finRange 10).all fun k =>
      test (matComm X (b2AdjBasisX2 R k)) (b2AdjActionX2 R (fun l => Y l k))) = true) :
    law R X Y := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  exact fun k => ok (h k)

def laws (R : B2Rep n) :=
  law R R.e1 so5AdjRep.e1 ∧
  law R R.f1 so5AdjRep.f1 ∧
  law R R.h1 so5AdjRep.h1 ∧
  law R R.e2 so5AdjRep.e2 ∧
  law R R.f2 so5AdjRep.f2 ∧
  law R R.h2 so5AdjRep.h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma adj1 : IsAdjIntertwiner (b2Tensor so5VecRep sp4Rep) outerMultMap1 := by
  have H : laws so5VecRep := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply checkLaw <;>
      simp only [action, b2AdjBasisX2, matComm, mf] <;> decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := H
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [outerMultMap1, sand _ _ _ pi.comm_e1,
      sand _ _ _ pi.comm_f1,
      sand _ _ _ pi.comm_h1,
      sand _ _ _ pi.comm_e2,
      sand _ _ _ pi.comm_f2,
      sand _ _ _ pi.comm_h2] <;>
    simp only [b2Tensor, kl, extendLaw a, extendLaw b, extendLaw c,
      extendLaw d, extendLaw e, extendLaw f] <;> exact fun _ _ => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma adj2 : IsAdjIntertwiner (b2Tensor so5VecRep sp4Rep) outerMultMap2 := by
  have H : laws sp4Rep := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply checkLaw <;>
      simp only [action, b2AdjBasisX2, matComm, mf] <;> decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := H
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [outerMultMap2, sand _ _ _ pi.comm_e1,
      sand _ _ _ pi.comm_f1,
      sand _ _ _ pi.comm_h1,
      sand _ _ _ pi.comm_e2,
      sand _ _ _ pi.comm_f2,
      sand _ _ _ pi.comm_h2] <;>
    simp only [b2Tensor, kr, extendLaw a, extendLaw b, extendLaw c,
      extendLaw d, extendLaw e, extendLaw f] <;> exact fun _ _ => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma independent (a b : ℤ)
    (h : ∀ v : Fin 10 → ℤ, ∀ i j : Fin 20,
      a * outerMultMap1 v i j + b * outerMultMap2 v i j = 0) : a = 0 ∧ b = 0 := by
  have t : outerMultMap1 (basisVec 4) 1 1 = 800 ∧ outerMultMap2 (basisVec 4) 1 1 = 0 ∧
      outerMultMap1 (basisVec 4) 0 0 = 800 ∧ outerMultMap2 (basisVec 4) 0 0 = 800 := by
    simp only [outerMultMap1, outerMultMap2, pq, mf, action]
    decide +kernel
  have u := h (basisVec 4) 1 1
  have w := h (basisVec 4) 0 0
  rw [t.1, t.2.1] at u
  rw [t.2.2.1, t.2.2.2] at w
  omega

end Aux278
open Aux278

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_278224.main := by
  refine ⟨tensor, ?_, ?_, ?_, ?_, ?_, ?_, wt, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, pp, by rw [pq]; decide +kernel, Aux278.pi, adj1, adj2,
    fun v => ⟨(idem _ _ pp).1, (idem _ _ pp).2, idem _ _ pp⟩, independent⟩
  all_goals
    first
    | apply ok
    | constructor <;> apply ok
    | decide +kernel
  all_goals
    simp only [b2Casimir2, b2Tensor, so4Subalgebra, so4CasimirL, so4CasimirR2, matComm, mf]
    decide +kernel

import OMAStatements.S_mo_443803
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases


section PW2
open OMA.S_mo_443803

namespace W2

instance cAdd (R : CRing) : Add R.carrier := ⟨R.add⟩
instance cMul (R : CRing) : Mul R.carrier := ⟨R.mul⟩
instance cNeg (R : CRing) : Neg R.carrier := ⟨R.neg⟩
instance cZero (R : CRing) : Zero R.carrier := ⟨R.zero⟩
instance cOne (R : CRing) : One R.carrier := ⟨R.one⟩

noncomputable instance cRing (R : CRing) : CommRing R.carrier :=
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm
    R.one_mul R.left_distrib

@[simp] lemma add_eq (R : CRing) (a b : R.carrier) : R.add a b = a + b := rfl
@[simp] lemma mul_eq (R : CRing) (a b : R.carrier) : R.mul a b = a * b := rfl
@[simp] lemma zero_eq (R : CRing) : R.zero = 0 := rfl
@[simp] lemma one_eq (R : CRing) : R.one = 1 := rfl
@[simp] lemma neg_eq (R : CRing) (a : R.carrier) : R.neg a = -a := rfl

@[simp] lemma finSum_eq (R : CRing) : ∀ {n : Nat} (f : Fin n → R.carrier),
    finSum R f = ∑ i, f i
  | 0, f => by simp [finSum]
  | (n+1), f => by
      rw [finSum, finSum_eq R, Fin.sum_univ_castSucc]
      simp

@[simp] lemma finProd_eq (R : CRing) : ∀ {n : Nat} (f : Fin n → R.carrier),
    finProd R f = ∏ i, f i
  | 0, f => by simp [finProd]
  | (n+1), f => by
      rw [finProd, finProd_eq R, Fin.prod_univ_castSucc]
      simp

@[simp] lemma listSum_eq (R : CRing) : ∀ (l : List R.carrier), listSum R l = l.sum
  | [] => by simp [listSum]
  | (x :: xs) => by rw [listSum, listSum_eq R]; simp

lemma matMul_eq (R : CRing) {n : Nat} (A B : Mat R n) :
    matMul R A B = (Matrix.of A * Matrix.of B : Matrix (Fin n) (Fin n) R.carrier) := by
  funext i j
  simp [matMul, Matrix.mul_apply]

end W2
end PW2

section PW2b
open OMA.S_mo_443803
namespace W2

/-- The hand-rolled permutation as a Mathlib permutation. -/
def toEq {n : Nat} (σ : Perm n) : Equiv.Perm (Fin n) :=
  ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

@[simp] lemma toEq_apply {n : Nat} (σ : Perm n) (i : Fin n) : toEq σ i = σ.toFun i := rfl

lemma toEq_inj {n : Nat} : Function.Injective (toEq (n := n)) := by
  rintro ⟨f, g, h1, h2⟩ ⟨f', g', h1', h2'⟩ h
  have hf : f = f' := congrArg (fun e => (e : Equiv.Perm (Fin n)).toFun) h
  have hg : g = g' := congrArg (fun e => (e : Equiv.Perm (Fin n)).invFun) h
  subst hf; subst hg; rfl

lemma mem_allFin : ∀ {n : Nat} (i : Fin n), i ∈ allFin n
  | 0, i => absurd i.isLt (by omega)
  | (n+1), i => by
      rcases Nat.lt_or_ge i.val n with h | h
      · refine List.mem_append_left _ ?_
        have : Fin.castSucc (⟨i.val, h⟩ : Fin n) = i := by apply Fin.ext; simp
        exact this ▸ List.mem_map_of_mem (mem_allFin ⟨i.val, h⟩)
      · refine List.mem_append_right _ ?_
        have : i = Fin.last n := by apply Fin.ext; simp [Fin.last]; omega
        simp [this]

lemma allFin_nodup : ∀ (n : Nat), (allFin n).Nodup
  | 0 => by simp [allFin]
  | (n+1) => by
      rw [allFin, List.nodup_append']
      refine ⟨(allFin_nodup n).map (Fin.castSucc_injective n), by simp, ?_⟩
      intro a ha hb
      have hb' : a = Fin.last n := by simpa using hb
      obtain ⟨b, _, hb2⟩ := List.mem_map.1 ha
      rw [hb'] at hb2
      have := congrArg Fin.val hb2
      simp [Fin.last] at this
      omega

lemma allFin_toFinset (n : Nat) : (allFin n).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall (fun i => List.mem_toFinset.2 (mem_allFin i))

lemma countP_eq_card {n : Nat} (p : Fin n → Bool) :
    (allFin n).countP p = (Finset.univ.filter (fun i => p i = true)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((allFin_nodup n).filter p),
    List.toFinset_filter, allFin_toFinset]

lemma foldl_flip {α : Type} (p : α → Bool) : ∀ (l : List α) (b : Bool),
    l.foldl (fun acc x => if p x = true then !acc else acc) b
      = xor (decide (l.countP p % 2 = 1)) b
  | [], b => by simp
  | (x :: xs), b => by
      rw [List.foldl_cons, foldl_flip p xs, List.countP_cons]
      rcases hx : p x with _ | _ <;>
        rcases Nat.mod_two_eq_zero_or_one (xs.countP p) with h | h <;>
        simp [hx, h, Nat.add_mod] <;> cases b <;> simp

end W2
end PW2b

section PW2c
open OMA.S_mo_443803
namespace W2

lemma foldl_xor {α : Type} (g : α → Bool) : ∀ (l : List α) (b : Bool),
    l.foldl (fun acc x => xor (g x) acc) b = xor (decide (l.countP g % 2 = 1)) b
  | [], b => by simp
  | (x :: xs), b => by
      rw [List.foldl_cons, foldl_xor g xs, List.countP_cons]
      rcases hx : g x with _ | _ <;>
        rcases Nat.mod_two_eq_zero_or_one (xs.countP g) with h | h <;>
        simp [hx, h, Nat.add_mod] <;> cases b <;> simp

lemma countP_odd_mod {α : Type} (f : α → ℕ) : ∀ (l : List α),
    (l.countP (fun x => decide (f x % 2 = 1))) % 2 = ((l.map f).sum) % 2
  | [] => by simp
  | (x :: xs) => by
      rw [List.countP_cons, List.map_cons, List.sum_cons]
      rcases Nat.mod_two_eq_zero_or_one (f x) with h | h <;>
        simp [h, Nat.add_mod, countP_odd_mod f xs, Nat.add_comm]

lemma sign_eq_signAux {n : Nat} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign τ = Equiv.Perm.signAux τ := by
  refine Equiv.Perm.swap_induction_on τ ?_ ?_
  · simp [Equiv.Perm.signAux_one]
  · intro f x y hxy ih
    rw [Equiv.Perm.signAux_mul, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.signAux_swap hxy, ih]

/-- Number of inversions of `τ` with smaller member `i`. -/
def invc {n : Nat} (τ : Equiv.Perm (Fin n)) (i : Fin n) : Nat :=
  (Finset.univ.filter (fun j => i < j ∧ τ j < τ i)).card

lemma signAux_eq {n : Nat} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.signAux τ = (-1 : ℤˣ) ^ (∑ i, invc τ i) := by
  rw [Equiv.Perm.signAux, Equiv.Perm.finPairsLT, Finset.prod_sigma]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine (Finset.prod_comm' (t' := Finset.univ) (s' := fun i => Finset.univ.filter (fun a => i < a))
    ?_).trans ?_
  · intro a b
    constructor
    · rintro ⟨-, hb⟩
      rw [Finset.mem_attachFin, Finset.mem_range] at hb
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by exact hb⟩, Finset.mem_univ _⟩
    · rintro ⟨ha, -⟩
      rw [Finset.mem_filter] at ha
      exact ⟨Finset.mem_univ _, by
        rw [Finset.mem_attachFin, Finset.mem_range]; exact ha.2⟩
  · refine Finset.prod_congr rfl ?_
    intro i _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_filter, invc]
    congr 1
    congr 1
    refine Finset.filter_congr ?_
    intro j _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, lt_of_le_of_ne h2 (fun hc => (ne_of_lt h1) (τ.injective hc.symm))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, le_of_lt h2⟩

lemma permParity_eq {n : Nat} (σ : Perm n) :
    permParity σ = decide ((∑ i, invc (toEq σ) i) % 2 = 1) := by
  have hcnt : ∀ i : Fin n,
      (allFin n).countP (fun j => decide (i.val < j.val) && decide (σ.toFun j < σ.toFun i))
        = invc (toEq σ) i := by
    intro i
    rw [countP_eq_card, invc]
    congr 1
    refine Finset.filter_congr ?_
    intro j _
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, h.2⟩
    · rintro ⟨h1, h2⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, h2⟩
  rw [permParity]
  simp only [foldl_flip, hcnt]
  rw [foldl_xor]
  have hsum : ((allFin n).map (fun i => invc (toEq σ) i)).sum = ∑ i, invc (toEq σ) i := by
    rw [← List.sum_toFinset _ (allFin_nodup n), allFin_toFinset]
  rw [Bool.xor_false, countP_odd_mod (fun i => invc (toEq σ) i) (allFin n), hsum]

lemma permSign_eq (R : CRing) {n : Nat} (σ : Perm n) :
    permSign R σ = ((Equiv.Perm.sign (toEq σ) : ℤ) : R.carrier) := by
  rw [permSign, permParity_eq, sign_eq_signAux, signAux_eq]
  rcases Nat.even_or_odd (∑ i, invc (toEq σ) i) with h | h
  · rw [Even.neg_one_pow h]
    have h2 : (∑ i, invc (toEq σ) i) % 2 = 0 := Nat.even_iff.1 h
    simp [h2]
  · rw [Odd.neg_one_pow h]
    have h2 : (∑ i, invc (toEq σ) i) % 2 = 1 := Nat.odd_iff.1 h
    simp [h2]

end W2
end PW2c

section PW2d
open OMA.S_mo_443803
namespace W2

lemma allFin_length : ∀ (n : Nat), (allFin n).length = n
  | 0 => rfl
  | (n+1) => by rw [allFin]; simp [allFin_length n]

lemma perm_ext {n : Nat} {σ τ : Perm n} (h : σ.toFun = τ.toFun) : σ = τ := by
  obtain ⟨f, g, h1, h2⟩ := σ
  obtain ⟨f', g', h1', h2'⟩ := τ
  simp only at h
  subst h
  have hg : g = g' := by
    funext j
    have hj := h1 (g' j)
    rw [h2' j] at hj
    exact hj
  subst hg
  rfl

lemma insertAt_last {n : Nat} (pos : Fin (n+1)) (σ : Perm n) :
    (insertAt pos σ).toFun (Fin.last n) = pos := by
  simp [insertAt]

lemma insertAt_inj {n : Nat} (pos : Fin (n+1)) : Function.Injective (insertAt pos) := by
  intro σ τ h
  have hfun := congrArg (fun e => (e : Perm (n+1)).toFun) h
  refine perm_ext ?_
  funext i
  have hi := congrFun hfun i.castSucc
  have hlt : (Fin.castSucc i).val < n := by simp
  simp only [insertAt, hlt, dite_true] at hi
  have hv := congrArg Fin.val hi
  have e1 : (Fin.castSucc i).val = i.val := by simp
  by_cases hA : (σ.toFun ⟨(Fin.castSucc i).val, hlt⟩).val < pos.val <;>
    by_cases hB : (τ.toFun ⟨(Fin.castSucc i).val, hlt⟩).val < pos.val <;>
    simp only [hA, hB, dite_true, dite_false, ↓reduceDIte] at hv <;>
    [skip; skip; skip; skip] <;>
    · apply Fin.ext
      have h1 : (⟨(Fin.castSucc i).val, hlt⟩ : Fin n) = i := by apply Fin.ext; simp
      rw [h1] at hv hA hB
      omega

lemma allPerms_nodup : ∀ (n : Nat), (allPerms n).Nodup
  | 0 => by simp [allPerms]
  | (n+1) => by
      rw [allPerms, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro pos _
        exact (allPerms_nodup n).map (insertAt_inj pos)
      · refine (allFin_nodup (n+1)).imp ?_
        intro pos pos' hne x hx hx'
        obtain ⟨σ, -, hs⟩ := List.mem_map.1 hx
        obtain ⟨τ, -, ht⟩ := List.mem_map.1 hx'
        apply hne
        rw [← insertAt_last pos σ, ← insertAt_last pos' τ, hs, ht]

lemma allPerms_length : ∀ (n : Nat), (allPerms n).length = n.factorial
  | 0 => rfl
  | (n+1) => by
      rw [allPerms, List.length_flatMap]
      have hc : ((allFin (n+1)).map (fun pos => ((allPerms n).map (insertAt pos)).length))
          = (allFin (n+1)).map (fun _ => n.factorial) := by
        refine List.map_congr_left ?_
        intro pos _
        simp [allPerms_length n]
      rw [hc]
      simp [allFin_length, Nat.factorial_succ, Nat.mul_comm]

lemma allPerms_toFinset (n : Nat) : ((allPerms n).map toEq).toFinset = Finset.univ := by
  have hnd : ((allPerms n).map toEq).Nodup := (allPerms_nodup n).map toEq_inj
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup hnd, List.length_map, allPerms_length,
    Fintype.card_perm, Fintype.card_fin]

lemma listSum_allPerms (R : CRing) {n : Nat} (g : Equiv.Perm (Fin n) → R.carrier) :
    listSum R ((allPerms n).map (fun σ => g (toEq σ))) = ∑ τ : Equiv.Perm (Fin n), g τ := by
  have hmm : (allPerms n).map (fun σ => g (toEq σ)) = ((allPerms n).map toEq).map g := by
    rw [List.map_map]
    rfl
  rw [listSum_eq, hmm,
    ← List.sum_toFinset _ ((allPerms_nodup n).map toEq_inj), allPerms_toFinset]

lemma leibnizDet_eq (R : CRing) {n : Nat} (A : Mat R n) :
    leibnizDet R A = Matrix.det (Matrix.transpose (Matrix.of A)) := by
  rw [leibnizDet]
  have hterm : ∀ σ : Perm n, R.mul (permSign R σ) (finProd R (fun i => A i (σ.toFun i)))
      = ((Equiv.Perm.sign (toEq σ) : ℤ) : R.carrier) * ∏ i, A i ((toEq σ) i) := by
    intro σ
    rw [mul_eq, permSign_eq, finProd_eq]
    rfl
  rw [List.map_congr_left (fun σ _ => hterm σ),
    listSum_allPerms R (fun τ => ((Equiv.Perm.sign τ : ℤ) : R.carrier) * ∏ i, A i (τ i)),
    Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro τ _
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end W2
end PW2d

section PW2e
open OMA.S_mo_443803
namespace W2

lemma det_mul (R : CRing) {n : Nat} (A B : Mat R n) :
    leibnizDet R (matMul R A B) = R.mul (leibnizDet R A) (leibnizDet R B) := by
  rw [mul_eq, leibnizDet_eq, leibnizDet_eq, leibnizDet_eq]
  have h : Matrix.of (matMul R A B) = Matrix.of A * Matrix.of B := by
    funext i j
    rw [matMul_eq]
    rfl
  rw [h, Matrix.transpose_mul, Matrix.det_mul, mul_comm]

lemma det_monomial (R : CRing) {n : Nat} (σ : Perm n) (t : Fin n → UnitElem R) :
    leibnizDet R (monomialMat R σ t)
      = R.mul (permSign R σ) (finProd R (fun i => (t i).val)) := by
  rw [mul_eq, permSign_eq, finProd_eq, leibnizDet_eq, Matrix.det_transpose, Matrix.det_apply,
    Finset.sum_eq_single (toEq σ)]
  · rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    show (if (toEq σ) i = σ.toFun i then (t i).val else R.zero) = (t i).val
    exact if_pos rfl
  · intro τ _ hne
    have hex : ∃ i, τ i ≠ σ.toFun i := by
      by_contra hc
      refine hne (Equiv.ext (fun i => ?_))
      by_contra hne2
      exact hc ⟨i, hne2⟩
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    show (if τ i = σ.toFun i then (t i).val else R.zero) = 0
    rw [if_neg hi]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma monomial_mul (R : CRing) {n : Nat} (σ τ : Perm n) (t s : Fin n → UnitElem R) :
    matMul R (monomialMat R σ t) (monomialMat R τ s)
      = monomialMat R (Perm.comp σ τ) (NTSL.mulDiag t τ s) := by
  funext i j
  simp only [matMul, monomialMat, NTSL.mulDiag, UnitElem.mul, Perm.comp, finSum_eq, mul_eq,
    zero_eq]
  rw [Finset.sum_eq_single (τ.toFun j)]
  · simp only [if_pos rfl]
    by_cases h : i = σ.toFun (τ.toFun j)
    · simp [h]
    · simp [h]
  · intro k _ hk
    simp [hk]
  · simp

lemma sign_mul_sign (R : CRing) {n : Nat} (σ : Perm n) :
    R.mul (permSign R σ) (permSign R σ) = R.one := by
  rw [mul_eq, permSign_eq, one_eq, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma exists_ntsl (n : Nat) (hn : 0 < n) (R : CRing) (σ : Perm n) :
    ∃ x : NTSL n R, x.perm = σ := by
  classical
  refine ⟨⟨σ, fun i => if i = (⟨0, hn⟩ : Fin n) then
      ⟨permSign R σ, permSign R σ, sign_mul_sign R σ, sign_mul_sign R σ⟩
    else ⟨R.one, R.one, R.one_mul R.one, R.one_mul R.one⟩, ?_⟩, rfl⟩
  have hp : finProd R (fun i => (if i = (⟨0, hn⟩ : Fin n) then
      (⟨permSign R σ, permSign R σ, sign_mul_sign R σ, sign_mul_sign R σ⟩ : UnitElem R)
    else ⟨R.one, R.one, R.one_mul R.one, R.one_mul R.one⟩).val) = permSign R σ := by
    rw [finProd_eq, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hp, sign_mul_sign]

end W2
end PW2e

section PW2f
open OMA.S_mo_443803
namespace W2

lemma unit_val_eq_zero (R : CRing) (u : UnitElem R) (h : u.val = R.zero) : R.one = R.zero := by
  rw [← u.mul_inv, h, mul_eq, zero_eq]
  simp

lemma all_eq_of_one_eq_zero (R : CRing) (h : R.one = R.zero) (x y : R.carrier) : x = y := by
  have h0 : (0 : R.carrier) = 1 := by
    rw [← zero_eq R, ← one_eq R, h]
  have := subsingleton_of_zero_eq_one h0
  exact Subsingleton.elim x y

def mapUnit {R S : CRing} (f : CRingHom R S) (u : UnitElem R) : UnitElem S where
  val := f.toFun u.val
  inv := f.toFun u.inv
  mul_inv := by rw [← f.map_mul, u.mul_inv, f.map_one]
  inv_mul := by rw [← f.map_mul, u.inv_mul, f.map_one]

lemma mapMat_monomial {R S : CRing} (f : CRingHom R S) {n : Nat} (σ : Perm n)
    (t : Fin n → UnitElem R) :
    mapMat f (monomialMat R σ t) = monomialMat S σ (fun a => mapUnit f (t a)) := by
  funext i j
  simp only [mapMat, monomialMat, mapUnit]
  by_cases h : i = σ.toFun j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, f.map_zero]

def oneUnit (R : CRing) : UnitElem R :=
  ⟨R.one, R.one, R.one_mul R.one, R.one_mul R.one⟩

lemma matOne_eq_monomial (R : CRing) (n : Nat) :
    matOne R n = monomialMat R (Perm.id n) (fun _ => oneUnit R) := by
  funext i j
  by_cases h : i = j <;> simp [matOne, monomialMat, Perm.id, oneUnit, h]

lemma monomial_eq_entry (R : CRing) {n : Nat} (σ π : Perm n) (t s : Fin n → UnitElem R)
    (h : monomialMat R σ t = monomialMat R π s) (a : Fin n) :
    (σ.toFun a = π.toFun a ∧ (t a).val = (s a).val) ∨ R.one = R.zero := by
  have h1 : (t a).val = (if σ.toFun a = π.toFun a then (s a).val else R.zero) := by
    have h2 := congrFun (congrFun h (σ.toFun a)) a
    rw [show monomialMat R σ t (σ.toFun a) a = (t a).val from if_pos rfl] at h2
    exact h2
  by_cases hc : σ.toFun a = π.toFun a
  · rw [if_pos hc] at h1
    exact Or.inl ⟨hc, h1⟩
  · rw [if_neg hc] at h1
    exact Or.inr (unit_val_eq_zero R (t a) h1)

lemma permSign_of_id (R : CRing) {n : Nat} (σ : Perm n) (h : ∀ a, σ.toFun a = a) :
    permSign R σ = R.one := by
  have he : toEq σ = Equiv.refl (Fin n) := Equiv.ext h
  rw [permSign_eq, he]
  simp

lemma monomial_id_eq_diag (R : CRing) {n : Nat} (σ : Perm n) (h : ∀ a, σ.toFun a = a)
    (t : Fin n → UnitElem R) :
    monomialMat R σ t = diagMat R (fun a => (t a).val) := by
  funext i j
  simp [monomialMat, diagMat, h]

end W2
end PW2f

section PW2g
open OMA.S_mo_443803
namespace W2

variable {C : CechCover} {n : Nat}

lemma key_cocycle (C : CechCover) (n : Nat) (g' : SLCocycle C n)
    (m : ∀ i j, NTSL n (C.O2 i j))
    (hmon : ∀ i j, (g'.trans i j).toGL.mat = monomialMat (C.O2 i j) (m i j).perm (m i j).diag)
    (i j k : C.Idx) (a : Fin n) :
    ((m i j).perm.toFun ((m j k).perm.toFun a) = (m i k).perm.toFun a ∧
      (C.O3 i j k).mul ((C.res12 i j k).toFun ((m i j).diag ((m j k).perm.toFun a)).val)
        ((C.res23 i j k).toFun ((m j k).diag a).val)
        = (C.res13 i j k).toFun ((m i k).diag a).val)
    ∨ (C.O3 i j k).one = (C.O3 i j k).zero := by
  have hc := g'.cocycle i j k
  rw [hmon i j, hmon j k, hmon i k, mapMat_monomial, mapMat_monomial, mapMat_monomial,
    monomial_mul] at hc
  exact monomial_eq_entry _ _ _ _ _ hc a

lemma key_diag (C : CechCover) (n : Nat) (g' : SLCocycle C n)
    (m : ∀ i j, NTSL n (C.O2 i j))
    (hmon : ∀ i j, (g'.trans i j).toGL.mat = monomialMat (C.O2 i j) (m i j).perm (m i j).diag)
    (i : C.Idx) (a : Fin n) :
    ((m i i).perm.toFun a = a ∧
      (C.diagRes i).toFun ((m i i).diag a).val = (C.O1 i).one)
    ∨ (C.O1 i).one = (C.O1 i).zero := by
  have hd := g'.diag_id i
  rw [hmon i i, mapMat_monomial, matOne_eq_monomial] at hd
  exact monomial_eq_entry _ _ _ _ _ hd a

def buildE (C : CechCover) (n : Nat) (g' : SLCocycle C n) (m : ∀ i j, NTSL n (C.O2 i j))
    (hmon : ∀ i j, (g'.trans i j).toGL.mat = monomialMat (C.O2 i j) (m i j).perm (m i j).diag) :
    EtaleCoverLineBundle C n where
  coverPerm := fun i j => (m i j).perm
  cover_cocycle := by
    intro i j k hne a
    rcases key_cocycle C n g' m hmon i j k a with ⟨h1, -⟩ | h
    · exact h1
    · exact absurd h hne
  cover_diag := by
    intro i hne a
    rcases key_diag C n g' m hmon i a with ⟨h1, -⟩ | h
    · exact h1
    · exact absurd h hne
  lineTrans := fun i j => (m i j).diag
  line_cocycle := by
    intro i j k a
    rcases key_cocycle C n g' m hmon i j k a with ⟨-, h2⟩ | h
    · exact h2
    · exact all_eq_of_one_eq_zero _ h _ _
  line_diag := by
    intro i a
    rcases key_diag C n g' m hmon i a with ⟨-, h2⟩ | h
    · exact h2
    · exact all_eq_of_one_eq_zero _ h _ _

lemma id_det_cond (R : CRing) {n : Nat} (d : Fin n → UnitElem R)
    (h : finProd R (fun i => (d i).val) = R.one) :
    R.mul (permSign R (Perm.id n)) (finProd R (fun i => (d i).val)) = R.one := by
  rw [permSign_of_id R (Perm.id n) (fun _ => rfl), R.one_mul, h]

lemma part2 (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    FactorsThroughBNTSL C n g ↔
      ∃ (E : EtaleCoverLineBundle C n),
        HasCompatibleOrientation C n E ∧
        ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E := by
  constructor
  · rintro ⟨g', m, hcoh, hmon⟩
    exact ⟨buildE C n g' m hmon, fun i j => (m i j).det_cond, g', hcoh, hmon⟩
  · rintro ⟨E, hor, g', hcoh, hpush⟩
    exact ⟨g', fun i j => ⟨E.coverPerm i j, E.lineTrans i j, hor i j⟩, hcoh, hpush⟩

lemma part3 (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    (FactorsThroughBTSL C n g ↔
      ∃ (E : EtaleCoverLineBundle C n),
        (∀ i j a, (E.coverPerm i j).toFun a = a) ∧
        HasCompatibleOrientation C n E ∧
        ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E) ∧
    (FactorsThroughBTSL C n g → FactorsThroughBNTSL C n g) := by
  have hBT : ∀ (g' : SLCocycle C n) (t : ∀ i j, TSL n (C.O2 i j)),
      (∀ i j, (g'.trans i j).toGL.mat
        = diagMat (C.O2 i j) (fun a => ((t i j).diag a).val)) →
      ∃ m : ∀ i j, NTSL n (C.O2 i j),
        (∀ i j, (m i j).perm = Perm.id n) ∧
        ∀ i j, (g'.trans i j).toGL.mat
          = monomialMat (C.O2 i j) (m i j).perm (m i j).diag := by
    intro g' t hdiag
    refine ⟨fun i j => ⟨Perm.id n, (t i j).diag, id_det_cond _ _ (t i j).det_cond⟩,
      fun i j => rfl, ?_⟩
    intro i j
    rw [hdiag i j, monomial_id_eq_diag _ (Perm.id n) (fun _ => rfl)]
  constructor
  · constructor
    · rintro ⟨g', t, hcoh, hdiag⟩
      obtain ⟨m, hid, hmon⟩ := hBT g' t hdiag
      refine ⟨buildE C n g' m hmon, ?_, fun i j => (m i j).det_cond, g', hcoh, hmon⟩
      intro i j a
      show (m i j).perm.toFun a = a
      rw [hid i j]
      rfl
    · rintro ⟨E, hid, hor, g', hcoh, hpush⟩
      refine ⟨g', fun i j => ⟨E.lineTrans i j, ?_⟩, hcoh, ?_⟩
      · have h1 := hor i j
        rw [show discriminantCocycle C n E i j = (C.O2 i j).one from
          permSign_of_id _ _ (hid i j), (C.O2 i j).one_mul] at h1
        exact h1
      · intro i j
        rw [hpush i j, monomial_id_eq_diag _ _ (hid i j)]
  · rintro ⟨g', t, hcoh, hdiag⟩
    obtain ⟨m, -, hmon⟩ := hBT g' t hdiag
    exact ⟨g', m, hcoh, hmon⟩

end W2
end PW2g

section PW2h
open OMA.S_mo_443803
namespace W2

lemma mat_eq_of_one_eq_zero (R : CRing) (h : R.one = R.zero) {n : Nat} (A B : Mat R n) : A = B := by
  funext i j
  exact all_eq_of_one_eq_zero R h _ _

lemma map_finSum {R S : CRing} (f : CRingHom R S) : ∀ {n : Nat} (g : Fin n → R.carrier),
    f.toFun (finSum R g) = finSum S (fun i => f.toFun (g i))
  | 0, g => by
      show f.toFun R.zero = S.zero
      exact f.map_zero
  | (n+1), g => by
      rw [finSum, finSum, f.map_add, map_finSum f]

lemma mapMat_one {R S : CRing} (f : CRingHom R S) (n : Nat) :
    mapMat f (matOne R n) = matOne S n := by
  funext i j
  simp only [mapMat, matOne]
  by_cases h : i = j
  · rw [if_pos h, if_pos h, f.map_one]
  · rw [if_neg h, if_neg h, f.map_zero]

lemma mapMat_matMul {R S : CRing} (f : CRingHom R S) {n : Nat} (A B : Mat R n) :
    mapMat f (matMul R A B) = matMul S (mapMat f A) (mapMat f B) := by
  funext i j
  show f.toFun (finSum R (fun k => R.mul (A i k) (B k j)))
    = finSum S (fun k => S.mul (f.toFun (A i k)) (f.toFun (B k j)))
  rw [map_finSum f]
  congr 1
  funext k
  exact f.map_mul _ _

lemma of_matOne (R : CRing) (n : Nat) :
    Matrix.of (matOne R n) = (1 : Matrix (Fin n) (Fin n) R.carrier) := by
  funext i j
  by_cases h : i = j
  · subst h
    show (if i = i then R.one else R.zero) = _
    rw [if_pos rfl, Matrix.one_apply_eq]
    rfl
  · show (if i = j then R.one else R.zero) = _
    rw [if_neg h, Matrix.one_apply_ne h]
    rfl

lemma det_matOne (R : CRing) (n : Nat) : leibnizDet R (matOne R n) = R.one := by
  rw [leibnizDet_eq, of_matOne, Matrix.transpose_one, Matrix.det_one, one_eq]

lemma matMul_one (R : CRing) {n : Nat} (A : Mat R n) : matMul R A (matOne R n) = A := by
  have h := matMul_eq R A (matOne R n)
  rw [of_matOne, mul_one] at h
  exact h

lemma one_matMul (R : CRing) {n : Nat} (A : Mat R n) : matMul R (matOne R n) A = A := by
  have h := matMul_eq R (matOne R n) A
  rw [of_matOne, one_mul] at h
  exact h

lemma det_inv (R : CRing) {n : Nat} (x : SL n R) : leibnizDet R x.toGL.inv = R.one := by
  have h := det_mul R x.toGL.mat x.toGL.inv
  rw [x.toGL.mul_inv, det_matOne, x.det_eq_one, R.one_mul] at h
  exact h.symm

def idSL (R : CRing) (n : Nat) : SL n R :=
  ⟨⟨matOne R n, matOne R n, matMul_one R _, matMul_one R _⟩, det_matOne R n⟩

def invSL {R : CRing} {n : Nat} (x : SL n R) : SL n R :=
  ⟨⟨x.toGL.inv, x.toGL.mat, x.toGL.inv_mul, x.toGL.mul_inv⟩, det_inv R x⟩

def circleTrans (M : SL 2 intRing) (i j : Fin 3) : SL 2 intRing :=
  if i = 0 ∧ j = 1 then M
  else if i = 1 ∧ j = 0 then invSL M
  else idSL intRing 2

lemma circleTrans_diag (M : SL 2 intRing) (i : Fin 3) :
    (circleTrans M i i).toGL.mat = matOne intRing 2 := by
  have h1 : ¬(i = 0 ∧ i = 1) := by rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  have h2 : ¬(i = 1 ∧ i = 0) := by rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  rw [circleTrans, if_neg h1, if_neg h2]
  rfl

lemma circleTrans_inv (M : SL 2 intRing) (i j : Fin 3) :
    matMul intRing (circleTrans M i j).toGL.mat (circleTrans M j i).toGL.mat
      = matOne intRing 2 := by
  have key : ∀ (i j : Fin 3), matMul intRing (circleTrans M i j).toGL.mat
      (circleTrans M j i).toGL.mat = matOne intRing 2 := by
   intro i j
   fin_cases i <;> fin_cases j <;>
    simp only [circleTrans, idSL, invSL, if_pos, if_neg, and_true, and_false, true_and,
      false_and, if_true, if_false] <;>
    first
      | exact M.toGL.mul_inv
      | exact M.toGL.inv_mul
      | exact matMul_one intRing _
      | simp [matMul_one]
  exact key i j

lemma circleCocycle_cond (M : SL 2 intRing) (i j k : circleCechCover.Idx) :
    matMul (circleCechCover.O3 i j k)
      (mapMat (circleCechCover.res12 i j k) (circleTrans M i j).toGL.mat)
      (mapMat (circleCechCover.res23 i j k) (circleTrans M j k).toGL.mat)
    = mapMat (circleCechCover.res13 i j k) (circleTrans M i k).toGL.mat := by
  by_cases h : i = j ∨ j = k ∨ i = k
  · rcases h with h | h | h
    · subst h
      have hd : (circleTrans M i i).toGL.mat = matOne (circleCechCover.O2 i i) 2 :=
        circleTrans_diag M i
      rw [hd, mapMat_one, one_matMul]
      rfl
    · subst h
      have hd : (circleTrans M j j).toGL.mat = matOne (circleCechCover.O2 j j) 2 :=
        circleTrans_diag M j
      rw [hd, mapMat_one, matMul_one]
      rfl
    · subst h
      have hd : (circleTrans M i i).toGL.mat = matOne (circleCechCover.O2 i i) 2 :=
        circleTrans_diag M i
      rw [hd, mapMat_one,
        show circleCechCover.res23 i j i = circleCechCover.res12 i j i from rfl]
      have hinv : matMul (circleCechCover.O2 i j) ((circleTrans M i j).toGL.mat)
          ((circleTrans M j i).toGL.mat) = matOne (circleCechCover.O2 i j) 2 :=
        circleTrans_inv M i j
      have step : matMul (circleCechCover.O3 i j i)
          (mapMat (circleCechCover.res12 i j i) ((circleTrans M i j).toGL.mat))
          (mapMat (circleCechCover.res12 i j i) ((circleTrans M j i).toGL.mat))
          = mapMat (circleCechCover.res12 i j i)
              (matMul (circleCechCover.O2 i j) ((circleTrans M i j).toGL.mat)
                ((circleTrans M j i).toGL.mat)) :=
        (mapMat_matMul (circleCechCover.res12 i j i) _ _).symm
      refine step.trans ?_
      rw [hinv]
      exact mapMat_one _ 2
  · refine mat_eq_of_one_eq_zero _ ?_ _ _
    rw [show circleCechCover.O3 i j k = zeroRing from if_neg h]
    rfl

lemma circleDiag_cond (M : SL 2 intRing) (i : circleCechCover.Idx) :
    mapMat (circleCechCover.diagRes i) (circleTrans M i i).toGL.mat
      = matOne (circleCechCover.O1 i) 2 := by
  have hd : (circleTrans M i i).toGL.mat = matOne (circleCechCover.O2 i i) 2 :=
    circleTrans_diag M i
  rw [hd]
  exact mapMat_one _ 2

def circleCocycle (M : SL 2 intRing) : SLCocycle circleCechCover 2 where
  trans := circleTrans M
  cocycle := circleCocycle_cond M
  diag_id := circleDiag_cond M

end W2
end PW2h

section PW2i
open OMA.S_mo_443803
namespace W2

lemma det_fin_two' (R : CRing) (A : Mat R 2) :
    leibnizDet R A = R.add (R.mul (A 0 0) (A 1 1)) (R.neg (R.mul (A 0 1) (A 1 0))) := by
  rw [leibnizDet_eq, Matrix.det_transpose, Matrix.det_fin_two, sub_eq_add_neg]
  rfl

lemma int_unit_val (u : UnitElem intRing) : u.val = 1 ∨ u.val = -1 := by
  refine Int.isUnit_iff.1 ⟨⟨u.val, u.inv, ?_, ?_⟩, rfl⟩
  · exact u.mul_inv
  · exact u.inv_mul

lemma cohomologous_refl (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    SLCohomologous C n g g := by
  refine ⟨fun i => idSL (C.O1 i) n, ?_⟩
  intro i j
  have h1 : mapMat (C.resL i j) (idSL (C.O1 i) n).toGL.mat = matOne (C.O2 i j) n :=
    mapMat_one _ n
  have h2 : mapMat (C.resR i j) (idSL (C.O1 j) n).toGL.mat = matOne (C.O2 i j) n :=
    mapMat_one _ n
  rw [h1, h2, one_matMul, matMul_one]

def swap2 : Perm 2 where
  toFun := fun i => if i = 0 then 1 else 0
  invFun := fun i => if i = 0 then 1 else 0
  left_inv := by decide
  right_inv := by decide

def unitOne : UnitElem intRing := ⟨1, 1, rfl, rfl⟩
def unitNeg : UnitElem intRing := ⟨-1, -1, rfl, rfl⟩

def tJ : Fin 2 → UnitElem intRing := fun a => if a = 0 then unitOne else unitNeg
def tJinv : Fin 2 → UnitElem intRing := fun a => if a = 0 then unitNeg else unitOne

lemma permSign_swap2 (R : CRing) : permSign R swap2 = R.neg R.one := by
  rw [permSign, show permParity swap2 = true from by decide]
  simp

def slJ : SL 2 intRing where
  toGL :=
    { mat := monomialMat intRing swap2 tJ
      inv := monomialMat intRing swap2 tJinv
      mul_inv := by funext i j; fin_cases i <;> fin_cases j <;> rfl
      inv_mul := by funext i j; fin_cases i <;> fin_cases j <;> rfl }
  det_eq_one := by
    rw [det_monomial, permSign_swap2]
    rfl

def gMon : SLCocycle circleCechCover 2 := circleCocycle slJ

lemma gMon_mon (i j : Fin 3) : ∃ x : NTSL 2 intRing,
    (circleTrans slJ i j).toGL.mat = monomialMat intRing x.perm x.diag := by
  by_cases h1 : i = 0 ∧ j = 1
  · refine ⟨⟨swap2, tJ, ?_⟩, ?_⟩
    · rw [← det_monomial]
      exact slJ.det_eq_one
    · rw [circleTrans, if_pos h1]
      rfl
  · by_cases h2 : i = 1 ∧ j = 0
    · refine ⟨⟨swap2, tJinv, ?_⟩, ?_⟩
      · rw [← det_monomial]
        exact (invSL slJ).det_eq_one
      · rw [circleTrans, if_neg h1, if_pos h2]
        rfl
    · refine ⟨⟨Perm.id 2, fun _ => oneUnit intRing, ?_⟩, ?_⟩
      · rw [← det_monomial, ← matOne_eq_monomial]
        exact det_matOne intRing 2
      · rw [circleTrans, if_neg h1, if_neg h2]
        exact matOne_eq_monomial intRing 2

lemma gMon_factors : FactorsThroughBNTSL circleCechCover 2 gMon := by
  have hmon : ∀ (i j : circleCechCover.Idx), ∃ x : NTSL 2 intRing,
      (gMon.trans i j).toGL.mat = monomialMat (circleCechCover.O2 i j) x.perm x.diag :=
    fun i j => gMon_mon i j
  exact ⟨gMon, fun i j => (hmon i j).choose, cohomologous_refl _ _ _,
    fun i j => (hmon i j).choose_spec⟩

end W2
end PW2i

section PW2j
open OMA.S_mo_443803
namespace W2

lemma matMul_entry2 (A B : Mat intRing 2) (i j : Fin 2) :
    (matMul intRing A B i j : Int) = A i 0 * B 0 j + A i 1 * B 1 j := by
  show finSum intRing (fun k => intRing.mul (A i k) (B k j)) = _
  rw [finSum_eq, Fin.sum_univ_two]
  rfl

lemma abstract_unit (R : CRing) {n : Nat} (u : Fin n → UnitElem R) :
    ∃ v : Fin n → R.carrier, (fun a => (u a).val) = v := ⟨_, rfl⟩

lemma gMon_not_torus : ¬ FactorsThroughBTSL circleCechCover 2 gMon := by
  rintro ⟨g', t, ⟨h, hcoh⟩, hdiag⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : Fin 2 → Int,
    (fun a => ((t (0 : Fin 3) (1 : Fin 3)).diag a).val) = dd := ⟨_, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ ee : Fin 2 → Int,
    (fun a => ((t (1 : Fin 3) (2 : Fin 3)).diag a).val) = ee := ⟨_, rfl⟩
  obtain ⟨ff, hff⟩ : ∃ ff : Fin 2 → Int,
    (fun a => ((t (0 : Fin 3) (2 : Fin 3)).diag a).val) = ff := ⟨_, rfl⟩
  have hdu : dd 0 = 1 ∨ dd 0 = -1 := by
    have h2 : ((t (0 : Fin 3) (1 : Fin 3)).diag 0).val = dd 0 := congrFun hdd 0
    rcases int_unit_val ((t (0 : Fin 3) (1 : Fin 3)).diag 0) with h1 | h1
    · exact Or.inl (h2.symm.trans h1)
    · exact Or.inr (h2.symm.trans h1)
  have heu : ee 0 = 1 ∨ ee 0 = -1 := by
    have h2 : ((t (1 : Fin 3) (2 : Fin 3)).diag 0).val = ee 0 := congrFun hee 0
    rcases int_unit_val ((t (1 : Fin 3) (2 : Fin 3)).diag 0) with h1 | h1
    · exact Or.inl (h2.symm.trans h1)
    · exact Or.inr (h2.symm.trans h1)
  have hfu : ff 0 = 1 ∨ ff 0 = -1 := by
    have h2 : ((t (0 : Fin 3) (2 : Fin 3)).diag 0).val = ff 0 := congrFun hff 0
    rcases int_unit_val ((t (0 : Fin 3) (2 : Fin 3)).diag 0) with h1 | h1
    · exact Or.inl (h2.symm.trans h1)
    · exact Or.inr (h2.symm.trans h1)
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → Fin 2 → Int, (h (0 : Fin 3)).toGL.mat = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Fin 2 → Int, (h (1 : Fin 3)).toGL.mat = B := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ Cm : Fin 2 → Fin 2 → Int, (h (2 : Fin 3)).toGL.mat = Cm := ⟨_, rfl⟩
  have E1 : matMul intRing A (monomialMat intRing swap2 tJ)
      = matMul intRing (diagMat intRing dd) B := by
    have hc := hcoh (0 : Fin 3) (1 : Fin 3)
    rw [hdiag (0 : Fin 3) (1 : Fin 3)] at hc
    rw [← hdd, ← hA, ← hB]
    exact hc
  have E2 : matMul intRing B (matOne intRing 2)
      = matMul intRing (diagMat intRing ee) Cm := by
    have hc := hcoh (1 : Fin 3) (2 : Fin 3)
    rw [hdiag (1 : Fin 3) (2 : Fin 3)] at hc
    rw [← hee, ← hB, ← hCm]
    exact hc
  have E3 : matMul intRing A (matOne intRing 2)
      = matMul intRing (diagMat intRing ff) Cm := by
    have hc := hcoh (0 : Fin 3) (2 : Fin 3)
    rw [hdiag (0 : Fin 3) (2 : Fin 3)] at hc
    rw [← hff, ← hA, ← hCm]
    exact hc
  have hdet : (Cm 0 0 * Cm 1 1 + -(Cm 0 1 * Cm 1 0) : Int) = 1 := by
    have hx := (h (2 : Fin 3)).det_eq_one
    rw [det_fin_two'] at hx
    rw [← hCm]
    exact hx
  have d00 : ((diagMat intRing dd) 0 0 : Int) = dd 0 := rfl
  have d01 : ((diagMat intRing dd) 0 1 : Int) = 0 := rfl
  have e00 : ((diagMat intRing ee) 0 0 : Int) = ee 0 := rfl
  have e01 : ((diagMat intRing ee) 0 1 : Int) = 0 := rfl
  have f00 : ((diagMat intRing ff) 0 0 : Int) = ff 0 := rfl
  have f01 : ((diagMat intRing ff) 0 1 : Int) = 0 := rfl
  have o00 : ((matOne intRing 2) 0 0 : Int) = 1 := rfl
  have o10 : ((matOne intRing 2) 1 0 : Int) = 0 := rfl
  have o01 : ((matOne intRing 2) 0 1 : Int) = 0 := rfl
  have o11 : ((matOne intRing 2) 1 1 : Int) = 1 := rfl
  have j00 : ((monomialMat intRing swap2 tJ) 0 0 : Int) = 0 := rfl
  have j10 : ((monomialMat intRing swap2 tJ) 1 0 : Int) = 1 := rfl
  have j01 : ((monomialMat intRing swap2 tJ) 0 1 : Int) = -1 := rfl
  have j11 : ((monomialMat intRing swap2 tJ) 1 1 : Int) = 0 := rfl
  have p1 : (A 0 0 * 0 + A 0 1 * 1 : Int) = dd 0 * B 0 0 + 0 * B 1 0 := by
    have q := congrFun (congrFun E1 0) 0
    rw [matMul_entry2 A (monomialMat intRing swap2 tJ) 0 0,
      matMul_entry2 (diagMat intRing dd) B 0 0, j00, j10, d00, d01] at q
    exact q
  have p2 : (A 0 0 * (-1) + A 0 1 * 0 : Int) = dd 0 * B 0 1 + 0 * B 1 1 := by
    have q := congrFun (congrFun E1 0) 1
    rw [matMul_entry2 A (monomialMat intRing swap2 tJ) 0 1,
      matMul_entry2 (diagMat intRing dd) B 0 1, j01, j11, d00, d01] at q
    exact q
  have p3 : (B 0 0 * 1 + B 0 1 * 0 : Int) = ee 0 * Cm 0 0 + 0 * Cm 1 0 := by
    have q := congrFun (congrFun E2 0) 0
    rw [matMul_entry2 B (matOne intRing 2) 0 0,
      matMul_entry2 (diagMat intRing ee) Cm 0 0, o00, o10, e00, e01] at q
    exact q
  have p4 : (B 0 0 * 0 + B 0 1 * 1 : Int) = ee 0 * Cm 0 1 + 0 * Cm 1 1 := by
    have q := congrFun (congrFun E2 0) 1
    rw [matMul_entry2 B (matOne intRing 2) 0 1,
      matMul_entry2 (diagMat intRing ee) Cm 0 1, o01, o11, e00, e01] at q
    exact q
  have p5 : (A 0 0 * 1 + A 0 1 * 0 : Int) = ff 0 * Cm 0 0 + 0 * Cm 1 0 := by
    have q := congrFun (congrFun E3 0) 0
    rw [matMul_entry2 A (matOne intRing 2) 0 0,
      matMul_entry2 (diagMat intRing ff) Cm 0 0, o00, o10, f00, f01] at q
    exact q
  have p6 : (A 0 0 * 0 + A 0 1 * 1 : Int) = ff 0 * Cm 0 1 + 0 * Cm 1 1 := by
    have q := congrFun (congrFun E3 0) 1
    rw [matMul_entry2 A (matOne intRing 2) 0 1,
      matMul_entry2 (diagMat intRing ff) Cm 0 1, o01, o11, f00, f01] at q
    exact q
  rcases hdu with hd | hd <;> rcases heu with he | he <;> rcases hfu with hf | hf <;>
    rw [hd] at p1 p2 <;> rw [he] at p3 p4 <;> rw [hf] at p5 p6 <;>
    · have hz1 : (Cm 0 0 : Int) = 0 := by omega
      have hz2 : (Cm 0 1 : Int) = 0 := by omega
      rw [hz1, hz2] at hdet
      omega

end W2
end PW2j

section PW2k
open OMA.S_mo_443803
namespace W2

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma perm2_cases (σ : Perm 2) :
    (σ.toFun 0 = 0 ∧ σ.toFun 1 = 1) ∨ (σ.toFun 0 = 1 ∧ σ.toFun 1 = 0) := by
  have hinj : ∀ a b : Fin 2, σ.toFun a = σ.toFun b → a = b := by
    intro a b hab
    rw [← σ.left_inv a, ← σ.left_inv b, hab]
  rcases fin2_cases (σ.toFun 0) with h0 | h0 <;> rcases fin2_cases (σ.toFun 1) with h1 | h1
  · exact absurd (hinj 0 1 (h0.trans h1.symm)) (by decide)
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (hinj 0 1 (h0.trans h1.symm)) (by decide)

lemma mono_entry (σ : Perm 2) (q : Fin 2 → UnitElem intRing) (i j : Fin 2) :
    (monomialMat intRing σ q i j : Int) = if i = σ.toFun j then (q j).val else 0 := rfl

lemma mono2_entries (σ : Perm 2) (q : Fin 2 → UnitElem intRing) :
    (∃ a b : Int, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      (monomialMat intRing σ q 0 0 : Int) = a ∧ (monomialMat intRing σ q 0 1 : Int) = 0 ∧
      (monomialMat intRing σ q 1 0 : Int) = 0 ∧ (monomialMat intRing σ q 1 1 : Int) = b) ∨
    (∃ a b : Int, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      (monomialMat intRing σ q 0 0 : Int) = 0 ∧ (monomialMat intRing σ q 0 1 : Int) = b ∧
      (monomialMat intRing σ q 1 0 : Int) = a ∧ (monomialMat intRing σ q 1 1 : Int) = 0) := by
  rcases perm2_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl ⟨(q 0).val, (q 1).val, int_unit_val _, int_unit_val _, ?_, ?_, ?_, ?_⟩
    · rw [mono_entry, h0, if_pos rfl]
    · rw [mono_entry, h1, if_neg (by decide)]
    · rw [mono_entry, h0, if_neg (by decide)]
    · rw [mono_entry, h1, if_pos rfl]
  · refine Or.inr ⟨(q 0).val, (q 1).val, int_unit_val _, int_unit_val _, ?_, ?_, ?_, ?_⟩
    · rw [mono_entry, h0, if_neg (by decide)]
    · rw [mono_entry, h1, if_pos rfl]
    · rw [mono_entry, h0, if_pos rfl]
    · rw [mono_entry, h1, if_neg (by decide)]

lemma entries4 (X Y Z W : Fin 2 → Fin 2 → Int)
    (hXY : matMul intRing X Y = matMul intRing Z W) (i j : Fin 2) :
    X i 0 * Y 0 j + X i 1 * Y 1 j = Z i 0 * W 0 j + Z i 1 * W 1 j := by
  have q := congrFun (congrFun hXY i) j
  rw [matMul_entry2 X Y i j, matMul_entry2 Z W i j] at q
  exact q

def slU : SL 2 intRing where
  toGL :=
    { mat := fun i j => if i = (0 : Fin 2) ∧ j = (1 : Fin 2) then 1 else if i = j then 1 else 0
      inv := fun i j => if i = (0 : Fin 2) ∧ j = (1 : Fin 2) then -1 else if i = j then 1 else 0
      mul_inv := by funext i j; fin_cases i <;> fin_cases j <;> rfl
      inv_mul := by funext i j; fin_cases i <;> fin_cases j <;> rfl }
  det_eq_one := by
    rw [det_fin_two']
    rfl

def gUnip : SLCocycle circleCechCover 2 := circleCocycle slU

end W2
end PW2k

section PW2l
open OMA.S_mo_443803
namespace W2

lemma det_col_zero (Cm : Fin 2 → Fin 2 → Int)
    (hdet : Cm 0 0 * Cm 1 1 + -(Cm 0 1 * Cm 1 0) = 1)
    (hz : Cm 0 0 = 0 ∧ Cm 1 0 = 0) : False := by
  rw [hz.1, hz.2] at hdet
  omega

set_option maxHeartbeats 4000000 in
lemma gUnip_not_monomial : ¬ FactorsThroughBNTSL circleCechCover 2 gUnip := by
  rintro ⟨g', m, ⟨h, hcoh⟩, hmon⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → Fin 2 → Int, (h (0 : Fin 3)).toGL.mat = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Fin 2 → Int, (h (1 : Fin 3)).toGL.mat = B := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ Cm : Fin 2 → Fin 2 → Int, (h (2 : Fin 3)).toGL.mat = Cm := ⟨_, rfl⟩
  obtain ⟨Uu, hU⟩ : ∃ Uu : Fin 2 → Fin 2 → Int, slU.toGL.mat = Uu := ⟨_, rfl⟩
  obtain ⟨Io, hIo⟩ : ∃ Io : Fin 2 → Fin 2 → Int, matOne intRing 2 = Io := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 2 → Fin 2 → Int,
    monomialMat intRing (m (0 : Fin 3) (1 : Fin 3)).perm (m (0 : Fin 3) (1 : Fin 3)).diag = P :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 2 → Fin 2 → Int,
    monomialMat intRing (m (1 : Fin 3) (2 : Fin 3)).perm (m (1 : Fin 3) (2 : Fin 3)).diag = Q :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 2 → Fin 2 → Int,
    monomialMat intRing (m (0 : Fin 3) (2 : Fin 3)).perm (m (0 : Fin 3) (2 : Fin 3)).diag = S :=
    ⟨_, rfl⟩
  have E1 : matMul intRing A Uu = matMul intRing P B := by
    have hc := hcoh (0 : Fin 3) (1 : Fin 3)
    rw [hmon (0 : Fin 3) (1 : Fin 3)] at hc
    rw [← hU, ← hP, ← hA, ← hB]
    exact hc
  have E2 : matMul intRing B Io = matMul intRing Q Cm := by
    have hc := hcoh (1 : Fin 3) (2 : Fin 3)
    rw [hmon (1 : Fin 3) (2 : Fin 3)] at hc
    rw [← hIo, ← hQ, ← hB, ← hCm]
    exact hc
  have E3 : matMul intRing A Io = matMul intRing S Cm := by
    have hc := hcoh (0 : Fin 3) (2 : Fin 3)
    rw [hmon (0 : Fin 3) (2 : Fin 3)] at hc
    rw [← hIo, ← hS, ← hA, ← hCm]
    exact hc
  have hdet : (Cm 0 0 * Cm 1 1 + -(Cm 0 1 * Cm 1 0) : Int) = 1 := by
    have hx := (h (2 : Fin 3)).det_eq_one
    rw [det_fin_two'] at hx
    rw [← hCm]
    exact hx
  have u00 : (slU.toGL.mat 0 0 : Int) = 1 := rfl
  have u01 : (slU.toGL.mat 0 1 : Int) = 1 := rfl
  have u10 : (slU.toGL.mat 1 0 : Int) = 0 := rfl
  have u11 : (slU.toGL.mat 1 1 : Int) = 1 := rfl
  have i00 : (matOne intRing 2 0 0 : Int) = 1 := rfl
  have i01 : (matOne intRing 2 0 1 : Int) = 0 := rfl
  have i10 : (matOne intRing 2 1 0 : Int) = 0 := rfl
  have i11 : (matOne intRing 2 1 1 : Int) = 1 := rfl
  rw [hU] at u00 u01 u10 u11
  rw [hIo] at i00 i01 i10 i11
  have k1 := entries4 A Uu P B E1 0 0
  have k2 := entries4 A Uu P B E1 0 1
  have k3 := entries4 A Uu P B E1 1 0
  have k4 := entries4 A Uu P B E1 1 1
  have k5 := entries4 B Io Q Cm E2 0 0
  have k6 := entries4 B Io Q Cm E2 0 1
  have k7 := entries4 B Io Q Cm E2 1 0
  have k8 := entries4 B Io Q Cm E2 1 1
  have k9 := entries4 A Io S Cm E3 0 0
  have k10 := entries4 A Io S Cm E3 0 1
  have k11 := entries4 A Io S Cm E3 1 0
  have k12 := entries4 A Io S Cm E3 1 1
  rw [u00, u10] at k1 k3
  rw [u01, u11] at k2 k4
  rw [i00, i10] at k5 k7 k9 k11
  rw [i01, i11] at k6 k8 k10 k12
  have hPe := mono2_entries (m (0 : Fin 3) (1 : Fin 3)).perm (m (0 : Fin 3) (1 : Fin 3)).diag
  have hQe := mono2_entries (m (1 : Fin 3) (2 : Fin 3)).perm (m (1 : Fin 3) (2 : Fin 3)).diag
  have hSe := mono2_entries (m (0 : Fin 3) (2 : Fin 3)).perm (m (0 : Fin 3) (2 : Fin 3)).diag
  rw [hP] at hPe
  rw [hQ] at hQe
  rw [hS] at hSe
  rcases hPe with ⟨a1, b1, ha1, hb1, x1, x2, x3, x4⟩ | ⟨a1, b1, ha1, hb1, x1, x2, x3, x4⟩ <;>
    rcases hQe with ⟨a2, b2, ha2, hb2, y1, y2, y3, y4⟩ | ⟨a2, b2, ha2, hb2, y1, y2, y3, y4⟩ <;>
    rcases hSe with ⟨a3, b3, ha3, hb3, z1, z2, z3, z4⟩ | ⟨a3, b3, ha3, hb3, z1, z2, z3, z4⟩ <;>
    rw [x1, x2] at k1 k2 <;> rw [x3, x4] at k3 k4 <;>
    rw [y1, y2] at k5 k6 <;> rw [y3, y4] at k7 k8 <;>
    rw [z1, z2] at k9 k10 <;> rw [z3, z4] at k11 k12 <;>
    rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1 <;>
    rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;>
    rcases ha3 with ha3 | ha3 <;> rcases hb3 with hb3 | hb3 <;>
    subst ha1 <;> subst hb1 <;> subst ha2 <;> subst hb2 <;> subst ha3 <;> subst hb3 <;>
    · exact det_col_zero Cm hdet (by omega)

end W2
end PW2l

section PW2m
open OMA.S_mo_443803
namespace W2

lemma ntsl_mul (n : Nat) (R : CRing) (x y : NTSL n R) :
    R.mul (permSign R (Perm.comp x.perm y.perm))
      (finProd R (fun i => ((NTSL.mulDiag x.diag y.perm y.diag) i).val)) = R.one := by
  rw [← det_monomial, ← monomial_mul, det_mul, det_monomial, det_monomial, x.det_cond,
    y.det_cond, R.one_mul]

end W2
end PW2m

theorem OMA.solution : type_of% @OMA.S_mo_443803.main :=
  ⟨fun _ R A B => W2.det_mul R A B,
    fun _ R σ t => W2.det_monomial R σ t,
    fun n R x y =>
      ⟨⟨⟨OMA.S_mo_443803.Perm.comp x.perm y.perm,
          OMA.S_mo_443803.NTSL.mulDiag x.diag y.perm y.diag, W2.ntsl_mul n R x y⟩,
        W2.monomial_mul R x.perm y.perm x.diag y.diag⟩,
      W2.monomial_mul R x.perm y.perm x.diag y.diag⟩,
    fun n hn R σ => W2.exists_ntsl n hn R σ,
    fun C n g => W2.part2 C n g,
    fun C n g => W2.part3 C n g,
    fun C n E i j => W2.det_monomial (C.O2 i j) (E.coverPerm i j) (E.lineTrans i j),
    ⟨W2.gMon, W2.gMon_factors, W2.gMon_not_torus⟩,
    ⟨W2.gUnip, W2.gUnip_not_monomial⟩⟩

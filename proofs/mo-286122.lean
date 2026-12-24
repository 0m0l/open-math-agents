import OMAStatements.S_mo_286122
import Mathlib

open OMA.S_mo_286122

namespace BB

variable {n : ℕ} (x : Fin n → ℤ)

lemma monoAppend (u v : List (Fin n)) :
    evalMono x (u ++ v) = evalMono x u * evalMono x v := by
  induction u with
  | nil => simp [evalMono]
  | cons a u ih => simp [evalMono, ih, mul_assoc]

lemma add (p q : Poly n) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  unfold polyAdd
  induction p with
  | nil => simp [polyEval]
  | cons t p ih => obtain ⟨a,u⟩ := t; simp [polyEval, ih, add_assoc]

lemma neg (p : Poly n) : polyEval (polyNeg p) x = -polyEval p x := by
  unfold polyNeg
  induction p with
  | nil => simp [polyEval]
  | cons t p ih => obtain ⟨a,u⟩ := t; simp [polyEval, ih]; ring

lemma sub (p q : Poly n) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  rw [polySub, add, neg, sub_eq_add_neg]

lemma term (a : ℤ) (u : List (Fin n)) (q : Poly n) :
    polyEval (polyMulTerm (a,u) q) x = a * evalMono x u * polyEval q x := by
  unfold polyMulTerm
  induction q with
  | nil => simp [polyEval]
  | cons t q ih =>
    obtain ⟨b,v⟩ := t
    simp [polyEval, monoAppend, ih]
    ring

lemma mul (p q : Poly n) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons t p ih =>
    obtain ⟨a,u⟩ := t
    rw [polyMul, add, term, ih, polyEval, add_mul]

lemma root (a b : Fin n) : polyEval (polyRoot a b) x = x a - x b := by
  simp [polyRoot, polyEval, evalMono, sub_eq_add_neg]

lemma zero : polyEval polyZero x = 0 := rfl
lemma one : polyEval polyOne x = 1 := by simp [polyOne, polyEval, evalMono]

lemma classify (w : Perm 3) : ∃ l, w = s3Perm l := by
  have inj := Function.LeftInverse.injective w.left_inv
  have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ l : Fin 6, (s3Perm l).toFun 0 = a ∧ (s3Perm l).toFun 1 = b ∧
        (s3Perm l).toFun 2 = c := by decide
  obtain ⟨l,h0,h1,h2⟩ := h (w.toFun 0) (w.toFun 1) (w.toFun 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have e : (s3Perm l).toFun = w.toFun := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have d : (s3Perm l).invFun = w.invFun := by
    funext i
    apply inj
    rw [w.right_inv, ← e, Perm.right_inv]
  exact ⟨l, by generalize s3Perm l = v at *; cases v; cases w; congr <;> exact Eq.symm (by assumption)⟩

lemma same (a b : Fin n) (p : Poly n) : RootDivides a b (polySub p p) := by
  exact ⟨polyZero, fun y => by rw [sub, zero, mul_zero, sub_self]⟩

set_option maxHeartbeats 4000000 in
lemma edges (k : Fin 6) : IsGKMClass hPerm3 (bbClass3 k) := by
  intro w i j hij hj
  obtain ⟨l,rfl⟩ := classify w
  have pairs : ∀ a b : Fin 3, a.val < b.val → b.val ≤ (hPerm3.val a).val →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by decide
  rcases pairs i j hij hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    fin_cases l <;> fin_cases k <;>
      simp [bbClass3, s3Index, Perm.mulSwap, swapIdx, s3Perm, mkPerm3, fn3]
  all_goals
    first
    | exact same _ _ _
    | refine ⟨polyOne, fun y => ?_⟩; rw [sub, one]; simp only [root, zero]; ring1
    | refine ⟨polyNeg polyOne, fun y => ?_⟩; rw [sub, neg, one]; simp only [root, zero]; ring1
    | refine ⟨polyRoot 1 0, fun y => ?_⟩; simp only [sub, mul, root, zero]; ring1
    | refine ⟨polyRoot 2 1, fun y => ?_⟩; simp only [sub, mul, root, zero]; ring1

lemma indep (c : Fin 6 → Poly 3) (y : Fin 3 → ℤ)
    (a : y 0 ≠ y 1) (b : y 1 ≠ y 2) (d : y 0 ≠ y 2)
    (h : ∀ l, PolyEq (bbLinComb3 c (s3Perm l)) polyZero) :
    ∀ k, polyEval (c k) y = 0 := by
  have h0 := h 0 y
  have h1 := h 1 y
  have h2 := h 2 y
  have h3 := h 3 y
  have h4 := h 4 y
  have h5 := h 5 y
  simp [bbLinComb3, show List.finRange 6 = [0,1,2,3,4,5] from rfl,
    add, mul, zero, one, root, bbClass3, s3Index, s3Perm, mkPerm3, fn3] at h0 h1 h2 h3 h4 h5
  simp [h0, sub_eq_zero, Ne.symm a, Ne.symm b] at h1 h2
  simp [h0, h1, h2, sub_eq_zero, Ne.symm d] at h3 h4
  simp [h0, h3, h4, sub_eq_zero, Ne.symm a, Ne.symm b] at h5
  intro k
  fin_cases k <;> assumption

end BB

open BB

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_286122.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨edges, ?_, ?_, indep, ?_⟩, ?_, ?_⟩
  · intro n h p w i j _ _
    exact same _ _ _
  · intro n h σ τ hs ht
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro w i j hij hj
      obtain ⟨p,hp⟩ := hs w i j hij hj
      obtain ⟨q,hq⟩ := ht w i j hij hj
    · refine ⟨polyAdd p q, fun x => ?_⟩
      simp only [sub, add]
      rw [mul_add, ← hp x, ← hq x, sub, sub]
      ring
    · refine ⟨polySub p q, fun x => ?_⟩
      simp only [sub]
      rw [mul_sub, ← hp x, ← hq x, sub, sub]
      ring
    · refine ⟨polyAdd (polyMul p (τ w)) (polyMul q (σ (w.mulSwap i j))), fun x => ?_⟩
      simp only [sub, mul, add]
      rw [mul_add, ← mul_assoc, ← hp x, ← mul_assoc, ← hq x, sub, sub]
      ring
  · intro n h₁ h₂ σ he hs w i j hij hj
    exact hs w i j hij (hj.trans (he i))
  · intro n h i j k hij hk
    exact hk.trans (h.mono i j hij)
  · intro n h
    exact Nat.le_antisymm (Nat.le_of_lt_succ (h.val ⟨n, by omega⟩).isLt)
      (h.ge_id ⟨n, by omega⟩)
  · intro n h w σ hs hv i j hij hj hw
    obtain ⟨p,hp⟩ := hs w i j hij hj
    refine ⟨p, fun x => ?_⟩
    rw [← hp x, sub, hv i j hij hj hw x, zero, sub_zero]
  · intro k
    have e : ∀ l, bbClass3 l (s3Perm l) = bbEulerClass hPerm3 (s3Perm l) := by decide
    rw [e]
    exact fun _ => rfl
  · intro k l hl
    have e : ∀ a b : Fin 6, b.val < a.val → bbClass3 a (s3Perm b) = polyZero := by decide
    rw [e k l hl]
    exact fun _ => rfl
  · decide
  · decide
  · intro h
    obtain ⟨p,hp⟩ := h (s3Perm 3) 0 2 (by decide) (by decide)
    let y : Fin 3 → ℤ := fun i => if i = 2 then 1 else 0
    have e := hp y
    change (1 : ℤ) = (0 - 0) * polyEval p y at e
    simp at e

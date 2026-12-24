import OMAStatements.S_arxiv_2311_12479
import Mathlib

-- Problem: arxiv-2311.12479
-- Upstream: https://arxiv.org/abs/2311.12479
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_arxiv_2311_12479
namespace OMA.Aux_arxiv_2311_12479

lemma sf {N : ℕ} (f : Fin N → ℤ) : sumFin f = ∑ i, f i := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_succ]

variable {N : ℕ}
def M (A : SMat N) : Matrix (Fin N) (Fin N) ℤ := Matrix.of A

lemma inj : Function.Injective (@M N) := by
  intro A B h
  exact congrArg (fun T : Matrix (Fin N) (Fin N) ℤ => fun i j => T i j) h

lemma plus (A B : SMat N) : M (matAdd A B) = M A + M B := rfl
lemma scale (s : ℤ) (A : SMat N) : M (matScale s A) = s • M A := rfl
lemma timesM (A B : SMat N) : M (matMul A B) = M A * M B := by
  ext i j
  exact sf _
lemma zeroM : M (matZero (N := N)) = 0 := rfl

lemma jac (p q r : Bool) (A B C : SMat N) :
      superBracket q p B A = matScale (-superSign p q) (superBracket p q A B) ∧
      matAdd
        (matAdd
          (matScale (superSign p r) (superBracket p (xor q r) A (superBracket q r B C)))
          (matScale (superSign q p) (superBracket q (xor r p) B (superBracket r p C A))))
        (matScale (superSign r q) (superBracket r (xor p q) C (superBracket p q A B))) =
        matZero := by
  constructor
  · apply inj
    cases p <;> cases q <;>
      simp [superBracket, plus, scale, timesM, superSign] <;> abel
  · apply inj
    cases p <;> cases q <;> cases r <;>
      simp [superBracket, plus, scale, timesM, zeroM, superSign, mul_add, add_mul, mul_assoc] <;> abel

variable {n m : ℕ} {p q : Bool} {X Y : SMat (ospDim n m)}

lemma prodHom (hx : IsHomog n m p X) (hy : IsHomog n m q Y) :
    IsHomog n m (xor p q) (matMul X Y) := by
  intro i j h
  rw [matMul, sf]
  apply Finset.sum_eq_zero
  intro k _
  by_cases a : xor (ospParity n m i) (ospParity n m k) = p
  · by_cases b : xor (ospParity n m k) (ospParity n m j) = q
    · subst p q
      simp at h
    · rw [hy k j b, mul_zero]
  · rw [hx i k a, zero_mul]

lemma moveJ (hx : IsOsp n m p X) (hy : IsOsp n m q Y)
    (i j : Fin (ospDim n m)) :
    matMul (matTrans (matMul X Y)) (ospForm n m) i j =
    superSign p q * superSign (xor p q) (ospParity n m i) *
      matMul (ospForm n m) (matMul Y X) i j := by
  have step (k : Fin (ospDim n m)) :
      matMul (matTrans X) (ospForm n m) k j =
      -(superSign p (ospParity n m k) * matMul (ospForm n m) X k j) :=
    eq_neg_of_add_eq_zero_left (hx.2 k j)
  let J := ospForm n m
  let s := superSign p q * superSign (xor p q) (ospParity n m i)
  calc
    _ = ∑ k, Y k i * matMul (matTrans X) J k j := by
      simp only [matMul, matTrans, sf, Finset.sum_mul, Finset.mul_sum, J]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intros
      ring
    _ = ∑ k, -(s * superSign q (ospParity n m i)) * Y k i * matMul J X k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [step]
      by_cases h : xor (ospParity n m k) (ospParity n m i) = q
      · have e : superSign p (ospParity n m k) = s * superSign q (ospParity n m i) := by
          subst q
          unfold s
          cases p <;> cases ospParity n m k <;> cases ospParity n m i <;> decide
        rw [e]
        unfold J
        ring
      · simp [hy.1 k i h]
    _ = ∑ l, (-(s * superSign q (ospParity n m i)) * matMul (matTrans Y) J i l) * X l j := by
      simp only [matMul, matTrans, sf, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      have e (l) : matMul (matTrans Y) J i l =
          -(superSign q (ospParity n m i) * matMul J Y i l) :=
        eq_neg_of_add_eq_zero_left (hy.2 i l)
      simp only [e, neg_mul_neg]
      change _ = s * matMul J (matMul Y X) i j
      simp only [matMul, sf, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      unfold superSign
      split <;> ring

lemma closed (hx : IsOsp n m p X) (hy : IsOsp n m q Y) :
    IsOsp n m (xor p q) (superBracket p q X Y) := by
  constructor
  · intro i j h
    have h' := prodHom hy.1 hx.1 i j (by rwa [Bool.xor_comm q p])
    simp [superBracket, matAdd, matScale, prodHom hx.1 hy.1 i j h, h']
  intro i j
  let J := ospForm n m
  have left (A B : SMat (ospDim n m)) (s : ℤ) :
      matMul (matTrans (matAdd A (matScale s B))) J i j =
      matMul (matTrans A) J i j + s * matMul (matTrans B) J i j := by
    simp [matMul, matTrans, matAdd, matScale, sf, add_mul, Finset.sum_add_distrib,
      mul_assoc, Finset.mul_sum]
  have right (A B : SMat (ospDim n m)) (s : ℤ) :
      matMul J (matAdd A (matScale s B)) i j =
      matMul J A i j + s * matMul J B i j := by
    simp [matMul, matAdd, matScale, sf, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm]
  unfold superBracket
  rw [left, right, moveJ hx hy, moveJ hy hx, Bool.xor_comm q p]
  unfold J
  cases p <;> cases q <;> cases ospParity n m i <;> simp [superSign] <;> ring

lemma cart (h g : Fin n → ℤ) (d f : Fin m → ℤ) :
    IsOsp n m false (ospCartan n m h d) ∧
    superBracket false false (ospCartan n m h d) (ospCartan n m g f) = matZero := by
  have diag (u : Fin n → ℤ) (v : Fin m → ℤ) (i j : Fin (ospDim n m)) :
      ospCartan n m u v i j = if i = j then ospCartan n m u v i i else 0 := by
    unfold ospCartan
    simp
  constructor
  · constructor
    · intro i j hij
      rw [diag, if_neg]
      intro e
      subst j
      simp at hij
    intro i j
    have pair : ospForm n m i j ≠ 0 →
        ospCartan n m h d i i = -ospCartan n m h d j j := by
      unfold ospForm ospCartan
      simp only [↓reduceIte]
      have hi := i.isLt
      have hj := j.isLt
      unfold ospDim at hi hj
      intro a
      split_ifs at a <;> try contradiction
      all_goals
        split_ifs <;> try omega
        all_goals simp only [neg_neg, neg_inj]
        all_goals (congr 1; apply Fin.ext; simp; omega)
    rw [matMul, matMul, sf, sf, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [matTrans, superSign, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
      by_cases a : ospForm n m i j = 0
      · simp [a]
      rw [pair a]
      ring
    · intro k _ hk
      rw [diag h d k j, if_neg hk, mul_zero]
    · simp
    · intro k _ hk
      rw [matTrans, diag h d k i, if_neg hk, zero_mul]
    · simp
  · funext i j
    unfold superBracket matAdd matScale matMul matZero
    rw [sf, sf, Finset.sum_eq_single i, Finset.sum_eq_single i]
    · by_cases a : i = j
      · subst j
        simp [superSign, mul_comm]
      rw [diag h d i j, diag g f i j, if_neg a, if_neg a]
      simp
    · intro k _ hk
      rw [diag g f i k, if_neg (Ne.symm hk), zero_mul]
    · simp
    · intro k _ hk
      rw [diag h d i k, if_neg (Ne.symm hk), zero_mul]
    · simp

lemma rootPair (a : Fin n) (c : Fin m) (w : Weight n m) :
    ospPairing n m w (oddRoot n m a c) = -(w.1 a + w.2 c) := by
  simp [ospPairing, oddRoot, sf, mul_ite]
  ring

lemma reflect (α w : Weight n m) (ha : ospPairing n m α α = 0) :
    ospPairing n m (oddReflect n m α w) α = ospPairing n m w α ∧
    oddReflect n m (wNeg α) (oddReflect n m α w) = w := by
  have keep : ospPairing n m (oddReflect n m α w) α = ospPairing n m w α := by
    unfold oddReflect
    split
    · rfl
    simp only [ospPairing, wAdd, sf, add_mul, Finset.sum_add_distrib] at ha ⊢
    omega
  refine ⟨keep, ?_⟩
  have neg (v : Weight n m) : ospPairing n m v (wNeg α) = -ospPairing n m v α := by
    simp [ospPairing, wNeg, sf, Finset.sum_neg_distrib]
    ring
  rw [oddReflect, neg, keep]
  simp only [neg_eq_zero]
  unfold oddReflect
  split
  · rfl
  · simp [wAdd, wNeg]

end OMA.Aux_arxiv_2311_12479

open OMA.Aux_arxiv_2311_12479

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12479.main := by
  refine ⟨fun _ => jac, fun _ _ _ _ _ _ => closed, fun _ _ => cart, ?_,
    fun _ _ => reflect, ?_⟩
  · intro n m a c
    rw [rootPair]
    simp [oddRoot]
  intro m c w
  dsimp only
  refine ⟨rootPair _ _ _, ?_⟩
  simp only [oddReflect, rootPair, neg_eq_zero]
  split
  · simp_all
  · rename_i h
    refine ⟨?_, iff_of_false h ?_⟩
    · simp [wAdd, oddRoot]
      ring
    intro e
    have t := congrArg (fun v : Weight 1 m => v.2 c) e
    simp [wAdd, oddRoot] at t

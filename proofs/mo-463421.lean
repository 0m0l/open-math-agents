import OMAStatements.S_mo_463421
import Mathlib

-- Problem: mo-463421
-- Upstream: https://mathoverflow.net/questions/463421
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_463421
namespace OMA.Aux_mo_463421

lemma negD (a b : Int) : fzDelta (-a) (-b) = -fzDelta a b := by
  unfold fzDelta
  split_ifs <;> first | omega | ring

lemma symD (a b : Int) : fzDelta a b = fzDelta b a := by
  simp only [fzDelta, and_comm, mul_comm]

lemma commute {n : Nat} (k l : Fin n) (B : ExchangeMatrix n)
    (h : IsSkewSymm B) (z : B k l = 0) :
    mutate k (mutate l B) = mutate l (mutate k B) := by
  by_cases e : k = l
  · rw [e]
  have z' : B l k = 0 := by rw [h.2, z, neg_zero]
  have dl (a : Int) : fzDelta 0 a = 0 := by simp [fzDelta]
  have dr (a : Int) : fzDelta a 0 = 0 := by simp [fzDelta]
  funext i j
  by_cases ik : i = k <;> by_cases il : i = l <;>
    by_cases jk : j = k <;> by_cases jl : j = l <;>
    simp_all only [mutate, neg_zero, or_true, or_false,
      if_true, if_false, add_zero, Ne.symm e]
  omega

lemma rot {α : Type} (n : Nat) (c : List α) : rotateN n c = c.rotate n := by
  induction n generalizing c with
  | zero => simp [rotateN]
  | succ n ih =>
    rw [rotateN, ih]
    cases c <;> simp [rotate1]

lemma shift (f : Nat → Bool) (n : Nat) (h : f (n+1) = f 0) :
    ((List.range (n+1)).filter (fun i => f (i+1))).length =
    ((List.range (n+1)).filter f).length := by
  conv_lhs => rw [List.range_succ, List.filter_append, List.length_append]
  conv_rhs => rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases hf : f 0 <;> simp [h, hf, Function.comp_def, Nat.succ_eq_add_one]

lemma invariant (Q : OMA.S_mo_463421.Quiver) (e : Q.E) (c p : List Q.E) :
    cycleDeriv Q e (rotate1 c) p = cycleDeriv Q e c p := by
  cases c with
  | nil => rfl
  | cons a l =>
    let _ := Q.decE
    let g : List Q.E → Bool := fun w => match w with
      | b :: t => decide (b = e ∧ t = p)
      | [] => false
    have H := shift (fun i => g (rotateN i (a :: l))) l.length (by
      change g (rotateN (a :: l).length (a :: l)) = g (a :: l)
      rw [rot, List.rotate_length])
    unfold cycleDeriv
    rw [show (rotate1 (a :: l)).length = l.length + 1 by simp [rotate1]]
    exact congrArg Nat.cast H

lemma fold (Q : OMA.S_mo_463421.Quiver) (e : Q.E) (p : List Q.E) (W : Potential Q) (t : Int) :
    W.foldl (fun acc term => acc + term.1 * cycleDeriv Q e term.2 p) t =
    t + cyclicDeriv Q e W p := by
  induction W generalizing t with
  | nil => simp [cyclicDeriv]
  | cons a W ih =>
    simp only [cyclicDeriv, List.foldl_cons, zero_add]
    rw [ih, ih (a.1 * _), add_assoc]

lemma skew {n : Nat} (k : Fin n) (B : ExchangeMatrix n) (h : IsSkewSymm B) :
    IsSkewSymm (mutate k B) := by
  constructor
  · intro i
    have d : fzDelta (B i k) (B k i) = 0 := by
      rw [h.2 i k]
      unfold fzDelta
      split_ifs <;> omega
    simp [mutate, h.1, d]
  · intro i j
    unfold mutate
    rw [h.2 i j, h.2 k j, h.2 i k, negD, symD (B k j)]
    simp only [or_comm]
    split <;> omega

lemma scale (Q : OMA.S_mo_463421.Quiver) (e : Q.E) (k : Int) (W : Potential Q) (p : List Q.E) :
    cyclicDeriv Q e (W.map (fun t => (k * t.1, t.2))) p = k * cyclicDeriv Q e W p := by
  have cons (t : Int × List Q.E) (L : Potential Q) :
      cyclicDeriv Q e (t :: L) p = t.1 * cycleDeriv Q e t.2 p + cyclicDeriv Q e L p := by
    simp only [cyclicDeriv, List.foldl_cons, zero_add]
    exact fold Q e p L _
  induction W with
  | nil => simp [cyclicDeriv]
  | cons a W ih => rw [List.map_cons, cons, cons, ih]; dsimp; ring

lemma mz (K : CommRing1) (x : K.Carrier) : K.mul x K.zero = K.zero := by
  let t := K.mul x K.zero
  have ht : t = K.add t t := by
    dsimp [t]
    rw [← K.left_distrib, K.zero_add]
  have h := congrArg (fun u => K.add u (K.neg t)) ht
  rw [K.add_neg, K.add_assoc, K.add_neg, K.add_comm, K.zero_add] at h
  exact h.symm

lemma assoc (K : CommRing1) (x y z : Cycle3Alg K) :
    algMul (algMul x y) z = algMul x (algMul y z) := by
  have rd (a b c : K.Carrier) : K.mul (K.add a b) c =
      K.add (K.mul a c) (K.mul b c) := by
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  simp [algMul, rd, K.left_distrib, K.mul_assoc, K.add_assoc]

lemma frob (K : CommRing1) (x y : Cycle3Alg K) :
    frobForm (algMul x y) = frobForm (algMul (nakayama y) x) := by
  have lc (a b c : K.Carrier) : K.add a (K.add b c) = K.add b (K.add a c) := by
    rw [← K.add_assoc, K.add_comm a b, K.add_assoc]
  simp only [frobForm, algMul, nakayama, K.mul_comm, K.add_assoc, K.add_comm, lc]

lemma units (K : CommRing1) (x : Cycle3Alg K) :
    algMul (algOne K) x = x ∧ algMul x (algOne K) = x := by
  have zm (a) : K.mul K.zero a = K.zero := by rw [K.mul_comm, mz]
  have mo (a) : K.mul a K.one = a := by rw [K.mul_comm, K.one_mul]
  have az (a) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]
  cases x
  simp [algMul, algOne, zm, mz, mo, K.one_mul, az, K.zero_add]

lemma nondeg (K : CommRing1) (x : Cycle3Alg K)
    (h : ∀ y, frobForm (algMul x y) = K.zero) : x = algZero K := by
  have zm (a) : K.mul K.zero a = K.zero := by rw [K.mul_comm, mz]
  have mo (a) : K.mul a K.one = a := by rw [K.mul_comm, K.one_mul]
  have az (a) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]
  have ha := h (algA K)
  have hb := h (algB K)
  have hc := h (algC K)
  have h0 := h (algE0 K)
  have h1 := h (algE1 K)
  have h2 := h (algE2 K)
  cases x
  simp only [algA, algB, algC, algE0, algE1, algE2, frobForm, algMul,
    mz, mo, az, K.zero_add] at ha hb hc h0 h1 h2
  simp [algZero, ha, hb, hc, h0, h1, h2]

end OMA.Aux_mo_463421
open OMA.Aux_mo_463421

theorem OMA.solution : type_of% @OMA.S_mo_463421.main := by
  refine ⟨⟨@skew, ?_, @commute, ?_, ?_, ?_⟩, ⟨invariant, ?_, scale, ?_⟩, ?_, by decide⟩
  · intro n k B _
    funext i j
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [mutate, hi, hj, negD]
  · unfold IsSkewSymm
    decide
  · unfold IsSkewSymm
    decide
  · funext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro Q e U V p
    unfold cyclicDeriv
    rw [List.foldl_append]
    exact fold Q e p V _
  · intro Q a b c ab bc ac
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals
      intros
      simp_all [cycleDeriv, List.range_succ, rotateN, rotate1, ne_comm]
  · intro K
    refine ⟨assoc K, units K, ?_, ?_, frob K, fun _ _ => rfl, fun _ => rfl, nondeg K, ?_⟩
    · have az (a) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]
      simp [algAdd, algE0, algE1, algE2, algOne, K.zero_add, az]
    · have zm (a) : K.mul K.zero a = K.zero := by rw [K.mul_comm, mz]
      simp [algMul, algA, algB, algC, algZero, zm, mz, K.zero_add]
    · intro x h
      apply nondeg K
      intro y
      rw [frob]
      exact h _

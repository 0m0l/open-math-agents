import OMAStatements.S_mo_271192
import Mathlib

-- Problem: mo-271192
-- Upstream: https://mathoverflow.net/questions/271192
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_271192
namespace OMA.Aux_mo_271192

lemma absent (L : Laur2) (a b : ℤ) (h : ∀ p ∈ L, p.1 ≠ (a,b)) :
    coeffOf L a b = 0 := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    change (if p.1 == (a,b) then _ else coeffOf l a b) = _
    simp [h.1, ih h.2]

lemma eqb (L K : Laur2) : laurEqBool L K = true ↔ laurEq L K := by
  simp only [laurEqBool, List.all_eq_true, beq_iff_eq]
  refine ⟨fun h a b => ?_, fun h p _ => h _ _⟩
  by_cases e : ∃ p ∈ L ++ K, p.1 = (a,b)
  · obtain ⟨p,hp,he⟩ := e
    simpa [he] using h p hp
  push Not at e
  rw [absent L a b (fun p hp => e p (List.mem_append_left _ hp)),
      absent K a b (fun p hp => e p (List.mem_append_right _ hp))]

abbrev R := AddMonoidAlgebra ℤ (ℤ × ℤ)
open AddMonoidAlgebra
noncomputable def P : Laur2 → R
  | [] => 0
  | p :: l => single p.1 p.2 + P l

lemma coef (l : Laur2) (a b : ℤ) : (P l).coeff (a,b) = coeffOf l a b := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp [P, Finsupp.single_apply, ih, coeffOf]
    split <;> simp_all [coeffOf]

lemma eqP (l k : Laur2) : laurEq l k ↔ P l = P k := by
  unfold laurEq
  simp_rw [← coef]
  refine ⟨fun h => AddMonoidAlgebra.ext (Finsupp.ext fun ⟨a,b⟩ => h a b), ?_⟩
  intro h a b
  rw [h]

noncomputable def E : R →ₐ[ℤ] ℤ := lift ℤ ℤ (ℤ × ℤ) 1
lemma ev (l : Laur2) : E (P l) = eval11 l := by
  induction l with
  | nil => exact map_zero E
  | cons p l ih =>
    rw [P, map_add, ih]
    change _ = p.2 + eval11 l
    simp [E, lift_single]

lemma plus (l k : Laur2) : P (l ++ k) = P l + P k := by
  induction l <;> simp_all [P, add_assoc]

lemma minus (l k : Laur2) : P (laurSub l k) = P l - P k := by
  rw [laurSub, laurAdd, plus, sub_eq_add_neg]
  congr 1
  induction k <;> simp_all [laurNeg, P, add_comm]

lemma times (l k : Laur2) : P (laurMul l k) = P l * P k := by
  induction l with
  | nil => simp [laurMul, P]
  | cons p l ih =>
    unfold laurMul at *
    rw [List.flatMap_cons, plus, ih, P, add_mul]
    congr 1
    clear ih
    induction k <;> simp_all [P, mul_add, single_mul_single]
    rfl


lemma evalEq {l k : Laur2} (h : laurEq l k) : eval11 l = eval11 k := by
  rw [← ev, ← ev, (eqP _ _).mp h]

def exch (a b c : Laur2) := laurEq (laurMul a c) (laurAdd (laurMul b b) laurOne)

lemma seqFacts (f : ℕ → Laur2)
    (recf : ∀ n, f (n+2) = laurSub (laurMul laurKronT (f (n+1))) (f n))
    (base : exch (f 0) (f 1) (f 2))
    (e0 : eval11 (f 0) = 1) (e1 : eval11 (f 1) = 1) :
    (∀ n, exch (f n) (f (n+1)) (f (n+2))) ∧
    (∀ n : ℕ, (n : ℤ) + 1 ≤ eval11 (f (n+1)) ∧
      eval11 (f (n+1)) < eval11 (f (n+2))) := by
  have recP (n : ℕ) : P (f (n+2)) = P laurKronT * P (f (n+1)) - P (f n) := by
    rw [recf n, minus, times]
  have recE (n : ℕ) : eval11 (f (n+2)) = 3 * eval11 (f (n+1)) - eval11 (f n) := by
    rw [← ev, recP, map_sub, map_mul, ev, ev, ev]
    rfl
  constructor
  · intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      simp only [exch, eqP, times, laurAdd, plus] at ih ⊢
      rw [recP (n+1), recP n]
      rw [recP n] at ih
      linear_combination ih
  · intro n
    induction n with
    | zero => have := recE 0; norm_num at *; omega
    | succ n ih =>
      have := recE (n+1)
      change eval11 (f (n+1+2)) = 3 * eval11 (f (n+2)) - eval11 (f (n+1)) at this
      simp only [Nat.cast_succ]
      change _ ≤ eval11 (f (n+2)) ∧ eval11 (f (n+2)) < eval11 (f (n+1+2))
      omega

lemma posFacts : (∀ n, exch (kronPos n) (kronPos (n+1)) (kronPos (n+2))) ∧
    (∀ n : ℕ, (n : ℤ) + 1 ≤ eval11 (kronPos (n+1)) ∧ eval11 (kronPos (n+1)) < eval11 (kronPos (n+2))) :=
  seqFacts kronPos (fun n => kronPos.eq_3 n)
    ((eqb _ _).mp (by decide)) rfl rfl

lemma negFacts : (∀ n, exch (kronNeg n) (kronNeg (n+1)) (kronNeg (n+2))) ∧
    (∀ n : ℕ, (n : ℤ) + 1 ≤ eval11 (kronNeg (n+1)) ∧ eval11 (kronNeg (n+1)) < eval11 (kronNeg (n+2))) :=
  seqFacts kronNeg (fun n => kronNeg.eq_3 n)
    ((eqb _ _).mp (by decide)) rfl rfl

lemma kp (n : ℕ) : kronVar (↑n + 1) = kronPos n := rfl
lemma kn (n : ℕ) : kronVar (2 - ↑n) = kronNeg n := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 =>
    rw [show (2 : ℤ) - ↑(n+3) = Int.negSucc n by omega]
    rfl

lemma allEx (m : ℤ) : exch (kronVar (m-1)) (kronVar m) (kronVar (m+1)) := by
  by_cases h : 2 ≤ m
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ↑n + 2 := ⟨(m-2).toNat, by omega⟩
    rw [show (n : ℤ) + 2 - 1 = ↑n + 1 by omega]
    exact posFacts.1 n
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = 1 - ↑n := ⟨(1-m).toNat, by omega⟩
  have e := negFacts.1 n
  rw [← kn, ← kn, ← kn] at e
  rw [show (1 : ℤ) - ↑n - 1 = 2 - ↑(n+2) by omega,
      show (1 : ℤ) - ↑n + 1 = 2 - ↑n by omega,
      show (1 : ℤ) - ↑n = 2 - ↑(n+1) by omega]
  simp only [exch, eqP, times] at e ⊢
  rw [mul_comm]
  exact e


lemma aCong (m n : ℤ) (h : m % 5 = n % 5) : a2Var m = a2Var n := by
  unfold a2Var
  simp only [show (m-1)%5 = (n-1)%5 by omega]

lemma aEx (m : ℤ) :
    laurEq (laurMul (a2Var (m-1)) (a2Var (m+1))) (laurAdd (a2Var m) laurOne) := by
  let r := m % 5
  rw [aCong (m-1) (r-1) (by unfold r; omega), aCong (m+1) (r+1) (by unfold r; omega),
    aCong m r (by unfold r; omega), ← eqb]
  have lo : 0 ≤ r := by unfold r; omega
  have hi : r ≤ 4 := by unfold r; omega
  clear_value r
  interval_cases r <;> decide

lemma grow (b : ℕ) (hb : 2 ≤ b) (w : ℕ → ℤ)
    (h0 : w 0 = 1) (h1 : w 1 = 1) (hp : ∀ i, 1 ≤ w i)
    (hr : ∀ i, w i * w (i+2) = w (i+1)^b + 1) :
    ∀ k : ℕ, w (k+1) < w (k+2) ∧ (k : ℤ) + 1 ≤ w (k+1) := by
  intro k
  have step (i : ℕ) (h : w i ≤ w (i+1)) : w (i+1) < w (i+2) := by
    have hh := pow_le_pow_right₀ (hp (i+1)) hb
    by_contra! e
    have t := mul_le_mul h e (by have := hp (i+2); omega) (by have := hp (i+1); omega)
    nlinarith [hr i]
  induction k with
  | zero => exact ⟨step 0 (by change w 0 ≤ w 1; omega), by simpa using hp 1⟩
  | succ k ih =>
    exact ⟨step (k+1) ih.1.le, by rw [Nat.cast_succ]; change _ ≤ w (k+2); omega⟩

lemma flipS (a b : ℤ) : sgnProd (-a) (-b) = -sgnProd a b := by
  unfold sgnProd
  split_ifs <;> first | omega | ring

lemma swapS (a b : ℤ) : sgnProd a b = sgnProd b a := by
  simp [sgnProd, and_comm, mul_comm]

end OMA.Aux_mo_271192
open OMA.Aux_mo_271192

theorem OMA.solution : type_of% @OMA.S_mo_271192.main := by
  refine ⟨?_, fun l k => ⟨eqb l k, evalEq⟩, ⟨fun m => ⟨aCong _ _ (by omega), aEx m⟩, ?_⟩,
    ⟨allEx, ?_, ?_⟩, ?_⟩
  · intro n B k h
    constructor
    · intro i j
      by_cases e : i = k ∨ j = k
      · simp only [mutateMatrix, if_pos e, if_pos (Or.symm e)]
        rw [h i j]
      have f : ¬ (j = k ∨ i = k) := by tauto
      simp only [mutateMatrix, if_neg e, if_neg f]
      rw [h j i, h j k, h k i, flipS, swapS (B k j)]
      ring
    · funext i j
      simp [mutateMatrix, flipS]
      split_ifs <;> simp
  · intro l
    simp only [decideA2, List.any_eq_true, List.mem_range, eqb]
    refine ⟨fun ⟨k,_,h⟩ => ⟨_,h⟩, ?_⟩
    rintro ⟨m,h⟩
    refine ⟨((m-1)%5).toNat, by omega, ?_⟩
    rwa [aCong _ m (by simp only [Int.ofNat_eq_natCast]; omega)]
  · intro i j hij h
    have mono : StrictMono (fun n : ℕ => eval11 (kronPos (n+1))) :=
      strictMono_nat_of_lt_succ fun n => (posFacts.2 n).2
    exact hij (mono.injective (evalEq h))
  · intro l
    simp only [decideKronecker, List.any_eq_true, List.mem_range, eqb]
    refine ⟨fun ⟨k,_,h⟩ => ⟨_,h⟩, ?_⟩
    rintro ⟨m,h⟩
    have he := evalEq h
    have bounds : 1 - eval11 l ≤ m ∧ m ≤ eval11 l + 2 := by
      by_cases hm : 2 ≤ m
      · obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = ↑n + 2 := ⟨(m-2).toNat, by omega⟩
        change eval11 l = eval11 (kronPos (n+1)) at he
        have := (posFacts.2 n).1
        omega
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = 2 - ↑(n+1) := ⟨(1-m).toNat, by omega⟩
      rw [kn] at he
      have := (negFacts.2 n).1
      omega
    refine ⟨(m + eval11 l + 1).toNat, by omega, ?_⟩
    convert h using 2
    simp only [Int.ofNat_eq_natCast]
    omega

  · intro b v hb h1 h2 hp hr
    simp only [Int.ofNat_eq_natCast]
    have right := grow b hb (fun i => v (↑i + 1)) h1 h2 (fun _ => hp _) (by
      intro i
      rw [show (i : ℤ) + 1 = (↑i + 2) - 1 by omega,
          show (↑(i+2) : ℤ) + 1 = ↑i + 2 + 1 by omega,
          show (↑(i+1) : ℤ) + 1 = ↑i + 2 by omega]
      exact hr (↑i + 2))
    have left := grow b hb (fun i => v (2 - ↑i)) h2 h1 (fun _ => hp _) (by
      intro i
      have t := hr (1 - (i : ℤ))
      rw [mul_comm] at t
      rw [show (2 : ℤ) - ↑i = 1 - ↑i + 1 by omega,
          show (2 : ℤ) - ↑(i+2) = 1 - ↑i - 1 by omega,
          show (2 : ℤ) - ↑(i+1) = 1 - ↑i by omega]
      exact t)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc,
      show (1 : ℤ) + 1 = 2 by decide, show (2 : ℤ) + 1 = 3 by decide] at right
    have le (k : ℕ) : v (1 - ↑k) < v (-↑k) ∧ (k : ℤ) + 1 ≤ v (1 - ↑k) := by
      have t := left k
      rw [show (2 : ℤ) - ↑(k+1) = 1 - ↑k by omega,
          show (2 : ℤ) - ↑(k+2) = -↑k by omega] at t
      exact t
    refine ⟨right, le, ?_⟩
    rintro m _ rfl
    by_cases h : 2 ≤ m
    · obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = ↑k + 2 := ⟨(m-2).toNat, by omega⟩
      have := (right k).2
      omega
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = 1 - ↑k := ⟨(1-m).toNat, by omega⟩
    have := (le k).2
    omega

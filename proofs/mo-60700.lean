import OMAStatements.S_mo_60700
import Mathlib

-- Problem: mo-60700
-- Upstream: https://mathoverflow.net/questions/60700
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_60700
namespace OMA.Aux_mo_60700

lemma gitCoeff (n k : ℕ) (h : k ≤ n) :
    (kapranovGIT n).coeff k = ((n : ℤ) - 1) * (min k (n-k) : ℕ) - k * ((n : ℤ) - k) := by
  simp only [kapranovGIT, if_pos h]
  rcases le_total k (n-k) with e | e
  · rw [min_eq_left e]
    ring
  · rw [min_eq_right e, Nat.cast_sub h]
    ring

lemma pairs (n a b c d : ℕ) (h : a+b+c+d=n) :
    min (a+b) (n-(a+b)) + min (a+c) (n-(a+c)) + min (a+d) (n-(a+d)) =
      min (n + 2 * min4 a b c d) (2 * (n - max4 a b c d)) := by
  rw [show n-(a+b)=c+d by omega, show n-(a+c)=b+d by omega,
    show n-(a+d)=b+c by omega]
  unfold min4 max4
  omega

lemma legs (n a b c d : ℕ) (h : a+b+c+d=n) :
    min a (n-a) + min b (n-b) + min c (n-c) + min d (n-d) =
      min n (2 * (n - max4 a b c d)) := by
  unfold max4
  omega

lemma diff (n m M : ℕ) (h : M ≤ n) :
    (min (n + 2*m) (2*(n-M)) : ℕ) = min n (2*(n-M)) + min (2*m) (n-2*M) := by
  omega

lemma small (n a b c d : ℕ) (h : a+b+c+d=n) :
    ((min (a+b) (n-(a+b)) : ℕ) : ℤ) + (min (a+c) (n-(a+c)) : ℕ) +
      (min (a+d) (n-(a+d)) : ℕ) - (min a (n-a) : ℕ) - (min b (n-b) : ℕ) -
      (min c (n-c) : ℕ) - (min d (n-d) : ℕ) =
      (min (2 * min4 a b c d) (n - 2 * max4 a b c d) : ℕ) := by
  have E := pairs n a b c d h
  rw [diff n _ _ (by unfold max4; omega), ← legs n a b c d h] at E
  have H := congrArg (fun x : ℕ => (x : ℤ)) E
  simp only [Nat.cast_add] at H
  linear_combination H

lemma gitEq (n : ℕ) : ∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
        (2 * max4 a1 a2 a3 a4 < n →
          fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
            ((n : Int) - 1) *
              ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int)) := by
  intro a b c d ha hb hc hd h

  have E := small n a b c d h
  generalize min (2 * min4 a b c d) (n - 2 * max4 a b c d) = m at E ⊢
  have H : n ≤ 2 * max4 a b c d → m = 0 := by
    intro he
    have := small n a b c d h
    rw [Nat.sub_eq_zero_of_le he, min_eq_right (Nat.zero_le _)] at this
    omega
  suffices T : fCurveInt n (kapranovGIT n) a b c d = ((n : ℤ) - 1) * (m : ℤ) from
    ⟨fun he => by rw [T, H he]; simp, fun _ => T⟩
  unfold fCurveInt
  repeat rw [gitCoeff n _ (by omega)]
  rw [← E]
  simp only [Nat.cast_add]
  subst n
  push_cast
  ring

lemma psiCoeff (n k : ℕ) (h : 1 ≤ k) (g : k+2 ≤ n) :
    (kapranovPsi n).coeff k = (k : ℤ) * ((n : ℤ)-k) -
      ((n : ℤ)-1) * (if k = 1 then 1 else 0) := by
  by_cases e : k = 1
  · simp [e, kapranovPsi]
  · simp [kapranovPsi, show 2 ≤ k by omega, g, Nat.cast_sub (show k ≤ n by omega), e]

lemma psiEq (n : ℕ) : ∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        fCurveInt n (kapranovPsi n) a1 a2 a3 a4 =
          ((n : Int) - 1) * countOnes a1 a2 a3 a4 := by
  intro a b c d ha hb hc hd h
  unfold fCurveInt
  rw [psiCoeff n (a + b) (by omega) (by omega) ]
  rw [psiCoeff n (a + c) (by omega) (by omega) ]
  rw [psiCoeff n (a + d) (by omega) (by omega) ]
  rw [psiCoeff n (a) (by omega) (by omega) ]
  rw [psiCoeff n (b) (by omega) (by omega) ]
  rw [psiCoeff n (c) (by omega) (by omega) ]
  rw [psiCoeff n (d) (by omega) (by omega) ]
  rw [if_neg (show a + b ≠ 1 by omega), if_neg (show a + c ≠ 1 by omega), if_neg (show a + d ≠ 1 by omega)]
  unfold countOnes

  subst n
  push_cast
  ring

lemma chowCoeff (n k : ℕ) (h : 1 ≤ k) (g : k+1 ≤ n) :
    (kapranovChow n).coeff k = (k : ℤ) * ((n : ℤ)-k) *
      (((k : ℤ)-1) * ((n : ℤ)-k-1)) := by
  simp only [kapranovChow, if_pos (And.intro h g), Nat.cast_sub (show k ≤ n by omega)]
  ring

lemma chowEq (n : ℕ) : ∀ a1 a2 a3 a4 : Nat,
        1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
        fCurveInt n (kapranovChow n) a1 a2 a3 a4 =
          12 * (a1 : Int) * (a2 : Int) * (a3 : Int) * (a4 : Int) := by
  intro a b c d ha hb hc hd h
  unfold fCurveInt
  rw [chowCoeff n (a + b) (by omega) (by omega) ]
  rw [chowCoeff n (a + c) (by omega) (by omega) ]
  rw [chowCoeff n (a + d) (by omega) (by omega) ]
  rw [chowCoeff n (a) (by omega) (by omega) ]
  rw [chowCoeff n (b) (by omega) (by omega) ]
  rw [chowCoeff n (c) (by omega) (by omega) ]
  rw [chowCoeff n (d) (by omega) (by omega) ]

  subst n
  push_cast
  ring

lemma gitPos (n a b c d : ℕ) (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h : a+b+c+d=n) (e : 2 * max4 a b c d < n) :
    0 < fCurveInt n (kapranovGIT n) a b c d := by
  rw [(gitEq n a b c d ha hb hc hd h).2 e]
  exact mul_pos (by omega) (by unfold min4; omega)

lemma gitN (n : ℕ) (hn : 4 ≤ n) : isFNef n (kapranovGIT n) := by
  intro a b c d ha hb hc hd h
  rcases le_or_gt n (2 * max4 a b c d) with e | e
  · exact ((gitEq n a b c d ha hb hc hd h).1 e).ge
  · exact (gitPos n a b c d hn ha hb hc hd h e).le

lemma psiN (n : ℕ) (hn : 4 ≤ n) : isFNef n (kapranovPsi n) := by
  intro a b c d ha hb hc hd h
  rw [psiEq n a b c d ha hb hc hd h]
  exact mul_nonneg (by omega) (by unfold countOnes; split_ifs <;> omega)

lemma chowA (n : ℕ) : isFAmple n (kapranovChow n) := by
  intro a b c d ha hb hc hd h
  rw [chowEq n a b c d ha hb hc hd h]
  positivity

end OMA.Aux_mo_60700
open OMA.Aux_mo_60700

theorem OMA.solution : type_of% @OMA.S_mo_60700.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn D H k hk
    have slope (i : ℕ) (hi : i+2 ≤ n) :
        D.coeff (i+1) - D.coeff i = (i : ℤ) * D.coeff 2 := by
      induction i with
      | zero => simp [D.coeff_zero, D.coeff_one]
      | succ i ih =>
        by_cases e : i = 0
        · subst i
          simp [D.coeff_one]
        have t := H 1 1 i (n-(i+2)) (by omega) (by omega) (by omega) (by omega) (by omega)
        unfold fCurveInt at t
        rw [show 1+(n-(i+2))=n-(i+1) by omega, D.coeff_symm _ (by omega),
          D.coeff_symm _ (by omega), Nat.add_comm 1 i, D.coeff_one] at t
        rw [Nat.cast_succ, add_mul, one_mul]
        rw [show 1+1 = (2 : ℕ) by rfl, show i+2=i+1+1 by rfl] at t
        specialize ih (by omega)
        omega
    have z := slope (n-2) (by omega)
    rw [show n-2+1=n-1 by omega, D.coeff_symm 1 (by omega), D.coeff_symm 2 (by omega),
      D.coeff_one] at z
    have zz : ((n-2 : ℕ) + 1 : ℤ) * D.coeff 2 = 0 := by rw [add_mul, one_mul]; omega
    have Z := (mul_eq_zero.mp zz).resolve_left (by omega)
    by_cases e : k = n
    · subst k
      simpa [D.coeff_zero] using D.coeff_symm 0 (Nat.zero_le n)
    have hkn : k < n := by omega
    clear e hk
    induction k with
    | zero => exact D.coeff_zero
    | succ k ih =>
      have t := slope k (by omega)
      rw [Z, mul_zero, ih (by omega)] at t
      omega
  · intro n hn
    refine ⟨gitEq n, gitN n hn, ?_, ?_⟩
    · intro A
      by_contra e
      have t := A 1 1 1 (n-3) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(gitEq n 1 1 1 (n-3) (by omega) (by omega) (by omega) (by omega)
        (by omega)).1 (by unfold max4; omega)] at t
      omega
    · intro e a b c d ha hb hc hd h
      exact gitPos n a b c d hn ha hb hc hd h (by unfold max4; omega)
  · intro n hn
    refine ⟨psiEq n, psiN n hn, ?_, ?_⟩
    · intro A
      by_contra e
      have t := A 2 2 2 (n-6) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [psiEq n 2 2 2 (n-6) (by omega) (by omega) (by omega) (by omega) (by omega)] at t
      simp [countOnes, show n-6 ≠ 1 by omega] at t
    · intro e a b c d ha hb hc hd h
      rw [psiEq n a b c d ha hb hc hd h]
      exact mul_pos (by omega) (by unfold countOnes; split_ifs <;> omega)
  · intro n _
    refine ⟨chowEq n, ?_, chowA n⟩
    intro k hk g
    rw [chowCoeff n k (by omega) (by omega)]
    exact mul_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega))
  · intro n hn x y z hx hy hz a b c d ha hb hc hd h
    have H := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos hx (chowA n a b c d ha hb hc hd h))
        (mul_nonneg hy (psiN n hn a b c d ha hb hc hd h)))
      (mul_nonneg hz (gitN n hn a b c d ha hb hc hd h))
    have E : fCurveInt n (linCombDiv n x y z (kapranovChow n) (kapranovPsi n)
        (kapranovGIT n)) a b c d =
        x * fCurveInt n (kapranovChow n) a b c d +
        y * fCurveInt n (kapranovPsi n) a b c d +
        z * fCurveInt n (kapranovGIT n) a b c d := by
      simp only [fCurveInt, linCombDiv]
      ring
    rw [E]
    exact H

import OMAStatements.S_mo_471767

open OMA.S_mo_471767

namespace OMA.P_mo_471767

open Finset

def F (l : List ℕ) (f : ℤ → ℤ) : ℤ → ℤ :=
  l.foldl (fun f s => step s f) f

lemma fold_sum (l : List ℕ) (s : ℕ) (c : Fin s → ℤ)
    (f : Fin s → ℤ → ℤ) (x : ℤ) :
    F l (fun y => ∑ i, c i * f i y) x = ∑ i, c i * F l (f i) x := by
  induction l generalizing f with
  | nil => rfl
  | cons t l ih =>
    change F l (step t (fun y => ∑ i, c i * f i y)) x =
      ∑ i, c i * F l (step t (f i)) x
    have he : step t (fun y => ∑ i, c i * f i y) =
        fun y => ∑ i, c i * step t (f i) y := by
      funext y
      simp only [step, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
    rw [he]
    exact ih (fun i => step t (f i))

lemma first_step (s : ℕ) :
    step s (fun _ => 1) = fun x => ∑ j : Fin s, (s.choose j : ℤ) * (x - 1) ^ (j : ℕ) := by
  funext x
  simp only [step, mul_one]
  have h := add_pow (x - 1) (1 : ℤ) s
  rw [show x - 1 + 1 = x by ring] at h
  simp only [one_pow, mul_one, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (s.choose j : ℤ) * (x - 1) ^ j)]
  rw [h, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma pow_gaps_eval (k j : ℕ) :
    F (gaps k) (fun x => (x - 1) ^ j) 2 = b (2 ^ j * k) := by
  by_cases hk : k = 0
  · subst k
    simp [b, F, gaps]
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : (2 : ℕ) ^ j ≠ 0 := by positivity
  have hv : padicValNat 2 (2 ^ j * k) = j + padicValNat 2 k := by
    rw [padicValNat.mul hp hk, padicValNat.prime_pow]
  have hd : 2 ^ j * k / 2 ^ (j + padicValNat 2 k + 1) =
      k / 2 ^ (padicValNat 2 k + 1) := by
    rw [show j + padicValNat 2 k + 1 = j + (padicValNat 2 k + 1) by omega, pow_add]
    exact Nat.mul_div_mul_left _ _ (by positivity)
  have h1 : gaps k = (padicValNat 2 k + 1) :: gaps (k / 2 ^ (padicValNat 2 k + 1)) := by
    rw [gaps]
    simp only [dif_neg hk, if_neg hk]
  have h2 : gaps (2 ^ j * k) =
      (j + padicValNat 2 k + 1) :: gaps (k / 2 ^ (padicValNat 2 k + 1)) := by
    rw [gaps]
    simp only [dif_neg (mul_ne_zero hp hk), if_neg (mul_ne_zero hp hk), hv, hd]
  unfold b
  change F (gaps k) (fun x => (x - 1) ^ j) 2 = F (gaps (2 ^ j * k)) (fun _ => 1) 2
  rw [h1, h2]
  change F _ (step (padicValNat 2 k + 1) (fun x => (x - 1) ^ j)) 2 =
    F _ (step (j + padicValNat 2 k + 1) (fun _ => 1)) 2
  apply congrArg (fun f => F (gaps (k / 2 ^ (padicValNat 2 k + 1))) f 2)
  funext x
  simp only [step, mul_one, show x + 1 - 1 = x by ring]
  rw [show j + padicValNat 2 k + 1 = (padicValNat 2 k + 1) + j by omega]
  simp only [pow_add]

end OMA.P_mo_471767

open OMA.P_mo_471767

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [a, b, gaps]
      simp
    let m := padicValNat 2 n
    let k := n / 2 ^ (m + 1)
    have hg : gaps n = (m + 1) :: gaps k := by
      rw [gaps]
      simp only [dif_neg hn, if_neg hn, m, k]
    have ha : a n = ∑ j : Fin (m + 1), (Nat.choose (m + 1) j : ℤ) * a (2 ^ (j : ℕ) * k) := by
      rw [a]
      simp only [dif_neg hn, if_neg hn, m, k]
    rw [ha]
    unfold b
    change F (gaps n) (fun _ => 1) 2 = _
    rw [hg]
    change F (gaps k) (step (m + 1) (fun _ => 1)) 2 = _
    rw [first_step, fold_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_gaps_eval, ih]
    have hj' : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
    calc
      2 ^ (j : ℕ) * k ≤ 2 ^ m * k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj')
      _ ≤ n / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide)).2
        rw [mul_right_comm, ← pow_succ]
        exact Nat.mul_div_le _ _
      _ < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

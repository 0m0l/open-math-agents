import OMAReductions.R_oeis_a015134_R1
import Mathlib

/-! Separate the possible Wall–Sun–Sun obstruction from the cycle count for an
individual prime with ordinary lifting. The first differences telescope. The
six numerical certificates establish the concrete primes' periods and zero counts.
Credit: @jiyongparkphysics. -/

namespace OMA.R_oeis_a015134_R1_H2_R1
open OMA.S_oeis_a015134

private theorem certify_period (p d : ℕ) (hd : 0<d)
    (yes : Nat.fastFib d % p = 0 ∧ Nat.fastFib (d+1) % p = 1%p)
    (smaller : ∀ i : Fin d, 0 < i.val →
      ¬ (Nat.fastFib i.val % p = 0 ∧ Nat.fastFib (i.val+1) % p = 1%p)) :
    pisano p = d := by
  unfold pisano
  rw [Nat.fib_eq_fastFib]
  let s := {k : ℕ | 0<k ∧ Nat.fastFib k % p=0 ∧ Nat.fastFib (k+1) % p=1%p}
  have good : d ∈ s := ⟨hd,yes⟩
  change sInf s = d
  apply le_antisymm (Nat.sInf_le good)
  by_contra! have_lt
  have member := Nat.sInf_mem (Set.nonempty_of_mem good)
  exact smaller ⟨_,have_lt⟩ member.1 member.2

private theorem data5 : pisano 5 = 20 ∧ ¬ InA053032 5 := by
  have h : pisano 5 = 20 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem data11 : pisano 11 = 10 ∧ InA053032 11 := by
  have h : pisano 11 = 10 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem data13 : pisano 13 = 28 ∧ ¬ InA053032 13 := by
  have h : pisano 13 = 28 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem data17 : pisano 17 = 36 ∧ ¬ InA053032 17 := by
  have h : pisano 17 = 36 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem data19 : pisano 19 = 18 ∧ InA053032 19 := by
  have h : pisano 19 = 18 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem data23 : pisano 23 = 48 ∧ ¬ InA053032 23 := by
  have h : pisano 23 = 48 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem data29 : pisano 29 = 14 ∧ InA053032 29 := by
  have h : pisano 29 = 14 := certify_period _ _ (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h,?_⟩
  unfold InA053032
  rw [h,Nat.fib_eq_fastFib]
  decide +kernel

private theorem telescope (p : ℕ) (c : ℚ)
    (step : ∀ k, (a (p^(k+1)) : ℚ) - (a (p^k) : ℚ) =
      (((p:ℚ)^2-1)*p^k+c)/pisano p) :
    ∀ n : ℕ, (a (p^n) : ℚ) = 1+(((p:ℚ)+1)*(p^n-1)+n*c)/pisano p := by
  intro n
  induction n with
  | zero => norm_num [show a 1=1 by decide +kernel]
  | succ n ih =>
    have h := step n
    rw [ih] at h
    push_cast
    simp only [pow_succ,div_eq_mul_inv] at h ⊢
    linear_combination h

/-- No prime other than five has an unchanged Pisano period upon first lifting. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 5 → pisano (p^2) ≠ pisano p

/-- The new primitive cycles at one level of an individually nonexceptional prime. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → p ≠ 5 → pisano (p^2) ≠ pisano p →
    (¬ InA053032 p →
      (a (p^(k+1)) : ℚ) - (a (p^k) : ℚ) =
        (((p:ℚ)^2-1)*p^k) / pisano p) ∧
    (InA053032 p →
      (a (p^(k+1)) : ℚ) - (a (p^k) : ℚ) =
        (((p:ℚ)^2-1)*p^k+(p-1)) / pisano p)

theorem main : H1 → H2 → OMA.R_oeis_a015134_R1.H2 := by
  intro lift count
  have regular (p n : ℕ) (hp : p.Prime) (hc : ¬ InA053032 p) (h5 : p≠5) :
      (a (p^n) : ℚ) = 1+((p+1)*((p:ℚ)^n-1))/pisano p := by
    have h := telescope p 0 (fun k => by simpa using (count p k hp h5 (lift p hp h5)).1 hc) n
    simpa using h
  have special (p n : ℕ) (hc : InA053032 p) :
      (a (p^n) : ℚ) = 1+((p+1)*((p:ℚ)^n-1)+n*(p-1))/pisano p := by
    have h5 : p≠5 := fun h => data5.2 (h ▸ hc)
    exact telescope p ((p:ℚ)-1) (fun k => (count p k hc.1 h5 (lift p hc.1 h5)).2 hc) n
  refine ⟨?_,?_,?_,?_,?_,?_,regular,special⟩
  · intro n
    rw [special 11 n data11.2,data11.1]
    push_cast
    ring
  · intro n
    rw [regular 13 n (by decide) data13.2 (by decide),data13.1]
    push_cast
    ring
  · intro n
    rw [regular 17 n (by decide) data17.2 (by decide),data17.1]
    push_cast
    ring
  · intro n
    rw [special 19 n data19.2,data19.1]
    push_cast
    ring
  · intro n
    rw [regular 23 n (by decide) data23.2 (by decide),data23.1]
    push_cast
    ring
  · intro n
    rw [special 29 n data29.2,data29.1]
    push_cast
    ring

end OMA.R_oeis_a015134_R1_H2_R1

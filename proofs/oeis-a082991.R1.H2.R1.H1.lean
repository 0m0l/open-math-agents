import OMAReductions.R_oeis_a082991_R1_H2_R1
import Mathlib

open OMA.S_oeis_a082991 Function
namespace AlternatingPeriod

private def f (x : ℕ) := (ArithmeticFunction.sigma 1 x).totient

private lemma even_step (x k : ℕ) : u x (2*k) = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, u, if_neg (show ¬ (2*k+1)%2 = 0 by omega),
      u, if_pos (by omega),ih,iterate_succ_apply']
    rfl

private lemma periodic {L x : ℕ} (e : minimalPeriod f x = L) (k : ℕ) :
    u x (k+2*L) = u x k := by
  have h (a : ℕ) : u x (2*a+2*L) = u x (2*a) := by
    rw [← mul_add,even_step,even_step,← e,iterate_add_minimalPeriod_eq]
  rcases Nat.even_or_odd k with ⟨a,rfl⟩|⟨a,rfl⟩
  · simpa only [two_mul] using h a
  have odd (j : ℕ) (hj : j%2=0) : u x (j+1) = ArithmeticFunction.sigma 1 (u x j) := by
    rw [u,if_pos hj]
  rw [show 2*a+1+2*L = 2*a+2*L+1 by omega,odd _ (by omega),h,odd _ (by omega)]

end AlternatingPeriod

open AlternatingPeriod

theorem OMA.solution : OMA.R_oeis_a082991_R1_H2_R1.H1 := by
  intro L hL x hx e
  change minimalPeriod f x = L at e
  refine ⟨⟨by omega,0,fun k _ => periodic e k⟩,?_⟩
  rintro p ⟨hp,N,ult⟩
  have repeat' (j k : ℕ) : u x (k+j*(2*L)) = u x k := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,← add_assoc,periodic e,ih]
  have allp (k : ℕ) : u x (k+p) = u x k := by
    have big := Nat.le_mul_of_pos_right N (show 0 < 2*L by omega)
    have h := ult (k+N*(2*L)) (by omega)
    rw [show k+N*(2*L)+p = k+p+N*(2*L) by omega,repeat',repeat'] at h
    exact h
  have back : u x p = x := by simpa [u] using allp 0
  rcases Nat.even_or_odd p with ⟨a,rfl⟩|ho
  · rw [← two_mul,even_step] at back
    have h : IsPeriodicPt f a x := back
    have l := h.minimalPeriod_le (by omega)
    omega
  obtain ⟨i,hi⟩ := ho
  have bad := allp 1
  rw [add_comm 1 p,u,if_neg (show ¬ p%2=0 by omega),back] at bad
  change x.totient = ArithmeticFunction.sigma 1 x at bad
  rw [ArithmeticFunction.sigma_one_apply] at bad
  have le : x ≤ ∑ d ∈ x.divisors, d :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)
  exact False.elim ((Nat.totient_lt x hx).not_ge (bad.symm ▸ le))

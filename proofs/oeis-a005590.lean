import OMAStatements.S_oeis_a005590

namespace Stern5590
open OMA.S_oeis_a005590

theorem z : a 0=0 := by rw [a]
theorem o : a 1=1 := by rw [a]

theorem e (n : ℕ) : a (2*n)=a n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1)=2*n+2 by omega,a,if_pos ⟨n+1,by omega⟩]
    congr 1
    omega

theorem od (n : ℕ) : a (2*n+1)=a (n+1)-a n := by
  cases n with
  | zero => simp [o, z]
  | succ n =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,a,if_neg (by rintro ⟨t,ht⟩; omega),
      show (2*n+1+1)/2=n+1 by omega]

theorem ft (n : ℕ) : a (4*n+3)=a n := by
  rw [show 4*n+3=2*(2*n+1)+1 by omega,od,
    show 2*n+1+1=2*(n+1) by omega,e,od]
  ring

theorem h2 (a b : ℕ) :
    a &&& b = 0 ↔ (a / 2 &&& b / 2) = 0 ∧ (a % 2 = 0 ∨ b % 2 = 0) := by
  have hdiv := Nat.and_div_two (a := a) (b := b)
  have hbit := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega

theorem fd (n : ℕ) : IsFibbinary (2*n) ↔ IsFibbinary n := by
  change 2*n &&& ((2*n)/2) = 0 ↔ n &&& (n/2) = 0
  rw [h2]
  simp

theorem fo (n : ℕ) :
    IsFibbinary (2*n+1) ↔ IsFibbinary n ∧ Even n := by
  change (2*n+1) &&& ((2*n+1)/2) = 0 ↔ n &&& (n/2) = 0 ∧ Even n
  rw [h2, Nat.even_iff]
  have h : (2*n+1)/2 = n := by omega
  have h' : (2*n+1)%2 = 1 := by omega
  simp [h,h']

theorem ai (n : ℕ) :
    0 ≤ a n * (a n - a (n+1)) ∧ (a n ≠ 0 ∨ a (n+1) ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      simp [z, o]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨q, nz⟩ := ih m (by omega)
    · rw [e, od]
      exact ⟨by nlinarith [sq_nonneg (a m)], by omega⟩
    · rw [show 2*m+1+1=2*(m+1) by omega, od, e]
      exact ⟨by nlinarith, by omega⟩

theorem nf (n : ℕ) : a (4*n+1) ≠ 0 := by
  obtain ⟨q, nz⟩ := ai n
  rw [show 4*n+1=2*(2*n)+1 by omega, od, od, e]
  intro h
  have : a (n+1)=2*a n := by omega
  rw [this] at q
  have : a n = 0 := by nlinarith [sq_nonneg (a n)]
  omega

theorem tz (n : ℕ) : a (3 * n) = 0 ↔ IsFibbinary n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact iff_of_true z rfl
    by_cases he : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
      rw [show 3*(2*k)=2*(3*k) by ring, e, fd]
      exact ih k (by omega)
    by_cases h1 : n % 4 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4*k+1 := ⟨n/4, by omega⟩
      rw [show 3*(4*k+1)=4*(3*k)+3 by ring, ft, show 4*k+1 = 2*(2*k)+1 by ring, fo, fd]
      simpa using ih k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4*k+3 := ⟨n/4, by omega⟩
      refine iff_of_false ?_ ?_
      · rw [show 3*(4*k+3)=4*(3*k+2)+1 by ring]
        exact nf _
      · rw [show 4*k+3 = 2*(2*k+1)+1 by ring, fo, Nat.even_iff]
        omega

end Stern5590

theorem OMA.solution : type_of% @OMA.S_oeis_a005590.main := by
  exact Stern5590.tz

import OMAReductions.R_oeis_a050412_R1
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.ModEq

/-! Convert the nonzero sequence value to the existence of a prime
at an original exponent of at least two. Modulo three rules out
one residue class of starting values and, in another class, all
even exponents. The initial values are checked separately. -/
namespace OMA.R_oeis_a050412_R1_H3_R1

open OMA.S_oeis_a050412

private def term (n j : ℕ) : ℕ := (n+1)*2^j-1

private theorem first {n : ℕ} (eq : a n=1) : (2*n+1).Prime := by
  let s : Set ℕ := {k | 1≤k ∧ (term n k).Prime}
  change sInf s=1 at eq
  have witnesses : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at eq
    omega
  have mem := Nat.sInf_mem witnesses
  rw [eq] at mem
  have p : (term n 1).Prime := mem.2
  unfold term at p
  simpa only [pow_one, show (n+1)*2-1=2*n+1 by omega] using p

private theorem nonzero {n j : ℕ} (large : 2≤j) (hp : (term n j).Prime) :
    a (2*n+1)≠0 := by
  let s : Set ℕ := {k | 1≤k ∧ (term (2*n+1) k).Prime}
  change sInf s≠0
  have eq : term (2*n+1) (j-1) = term n j := by
    unfold term
    rw [show 2*n+1+1=(n+1)*2 by omega, Nat.mul_assoc, ← pow_succ',
      show j-1+1=j by omega]
  have witnesses : s.Nonempty :=
    ⟨j-1,by change 1≤j-1 ∧ (term (2*n+1) (j-1)).Prime; rw [eq]; exact ⟨by omega,hp⟩⟩
  have mem := Nat.sInf_mem witnesses
  exact Nat.ne_of_gt mem.1

private theorem cannot_start_one {n : ℕ} (large : 2≤n) (p : (2*n+1).Prime) :
    n%3≠1 := by
  intro h
  exact Nat.not_prime_of_dvd_of_lt (by omega : 3∣2*n+1) (by decide) (by omega) p

theorem even_exponents_fail {n k : ℕ} (large : 2≤n) (h : n%3=0)
    (pos : 0<k) : ¬ (term n (2*k)).Prime := by
  have p : 2^(2*k) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    have four : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using four.pow k
  have start : n+1 ≡ 1 [MOD 3] := by
    change (n+1)%3=1%3
    omega
  have modulo : ((n+1)*2^(2*k))%3=1 := by
    have hp := start.mul p
    exact hp
  have lower : 4≤(2:ℕ)^(2*k) := by
    change (2:ℕ)^2≤2^(2*k)
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have product := Nat.mul_le_mul (by omega : 3≤n+1) lower
  exact Nat.not_prime_of_dvd_of_lt (by unfold term; omega : 3∣term n (2*k))
    (by decide) (by unfold term; omega)

set_option maxRecDepth 4000 in
private theorem small {n : ℕ} (lo : 1≤n) (hi : n≤20) (p : (2*n+1).Prime) :
    a (2*n+1)≠0 := by
  interval_cases n <;> norm_num at p
  · exact nonzero (n:=1) (j:=2) (by decide) (by norm_num [term])
  · exact nonzero (n:=2) (j:=2) (by decide) (by norm_num [term])
  · exact nonzero (n:=3) (j:=3) (by decide) (by norm_num [term])
  · exact nonzero (n:=5) (j:=2) (by decide) (by norm_num [term])
  · exact nonzero (n:=6) (j:=5) (by decide) (by norm_num [term])
  · exact nonzero (n:=8) (j:=3) (by decide) (by norm_num [term])
  · exact nonzero (n:=9) (j:=3) (by decide) (by norm_num [term])
  · exact nonzero (n:=11) (j:=2) (by decide) (by norm_num [term])
  · exact nonzero (n:=14) (j:=2) (by decide) (by norm_num [term])
  · exact nonzero (n:=15) (j:=3) (by decide) (by norm_num [term])
  · exact nonzero (n:=18) (j:=3) (by decide) (by norm_num [term])
  · exact nonzero (n:=20) (j:=2) (by decide) (by norm_num [term])

def H1 : Prop := ∀ n : ℕ, 21≤n → (2*n+1).Prime → n%3=0 →
  ∃ j : ℕ, 1≤j ∧ (term n (2*j+1)).Prime

def H2 : Prop := ∀ n : ℕ, 21≤n → (2*n+1).Prime → n%3=2 →
  ∃ j : ℕ, 2≤j ∧ (term n j).Prime

theorem main : H1 → H2 → OMA.R_oeis_a050412_R1.H3 := by
  intro zero two n lo eq
  have p := first eq
  by_cases hi : n≤20
  · exact small lo hi p
  have notOne := cannot_start_one (by omega) p
  by_cases h : n%3=0
  · obtain ⟨j,jlarge,prime⟩ := zero n (by omega) p h
    exact nonzero (by omega) prime
  · obtain ⟨j,jlarge,prime⟩ := two n (by omega) p (by omega)
    exact nonzero jlarge prime

end OMA.R_oeis_a050412_R1_H3_R1

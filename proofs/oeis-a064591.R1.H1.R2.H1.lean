import OMAReductions.R_oeis_a064591_R1_H1_R2

-- Credit: @vavo
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OddDivisors

private def Shape (n : ℕ) : Prop :=
  ∃ p a s : ℕ, p.Prime ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ p.Coprime s ∧ n = p^a * s^2

-- At an odd prime, the divisor sum is periodic modulo four.
private theorem residue (p : ℕ) (hp : Odd p) (t : ℕ) :
    (∑ i ∈ Finset.range t, p^i) % 4 = if p % 4 = 1 then t % 4 else t % 2 := by
  have h := Nat.odd_iff.mp hp
  induction t with
  | zero => simp
  | succ t ih =>
    rw [geom_sum_succ, Nat.add_mod, Nat.mul_mod, ih]
    by_cases e : p % 4 = 1
    · rw [if_pos e, if_pos e, e, one_mul]
      omega
    · have g : p % 4 = 3 := by omega
      rw [if_neg e, if_neg e, g]
      have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases ht with ht|ht <;> rw [ht] <;> omega

private theorem extend {a b : ℕ} (h : a.Coprime b) (ha : Shape a)
    (hb : ∃ t : ℕ, b = t^2) : Shape (a*b) := by
  obtain ⟨p,k,s,hp,ep,ek,hs,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  have hc := (Nat.coprime_mul_iff_left.mp h).1
  have ht := (Nat.coprime_pow_right_iff (by decide : 0 < 2) p t).mp
    ((Nat.coprime_pow_left_iff (by omega : 0 < k) p _).mp hc)
  exact ⟨p,k,s*t,hp,ep,ek,Nat.coprime_mul_iff_right.mpr ⟨hs,ht⟩,by rw [mul_pow, mul_assoc]⟩

private theorem two {a b : ℕ} (h : (a*b) % 4 = 2) :
    (a % 4 = 2 ∧ Odd b) ∨ (b % 4 = 2 ∧ Odd a) := by
  rw [Nat.mul_mod] at h
  rw [Nat.odd_iff, Nat.odd_iff]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases ha with e|e|e|e <;> rw [e] at h <;> omega

-- Carry the odd-sum case along: all other prime powers must be squares.
private theorem classify (n : ℕ) : Odd n →
    (Odd (σ 1 n) → ∃ t : ℕ, n = t^2) ∧ (σ 1 n % 4 = 2 → Shape n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    intro hn
    by_cases hk : k = 0
    · simp [hk]
      exact ⟨1,by simp⟩
    have h := (Nat.odd_pow_iff hk).mp hn
    have e : σ 1 (p^k) % 4 = if p % 4 = 1 then (k+1) % 4 else (k+1) % 2 := by
      rw [sigma_one_apply_prime_pow hp, residue p h]
    constructor
    · intro ho
      have hodd := Nat.odd_iff.mp ho
      have he : k = 2 * (k/2) := by split at e <;> omega
      exact ⟨p^(k/2), by rw [← pow_mul, mul_comm (k/2), ← he]⟩
    · intro hs
      split at e
      · exact ⟨p,k,1,hp,by assumption,by omega,by simp,by simp⟩
      · omega
  | coprime a b _ _ hc ia ib =>
    intro hn
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp hn
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    constructor
    · intro ho
      obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
      obtain ⟨s,hs⟩ := (ia ha).1 oa
      obtain ⟨t,ht⟩ := (ib hb).1 ob
      exact ⟨s*t,by rw [mul_pow,hs,ht]⟩
    · intro he
      rcases two he with ⟨ea,ob⟩|⟨eb,oa⟩
      · exact extend hc ((ia ha).2 ea) ((ib hb).1 ob)
      · rw [mul_comm]
        exact extend hc.symm ((ib hb).2 eb) ((ia ha).1 oa)

end OddDivisors

theorem OMA.solution : OMA.R_oeis_a064591_R1_H1_R2.H1 := by
  intro n hn hp
  have ho := Nat.odd_iff.mp hn
  have h : σ 1 n = 2*n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).mp hp
  obtain ⟨p,a,s,pr,ep,ea,hc,eq⟩ := (OddDivisors.classify n hn).2 (by omega)
  rw [eq] at hn
  refine ⟨p,a,s,pr,ep,ea,(Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (Nat.odd_mul.mp hn).2,hc,eq,?_⟩
  have cop : Nat.Coprime (p^a) (s^2) := (hc.pow_left a).pow_right 2
  rw [← h, eq, isMultiplicative_sigma.map_mul_of_coprime cop,
    sigma_one_apply_prime_pow pr, sigma_one_apply]
  rfl

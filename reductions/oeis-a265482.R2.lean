import OMAStatements.S_oeis_a265482
import Mathlib

/-!
A growing divisor sieve for OEIS A265482. For k at least two, no positive d at most
2*k^2 gives 4^d congruent to either sign of one modulo 16^k-4^k-1.
If a prime factor returns to either sign in this range, it is a proper factor.
The two hypotheses concern the remaining prime and composite exponents.
-/

namespace OMA.R_oeis_a265482_R2

lemma representatives {x n : ℕ} (hx : 1 ≤ x) (hgold : x*x ≡ x+1 [MOD n]) (t : ℕ) :
    ∃ a b : ℕ, x^t ≡ a [MOD n] ∧ x^(t+1) ≡ b [MOD n] ∧
      a ≤ b ∧ x ≤ b ∧ b ≤ 2^t*x := by
  induction t with
  | zero => exact ⟨1, x, by simp [Nat.ModEq], by simp [Nat.ModEq], hx, le_rfl, by simp⟩
  | succ t ih =>
    obtain ⟨a, b, ha, hb, hab, hxb, hbound⟩ := ih
    refine ⟨b, b+a, hb, ?_, by omega, by omega, ?_⟩
    · calc x^(t+1+1) = x^t*(x*x) := by ring
           _ ≡ x^t*(x+1) [MOD n] := hgold.mul_left _
           _ = x^(t+1)+x^t := by ring
           _ ≡ b+a [MOD n] := hb.add ha
    · rw [pow_succ, Nat.mul_right_comm]
      omega

lemma short_powers {k d : ℕ} (hk : 2 ≤ k) (hd0 : 0 < d) (hd : d ≤ 2*k^2) :
    ¬ (16^k - 4^k - 1) ∣ (4^d-1) ∧ ¬ (16^k - 4^k - 1) ∣ (4^d+1) := by
  let x := 4^k
  let n := x*x-x-1
  have hx : 16 ≤ x := Nat.pow_le_pow_right (n := 4) (by decide) hk
  have hxx : 5*x ≤ x*x := Nat.mul_le_mul_right x (by omega)
  have hn : n + (x+1) = x*x := by dsimp [n]; omega
  have hgold : x*x ≡ x+1 [MOD n] := by
    conv_lhs => rw [← hn]
    exact Nat.add_modEq_left
  have base : 16^k = x*x := by dsimp [x]; rw [← mul_pow]; rfl
  rw [base]
  change (¬ n ∣ 4^d-1) ∧ (¬ n ∣ 4^d+1)
  let q := (d-1)/k
  let r := k-1-(d-1)%k
  have hmod := Nat.mod_lt (d-1) (by omega : 0 < k)
  have hdiv := Nat.div_add_mod (d-1) k
  have hqr : d+r = k*(q+1) := by dsimp [q,r]; rw [Nat.mul_add]; omega
  have hr : r < k := by dsimp [r]; omega
  have hq : q < 2*k := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2
    rw [show 2*k*k = 2*k^2 by ring]
    omega
  obtain ⟨a,b,_,hb,_,hxb,hbnd⟩ := representatives (by omega : 1 ≤ x) hgold q
  have h2 : 2^(q+1) ≤ x := by
    calc 2^(q+1) ≤ 2^(2*k) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
         _ = x := by dsimp [x]; rw [pow_mul]; rfl
  rw [pow_succ] at h2
  have hb2 : 2*b ≤ x*x := by
    calc 2*b ≤ 2*(2^q*x) := Nat.mul_le_mul_left 2 hbnd
         _ = (2^q*2)*x := by ring
         _ ≤ x*x := Nat.mul_le_mul_right x h2
  have hy : 4^r < x := Nat.pow_lt_pow_right (a := 4) (by decide) hr
  have hbn : b+4^r < n := by omega
  have hpos : 0 < 4^r := by positivity
  have liftPower : 4^(d+r) ≡ b [MOD n] := by
    rw [hqr, pow_mul]
    exact hb
  constructor
  · intro h
    have hposd : 1 ≤ 4^d := Nat.pow_pos (by decide : 0 < 4)
    have u : 4^d ≡ 1 [MOD n] := ((Nat.modEq_iff_dvd' hposd).2 h).symm
    have eqv : b ≡ 4^r [MOD n] := liftPower.symm.trans (by
      simpa only [pow_add, one_mul] using u.mul_right (4^r))
    have := eqv.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · intro h
    have u : 4^d+1 ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr h
    have eqv : b+4^r ≡ 0 [MOD n] := by
      calc b+4^r ≡ 4^(d+r)+4^r [MOD n] := liftPower.symm.add_right _
           _ = (4^d+1)*4^r := by rw [pow_add]; ring
           _ ≡ 0 [MOD n] := by simpa only [zero_mul] using u.mul_right (4^r)
    have := eqv.eq_of_lt_of_lt hbn (by omega)
    omega

lemma prime_passes {k : ℕ} (hk : 2 ≤ k) (hp : (16^k - 4^k - 1).Prime) :
    ∀ d : ℕ, 0 < d → d ≤ 2*k^2 →
      (16^k-4^k-1).Coprime (4^(2*d)-1) := by
  intro d hd hlim
  have h := short_powers hk hd hlim
  have hpos : 1 ≤ 4^d := Nat.pow_pos (by decide : 0 < 4)
  have fac : 4^(2*d)-1 = (4^d-1)*(4^d+1) := by
    rw [Nat.mul_comm 2 d, pow_mul]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 4^d ≠ 0)
    rw [ht, Nat.succ_sub_one]
    have e : (t+1)^2 = t*(t+1+1)+1 := by ring
    change (t+1)^2-1 = t*(t+1+1)
    omega
  rw [fac]
  exact (hp.coprime_iff_not_dvd.mpr h.1).mul_right (hp.coprime_iff_not_dvd.mpr h.2)

-- Prime exponents left after the moving sieve.
def H1 : Prop := ∀ k : ℕ, k.Prime → k % 8 = 7 →
  (∀ d : ℕ, 0 < d → d ≤ 2*k^2 → (16^k-4^k-1).Coprime (4^(2*d)-1)) →
  ¬ (16^k-4^k-1).Prime

-- Products of two nontrivial factors left after the same sieve.
def H2 : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → (a*b) % 8 = 7 →
  (∀ d : ℕ, 0 < d → d ≤ 2*(a*b)^2 → (16^(a*b)-4^(a*b)-1).Coprime (4^(2*d)-1)) →
  ¬ (16^(a*b)-4^(a*b)-1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265482.main := by
  intro h1 h2 k hp _ hk
  have hk2 : 2 ≤ k := by omega
  have hs := prime_passes hk2 hp
  by_cases hprime : k.Prime
  · exact h1 k hprime hk hs hp
  · rw [Nat.prime_iff_not_exists_mul_eq] at hprime
    obtain ⟨a,b,ha,hb,hab⟩ : ∃ a b : ℕ, a < k ∧ b < k ∧ a*b = k := by tauto
    have ha2 : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    have hb2 : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    subst k
    exact h2 a b ha2 hb2 hk hs hp

end OMA.R_oeis_a265482_R2

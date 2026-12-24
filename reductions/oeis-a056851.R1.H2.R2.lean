import OMAReductions.R_oeis_a056851_R1
import Mathlib

/-!
The odd-center factorial equation splits according to which of the consecutive
half-neighbors carries the full power of 2. The odd cofactor of the factorial then
has one of two explicit, one-parameter factorizations. For 8 ≤ k ≤ 128, monotonicity
of the consecutive triple and checked adjacent values exclude both forms.
-/
-- Credit: @joce

namespace OMA.R_oeis_a056851_R1_H2_R2

private def cubic (n : ℕ) : ℕ := n * (n - 1) * (n + 1)

private theorem cubic_eq (n : ℕ) : cubic n = n ^ 3 - n := by
  cases n with
  | zero => simp [cubic]
  | succ n =>
    symm
    apply (Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by decide) _)).2
    simp only [cubic, Nat.succ_sub_one]
    ring

private theorem cubic_mono : Monotone cubic := by
  intro n m h
  exact Nat.mul_le_mul (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
    (Nat.add_le_add_right h 1)

-- The search supplies proposed fences. The inequalities are checked directly.
private def lowerFence (target : ℕ) (lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if cubic mid < target then lowerFence target mid hi fuel
      else lowerFence target lo mid fuel
    else lo

private def factorialFence (k : ℕ) : ℕ :=
  let f := k.factorial
  let e := f.log2 / 3 + 2
  lowerFence f 1 (2 ^ e) e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem finite_fences : ∀ j : Fin 121,
    let k := j.val + 8
    cubic (factorialFence k) < k.factorial ∧
    k.factorial < cubic (factorialFence k + 1) := by decide +kernel

private theorem ne_factorial_through_128 (n k : ℕ) (hk : 8 ≤ k) (hmax : k ≤ 128) :
    n ^ 3 - n ≠ k.factorial := by
  let j : Fin 121 := ⟨k - 8, by omega⟩
  have h := finite_fences j
  dsimp only [j] at h
  rw [Nat.sub_add_cancel hk] at h
  rw [← cubic_eq]
  intro e
  rcases le_or_gt n (factorialFence k) with hle | hgt
  · exact h.1.not_ge (e ▸ cubic_mono hle)
  · exact h.2.not_ge (e ▸ cubic_mono (show factorialFence k + 1 ≤ n by omega))


private theorem two_fac_of_odd {a : ℕ} (ha : Odd a) :
    a.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd
    (fun h => (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h))

private theorem odd_part_eq_of_odd {a : ℕ} (ha : Odd a) : ordCompl[2] a = a := by
  simp [two_fac_of_odd ha]

private theorem isolate_even_factor {a b c k : ℕ}
    (ha : 0 < a) (hb : Odd b) (hc : Odd c)
    (he : k.factorial = 2 ^ 2 * (a * b * c)) :
    let q := 2 ^ (k.factorial.factorization 2 - 2)
    ∃ t : ℕ, Odd t ∧ a = q * t ∧ ordCompl[2] (k.factorial) = t * b * c := by
  intro q
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hv := congrArg (fun x : ℕ => x.factorization 2) he
  simp only [Nat.factorization_mul (by decide : (2 : ℕ)^2 ≠ 0)
    (mul_ne_zero (mul_ne_zero ha.ne' hb0) hc0),
    Nat.factorization_mul (mul_ne_zero ha.ne' hb0) hc0,
    Nat.factorization_mul ha.ne' hb0, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, two_fac_of_odd hb, two_fac_of_odd hc,
    add_zero] at hv
  let t := ordCompl[2] a
  have ht : Odd t := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp h))
  have heven : a = q * t := by
    dsimp only [q, t]
    rw [hv, Nat.add_sub_cancel_left]
    exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  refine ⟨t, ht, heven, ?_⟩
  have he' := congrArg (fun x : ℕ => ordCompl[2] x) he
  change ordCompl[2] (k.factorial) = ordCompl[2] (2 ^ 2 * (a * b * c)) at he'
  rw [Nat.ordCompl_self_pow_mul _ _ Nat.prime_two, Nat.ordCompl_mul (a*b) c 2,
    Nat.ordCompl_mul a b 2, odd_part_eq_of_odd hb, odd_part_eq_of_odd hc] at he'
  exact he'

/-- For an odd center solving the factorial equation, the full even part lands
    in exactly one of the two consecutive half-neighbors. -/
private theorem two_adic_forms {n k : ℕ} (hn : Odd n)
    (he : n ^ 3 - n = k.factorial) :
    let q := 2 ^ (k.factorial.factorization 2 - 2)
    (∃ t : ℕ, Odd t ∧ n = 2 * (q * t) + 1 ∧
      ordCompl[2] (k.factorial) = t * (q * t + 1) * (2 * (q * t) + 1)) ∨
    (∃ t : ℕ, Odd t ∧ n = 2 * (q * t) - 1 ∧
      ordCompl[2] (k.factorial) = t * (q * t - 1) * (2 * (q * t) - 1)) := by
  intro q
  obtain ⟨a, rfl⟩ := odd_iff_exists_bit1.mp hn
  have hfac : k.factorial = 2 ^ 2 * (a * (a + 1) * (2 * a + 1)) := by
    rw [← he]
    apply (Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by decide) _)).2
    ring
  have ha : 0 < a := by
    by_contra! h
    have ha : a = 0 := by omega
    rw [ha] at hfac
    simp [Nat.factorial_ne_zero] at hfac
  rcases Nat.even_or_odd a with haEven | haOdd
  · have hNext : Odd (a + 1) := by
      rw [Nat.odd_iff]
      have hd : 2 ∣ a := even_iff_two_dvd.mp haEven
      omega
    obtain ⟨t, ht, e, hf⟩ :=
      isolate_even_factor ha hNext (odd_iff_exists_bit1.mpr ⟨a, rfl⟩) hfac
    refine Or.inl ⟨t, ht, ?_, ?_⟩
    · change a = q * t at e
      rw [← e]
    · change a = q * t at e
      rw [← e]
      exact hf
  · have hx : k.factorial = 2 ^ 2 * ((a + 1) * a * (2 * a + 1)) := by
      simpa only [mul_comm a (a+1)] using hfac
    obtain ⟨t, ht, e, hf⟩ :=
      isolate_even_factor (Nat.succ_pos a) haOdd (odd_iff_exists_bit1.mpr ⟨a, rfl⟩) hx
    change a + 1 = q * t at e
    refine Or.inr ⟨t, ht, ?_, ?_⟩
    · omega
    · have left : q * t - 1 = a := by omega
      have right : 2 * (q * t) - 1 = 2 * a + 1 := by omega
      simpa only [left, right] using hf


/-- The lower neighbor carries the large power of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 129 ≤ k → ∀ t : ℕ, Odd t →
    let q := 2 ^ (k.factorial.factorization 2 - 2)
    ordCompl[2] (k.factorial) ≠ t * (q * t + 1) * (2 * (q * t) + 1)

/-- The upper neighbor carries the large power of two. -/
def H2 : Prop :=
  ∀ k : ℕ, 129 ≤ k → ∀ t : ℕ, Odd t →
    let q := 2 ^ (k.factorial.factorization 2 - 2)
    ordCompl[2] (k.factorial) ≠ t * (q * t - 1) * (2 * (q * t) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a056851_R1.H2 := by
  intro h1 h2 n k hk ho he
  by_cases hsmall : k ≤ 128
  · exact ne_factorial_through_128 n k hk hsmall he
  have hlarge : 129 ≤ k := by omega
  rcases two_adic_forms ho he with ⟨t, ht, _, heq⟩ | ⟨t, ht, _, heq⟩
  · exact h1 k hlarge t ht heq
  · exact h2 k hlarge t ht heq

end OMA.R_oeis_a056851_R1_H2_R2


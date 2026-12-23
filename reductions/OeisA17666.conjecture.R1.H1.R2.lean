import OMAReductions.R_OeisA17666_conjecture_R1

-- Reduction OeisA17666.conjecture.R1.H1.R2 of step OeisA17666.conjecture.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA17666_conjecture_R1_H1_R2

open scoped BigOperators ArithmeticFunction.sigma

/-- Euler's prime-power times square form from the residue of the divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → σ 1 n % 4 = 2 →
    ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ e * m ^ 2

/-- An integral ratio of the divisor sum to the square's deficiency
cannot give an admissible special prime. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    let s := σ 1 (m ^ 2)
    let d := 2 * m ^ 2 - s
    0 < d → s % d = 0 →
    ¬ ((s / d).Prime ∧ (s / d) % 4 = 1 ∧ ¬ (s / d) ∣ m)

/-- For a nonintegral ratio, the remainder cannot multiply the indicated
geometric sum to give the square's deficiency. -/
def H3 : Prop :=
  ∀ m k : ℕ, Odd m → 0 < k →
    let s := σ 1 (m ^ 2)
    let d := 2 * m ^ 2 - s
    let p := s / d + 1
    0 < d → 0 < s % d → p.Prime → p % 4 = 1 → ¬ p ∣ m →
    d ≠ (s % d) * ∑ i ∈ Finset.range (4 * k + 1), p ^ i

theorem main : H1 → H2 → H3 → OMA.R_OeisA17666_conjecture_R1.H1 := by
  intro hEuler hIntegral hNonintegral n _ hOdd hPerfect
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hOdd
  have hsmod : σ 1 n % 4 = 2 := by omega
  obtain ⟨p, e, m, hp, hp4, he4, hpm, rfl⟩ := hEuler n hOdd hsmod
  have hm : Odd m := by
    simpa only [pow_two, Nat.odd_mul, and_self] using (Nat.odd_mul.mp hOdd).2
  have he : 0 < e := by omega
  have hcop : (p ^ e).Coprime (m ^ 2) := (hp.coprime_iff_not_dvd.mpr hpm).pow e 2
  have hpSub : p - 1 + 1 = p := by
    have := hp.one_lt
    omega
  let s := σ 1 (m ^ 2)
  let d := 2 * m ^ 2 - s
  let t := ∑ i ∈ Finset.range e, p ^ i
  have ht : 0 < t := by
    have hterm := Finset.single_le_sum (f := fun i : ℕ => p ^ i)
      (fun i _ => Nat.zero_le (p ^ i)) (Finset.mem_range.mpr he)
    apply Nat.succ_le_iff.mp
    simpa [t] using hterm
  have hm0 : m ≠ 0 := by
    have := Nat.odd_iff.mp hm
    omega
  have hs : 0 < s := ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm0)
  have hgeom : p ^ e = t * (p - 1) + 1 := by
    simpa only [hpSub, t] using (geom_sum_mul_add (p - 1) e).symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at hPerfect
  change (t + p ^ e) * s = 2 * (p ^ e * m ^ 2) at hPerfect
  have hbal : t * s + p ^ e * s = p ^ e * (2 * m ^ 2) := by
    simpa only [add_mul, mul_left_comm, mul_assoc] using hPerfect
  have hd : 0 < d := by
    dsimp [d]
    by_contra! hz
    have hle := Nat.mul_le_mul_left (p ^ e) (show 2 * m ^ 2 ≤ s by omega)
    have hpos := Nat.mul_pos ht hs
    omega
  have hds : s + d = 2 * m ^ 2 := by
    dsimp [d] at hd ⊢
    omega
  have htd : t * s = p ^ e * d := by
    rw [← hds, Nat.mul_add] at hbal
    omega
  have hrhs : t * s = t * ((p - 1) * d) + d := by
    calc
      t * s = p ^ e * d := htd
      _ = (t * (p - 1) + 1) * d := congrArg (· * d) hgeom
      _ = t * ((p - 1) * d) + d := by ring
  have hdiv : t ∣ d := (Nat.dvd_add_iff_right (dvd_mul_right t ((p - 1) * d))).mpr
    (hrhs ▸ dvd_mul_right t s)
  obtain ⟨r, hr⟩ := hdiv
  have hdecomp : s = (p - 1) * d + r := by
    apply Nat.mul_left_cancel ht
    rw [Nat.mul_add, ← hr]
    exact hrhs
  by_cases heOne : e = 1
  · have htOne : t = 1 := by simp [t, heOne]
    have hrEq : r = d := by simpa [htOne] using hr.symm
    have hsp : s = p * d := by
      calc
        s = (p - 1) * d + d := by rw [hdecomp, hrEq]
        _ = (p - 1 + 1) * d := by rw [add_mul, one_mul]
        _ = p * d := congrArg (· * d) hpSub
    have hquot : s / d = p := hsp ▸ Nat.mul_div_cancel p hd
    have hrem : s % d = 0 := hsp ▸ Nat.mul_mod_left p d
    exact hIntegral m hm hd hrem ⟨hquot.symm ▸ hp, hquot.symm ▸ hp4, hquot.symm ▸ hpm⟩
  · have heTwo : 1 < e := by omega
    have htGt : 1 < t := by
      have hterm := Finset.single_le_sum (f := fun i : ℕ => p ^ i)
        (fun i _ => Nat.zero_le (p ^ i)) (Finset.mem_range.mpr heTwo)
      exact hp.one_lt.trans_le (by simpa [t] using hterm)
    have hrPos : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h, hd.ne'] at hr
    have hrLt : r < d := by
      calc
        r = 1 * r := by simp
        _ < t * r := Nat.mul_lt_mul_of_pos_right htGt hrPos
        _ = d := hr.symm
    have hquot : s / d + 1 = p := by
      rw [hdecomp, mul_comm (p - 1) d, Nat.mul_add_div hd, Nat.div_eq_of_lt hrLt,
        Nat.add_zero, hpSub]
    have hrem : s % d = r := by
      rw [hdecomp, mul_comm (p - 1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
    have hk : 0 < e / 4 := by omega
    have heEq : 4 * (e / 4) + 1 = e := by omega
    apply hNonintegral m (e / 4) hm hk hd (hrem.symm ▸ hrPos)
      (hquot.symm ▸ hp) (hquot.symm ▸ hp4) (hquot.symm ▸ hpm)
    change d = (s % d) * ∑ i ∈ Finset.range (4 * (e / 4) + 1), (s / d + 1) ^ i
    rw [hrem, heEq, hquot]
    exact hr.trans (Nat.mul_comm t r)

end OMA.R_OeisA17666_conjecture_R1_H1_R2

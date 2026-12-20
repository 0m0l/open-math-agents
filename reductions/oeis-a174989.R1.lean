import OMAStatements.S_oeis_a174989

/-
OEIS A174989, Griffin N. Macris's prime-values conjecture.
Statement by @unserus (#19432). Credit for this reduction: @science-prince.
The triangular recurrence is from the OEIS entry. The two estimates at the
end of this file are open. All other results here are unconditional.
-/

namespace OMA.R_oeis_a174989_R1

open Finset OMA.S_oeis_a174989

theorem step (n : ℕ) : a174989 (n + 1) = a174989 n + a003602 (n + 1) := by
  exact sum_Icc_succ_top (by omega : 1 ≤ n + 1) a003602

theorem even_term (n : ℕ) : a003602 (2 * n) = a003602 n := by
  by_cases hn : n = 0
  · rw [hn, mul_zero]
  unfold a003602
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self, pow_add, pow_one, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

theorem odd_term (n : ℕ) : a003602 (2 * n + 1) = n + 1 := by
  unfold a003602
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * n + 1), pow_zero, Nat.div_one]
  omega

theorem even_sum (n : ℕ) : 2 * a174989 (2 * n) = 2 * a174989 n + n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, step, step (2 * n),
      odd_term, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, even_term, step n]
    nlinarith

theorem odd_sum (n : ℕ) : 2 * a174989 (2 * n + 1) = 2 * a174989 n + (n + 1) * (n + 2) := by
  rw [step, odd_term]
  nlinarith [even_sum n]

/-- An explicit O(k)-term membership test for the image, using the odd
binary prefixes. Each 1-bit contributes its entire prefix plus one. -/
theorem binary_sum (k n : ℕ) (hn : n < 2 ^ k) :
    6 * a174989 n = n ^ 2 + 3 * n +
      ∑ j ∈ range k, (n / 2 ^ j % 2) * (n / 2 ^ j + 1) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, a174989]
  | succ k ih =>
    have h := ih (n / 2) (by rw [pow_succ] at hn; omega)
    rw [sum_range_succ']
    simp only [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]
    let m := n / 2
    change 6 * a174989 m = m ^ 2 + 3 * m + _ at h
    have cases : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
    rcases cases with he | ho
    · have hm : n % 2 = 0 := by omega
      rw [hm, zero_mul, add_zero]
      have hh := even_sum m
      rw [← he] at hh
      have hs : n ^ 2 = (2 * m) ^ 2 := congrArg (fun x : ℕ => x ^ 2) he
      nlinarith
    · have hm : n % 2 = 1 := by omega
      rw [hm, one_mul]
      have hh := odd_sum m
      rw [← ho] at hh
      have hs : n ^ 2 = (2 * m + 1) ^ 2 := congrArg (fun x : ℕ => x ^ 2) ho
      nlinarith

/-- Sharp quadratic envelopes. The lower envelope is attained at powers
of two and the upper one at one less than a power of two. -/
theorem envelopes (n : ℕ) (h : 0 < n) :
    n ^ 2 + 3 * n + 2 ≤ 6 * a174989 n ∧ 6 * a174989 n ≤ n ^ 2 + 5 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hone : n = 1
    · subst n
      have h0 : a174989 0 = 0 := by simp [a174989]
      have h1 := odd_sum 0
      norm_num [h0] at h1
      norm_num [show a174989 1 = 1 by omega]
    let m := n / 2
    obtain ⟨hlo, hhi⟩ := ih m (by dsimp [m]; omega) (by dsimp [m]; omega)
    have cases : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
    rcases cases with e | e
    · rw [e]
      constructor <;> nlinarith [even_sum m]
    · rw [e]
      constructor <;> nlinarith [odd_sum m]

/-- Only one index can possibly give a prescribed positive value. -/
theorem recover_index (n : ℕ) (hn : 0 < n) :
    (Nat.sqrt (24 * a174989 n + 1) - 3) / 2 = n := by
  obtain ⟨lo, hi⟩ := envelopes n hn
  have l : 2 * n + 3 ≤ Nat.sqrt (24 * a174989 n + 1) := Nat.le_sqrt'.mpr (by nlinarith)
  have u : Nat.sqrt (24 * a174989 n + 1) < 2 * n + 5 := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

/-- A number below t^6 with no prime factor below t^2 has at most two
prime factors, with multiplicity. Both factors then lie below t^4. -/
theorem rough_composite {t a : ℕ} (ha : 2 ≤ a)
    (hu : a < t ^ 6) (hr : t ^ 2 ≤ a.minFac) (hc : ¬ a.Prime) :
    let p := a.minFac
    let q := a / p
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < t ^ 4 ∧ p * q = a := by
  let p := a.minFac
  let q := a / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hc
  have e : p * q = a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have bound : q < t ^ 4 := by
    by_contra! bad
    have b := Nat.mul_le_mul hr bad
    change t ^ 2 * t ^ 4 ≤ p * q at b
    rw [← pow_add, e] at b
    exact hu.not_ge b
  refine ⟨hp, ?_, hpq, bound, e⟩
  by_contra b
  have q2 : 2 ≤ q := hp.two_le.trans hpq
  have d : q.minFac ∣ a := (Nat.minFac_dvd q).trans (by rw [← e]; exact dvd_mul_left _ _)
  have le : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le d
  have z : t ^ 2 ≤ q.minFac := hr.trans le
  have z2 := (Nat.pow_le_pow_left z 2).trans (Nat.minFac_sq_le_self (by omega) b)
  rw [← pow_mul] at z2
  exact bound.not_ge z2

/-- The smaller member of an ordered prime pair is the least factor, even
on the diagonal. -/
theorem first_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have pm := Nat.minFac_prime (show p * q ≠ 1 by nlinarith [hp.two_le, hq.two_le])
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
  rcases pm.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq pm hp).mp h).ge
  · exact hle.trans ((Nat.prime_dvd_prime_iff_eq pm hq).mp h).ge

/-- On the whole interval the image stays between t² and t⁶, with a
strict upper bound. -/
theorem block_bounds {n t : ℕ} (ht : 2 ≤ t) (hn : n ∈ Ico (t ^ 3) (2 * t ^ 3)) :
    0 < n ∧ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ a174989 n ∧ a174989 n < t ^ 6 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  have h2 : 2 ≤ t ^ 2 := by nlinarith
  have h3 : 8 ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
  have hp : 0 < n := by omega
  obtain ⟨lo, hi⟩ := envelopes n hp
  have hx : t ^ 2 ≤ n := le_trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 3)) hl
  refine ⟨hp, h2, ?_, ?_⟩
  · nlinarith
  · have hsq := Nat.pow_le_pow_left hu.le 2
    have hlarge := Nat.mul_le_mul_right (t ^ 3) h3
    nlinarith

/-- Exact finite sieve identity. The rough count minus the prime count
is a bilinear count over p ≤ q, with only a square root and a short
binary sum testing membership in the image. -/
theorem split_count (k : ℕ) (hk : 1 ≤ k) :
    let t : ℕ := 2 ^ k
    ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n => t ^ 2 ≤ (a174989 n).minFac).card =
    ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n => (a174989 n).Prime).card +
    ((Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
        let m := z.1 * z.2
        let n := (Nat.sqrt (24 * m + 1) - 3) / 2
        n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
        6 * m = n ^ 2 + 3 * n +
          ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1)).card := by
  let t : ℕ := 2 ^ k
  let S := ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n => t ^ 2 ≤ (a174989 n).minFac)
  let P := ((Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
        let m := z.1 * z.2
        let n := (Nat.sqrt (24 * m + 1) - 3) / 2
        n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
        6 * m = n ^ 2 + 3 * n +
          ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1))
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hb : 2 * t ^ 3 = 2 ^ (3 * k + 1) := by
    dsimp [t]
    rw [pow_succ' 2 (3 * k), mul_comm 3 k, pow_mul]
  have hmem {n : ℕ} (hn : n ∈ Ico (t ^ 3) (2 * t ^ 3)) :
      6 * a174989 n = n ^ 2 + 3 * n +
        ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1) :=
    binary_sum _ _ (by rw [← hb]; exact (mem_Ico.mp hn).2)
  have primes : (S.filter fun n => (a174989 n).Prime) =
      ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n => (a174989 n).Prime) := by
    ext n
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hn, h⟩ =>
      ⟨⟨hn, by rw [h.minFac_eq]; exact (block_bounds ht hn).2.2.1⟩, h⟩⟩
  have comp : (S.filter fun n => ¬ (a174989 n).Prime).card = P.card := by
    apply card_nbij' (fun n => ((a174989 n).minFac, a174989 n / (a174989 n).minFac))
      (fun z => (Nat.sqrt (24 * (z.1 * z.2) + 1) - 3) / 2)
    · intro n hn
      obtain ⟨hs, hc⟩ := mem_filter.mp hn
      obtain ⟨hi, hr⟩ := mem_filter.mp hs
      obtain ⟨hn0, h2, hlo, hhi⟩ := block_bounds ht hi
      obtain ⟨hp, hq, le, ub, e⟩ := rough_composite (h2.trans hlo) hhi hr hc
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hr, le.trans_lt ub⟩,
        mem_Ico.mpr ⟨hr.trans le, ub⟩⟩, hp, hq, le, ?_⟩
      dsimp only
      rw [e, recover_index _ hn0]
      exact ⟨hi, hmem hi⟩
    · rintro ⟨p, q⟩ hz
      obtain ⟨hz', hp, hq, le, hi, he⟩ := mem_filter.mp hz
      have lb := (mem_Ico.mp (mem_product.mp hz').1).1
      dsimp only at hp hq le hi he lb ⊢
      have ha := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) ((hmem hi).trans he.symm)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi, ?_⟩, ?_⟩
      · rw [ha, first_factor hp hq le]
        exact lb
      · rw [ha]
        intro h
        have heq := (first_factor hp hq le).symm.trans h.minFac_eq
        nlinarith [hp.two_le, hq.two_le]
    · intro n hn
      have hi := (mem_filter.mp (mem_filter.mp hn).1).1
      dsimp only
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd _), recover_index n (block_bounds ht hi).1]
    · rintro ⟨p, q⟩ hz
      obtain ⟨_, hp, hq, le, hi, he⟩ := mem_filter.mp hz
      dsimp only at hp hq le hi he ⊢
      have ha := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) ((hmem hi).trans he.symm)
      rw [ha, first_factor hp hq le, Nat.mul_div_cancel_left _ hp.pos]
  have eq := S.card_filter_add_card_filter_not (fun n => (a174989 n).Prime)
  rw [primes, comp] at eq
  exact eq.symm

/-- The fixed-cutoff analogue below shows that no finite list of primes
can cover a tail. It does not give a moving cutoff or a density bound.
For x = 2^s and n = 12x - 3 we have a(n) = 24x² - 3x - 1. -/
theorem special_value (s n : ℕ) (hn : n + 3 = 12 * 2 ^ s) :
    a174989 n + 3 * 2 ^ s + 1 = 24 * (2 ^ s) ^ 2 := by
  induction s generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have a0 : a174989 0 = 0 := by simp [a174989]
    have a1 := odd_sum 0
    have a2 := even_sum 1
    have a4 := even_sum 2
    have a9 := odd_sum 4
    norm_num at a1 a2 a4 a9
    rw [show n = 9 by omega, pow_zero]
    omega
  | succ s ih =>
    let x : ℕ := 2 ^ s
    have hx : 0 < x := by dsimp [x]; positivity
    let m := 12 * x - 3
    have hm : m + 3 = 12 * x := by dsimp [m]; omega
    have hi := ih m hm
    rw [pow_succ] at hn ⊢
    change n + 3 = 12 * (x * 2) at hn
    change a174989 m + 3 * x + 1 = 24 * x ^ 2 at hi
    have odd : a003602 (m + 1) = 3 * x := by
      rw [show m + 1 = 2 * (2 * (3 * x - 1) + 1) by omega, even_term, odd_term]
      omega
    have h := odd_sum (m + 1)
    rw [← show n = 2 * (m + 1) + 1 by omega, step m, odd] at h
    change a174989 n + 3 * (x * 2) + 1 = 24 * (x * 2) ^ 2
    have hsq : (m + 3) ^ 2 = (12 * x) ^ 2 := congrArg (fun z : ℕ => z ^ 2) hm
    nlinarith only [h, hi, hm, hsq]

/-- For every fixed modulus, arbitrarily late terms are units modulo it. -/
theorem escape_modulus (M B : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, B < n ∧ (a174989 n).Coprime M := by
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  have pos : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, mul_zero] at he
    omega
  let r := m.totient * (B + 3)
  have hr : B + 3 ≤ r := by
    have h := Nat.mul_le_mul_right (B + 3) (Nat.totient_pos.mpr pos)
    simpa [r] using h
  let s := r - 2
  let x : ℕ := 2 ^ s
  let n : ℕ := 12 * x - 3
  have hs : B < s := by dsimp [s]; omega
  have hx : s < x := Nat.lt_two_pow_self
  have hn : n + 3 = 12 * x := by dsimp [n]; omega
  have val : a174989 n + 3 * x + 1 = 24 * x ^ 2 := special_value s n hn
  have par : (a174989 n).Coprime 2 := by
    obtain ⟨u, hu⟩ : 2 ∣ x := dvd_pow_self 2 (by omega : s ≠ 0)
    rw [hu] at val
    apply Nat.coprime_two_right.mpr
    exact ⟨a174989 n / 2, by omega⟩
  have congr : 1 ≡ 4 * x [MOD m] := by
    have h := (Nat.ModEq.pow_totient hm.coprime_two_left).pow (B + 3)
    rw [one_pow, ← pow_mul] at h
    change 2 ^ r ≡ 1 [MOD m] at h
    rw [show r = 2 + s by dsimp [s]; omega, pow_add] at h
    exact h.symm
  have d : m ∣ 4 * a174989 n + 1 := by
    have eq : 4 * a174989 n + 1 = (4 * x - 1) * (24 * x + 3) := by
      have add : 4 * x - 1 + 1 = 4 * x := by omega
      nlinarith only [val, congrArg (fun z : ℕ => z * (24 * x + 3)) add]
    rw [eq]
    exact dvd_mul_of_dvd_left congr.dvd' _
  have cop : (a174989 n).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (a174989 n) m) 4)).mpr
      ((Nat.gcd_dvd_right (a174989 n) m).trans d)
  refine ⟨n, by omega, ?_⟩
  rw [he]
  exact (par.pow_right e).mul_right cop

/-- Infinitely many terms survive the sieve with any constant bound L. -/
theorem infinitely_many_rough (L : ℕ) :
    {n : ℕ | 1 ≤ n ∧ L < (a174989 n).minFac}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hc⟩ := escape_modulus L.factorial (B + 2) (Nat.factorial_pos L)
  refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
  have lo := (envelopes n (by omega)).1
  have hne : a174989 n ≠ 1 := by nlinarith
  by_contra! bad
  have dv := Nat.dvd_factorial (Nat.minFac_pos (a174989 n)) bad
  exact (Nat.minFac_prime hne).ne_one
    ((Nat.Coprime.of_dvd_left (Nat.minFac_dvd _) hc).eq_one_of_dvd dv)

/-- Open lower bound for the count left by sieving out factors below
2^(2k), required on arbitrarily large blocks only. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    let t : ℕ := 2 ^ k
    t ^ 3 ≤ 4 * k * ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n => t ^ 2 ≤ (a174989 n).minFac).card

/-- Open upper bound for a count of ordered prime pairs. It uses no
sequence values, factorization tests on those values or prime-index set. -/
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let t : ℕ := 2 ^ k
    5 * k * ((Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
        let m := z.1 * z.2
        let n := (Nat.sqrt (24 * m + 1) - 3) / 2
        n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
        6 * m = n ^ 2 + 3 * n +
          ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1)).card ≤ t ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174989.main := by
  intro lower upper
  obtain ⟨K, hu⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, h1⟩ := lower (max K B)
  have h2 := hu k (by omega)
  have eq := split_count k (by omega)
  let t : ℕ := 2 ^ k
  let S := ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n => (a174989 n).Prime)
  have lt : B < t ^ 3 := by
    have h := (Nat.lt_two_pow_self : k < 2 ^ k)
    have ht : k < t := h
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) t
    omega
  have quant : t ^ 3 ≤ 20 * k * S.card := by
    dsimp only at eq h1 h2
    dsimp only [S, t]
    rw [eq, Nat.mul_add] at h1
    linarith only [h1, h2]
  have hpos : 0 < S.card := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at quant; omega
  obtain ⟨n, hn⟩ := card_pos.mp hpos
  obtain ⟨hi, hp⟩ := mem_filter.mp hn
  have hbn := lt.trans_le (mem_Ico.mp hi).1
  exact ⟨n, ⟨by omega, hp⟩, hbn⟩

end OMA.R_oeis_a174989_R1

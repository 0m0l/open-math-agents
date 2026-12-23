import OMAStatements.S_mo_368675

/-!
# Recovering the largest prime power of a multiperfect number

Write a multiperfect number as `n = p^e * m` with `p` its largest prime
factor. Its multiplier is less than `p`. Hence `s = σ(m)` has the same
largest prime factor `p` and the same exponent `e` at that prime as `n`.

Put `t = s / p^e`. Multiplicativity gives the multiplier times `m` as
`s + t * (1 + p + ... + p^(e-1))`. The second summand is strictly
between zero and `m`, so it is the distance from `s` to the next
multiple of `m`. Multiplication by `p-1` gives the test in H2.
-/

namespace OMA.R_mo_368675_R1

open ArithmeticFunction Finset

private theorem sup_prime_mem {n : ℕ} (hn : 1 < n) :
    n.primeFactors.sup id ∈ n.primeFactors := by
  simpa using n.primeFactors.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn)

private theorem smaller_cofactor {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hb : ∀ q ∈ n.primeFactors, q ≤ p) :
    ∀ q ∈ (ordCompl[p] n).primeFactors, q < p := by
  intro q hq
  have hle := hb q (Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn hq)
  apply lt_of_le_of_ne hle
  rintro rfl
  exact Nat.not_dvd_ordCompl hp hn (Nat.dvd_of_mem_primeFactors hq)

/-- The multiplier is smaller than the largest prime factor. -/
def H1 : Prop := ∀ n k : ℕ, 1 < n → sigma 1 n = n * k → k < n.primeFactors.sup id

/-- A cofactor all of whose prime divisors occur repeatedly cannot satisfy
the gap equation with a new largest prime occurring repeatedly in its divisor sum. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → (∀ q ∈ m.primeFactors, 2 ≤ m.factorization q) →
    let s := sigma 1 m
    let p := s.primeFactors.sup id
    m.primeFactors.sup id < p → 2 ≤ s.factorization p →
      (p - 1) * (m - s % m) ≠ s - ordCompl[p] s

/-- Bounding Euler's product one prime at a time, with a strict bound for b ≥ 2. -/
theorem sigma_smooth_bound (b n : ℕ) (hb : 0 < b) (hn : n ≠ 0)
    (hs : ∀ q ∈ n.primeFactors, q ≤ b) :
    sigma 1 n ≤ b * n ∧ (1 < b → sigma 1 n < b * n) := by
  induction b generalizing n with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst b
      have h1 : n = 1 := by
        by_contra h
        obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
        have := (Nat.prime_of_mem_primeFactors hq).two_le
        have := hs q hq
        omega
      simp [h1]
    suffices h : sigma 1 n < (b + 1) * n from ⟨h.le, fun _ => h⟩
    by_cases hmem : b + 1 ∈ n.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hmem
      let m := ordCompl[b + 1] n
      let e := n.factorization (b + 1)
      have hm : 0 < m := Nat.ordCompl_pos _ hn
      have hsplit : (b + 1)^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n _
      have hsmall := smaller_cofactor hn hp hs
      have bound := (ih m (by omega) hm.ne' (fun q hq => Nat.le_of_lt_succ (hsmall q hq))).1
      have hcop := (Nat.coprime_ordCompl hp hn).pow_left e
      have hgeo := geom_sum_mul_add b (e + 1)
      rw [pow_succ] at hgeo
      have hlt : (∑ i ∈ range (e + 1), (b + 1)^i) * b < (b + 1)^e * (b + 1) := by omega
      rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_apply_prime_pow hp]
      calc
        _ ≤ (∑ i ∈ range (e + 1), (b + 1)^i) * (b * m) := Nat.mul_le_mul_left _ bound
        _ < _ := by
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
            Nat.mul_lt_mul_of_pos_right hlt hm
    · have bound := (ih n (by omega) hn (fun q hq => by
          have := hs q hq
          have : q ≠ b+1 := fun h => hmem (h ▸ hq)
          omega)).1
      exact bound.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hn))

theorem multiplier_bound : H1 := by
  intro n k hn heq
  let p := n.primeFactors.sup id
  have hp := Nat.prime_of_mem_primeFactors (sup_prime_mem hn)
  have h := (sigma_smooth_bound p n hp.pos (by omega)
    (fun q hq => Finset.le_sup (f := id) hq)).2 hp.one_lt
  rw [heq, Nat.mul_comm n] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem prime_not_dvd_sigma_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom_sum_succ,
    ← Nat.dvd_add_iff_right (dvd_mul_right p _)]
  exact hp.not_dvd_one

/-- Both the prime and its exponent can be read off from the cofactor alone. -/
theorem reconstruct {n k : ℕ} (hn : 1 < n) (hk : sigma 1 n = n*k)
    (hlt : k < n.primeFactors.sup id) :
    let p := n.primeFactors.sup id
    let s := sigma 1 (ordCompl[p] n)
    s.primeFactors.sup id = p ∧ s.factorization p = n.factorization p := by
  let p := n.primeFactors.sup id
  let m := ordCompl[p] n
  let e := n.factorization p
  let s := sigma 1 m
  change s.primeFactors.sup id = p ∧ s.factorization p = e
  have hn0 : n ≠ 0 := by omega
  have hpm : p ∈ n.primeFactors := sup_prime_mem hn
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hm : 0 < m := Nat.ordCompl_pos _ hn0
  have hs : 0 < s := sigma_pos 1 m hm.ne'
  have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpm)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := sigma_pos 1 n hn0
    simp_all
  have heq : sigma 1 (p^e) * s = n*k := by
    rw [← hk, ← Nat.ordProj_mul_ordCompl_eq_self n p,
      isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hn0).pow_left e)]
  have hkfac := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ p ∣ k from fun h => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h))
  have hfac : s.factorization p = e := by
    have h := congrArg (fun a : ℕ => a.factorization p) heq
    simp only [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero e hp.ne_zero)).ne' hs.ne',
      Nat.factorization_mul hn0 hk0, Finsupp.add_apply, hkfac,
      Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_sigma_pow hp e), zero_add, add_zero] at h
    exact h
  refine ⟨le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) ?_), hfac⟩
  · intro q hq
    have hqd : q ∣ n*k := heq ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
    rcases (Nat.prime_of_mem_primeFactors hq).dvd_mul.mp hqd with h | h
    · exact Finset.le_sup (f := id) ((Nat.prime_of_mem_primeFactors hq).mem_primeFactors h hn0)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h).trans hlt.le
  · exact hp.mem_primeFactors ((hp.dvd_iff_one_le_factorization hs.ne').mpr (hfac ▸ he)) hs.ne'

private theorem dvd_add_iff_gap {m s g : ℕ} (hg : 0 < g) (hgm : g < m) :
    m ∣ s+g ↔ g = m - s % m := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_eq_sub, Nat.mod_eq_of_lt hgm]
  have := Nat.mod_lt s (show 0 < m by omega)
  split <;> omega

/-- Once the prime and its exponent have been reconstructed, the gap equation is
both necessary and sufficient for the resulting number to be multiperfect. -/
theorem gap_iff {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hl : m.primeFactors.sup id < p) (he : 0 < (sigma 1 m).factorization p) :
    let s := sigma 1 m
    let e := s.factorization p
    p^e * m ∣ sigma 1 (p^e * m) ↔ (p-1) * (m - s % m) = s - ordCompl[p] s := by
  let s := sigma 1 m
  let e := s.factorization p
  let t := ordCompl[p] s
  let g := t * ∑ i ∈ range e, p^i
  change p^e * m ∣ sigma 1 (p^e * m) ↔ (p-1) * (m - s % m) = s - t
  have hs : 0 < s := sigma_pos 1 m hm.ne'
  have ht : 0 < t := Nat.ordCompl_pos _ hs.ne'
  have hpow : p^e * t = s := Nat.ordProj_mul_ordCompl_eq_self s p
  have hpred : p - 1 + 1 = p := by have := hp.two_le; omega
  have hprod : (p-1)*g + t = s := by
    have hgeo := geom_sum_mul_add (p-1) e
    rw [hpred] at hgeo
    calc
      _ = ((∑ i ∈ range e, p^i) * (p-1) + 1) * t := by dsimp [g]; ring
      _ = s := by rw [hgeo, hpow]
  have hg : 0 < g := by
    apply Nat.mul_pos ht
    exact Finset.sum_pos' (by intros; omega) ⟨0, mem_range.mpr he, by simp⟩
  have hbound := (sigma_smooth_bound (p-1) m (by have := hp.two_le; omega) hm.ne'
    (fun q hq => by have : q ≤ m.primeFactors.sup id := le_sup (f := id) hq; omega)).1
  have hgm : g < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := p-1)
    change s ≤ (p-1)*m at hbound
    omega
  have hnd : ¬ p ∣ m := fun h => hl.not_ge (le_sup (f := id) (hp.mem_primeFactors h hm.ne'))
  have hcop := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
  have hsig : sigma 1 (p^e * m) = p^e * (s + g) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow hp,
      Finset.sum_range_succ]
    change ((∑ i ∈ range e, p^i) + p^e) * s = p^e * (s + g)
    dsimp only [g]
    rw [← hpow]
    ring
  rw [hsig, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e), dvd_add_iff_gap hg hgm]
  have hpos : 0 < p-1 := by have := hp.two_le; omega
  have hd : s - t = (p-1)*g := by omega
  rw [hd, Nat.mul_right_inj hpos.ne', eq_comm]

theorem main : H1 → H2 → type_of% @OMA.S_mo_368675.main := by
  intro h₁ h₂ n hn hd
  obtain ⟨k, hk⟩ := hd
  let p := n.primeFactors.sup id
  let m := ordCompl[p] n
  let s := sigma 1 m
  have hn0 : n ≠ 0 := by omega
  have hm : 0 < m := Nat.ordCompl_pos p hn0
  have hpm : p ∈ n.primeFactors := sup_prime_mem hn
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hsmall := smaller_cofactor hn0 hp (fun q hq => Finset.le_sup (f := id) hq)
  have hl : m.primeFactors.sup id < p := (Finset.sup_lt_iff hp.pos).mpr hsmall
  obtain ⟨hprime, hexp⟩ := reconstruct hn hk (h₁ n k hn hk)
  change s.primeFactors.sup id = p at hprime
  change s.factorization p = n.factorization p at hexp
  by_contra hnone
  have hpower : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have := (hqp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
    have : n.factorization q ≠ 1 := fun h => hnone ⟨q, hqp, h⟩
    omega
  have hmpower : ∀ q ∈ m.primeFactors, 2 ≤ m.factorization q := by
    intro q hq
    have hne := (hsmall q hq).ne
    simpa only [m, Nat.factorization_ordCompl, Finsupp.erase_ne hne] using
      hpower q (Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn0 hq)
  have he : 2 ≤ s.factorization p := hexp ▸ hpower p hpm
  have htest : m.primeFactors.sup id < s.primeFactors.sup id →
      2 ≤ s.factorization (s.primeFactors.sup id) →
      (s.primeFactors.sup id - 1) * (m - s % m) ≠ s - ordCompl[s.primeFactors.sup id] s :=
    h₂ m hm hmpower
  rw [hprime] at htest
  apply htest hl he
  apply (gap_iff hm hp hl (by omega : 0 < s.factorization p)).mp
  change p ^ s.factorization p * m ∣ sigma 1 (p ^ s.factorization p * m)
  rw [hexp, Nat.ordProj_mul_ordCompl_eq_self n p]
  exact ⟨k, hk⟩

/-- The remaining cofactor test is equivalent to the original universal statement. -/
theorem cofactor_iff : (type_of% @OMA.S_mo_368675.main) ↔ H2 := by
  refine ⟨?_, main multiplier_bound⟩
  intro hall m hm hpower
  let s := sigma 1 m
  let p := s.primeFactors.sup id
  let e := s.factorization p
  change m.primeFactors.sup id < p → 2 ≤ e → (p-1) * (m-s % m) ≠ s-ordCompl[p] s
  intro hl he hgap
  have hp : p.Prime := by
    by_contra h
    have hz : e = 0 := Nat.factorization_eq_zero_of_not_prime s h
    omega
  have hpe : 1 < p^e := one_lt_pow' hp.one_lt (by omega)
  have hn : 1 < p^e * m := hpe.trans_le (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨q, hq, hfac⟩ := hall _ hn ((gap_iff hm hp hl (by omega : 0 < e)).mpr hgap)
  simp only [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm.ne', hp.factorization_pow,
    Finsupp.add_apply] at hfac
  by_cases heq : q = p
  · subst q
    rw [Finsupp.single_eq_same] at hfac
    omega
  · rw [Finsupp.single_eq_of_ne heq, zero_add] at hfac
    have hqm := hq.mem_primeFactors (Nat.dvd_of_factorization_pos (by omega : m.factorization q ≠ 0)) hm.ne'
    have := hpower q hqm
    omega

end OMA.R_mo_368675_R1

import OMAReductions.R_oeis_a086469_R1

-- Reduction oeis-a086469.R1.H2.R1 of step oeis-a086469.R1.H2
-- Credit: @MBimrose

/-!
# Case split of `oeis-a086469.R1.H2` by the multiplicity of the largest prime factor

H2 asks that no `psigma`-perfect number `n` has at least three distinct prime factors, a smallest
prime factor of exponent at least two, and some prime factor of strictly larger exponent.

Let `P` be the largest prime factor of `n` and `m = n / P`.

* `H3`: the case `2 ≤ n.factorization P` (the largest prime occurs at least twice).
* The case `n.factorization P = 1` is reduced to a statement about the cofactor `m` alone. By
  `Murthy.adjoin_largest_prime` the signatures of the divisors of `P*m` split into those of `m`
  and the `P`-shifted full-support signatures of `m`, so perfection of `P*m` is *equivalent* to
  the equation `psigma m = P * (2*m - G m)` on the cofactor; `H1`/`H2` deny exactly this
  equation, split by the number of distinct prime factors of `m` (two, respectively three or more).

`H1` is the innermost case: a cofactor with two distinct prime factors, where the standard
triangular-geometric-sum argument is available (see the `omega = 2` part of the parent reduction).
-/

namespace OMA.R_oeis_a086469_R1_H2_R1

open Finset
open scoped Classical BigOperators
open OMA.S_oeis_a086469

theorem positive_psigma {m : ℕ} (hm : m ≠ 0) : 0 < psigma m := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hmem : primeSignature 1 ∈ m.divisors.image primeSignature :=
    Finset.mem_image_of_mem _ (Nat.one_mem_divisors.mpr hm)
  have hterm : 0 < (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) m (primeSignature 1) := by
    obtain ⟨hd, -⟩ := Murthy.rep_mem hmem
    exact Nat.pos_of_mem_divisors hd
  have hle := Finset.single_le_sum
    (f := (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) m)
    (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_lt_of_le hterm hle

-- Perfection of the one-copy largest-prime extension `P*m` is exactly the cofactor equation
-- `psigma m = P * (2*m - G m)`.
set_option maxHeartbeats 1200000 in
theorem qp_iff {m P : ℕ} (hm : m ≠ 0) (hP : P.Prime)
    (hl : ∀ p ∈ m.primeFactors, p < P) :
    (psigma m = P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
        (fun s => s.card = m.primeFactors.card)),
        sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}))) ↔
    psigma (P*m) = 2*(P*m) := by
  have hadj := Murthy.adjoin_largest_prime (q := P) (M := m) hm hP hl
  have h1 : psigma (P*m) = psigma m + P * (∑ s ∈ ((m.divisors.image primeSignature).filter
      (fun s => s.card = m.primeFactors.card)),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) := hadj.1
  have hpos := positive_psigma hm
  constructor
  · intro hq
    have h2m : (∑ s ∈ ((m.divisors.image primeSignature).filter
        (fun s => s.card = m.primeFactors.card)),
        sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) ≤ 2*m := by
      rcases Nat.eq_zero_or_pos (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
          (fun s => s.card = m.primeFactors.card)),
          sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s})) with h | h
      · rw [h, Nat.mul_zero] at hq; omega
      · omega
    calc psigma (P*m) = psigma m + P * (∑ s ∈ ((m.divisors.image primeSignature).filter
          (fun s => s.card = m.primeFactors.card)),
          sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) := h1
      _ = P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
            (fun s => s.card = m.primeFactors.card)),
            sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s})) + P * (∑ s ∈ ((m.divisors.image primeSignature).filter
            (fun s => s.card = m.primeFactors.card)),
            sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) := by rw [hq]
      _ = P * (2*m) := by
            rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left P h2m)]
      _ = 2*(P*m) := by ring
  · intro hperf
    have key : psigma m + P * (∑ s ∈ ((m.divisors.image primeSignature).filter
        (fun s => s.card = m.primeFactors.card)),
        sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) = P * (2*m) := by
      rw [h1] at hperf
      rw [show P*(2*m) = 2*(P*m) by ring]
      exact hperf
    calc psigma m = P * (2*m) - P * (∑ s ∈ ((m.divisors.image primeSignature).filter
          (fun s => s.card = m.primeFactors.card)),
          sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) := Nat.eq_sub_of_add_eq key
      _ = P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
            (fun s => s.card = m.primeFactors.card)),
            sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s})) :=
          (Nat.mul_sub_left_distrib P (2*m) (∑ s ∈ ((m.divisors.image primeSignature).filter
            (fun s => s.card = m.primeFactors.card)),
            sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s})).symm

/-- Open core: the cofactor equation for a cofactor with exactly two distinct prime factors. -/
def H1 : Prop :=
  ∀ (m P : ℕ), 1 < m → m.primeFactors.card = 2 → 2 ≤ m.factorization m.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ m ∧ m.factorization m.minFac < m.factorization r) →
    P.Prime → (∀ p ∈ m.primeFactors, p < P) →
    psigma m ≠ P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
      (fun s => s.card = m.primeFactors.card)),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}))

/-- Open core: the cofactor equation for a cofactor with at least three distinct prime factors. -/
def H2 : Prop :=
  ∀ (m P : ℕ), 1 < m → 3 ≤ m.primeFactors.card → 2 ≤ m.factorization m.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ m ∧ m.factorization m.minFac < m.factorization r) →
    P.Prime → (∀ p ∈ m.primeFactors, p < P) →
    psigma m ≠ P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
      (fun s => s.card = m.primeFactors.card)),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}))

/-- Open core: the case where the largest prime factor of `n` occurs at least twice. -/
def H3 : Prop :=
  ∀ (n P : ℕ), 1 < n → P ∈ n.primeFactors → (∀ p ∈ n.primeFactors, p ≤ P) →
    2 ≤ n.factorization P → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) → psigma n ≠ 2*n

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a086469_R1.H2 := by
  intro h1 h2 h3 n _ hn1 hk ha hmore
  have hne : n ≠ 0 := by omega
  have hnon : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let P := n.primeFactors.max' hnon
  have hPmem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hPmax : ∀ p ∈ n.primeFactors, p ≤ P := fun p hp => Finset.le_max' _ _ hp
  by_cases hmult : n.factorization P = 1
  · -- the largest prime factor occurs exactly once: peel it off, work on the cofactor
    obtain ⟨hPp, hPdvd, _⟩ := Nat.mem_primeFactors.mp hPmem
    intro hperf
    set m := n / P with hmdef
    have hPm : P * m = n := Nat.mul_div_cancel' hPdvd
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hPm
      omega
    have hPnm : P ∉ m.primeFactors := by
      intro hmem
      obtain ⟨-, hdm, -⟩ := Nat.mem_primeFactors.mp hmem
      have hsq : P^2 ∣ n := ⟨m / P, by rw [pow_two, mul_assoc, Nat.mul_div_cancel' hdm, hPm]⟩
      have := (hPp.pow_dvd_iff_le_factorization hne).mp hsq
      omega
    have hunion : n.primeFactors = insert P m.primeFactors := by
      rw [← hPm, Nat.primeFactors_mul hPp.ne_zero hm0, hPp.primeFactors,
        Finset.singleton_union]
    have hcard : m.primeFactors.card + 1 = n.primeFactors.card := by
      rw [hunion, Finset.card_insert_of_notMem hPnm]
    have hm1 : 1 < m := by
      refine Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, ?_⟩
      intro hm1'
      have : m.primeFactors.card = 0 := by rw [hm1']; simp
      omega
    have hminmem : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hne⟩
    have hex : ∃ q ∈ n.primeFactors, q ≠ P := by
      by_contra h
      push_neg at h
      have hsub : n.primeFactors ⊆ {P} := fun q hq => by simpa using h q hq
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hminP : n.minFac ≠ P := by
      obtain ⟨q, hq, hqP⟩ := hex
      obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
      have := Nat.minFac_le_of_dvd hqp.two_le hqd
      have hlt : q < P := lt_of_le_of_ne (hPmax q hq) hqP
      omega
    have hminm : n.minFac ∈ m.primeFactors := by
      rw [hunion] at hminmem
      rcases Finset.mem_insert.mp hminmem with h | h
      · exact absurd h hminP
      · exact h
    have hmin_eq : m.minFac = n.minFac := by
      have hmdvdn : m ∣ n := ⟨P, by rw [← hPm, Nat.mul_comm]⟩
      have h1' : m.minFac ≤ n.minFac :=
        Nat.minFac_le_of_dvd (n := m) (Nat.minFac_prime (by omega)).two_le
          (Nat.mem_primeFactors.mp hminm).2.1
      have h2' : n.minFac ≤ m.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          ((Nat.minFac_dvd m).trans hmdvdn)
      omega
    have hfact : ∀ q : ℕ, q ≠ P → n.factorization q = m.factorization q := by
      intro q hq
      have hf : n.factorization = (fun₀ | P => (1:ℕ)) + m.factorization := by
        rw [← hPm, Nat.factorization_mul hPp.ne_zero hm0, hPp.factorization]
      calc n.factorization q = (((fun₀ | P => (1:ℕ)) + m.factorization) q) := by rw [hf]
        _ = m.factorization q := by
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hq, zero_add]
    have ha' : 2 ≤ m.factorization m.minFac := by
      rw [hmin_eq, ← hfact n.minFac hminP]
      exact ha
    obtain ⟨r, hrp, hrdvd, hrlt⟩ := hmore
    have hrne : r ≠ P := by
      rintro rfl
      rw [hmult] at hrlt
      omega
    have hrmem : r ∈ m.primeFactors := by
      have hr : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrdvd, hne⟩
      rw [hunion] at hr
      rcases Finset.mem_insert.mp hr with h | h
      · exact absurd h hrne
      · exact h
    have hrdvd' : r ∣ m := (Nat.mem_primeFactors.mp hrmem).2.1
    have hrlt' : m.factorization m.minFac < m.factorization r := by
      rw [hmin_eq, ← hfact r hrne, ← hfact n.minFac hminP]
      exact hrlt
    have hperf' : psigma (P*m) = 2*(P*m) := by rw [hPm]; exact hperf
    have hl : ∀ p ∈ m.primeFactors, p < P := by
      intro p hp
      have hpn : p ∈ n.primeFactors := by
        rw [hunion]; exact Finset.mem_insert_of_mem hp
      exact lt_of_le_of_ne (hPmax p hpn) (fun h => hPnm (h ▸ hp))
    rcases lt_or_ge m.primeFactors.card 3 with hc | hc
    · refine absurd ?_ (h1 m P hm1 (by omega) ha' ⟨r, hrp, hrdvd', hrlt'⟩ hPp hl)
      exact (qp_iff hm0 hPp hl).mpr hperf'
    · refine absurd ?_ (h2 m P hm1 hc ha' ⟨r, hrp, hrdvd', hrlt'⟩ hPp hl)
      exact (qp_iff hm0 hPp hl).mpr hperf'
  · refine h3 n P hn1 hPmem hPmax ?_ hk ha hmore
    obtain ⟨hp, hdvd, -⟩ := Nat.mem_primeFactors.mp hPmem
    have hpos : 0 < n.factorization P := hp.factorization_pos_of_dvd hne hdvd
    omega

end OMA.R_oeis_a086469_R1_H2_R1

import OMAReductions.R_oeis_a356430_R1
import Mathlib

/- Step H1 of the reduction oeis-a356430.R1: A356430 is a permutation of the positive integers.

Write `b k` for the newest term at stage `k` and `D k` for its number of divisors; the next term
is the least unused positive number sharing a factor with `D k`.

1. The terms are distinct, so they tend to infinity (`b_large`).
2. If a prime `q` divides `D k` for arbitrarily large `k`, every multiple of `q` is a term
   (`lrs`): an unused multiple is a candidate at each of these stages, so the terms could not
   grow.
3. `D k` is even for arbitrarily large `k` (`even_freq`). Otherwise let `K` bound the finitely
   many terms with an even number of divisors and let `s` be the least prime factor of an odd
   `D k`. The next term is a multiple `s1 * c` of a prime `s1 >= s` and is at most `2 * s`
   (if `2 * s > K`, as `2 * s` has four divisors and is therefore unused), so `c <= 2`, and
   both `s1` and `2 * s1` have an even number of divisors. If `2 * s <= K` the next term is at
   most `s * t` for a fixed prime `t > K`, which is impossible for a late term.
4. So every even number is a term. For a prime `p` the terms `2 ^ (p * i - 1)` have `p * i`
   divisors, so `p` divides `D k` for arbitrarily large `k` (`prime_freq`), and every multiple
   of `p` is a term. -/

namespace OMA.P_oeis_a356430_R1_H1
open OMA.S_oeis_a356430

/-- The newest term at stage `k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

/-- The number of divisors of the newest term. -/
noncomputable def D (k : ℕ) : ℕ := (b k).divisors.card

/-- The candidates for the next term. -/
def S (k : ℕ) : Set ℕ := {m | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (D k)}

theorem le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons y l ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih x h
      simp only [List.sum_cons]
      omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem b_zero : b 0 = 2 := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

theorem b_succ_eq (k : ℕ) : b (k + 1) = sInf (S k) := rfl

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ ∃ j, j ≤ k ∧ b j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : x = 2 ∨ x = 1 := by simpa [terms] using h
      rcases h' with h | h
      · exact Or.inr ⟨0, le_refl 0, by rw [b_zero, h]⟩
      · exact Or.inl h
    · rintro (h | ⟨j, hj, h⟩)
      · simp [terms, h]
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [b_zero] at h
        simp [terms, ← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inr ⟨k + 1, le_refl _, by rw [b_succ, h]⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
        · have hj1 : j = k + 1 := by omega
          subst hj1
          exact Or.inl (by rw [← h, b_succ])

theorem two_le_card (x : ℕ) (hx : 2 ≤ x) : 2 ≤ x.divisors.card := by
  have h1 : (1 : ℕ) ∈ x.divisors := Nat.mem_divisors.mpr ⟨one_dvd x, by omega⟩
  have h2 : x ∈ x.divisors := Nat.mem_divisors.mpr ⟨dvd_refl x, by omega⟩
  have hsub : ({1, x} : Finset ℕ) ⊆ x.divisors := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h1
    · rw [Finset.mem_singleton.mp hy]; exact h2
  have hcard : ({1, x} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  calc 2 = ({1, x} : Finset ℕ).card := hcard.symm
    _ ≤ x.divisors.card := Finset.card_le_card hsub

theorem S_nonempty (k : ℕ) (hb : 2 ≤ b k) : (S k).Nonempty := by
  have hD : 2 ≤ D k := two_le_card (b k) hb
  refine ⟨D k * ((terms k).sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · intro hmem
    have h1 := le_sum _ _ hmem
    have h2 : 1 * ((terms k).sum + 1) ≤ D k * ((terms k).sum + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega

theorem b_succ_mem (k : ℕ) (hb : 2 ≤ b k) : b (k + 1) ∈ S k := by
  rw [b_succ_eq]
  exact Nat.sInf_mem (S_nonempty k hb)

theorem b_succ_le (k m : ℕ) (hm : m ∈ S k) : b (k + 1) ≤ m := by
  rw [b_succ_eq]
  exact Nat.sInf_le hm

theorem two_le_b : ∀ k, 2 ≤ b k := by
  intro k
  induction k with
  | zero => rw [b_zero]
  | succ k ih =>
    have h := b_succ_mem k ih
    have h1 : b (k + 1) ≠ 1 := by
      intro h1
      exact h.2.1 ((mem_terms k _).mpr (Or.inl h1))
    have h0 := h.1
    omega

theorem b_ne (j k : ℕ) (h : j < k) : b j ≠ b k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro heq
  have hm := b_succ_mem i (two_le_b i)
  exact hm.2.1 ((mem_terms i _).mpr (Or.inr ⟨j, by omega, heq⟩))

theorem b_inj : Function.Injective b := by
  intro j k h
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h (b_ne j k hlt)
  · exact heq
  · exact absurd h.symm (b_ne k j hgt)

theorem b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := by
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  have := hN hmem
  omega

theorem early_bound (N : ℕ) : ∃ K, ∀ j, j < N → b j ≤ K :=
  ⟨(Finset.range N).sup b, fun j hj => Finset.le_sup (f := b) (Finset.mem_range.mpr hj)⟩

theorem not_mem_terms_of (m : ℕ) (hm1 : m ≠ 1) (h : ∀ j, b j ≠ m) (k : ℕ) : m ∉ terms k := by
  intro hmem
  rcases (mem_terms k m).mp hmem with h1 | ⟨j, _, hj⟩
  · exact hm1 h1
  · exact h j hj

/-- A number with a factor in common with `D k` that never occurs bounds the next term. -/
theorem cand (k q w : ℕ) (hq : q.Prime) (hqD : q ∣ D k) (hw : 0 < w) (hqw : q ∣ w)
    (hnt : ∀ j, b j ≠ w) : b (k + 1) ≤ w := by
  apply b_succ_le
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqw)
  refine ⟨hw, not_mem_terms_of w hw1 hnt k, ?_⟩
  have hdvd : q ∣ Nat.gcd w (D k) := Nat.dvd_gcd hqw hqD
  have hpos : 0 < Nat.gcd w (D k) := Nat.gcd_pos_of_pos_left _ hw
  have h1 := Nat.le_of_dvd hpos hdvd
  have h2 := hq.two_le
  omega

theorem lrs (q : ℕ) (hq : q.Prime) (hfreq : ∀ N, ∃ k, N ≤ k ∧ q ∣ D k) (m : ℕ) (hm : 0 < m)
    (hqm : q ∣ m) : ∃ j, b j = m := by
  by_contra hno
  push_neg at hno
  obtain ⟨N, hN⟩ := b_large m
  obtain ⟨k, hk, hqD⟩ := hfreq N
  have h1 := cand k q m hq hqD hm hqm hno
  have h2 := hN (k + 1) (by omega)
  omega

theorem card_prime_mul (t u : ℕ) (ht : t.Prime) (hu : ¬ t ∣ u) :
    (t * u).divisors.card = 2 * u.divisors.card := by
  have hcop : Nat.Coprime t u := (Nat.Prime.coprime_iff_not_dvd ht).mpr hu
  rw [hcop.card_divisors_mul, ht.divisors, Finset.card_pair ht.one_lt.ne]

theorem card_prime (t : ℕ) (ht : t.Prime) : t.divisors.card = 2 := by
  rw [ht.divisors, Finset.card_pair ht.one_lt.ne]

theorem even_freq : ∀ N, ∃ k, N ≤ k ∧ 2 ∣ D k := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ := hcon
  obtain ⟨K, hK⟩ := early_bound N
  have never : ∀ x, K < x → 2 ∣ x.divisors.card → ∀ j, b j ≠ x := by
    intro x hx hd j hj
    rcases Nat.lt_or_ge j N with hlt | hge
    · have := hK j hlt
      omega
    · apply hN j hge
      show 2 ∣ (b j).divisors.card
      rw [hj]
      exact hd
  obtain ⟨t, htK, ht⟩ := Nat.exists_infinite_primes (K + 1)
  obtain ⟨N', hN'⟩ := b_large (K * t)
  obtain ⟨k, hkN, hkN'⟩ : ∃ k, N ≤ k ∧ N' ≤ k := ⟨max N N', le_max_left _ _, le_max_right _ _⟩
  have hodd : ¬ 2 ∣ D k := hN k hkN
  have hD2 : 2 ≤ D k := two_le_card (b k) (two_le_b k)
  obtain ⟨s, hs⟩ : ∃ s, s = (D k).minFac := ⟨_, rfl⟩
  have hsp : s.Prime := by
    rw [hs]
    exact Nat.minFac_prime (by omega)
  have hsD : s ∣ D k := by
    rw [hs]
    exact Nat.minFac_dvd _
  have hs2 : s ≠ 2 := by
    intro h
    rw [h] at hsD
    exact hodd hsD
  have hs3 : 3 ≤ s := by
    have := hsp.two_le
    omega
  have hmem := b_succ_mem k (two_le_b k)
  have hbig := hN' (k + 1) (by omega)
  rcases Nat.lt_or_ge K (2 * s) with hcase | hcase
  · have h2s : ¬ 2 ∣ s := by
      intro h
      exact hs2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hsp).mp h).symm
    have hd : (2 * s).divisors.card = 2 * s.divisors.card :=
      card_prime_mul 2 s Nat.prime_two h2s
    have hle : b (k + 1) ≤ 2 * s :=
      cand k s (2 * s) hsp hsD (by omega) (Dvd.intro_left 2 rfl)
        (never (2 * s) hcase (by rw [hd]; exact Dvd.intro _ rfl))
    have hg : 1 < Nat.gcd (b (k + 1)) (D k) := hmem.2.2
    obtain ⟨s1, hs1p, hs1⟩ :=
      Nat.exists_prime_and_dvd (by omega : Nat.gcd (b (k + 1)) (D k) ≠ 1)
    have hs1b : s1 ∣ b (k + 1) := dvd_trans hs1 (Nat.gcd_dvd_left _ _)
    have hs1D : s1 ∣ D k := dvd_trans hs1 (Nat.gcd_dvd_right _ _)
    have hss1 : s ≤ s1 := by
      rw [hs]
      exact Nat.minFac_le_of_dvd hs1p.two_le hs1D
    have hs1_2 : ¬ 2 ∣ s1 := by
      intro h
      have h2 : 2 = s1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs1p).mp h
      rw [← h2] at hs1D
      exact hodd hs1D
    obtain ⟨c, hc⟩ := hs1b
    have hbpos : 0 < b (k + 1) := hmem.1
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc
        omega
      · exact h
    have hc2 : c ≤ 2 := by
      by_contra h
      have h3 : s1 * 3 ≤ s1 * c := Nat.mul_le_mul_left s1 (by omega)
      omega
    have hodd' : ¬ 2 ∣ D (k + 1) := hN (k + 1) (by omega)
    have hc12 : c = 1 ∨ c = 2 := by omega
    rcases hc12 with rfl | rfl
    · apply hodd'
      show 2 ∣ (b (k + 1)).divisors.card
      rw [hc, mul_one, card_prime s1 hs1p]
    · apply hodd'
      show 2 ∣ (b (k + 1)).divisors.card
      rw [hc, mul_comm, card_prime_mul 2 s1 Nat.prime_two hs1_2]
      exact Dvd.intro _ rfl
  · have hts : ¬ s ∣ t := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hsp ht).mp h
      omega
    have hd : (s * t).divisors.card = 2 * t.divisors.card := card_prime_mul s t hsp hts
    have h1 : 1 * t ≤ s * t := Nat.mul_le_mul_right t (by omega)
    have hKlt : K < s * t := by omega
    have hle : b (k + 1) ≤ s * t :=
      cand k s (s * t) hsp hsD (by omega) (Dvd.intro _ rfl)
        (never (s * t) hKlt (by rw [hd]; exact Dvd.intro _ rfl))
    have h2 : s * t ≤ K * t := Nat.mul_le_mul_right t (by omega)
    omega

theorem card_two_pow (e : ℕ) : (2 ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]

theorem prime_freq (p : ℕ) (hp : p.Prime) : ∀ N, ∃ k, N ≤ k ∧ p ∣ D k := by
  intro N
  obtain ⟨K, hK⟩ := early_bound N
  have hp2 := hp.two_le
  obtain ⟨e, he⟩ : ∃ e, e + 1 = p * (K + 1) :=
    ⟨p * (K + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))⟩
  have h1 : 2 * (K + 1) ≤ p * (K + 1) := Nat.mul_le_mul_right _ hp2
  have heK : K < e := by omega
  have hbig : K < 2 ^ e := lt_trans heK Nat.lt_two_pow_self
  obtain ⟨k, hk⟩ := lrs 2 Nat.prime_two even_freq (2 ^ e) (by positivity)
    (dvd_pow_self 2 (by omega))
  refine ⟨k, ?_, ?_⟩
  · by_contra hlt
    have := hK k (by omega)
    omega
  · show p ∣ (b k).divisors.card
    rw [hk, card_two_pow, he]
    exact Dvd.intro _ rfl

theorem all_terms (m : ℕ) (hm : 2 ≤ m) : ∃ j, b j = m := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  exact lrs m.minFac hp (prime_freq m.minFac hp) m (by omega) (Nat.minFac_dvd m)

theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

theorem rev_getD (k : ℕ) : ∀ n, k ≤ n → ∀ i, i < k + 2 →
    (terms n).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hn ih =>
    intro i hi
    rw [terms_succ, List.reverse_cons,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]
    exact ih i hi

theorem rev_last (l : List ℕ) (x : ℕ) : (x :: l).reverse.getD l.length 0 = x := by
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [List.length_reverse])]
  simp

theorem a_one : a 1 = 1 := by
  have h := rev_getD 0 1 (by omega) 0 (by omega)
  have ha : a 1 = (terms 1).reverse.getD 0 0 := rfl
  rw [ha, h]
  rfl

theorem a_add_two (k : ℕ) : a (k + 2) = b k := by
  have h := rev_getD k (k + 2) (by omega) (k + 1) (by omega)
  have ha : a (k + 2) = (terms (k + 2)).reverse.getD (k + 1) 0 := rfl
  rw [ha, h]
  cases k with
  | zero => rfl
  | succ j =>
    have h2 := rev_last (terms j) (next (terms j))
    rw [length_terms] at h2
    rw [terms_succ, h2, b_succ]

theorem perm : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      rw [h1, a_one]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [a_add_two]
      have := two_le_b k
      omega
  · intro n hn n' hn' heq
    simp only [Set.mem_setOf_eq] at hn hn'
    rcases Nat.lt_or_ge n 2 with h | h <;> rcases Nat.lt_or_ge n' 2 with h' | h'
    · omega
    · have h1 : n = 1 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n' = k + 2 := ⟨n' - 2, by omega⟩
      rw [h1, a_one, a_add_two] at heq
      have := two_le_b k
      omega
    · have h1 : n' = 1 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [h1, a_one, a_add_two] at heq
      have := two_le_b k
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 2 := ⟨n' - 2, by omega⟩
      rw [a_add_two, a_add_two] at heq
      have := b_inj heq
      omega
  · intro m hm
    simp only [Set.mem_setOf_eq] at hm
    rcases Nat.lt_or_ge m 2 with h | h
    · refine ⟨1, by simp, ?_⟩
      rw [a_one]
      omega
    · obtain ⟨j, hj⟩ := all_terms m h
      exact ⟨j + 2, by simp, by rw [a_add_two, hj]⟩

end OMA.P_oeis_a356430_R1_H1

theorem OMA.solution : OMA.R_oeis_a356430_R1.H1 := OMA.P_oeis_a356430_R1_H1.perm

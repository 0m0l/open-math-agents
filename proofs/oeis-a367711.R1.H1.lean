import OMAReductions.R_oeis_a367711_R1
import Mathlib

/- Step H1 of the reduction oeis-a367711.R1: A367711 is a permutation of the integers greater
than `1`.

Write `b k` for the newest term at stage `k` and `F k` for the sum of its prime factors counted
with multiplicity; the next term is the least unused positive number sharing a factor with `F k`.

1. The terms are distinct, so they tend to infinity (`b_large`).
2. If a prime `q` divides `F k` for arbitrarily large `k`, every multiple of `q` is a term
   (`lrs`): an unused multiple is a candidate at each of these stages.
3. `F k` is even for arbitrarily large `k` (`even_freq`). Suppose not; let `K` bound the
   finitely many terms whose sum of prime factors is even. For a late stage let `s` be the least
   prime factor of the odd number `F k`. The number `3 * s` has an even sum of prime factors, so
   it is unused and bounds the next term, which is therefore `s1`, `2 * s1` or `3 * s1` for a
   prime `s1 >= s` dividing `F k`; the last one is excluded (`shape`). So every late term is `q`
   or `2 * q` for an odd prime `q`; after `q` the prime stays the same, and after `2 * q` the new
   prime divides `q + 2`. Three numbers `q - 2`, `q`, `q + 2` are not all prime for `q > 5`, so
   the prime can never exceed a fixed bound by more than `2`, and the terms would be bounded.
4. So every even number is a term. For a prime `p` the terms `2 ^ (p * i)` have sum of prime
   factors `2 * p * i`, so `p` divides `F k` for arbitrarily large `k` and every multiple of `p`
   is a term. -/

namespace OMA.P_oeis_a367711_R1_H1
open OMA.S_oeis_a367711

/-- The newest term at stage `k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

/-- The sum of the prime factors of the newest term. -/
noncomputable def F (k : ℕ) : ℕ := sopfr (b k)

/-- The candidates for the next term. -/
def S (k : ℕ) : Set ℕ := {m | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (F k)}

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

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ j, j ≤ k ∧ b j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : x = 2 := by simpa [terms] using h
      exact ⟨0, le_refl 0, by rw [b_zero, h']⟩
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [b_zero] at h
      simp [terms, ← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨k + 1, le_refl _, by rw [b_succ, h]⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact Or.inr ⟨j, by omega, h⟩
      · have hj1 : j = k + 1 := by omega
        subst hj1
        exact Or.inl (by rw [← h, b_succ])

theorem sopfr_prime (q : ℕ) (hq : q.Prime) : sopfr q = q := by
  unfold sopfr
  rw [Nat.primeFactorsList_prime hq]
  simp

theorem sopfr_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : sopfr (x * y) = sopfr x + sopfr y := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul hx hy).sum_eq, List.sum_append]

theorem sopfr_two_pow (e : ℕ) : sopfr (2 ^ e) = e * 2 := by
  unfold sopfr
  rw [Nat.Prime.primeFactorsList_pow Nat.prime_two, List.sum_replicate, smul_eq_mul]

theorem two_le_sopfr (x : ℕ) (hx : 2 ≤ x) : 2 ≤ sopfr x := by
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hmem : x.minFac ∈ x.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, Nat.minFac_dvd x⟩
  have h1 := le_sum _ _ hmem
  have h2 := hp.two_le
  unfold sopfr
  omega

theorem S_nonempty (k : ℕ) (hb : 2 ≤ b k) : (S k).Nonempty := by
  have hD : 2 ≤ F k := two_le_sopfr (b k) hb
  refine ⟨F k * ((terms k).sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · intro hmem
    have h1 := le_sum _ _ hmem
    have h2 : 1 * ((terms k).sum + 1) ≤ F k * ((terms k).sum + 1) :=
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
      have h2 := h.2.2
      rw [h1, Nat.gcd_one_left] at h2
      omega
    have h0 := h.1
    omega

theorem b_ne (j k : ℕ) (h : j < k) : b j ≠ b k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro heq
  have hm := b_succ_mem i (two_le_b i)
  exact hm.2.1 ((mem_terms i _).mpr ⟨j, by omega, heq⟩)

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

theorem not_mem_terms_of (m : ℕ) (h : ∀ j, b j ≠ m) (k : ℕ) : m ∉ terms k := by
  intro hmem
  obtain ⟨j, _, hj⟩ := (mem_terms k m).mp hmem
  exact h j hj

/-- A number with a factor in common with `F k` that never occurs bounds the next term. -/
theorem cand (k q w : ℕ) (hq : q.Prime) (hqD : q ∣ F k) (hw : 0 < w) (hqw : q ∣ w)
    (hnt : ∀ j, b j ≠ w) : b (k + 1) ≤ w := by
  apply b_succ_le
  refine ⟨hw, not_mem_terms_of w hnt k, ?_⟩
  have hdvd : q ∣ Nat.gcd w (F k) := Nat.dvd_gcd hqw hqD
  have hpos : 0 < Nat.gcd w (F k) := Nat.gcd_pos_of_pos_left _ hw
  have h1 := Nat.le_of_dvd hpos hdvd
  have h2 := hq.two_le
  omega

theorem lrs (q : ℕ) (hq : q.Prime) (hfreq : ∀ N, ∃ k, N ≤ k ∧ q ∣ F k) (m : ℕ) (hm : 0 < m)
    (hqm : q ∣ m) : ∃ j, b j = m := by
  by_contra hno
  push_neg at hno
  obtain ⟨N, hN⟩ := b_large m
  obtain ⟨k, hk, hqD⟩ := hfreq N
  have h1 := cand k q m hq hqD hm hqm hno
  have h2 := hN (k + 1) (by omega)
  omega

theorem prime_odd (q : ℕ) (hq : q.Prime) (h : q ≠ 2) : q % 2 = 1 := by
  rcases hq.eq_two_or_odd with h2 | h2
  · exact absurd h2 h
  · exact h2

theorem sopfr_prime_mul (x y : ℕ) (hx : x.Prime) (hy : y.Prime) : sopfr (x * y) = x + y := by
  rw [sopfr_mul x y hx.ne_zero hy.ne_zero, sopfr_prime x hx, sopfr_prime y hy]

/-- If `F k` is odd from the stage `N` on, every late term is `q` or `2 * q` for an odd prime
`q` dividing `F` of the stage before. -/
theorem shape (N : ℕ) (hN : ∀ k, N ≤ k → ¬ 2 ∣ F k) :
    ∃ M, N ≤ M ∧ ∀ k, M ≤ k → ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ F k ∧
      (b (k + 1) = q ∨ b (k + 1) = 2 * q) := by
  obtain ⟨K, hK⟩ := early_bound N
  have never : ∀ x, K < x → 2 ∣ sopfr x → ∀ j, b j ≠ x := by
    intro x hx hd j hj
    rcases Nat.lt_or_ge j N with hlt | hge
    · have := hK j hlt
      omega
    · apply hN j hge
      show 2 ∣ sopfr (b j)
      rw [hj]
      exact hd
  obtain ⟨t, htK, ht⟩ := Nat.exists_infinite_primes (K + 3)
  have htodd : t % 2 = 1 := prime_odd t ht (by omega)
  obtain ⟨N', hN'⟩ := b_large (K * t)
  refine ⟨max N N', le_max_left _ _, ?_⟩
  intro k hk
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hkN' : N' ≤ k := le_trans (le_max_right _ _) hk
  have hodd : ¬ 2 ∣ F k := hN k hkN
  have hF2 : 2 ≤ F k := two_le_sopfr (b k) (two_le_b k)
  obtain ⟨s, hs⟩ : ∃ s, s = (F k).minFac := ⟨_, rfl⟩
  have hsp : s.Prime := by
    rw [hs]
    exact Nat.minFac_prime (by omega)
  have hsD : s ∣ F k := by
    rw [hs]
    exact Nat.minFac_dvd _
  have hs2 : s ≠ 2 := by
    intro h
    rw [h] at hsD
    exact hodd hsD
  have hsodd : s % 2 = 1 := prime_odd s hsp hs2
  have hmem := b_succ_mem k (two_le_b k)
  have hbig := hN' (k + 1) (by omega)
  rcases Nat.lt_or_ge K (3 * s) with hcase | hcase
  · have hsum : sopfr (3 * s) = 3 + s := sopfr_prime_mul 3 s Nat.prime_three hsp
    have hle : b (k + 1) ≤ 3 * s :=
      cand k s (3 * s) hsp hsD (by omega) (Dvd.intro_left 3 rfl)
        (never (3 * s) hcase (by rw [hsum]; omega))
    obtain ⟨s1, hs1p, hs1⟩ :=
      Nat.exists_prime_and_dvd (by have := hmem.2.2; omega : Nat.gcd (b (k + 1)) (F k) ≠ 1)
    have hs1b : s1 ∣ b (k + 1) := dvd_trans hs1 (Nat.gcd_dvd_left _ _)
    have hs1D : s1 ∣ F k := dvd_trans hs1 (Nat.gcd_dvd_right _ _)
    have hss1 : s ≤ s1 := by
      rw [hs]
      exact Nat.minFac_le_of_dvd hs1p.two_le hs1D
    have hs1_2 : s1 ≠ 2 := by
      intro h
      rw [h] at hs1D
      exact hodd hs1D
    have hs1odd : s1 % 2 = 1 := prime_odd s1 hs1p hs1_2
    obtain ⟨c, hc⟩ := hs1b
    have hbpos : 0 < b (k + 1) := hmem.1
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc
        omega
      · exact h
    have hc3 : c ≤ 3 := by
      by_contra h
      have h3 : s1 * 4 ≤ s1 * c := Nat.mul_le_mul_left s1 (by omega)
      omega
    have hc123 : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc123 with rfl | rfl | rfl
    · exact ⟨s1, hs1p, hs1_2, hs1D, Or.inl (by rw [hc, mul_one])⟩
    · exact ⟨s1, hs1p, hs1_2, hs1D, Or.inr (by rw [hc, mul_comm])⟩
    · exfalso
      apply hN (k + 1) (by omega)
      show 2 ∣ sopfr (b (k + 1))
      rw [hc, sopfr_prime_mul s1 3 hs1p Nat.prime_three]
      omega
  · exfalso
    have hsum : sopfr (s * t) = s + t := sopfr_prime_mul s t hsp ht
    have h1 : 1 * t ≤ s * t := Nat.mul_le_mul_right t (by have := hsp.two_le; omega)
    have hle : b (k + 1) ≤ s * t :=
      cand k s (s * t) hsp hsD (by omega) (Dvd.intro _ rfl)
        (never (s * t) (by omega) (by rw [hsum]; omega))
    have h2 : s * t ≤ K * t := Nat.mul_le_mul_right t (by omega)
    omega

/-- The three numbers `q - 2`, `q`, `q + 2` are not all prime when `q > 5`. -/
theorem no_triple (q : ℕ) (hq : q.Prime) (h1 : (q - 2).Prime) (h2 : (q + 2).Prime) (h7 : 7 ≤ q) :
    False := by
  have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  · have hd : 3 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega
  · have hd : 3 ∣ q - 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega

theorem even_freq : ∀ N, ∃ k, N ≤ k ∧ 2 ∣ F k := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ := hcon
  obtain ⟨M, hNM, hM⟩ := shape N hN
  -- the prime attached to the term at the stage `M + 1`
  obtain ⟨q0, hq0p, hq0_2, _, hq0b⟩ := hM M (le_refl M)
  obtain ⟨C, hC⟩ : ∃ C, C = max q0 7 := ⟨_, rfl⟩
  have hCq0 : q0 ≤ C := by
    rw [hC]
    exact le_max_left _ _
  have hC7 : 7 ≤ C := by
    rw [hC]
    exact le_max_right _ _
  have inv : ∀ k, M + 1 ≤ k → ∃ q, q.Prime ∧ q ≠ 2 ∧ (b k = q ∨ b k = 2 * q) ∧
      (q ≤ C ∨ (q ≤ C + 2 ∧ (q - 2).Prime)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨q0, hq0p, hq0_2, hq0b, Or.inl hCq0⟩
    | succ k hk ih =>
      obtain ⟨q, hqp, hq2, hbq, hI⟩ := ih
      obtain ⟨q', hq'p, hq'2, hq'F, hq'b⟩ := hM k (by omega)
      have hstep : q' = q ∨ q' ∣ q + 2 := by
        rcases hbq with hb | hb
        · left
          have hF : F k = q := by
            show sopfr (b k) = q
            rw [hb, sopfr_prime q hqp]
          rw [hF] at hq'F
          exact (Nat.prime_dvd_prime_iff_eq hq'p hqp).mp hq'F
        · right
          have hF : F k = 2 + q := by
            show sopfr (b k) = 2 + q
            rw [hb, sopfr_prime_mul 2 q Nat.prime_two hqp]
          rw [hF, Nat.add_comm] at hq'F
          exact hq'F
      refine ⟨q', hq'p, hq'2, hq'b, ?_⟩
      rcases hstep with h | h
      · rw [h]
        exact hI
      · rcases eq_or_ne q' (q + 2) with heq | hne
        · rcases Nat.lt_or_ge C q with hlt | hge
          · exfalso
            rcases hI with hI | ⟨_, hI⟩
            · omega
            · exact no_triple q hqp hI (by rw [← heq]; exact hq'p) (by omega)
          · right
            refine ⟨by omega, ?_⟩
            have h2 : q' - 2 = q := by omega
            rw [h2]
            exact hqp
        · left
          obtain ⟨e, he⟩ := h
          have he2 : 2 ≤ e := by
            rcases Nat.lt_or_ge e 2 with hlt | hge
            · exfalso
              have he01 : e = 0 ∨ e = 1 := by omega
              rcases he01 with rfl | rfl
              · omega
              · omega
            · exact hge
          have h3 : q' * 2 ≤ q' * e := Nat.mul_le_mul_left q' he2
          have hqle : q ≤ C + 2 := by
            rcases hI with hI | ⟨hI, _⟩
            · omega
            · exact hI
          omega
  obtain ⟨N3, hN3⟩ := b_large (2 * (C + 2))
  obtain ⟨k, hk1, hk2⟩ : ∃ k, M + 1 ≤ k ∧ N3 ≤ k := ⟨max (M + 1) N3, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨q, _, _, hbq, hI⟩ := inv k hk1
  have hbig := hN3 k hk2
  have hqle : q ≤ C + 2 := by
    rcases hI with hI | ⟨hI, _⟩
    · omega
    · exact hI
  rcases hbq with hb | hb
  · omega
  · omega

theorem prime_freq (p : ℕ) (hp : p.Prime) : ∀ N, ∃ k, N ≤ k ∧ p ∣ F k := by
  intro N
  obtain ⟨K, hK⟩ := early_bound N
  have hp2 := hp.two_le
  have h1 : 1 * (K + 1) ≤ p * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : p * (K + 1) < 2 ^ (p * (K + 1)) := Nat.lt_two_pow_self
  obtain ⟨k, hk⟩ := lrs 2 Nat.prime_two even_freq (2 ^ (p * (K + 1))) (by positivity)
    (dvd_pow_self 2 (by omega))
  refine ⟨k, ?_, ?_⟩
  · by_contra hlt
    have := hK k (by omega)
    omega
  · show p ∣ sopfr (b k)
    rw [hk, sopfr_two_pow, mul_assoc]
    exact Dvd.intro _ rfl

theorem all_terms (m : ℕ) (hm : 2 ≤ m) : ∃ j, b j = m := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  exact lrs m.minFac hp (prime_freq m.minFac hp) m (by omega) (Nat.minFac_dvd m)

theorem length_terms (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

theorem rev_getD (k : ℕ) : ∀ n, k ≤ n → ∀ i, i < k + 1 →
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

theorem a_succ (k : ℕ) : a (k + 1) = b k := by
  have h := rev_getD k (k + 1) (by omega) k (by omega)
  have ha : a (k + 1) = (terms (k + 1)).reverse.getD k 0 := by
    unfold a
    rw [if_neg (by omega)]
    rfl
  rw [ha, h]
  cases k with
  | zero => rfl
  | succ j =>
    have h2 := rev_last (terms j) (next (terms j))
    rw [length_terms] at h2
    rw [terms_succ, h2, b_succ]

theorem perm : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show 2 ≤ a (k + 1)
    rw [a_succ]
    exact two_le_b k
  · intro n hn n' hn' heq
    have h1 : 1 ≤ n := hn
    have h2 : 1 ≤ n' := hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 1 := ⟨n' - 1, by omega⟩
    rw [a_succ, a_succ] at heq
    have := b_inj heq
    omega
  · intro m hm
    have hm' : 2 ≤ m := hm
    obtain ⟨j, hj⟩ := all_terms m hm'
    exact ⟨j + 1, by show 1 ≤ j + 1; omega, by rw [a_succ, hj]⟩

end OMA.P_oeis_a367711_R1_H1

theorem OMA.solution : OMA.R_oeis_a367711_R1.H1 := OMA.P_oeis_a367711_R1_H1.perm

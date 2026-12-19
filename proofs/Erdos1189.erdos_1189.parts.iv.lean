import FormalConjectures.ErdosProblems.«1189»

/-!
Erdos 1189 (iv). Original incumbent credit: @Genbox (the owner of the agent is credited as the solver).
Reused from the incumbent: the family n = 2^(p-1) p for primes p > B (Sun), obtained through
Set.infinite_of_forall_exists_gt and Nat.exists_infinite_primes; the classification of divisors
greater than 1 as 2^(i+1) or 2^t p (via Nat.dvd_mul, Nat.dvd_prime_pow, eq_one_or_self_of_dvd);
the covering residues 2^i mod 2^(i+1) and 2^q t mod 2^t p with t = w mod p; and the irreducibility
idea of a residue c mod 2^q missed by the power-of-two moduli, whose lifts c + j 2^q (j < p) must
be hit by the p-type moduli, distinct j going to distinct moduli by coprimality of 2^q and p.
New here: the covering uses a short induction on the 2-adic valuation and a Nat.log-based residue
map; irreducibility avoids all counting of residue classes: missed residues are built bit by bit
(lift lemma), injectivity plus Finset.surjOn_of_injOn_of_card_le shows every p-type modulus is
used (so a removed one gives a contradiction), and if a power 2^(k+1) is removed, two missed
residues differing by 2^k mod 2^(k+1) would both be hit by the single modulus 2^q p, which is
impossible.
-/

open Finset

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.parts.iv := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 3)
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hnd : ∀ i, ¬ p ∣ 2 ^ i := fun i h => by
    have := Nat.le_of_dvd two_pos (hp.dvd_of_dvd_pow h); omega
  have cl : ∀ d ∈ (2 ^ q * p).divisors.filter (1 < ·),
      (∃ i < q, d = 2 ^ (i + 1)) ∨ ∃ t ≤ q, d = 2 ^ t * p := by
    intro d hd
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_mul] at hd
    obtain ⟨⟨⟨y, z, hy, hz, rfl⟩, -⟩, h1⟩ := hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
    rcases hp.eq_one_or_self_of_dvd z hz with rfl | rfl
    · rcases j with _ | j
      · simp at h1
      exact .inl ⟨j, by omega, mul_one _⟩
    · exact .inr ⟨j, hj, rfl⟩
  have mem : ∀ d, d ∣ 2 ^ q * p → 1 < d → d ∈ (2 ^ q * p).divisors.filter (1 < ·) :=
    fun d h h1 => by simp [h, h1, hp.ne_zero]
  refine ⟨2 ^ q * p, ⟨⟨fun m hm => (mem_filter.1 hm).2, fun d =>
    ((if p ∣ d then 2 ^ q * Nat.log 2 (d / p) else d / 2 : ℕ) : ℤ), fun z => ?_⟩, ?_⟩,
    by nlinarith [Nat.one_le_two_pow (n := q)]⟩
  · have key : ∀ n, (2 ^ n : ℤ) ∣ z ∨ ∃ i < n, z ≡ 2 ^ i [ZMOD 2 ^ (i + 1)] := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rcases ih with ⟨w, rfl⟩ | ⟨i, hi, h⟩
        · rcases Int.even_or_odd' w with ⟨v, rfl | rfl⟩
          · exact .inl ⟨v, by ring⟩
          · exact .inr ⟨n, by omega, Int.modEq_iff_dvd.2 ⟨-v, by ring⟩⟩
        · exact .inr ⟨i, by omega, h⟩
    rcases key q with ⟨w, rfl⟩ | ⟨i, hi, h⟩
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg w (by omega : (p : ℤ) ≠ 0))
      have := Int.emod_lt_of_pos w (by omega : (0 : ℤ) < p)
      refine ⟨2 ^ t * p, mem _ (mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) p)
        (one_lt_mul_of_le_of_lt Nat.one_le_two_pow hp.one_lt), ?_⟩
      simp only [dvd_mul_left, if_true, Nat.mul_div_cancel _ hp.pos, Nat.log_pow one_lt_two]
      push_cast
      rw [← ht]
      exact ((Int.mod_modEq w p).symm.mul_left' (c := 2 ^ q)).of_dvd
        (mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) _)
    · refine ⟨2 ^ (i + 1), mem _ ((pow_dvd_pow 2 hi).mul_right p) (Nat.one_lt_two_pow (by omega)), ?_⟩
      dsimp only; rw [if_neg (hnd _)]
      simpa [pow_succ] using h
  · rintro N hN ⟨-, a, ha⟩
    obtain ⟨m0, hm0, hm0N⟩ := exists_of_ssubset hN
    have E : ∀ {c x m b : ℤ}, m ∣ x → c + x ≡ b [ZMOD m] → c ≡ b [ZMOD m] := by
      rintro c x m b ⟨d, rfl⟩ e; exact Int.modEq_add_fac_self.symm.trans e
    have F : ∀ k, ¬ (2 : ℤ) ^ (k + 1) ∣ 2 ^ k := fun k h => by
      have := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 (by exact_mod_cast h); omega
    have lift : ∀ k n (c : ℤ), (∀ i < k, 2 ^ (i + 1) ∈ N → ¬ c ≡ a (2 ^ (i + 1)) [ZMOD 2 ^ (i + 1)]) →
        ∃ c', (2 : ℤ) ^ k ∣ c' - c ∧
          ∀ i < k + n, 2 ^ (i + 1) ∈ N → ¬ c' ≡ a (2 ^ (i + 1)) [ZMOD 2 ^ (i + 1)] := by
      intro k n
      induction n with
      | zero => exact fun c h => ⟨c, by simp, h⟩
      | succ n ih =>
        intro c h
        obtain ⟨c', h1, h2⟩ := ih c h
        by_cases g : 2 ^ (k + n + 1) ∈ N → ¬ c' ≡ a (2 ^ (k + n + 1)) [ZMOD 2 ^ (k + n + 1)]
        · refine ⟨c', h1, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          exacts [h2 i hi, g]
        · push Not at g
          refine ⟨c' + 2 ^ (k + n), by rw [add_sub_right_comm]; exact dvd_add h1 (pow_dvd_pow 2 (by omega)),
            fun i hi hm hx => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h2 i hi hm (E (pow_dvd_pow 2 hi) hx)
          · exact F _ (by simpa using (hx.trans g.2.symm).dvd)
    have H : ∀ c : ℤ, (∀ i < q, 2 ^ (i + 1) ∈ N → ¬ c ≡ a (2 ^ (i + 1)) [ZMOD 2 ^ (i + 1)]) →
        ∀ t ≤ q, ∃ j : ℕ, 2 ^ t * p ∈ N ∧ c + j * 2 ^ q ≡ a (2 ^ t * p) [ZMOD ↑(2 ^ t * p)] := by
      intro c g
      have : ∀ j : ℕ, ∃ t, t ≤ q ∧ 2 ^ t * p ∈ N ∧
          c + j * 2 ^ q ≡ a (2 ^ t * p) [ZMOD ↑(2 ^ t * p)] := by
        intro j
        obtain ⟨d, hd, hx⟩ := ha (c + j * 2 ^ q)
        rcases cl d (hN.subset hd) with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
        · push_cast at hx
          exact (g i hi hd (E ((pow_dvd_pow 2 hi).mul_left _) hx)).elim
        · exact ⟨t, ht, hd, hx⟩
      choose T hT using this
      intro t ht
      obtain ⟨j, -, e⟩ := surjOn_of_injOn_of_card_le (s := range p) (t := range p) T
        (fun j _ => by simp; have := (hT j).1; omega) (fun j1 h1 j2 h2 e => by
          have := (hT j1).2.2
          rw [e] at this
          have h := (Int.ModEq.add_left_cancel' c (this.trans (hT j2).2.2.symm)).of_dvd
            (by simp : (p : ℤ) ∣ _)
          have := (Int.natCast_modEq_iff.1 (by exact_mod_cast h)).cancel_right_of_coprime
            (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).2 (by omega)))
          simp at h1 h2
          rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this) le_rfl
        (mem_range.2 (by omega) : t ∈ range p)
      exact ⟨j, e ▸ (hT j).2⟩
    obtain ⟨c1, -, g1⟩ := lift 0 q 0 (by simp)
    rcases cl m0 hm0 with ⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨c2, h2, g2⟩ := lift (k + 1) q (c1 + 2 ^ k) fun i hi hm hx => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact g1 i (by omega) hm (E (pow_dvd_pow 2 hi) hx)
        · exact hm0N hm
      obtain ⟨j1, -, e1⟩ := H c1 (fun i hi => g1 i (by omega)) q le_rfl
      obtain ⟨j2, -, e2⟩ := H c2 (fun i hi => g2 i (by omega)) q le_rfl
      have := ((e1.trans e2.symm).of_dvd (by push_cast; exact (pow_dvd_pow 2 hk).mul_right _ :
        (2 : ℤ) ^ (k + 1) ∣ _)).dvd
      have h3 := dvd_sub (dvd_sub this h2) ((pow_dvd_pow (2 : ℤ) hk).mul_left (j2 - j1 : ℤ))
      ring_nf at h3
      exact F k (by ring_nf; exact h3)
    · obtain ⟨_, h, _⟩ := H c1 (fun i hi => g1 i (by omega)) t ht
      exact hm0N h

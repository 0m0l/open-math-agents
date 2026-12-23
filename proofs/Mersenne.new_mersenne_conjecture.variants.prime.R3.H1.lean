import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R3

/-
# Proof of `Mersenne.new_mersenne_conjecture.variants.prime.R3.H1`

Proves `NewMersenneConjectureStatement p` for every odd prime `p ≤ 127`:
- For the 9 primes `p ∈ {3, 5, 7, 13, 17, 19, 31, 61, 127}`, all three conditions hold
  (`p.IsSpecialForm`, `(mersenne p).Prime`, and `p.GivesWagstaffPrime`), proved via a verified
  binary-exponentiation Lucas/Pratt primality certificate.
- For `p = 67` (`4^3 + 3`), both `mersenne 67` and `(2^67 + 1)/3` are composite, witnessed by
  explicit divisors `193707721` and `7327657`.
- For the remaining 20 odd primes `p ≤ 127`, `¬ p.IsSpecialForm` holds (checked via `k < 8`),
  and either `mersenne p` or `(2^p + 1)/3` has an explicit small divisor checked by modular
  exponentiation.
-/

namespace OMA.P_Mersenne_new_mersenne_conjecture_variants_prime_R3_H1

open Mersenne

/-- Fast binary modular exponentiation `a ^ e % m`. -/
private def powMod (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := powMod a (e / 2) m
    let sq := (h * h) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m
termination_by e

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with he0 heven
    · subst he0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      rw [Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m]

/-- Lucas primality criterion: if `2 ≤ n`, `a^(n-1) ≡ 1 (mod n)`, `n - 1 = ∏ p^e` with each `p`
prime, and `a^((n-1)/p) ≢ 1 (mod n)` for every `p` in the factorization, then `n.Prime`. -/
private lemma prime_of_lucas (n a : ℕ) (facs : List (ℕ × ℕ))
    (hn : 2 ≤ n)
    (hprod : (facs.map (fun pe => pe.1 ^ pe.2)).prod = n - 1)
    (hprimes : ∀ pe ∈ facs, pe.1.Prime)
    (hpow1 : powMod a (n - 1) n = 1)
    (hpow_ne : ∀ pe ∈ facs, powMod a ((n - 1) / pe.1) n ≠ 1) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have h1mod : a ^ (n - 1) % n = 1 := by rwa [← powMod_eq]
  have hcop : a.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg_dvd_a : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
    have hg_dvd_n : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have hg_dvd_pow : Nat.gcd a n ∣ a ^ (n - 1) := dvd_pow hg_dvd_a (by omega)
    have hdiv_eq : a ^ (n - 1) = n * (a ^ (n - 1) / n) + 1 := by
      have := Nat.div_add_mod (a ^ (n - 1)) n
      omega
    have hg_dvd_one : Nat.gcd a n ∣ 1 := by
      have h1 : Nat.gcd a n ∣ n * (a ^ (n - 1) / n) := dvd_mul_of_dvd_left hg_dvd_n _
      exact (Nat.dvd_add_right h1).mp (hdiv_eq ▸ hg_dvd_pow)
    exact Nat.dvd_one.mp hg_dvd_one
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (n - 1) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1mod, Nat.cast_one]
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    have hle : orderOf u ≤ n - 1 := Nat.le_of_dvd (by omega) hord_dvd
    have hlt : orderOf u < n - 1 := lt_of_le_of_ne hle hne
    rcases hord_dvd with ⟨k, hk⟩
    have hk_gt1 : 1 < k := by nlinarith
    let q := k.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
    have hq_dvd_nm1 : q ∣ n - 1 := dvd_trans hq_dvd_k ⟨orderOf u, by linarith⟩
    have hq_in : ∃ pe ∈ facs, q = pe.1 := by
      rw [← hprod] at hq_dvd_nm1
      have hdvd_list : ∀ l : List ℕ, q ∣ l.prod → ∃ x ∈ l, q ∣ x := by
        intro l
        induction l with
        | nil => intro h; exact (hq_prime.not_dvd_one h).elim
        | cons x xs ih =>
          rw [List.prod_cons]
          intro h
          rcases hq_prime.dvd_mul.mp h with hx | hxs
          · exact ⟨x, List.mem_cons_self .., hx⟩
          · obtain ⟨y, hy, hqy⟩ := ih hxs
            exact ⟨y, List.mem_cons_of_mem x hy, hqy⟩
      obtain ⟨x, hx_mem, hq_dvd_x⟩ := hdvd_list _ hq_dvd_nm1
      rcases List.mem_map.mp hx_mem with ⟨pe, hpe_mem, rfl⟩
      have hq_dvd_p : q ∣ pe.1 := hq_prime.dvd_of_dvd_pow hq_dvd_x
      have hpe_prime := hprimes pe hpe_mem
      exact ⟨pe, hpe_mem, ((hpe_prime.dvd_iff_eq hq_prime.ne_one).mp hq_dvd_p).symm⟩
    rcases hq_in with ⟨pe, hpe_mem, hqeq⟩
    have hord_dvd_div : orderOf u ∣ (n - 1) / q := by
      rcases hq_dvd_k with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : n - 1 = (orderOf u * t) * q := by rw [hk, ht]; ring
      rw [h1, Nat.mul_div_cancel _ hq_prime.pos]
    have hu_sub : u ^ ((n - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have hmod_sub : a ^ ((n - 1) / q) % n = 1 := by
      have hv := congrArg Units.val hu_sub
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime] at hv
      have hcast : ((a ^ ((n - 1) / q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        simpa [Nat.cast_pow] using hv
      have hmeq := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      change a ^ ((n - 1) / q) % n = 1 % n at hmeq
      rwa [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmeq
    exact hpow_ne pe hpe_mem (by rw [← hqeq, powMod_eq, hmod_sub])
  have htot_ge : n - 1 ≤ n.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient]
    exact orderOf_le_card_univ
  -- `n - 1 ≤ φ(n)` for `2 ≤ n` forces `n` prime
  by_contra hnp
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_gt1 : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have hmf_lt : n.minFac < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ Nat.minFac_prime (by omega)))
  have hnot_cop : ¬ n.Coprime n.minFac := by
    intro hc
    have : n.minFac ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd hmf_dvd (dvd_refl _)
    have := Nat.le_of_dvd one_pos this
    omega
  have hsub : (Finset.range n).filter n.Coprime ⊆ ((Finset.range n).erase 0).erase n.minFac := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx.1⟩⟩
    · intro hxeq; subst hxeq; exact hnot_cop hx.2
    · intro hx0; subst hx0
      have h := hx.2
      simp at h
      omega
  have hcard_le : n.totient ≤ n - 2 := by
    rw [Nat.totient_eq_card_coprime]
    calc ((Finset.range n).filter n.Coprime).card
        ≤ (((Finset.range n).erase 0).erase n.minFac).card := Finset.card_le_card hsub
      _ = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hmf_lt⟩),
            Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
          omega
  omega

/-- Composite witness for `mersenne p = 2^p - 1` via fast `powMod 2 p d = 1`. -/
private lemma not_prime_mersenne_of_dvd {p d : ℕ} (hd1 : 1 < d) (hdlt : d < mersenne p)
    (hpow : powMod 2 p d = 1) : ¬ (mersenne p).Prime := by
  intro hp
  have hmod : 2 ^ p % d = 1 := by rwa [← powMod_eq]
  have hdvd : d ∣ mersenne p := by
    rw [mersenne]
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    have hmeq : 2 ^ p ≡ 1 [MOD d] := by
      change 2 ^ p % d = 1 % d
      rw [hmod, Nat.mod_eq_of_lt hd1]
    exact (Nat.modEq_iff_dvd' h1).mp hmeq.symm
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Composite witness for Wagstaff number `(2^p + 1)/3` via `powMod 2 p (3 * d) = 3 * d - 1`. -/
private lemma not_prime_wagstaff_of_dvd {p d : ℕ} (hd1 : 1 < d) (hdlt : 3 * d < 2 ^ p + 1)
    (hpow : powMod 2 p (3 * d) = 3 * d - 1) : ¬ p.GivesWagstaffPrime := by
  rintro ⟨_, hwp⟩
  have hmod : 2 ^ p % (3 * d) = 3 * d - 1 := by rwa [← powMod_eq]
  have h3d_dvd : 3 * d ∣ 2 ^ p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < 3 * d)]
    have : 3 * d - 1 + 1 = 3 * d := by omega
    rw [this, Nat.mod_self]
  rcases h3d_dvd with ⟨q, hq⟩
  have hdiv_eq : (2 ^ p + 1) / 3 = d * q := by
    have : 2 ^ p + 1 = 3 * (d * q) := by linarith
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hdvd : d ∣ (2 ^ p + 1) / 3 := ⟨q, hdiv_eq⟩
  have hdlt' : d < (2 ^ p + 1) / 3 := by nlinarith
  rcases hwp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Bounded characterization of `Nat.IsSpecialForm` for `p ≤ 127`. -/
private lemma not_isSpecialForm_of_le_127 {p : ℕ} (hp : p ≤ 127)
    (h : ∀ k ∈ Finset.range 8, p ≠ 2 ^ k + 1 ∧ p ≠ 2 ^ k - 1 ∧ p ≠ 4 ^ k + 3 ∧ p ≠ 4 ^ k - 3) :
    ¬ p.IsSpecialForm := by
  rintro ⟨k, hk⟩
  by_cases hk8 : k < 8
  · have h' := h k (Finset.mem_range.mpr hk8)
    rcases hk with rfl | rfl | rfl | rfl <;> tauto
  · have h2 : 256 ≤ 2 ^ k := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 256 ≤ 4 ^ k := by
      calc 256 = 4 ^ 4 := by decide
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rcases hk with rfl | rfl | rfl | rfl <;> omega

-- Verified Pratt primality certificates (all auxiliary primes + all 9 Mersenne/Wagstaff pairs)
private lemma prime_257 : Nat.Prime 257 :=
  prime_of_lucas 257 3 [(2, 8)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl; decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl; decide +kernel)

private lemma prime_331 : Nat.Prime 331 :=
  prime_of_lucas 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_337 : Nat.Prime 337 :=
  prime_of_lucas 337 10 [(2, 4), (3, 1), (7, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl <;> decide +kernel)

private lemma prime_1289 : Nat.Prime 1289 :=
  prime_of_lucas 1289 6 [(2, 3), (7, 1), (23, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl <;> decide +kernel)

private lemma prime_1321 : Nat.Prime 1321 :=
  prime_of_lucas 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_2731 : Nat.Prime 2731 :=
  prime_of_lucas 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_5419 : Nat.Prime 5419 :=
  prime_of_lucas 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_8191 : Nat.Prime 8191 :=
  prime_of_lucas 8191 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_43691 : Nat.Prime 43691 :=
  prime_of_lucas 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl; decide; decide; decide; exact prime_257)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_92737 : Nat.Prime 92737 :=
  prime_of_lucas 92737 5 [(2, 6), (3, 2), (7, 1), (23, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_131071 : Nat.Prime 131071 :=
  prime_of_lucas 131071 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · exact prime_257)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_174763 : Nat.Prime 174763 :=
  prime_of_lucas 174763 17 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_524287 : Nat.Prime 524287 :=
  prime_of_lucas 524287 3 [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_649657 : Nat.Prime 649657 :=
  prime_of_lucas 649657 5 [(2, 3), (3, 2), (7, 1), (1289, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact prime_1289)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_699053 : Nat.Prime 699053 :=
  prime_of_lucas 699053 2 [(2, 2), (174763, 1)] (by decide) (by decide)
    (by intro pe h; simp at h; rcases h with rfl | rfl
        · decide
        · exact prime_174763)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl <;> decide +kernel)

private lemma prime_W31 : Nat.Prime 715827883 :=
  prime_of_lucas 715827883 5 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_331)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_M31 : Nat.Prime 2147483647 :=
  prime_of_lucas 2147483647 7 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_331)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_77158673929 : Nat.Prime 77158673929 :=
  prime_of_lucas 77158673929 11 [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
    (by decide) (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · exact prime_699053)
    (by decide +kernel)
    (by intro pe h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_W61 : Nat.Prime 768614336404564651 :=
  prime_of_lucas 768614336404564651 3
    [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide) (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_331
        · exact prime_1321)
    (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_M61 : Nat.Prime 2305843009213693951 :=
  prime_of_lucas 2305843009213693951 37
    [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide) (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_331
        · exact prime_1321)
    (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_W127 : Nat.Prime 56713727820156410577229101238628035243 :=
  prime_of_lucas 56713727820156410577229101238628035243 3
    [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]
    (by decide +kernel) (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_337
        · exact prime_5419
        · exact prime_92737
        · exact prime_649657
        · exact prime_77158673929)
    (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma prime_M127 : Nat.Prime 170141183460469231731687303715884105727 :=
  prime_of_lucas 170141183460469231731687303715884105727 43
    [(2, 1), (3, 3), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]
    (by decide +kernel) (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact prime_337
        · exact prime_5419
        · exact prime_92737
        · exact prime_649657
        · exact prime_77158673929)
    (by decide +kernel)
    (by intro pe h; simp at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

private lemma stmt_of_all_three {p : ℕ} (hM : (mersenne p).Prime) (hW : p.GivesWagstaffPrime)
    (hS : p.IsSpecialForm) : NewMersenneConjectureStatement p :=
  ⟨fun _ => hS, fun _ => hW, fun _ => hM⟩

private lemma stmt_of_not_special_not_M {p : ℕ} (hS : ¬ p.IsSpecialForm) (hM : ¬ (mersenne p).Prime) :
    NewMersenneConjectureStatement p :=
  ⟨fun h => (hM h.1).elim, fun h => (hS h.2).elim, fun h => (hS h.2).elim⟩

private lemma stmt_of_not_special_not_W {p : ℕ} (hS : ¬ p.IsSpecialForm) (hW : ¬ p.GivesWagstaffPrime) :
    NewMersenneConjectureStatement p :=
  ⟨fun h => (hW h.2).elim, fun h => (hS h.2).elim, fun h => (hS h.2).elim⟩

private lemma stmt_of_not_M_not_W {p : ℕ} (hM : ¬ (mersenne p).Prime) (hW : ¬ p.GivesWagstaffPrime) :
    NewMersenneConjectureStatement p :=
  ⟨fun h => (hM h.1).elim, fun h => (hM h.1).elim, fun h => (hW h.1).elim⟩

private lemma odd_primes_le_127 :
    ∀ p : ℕ, p.Prime → Odd p → p ≤ 127 →
      p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
            71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ) := by
  intro p hp hodd hle
  have hmem : p ∈ (Finset.range 128).filter (fun n => n.Prime ∧ n % 2 = 1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, ?_⟩
    rcases hodd with ⟨k, rfl⟩; omega
  have hsub : ∀ x ∈ (Finset.range 128).filter (fun n => n.Prime ∧ n % 2 = 1),
      x ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
            71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ) := by
    decide +kernel
  exact hsub p hmem

theorem main : OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R3.H1 := by
  intro p hp hodd hle
  have hmem := odd_primes_le_127 p hp hodd hle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmt_of_all_three (by decide) ⟨⟨1, rfl⟩, by decide⟩ ⟨2, by decide⟩
  · exact stmt_of_all_three (by decide) ⟨⟨2, rfl⟩, by decide⟩ ⟨2, by decide⟩
  · exact stmt_of_all_three (by decide) ⟨⟨3, rfl⟩, by decide⟩ ⟨3, by decide⟩
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 23) (by decide) (by decide) (by decide +kernel))
  · exact stmt_of_all_three (by simpa [mersenne] using prime_8191)
      ⟨⟨6, rfl⟩, by simpa using prime_2731⟩ ⟨2, by decide⟩
  · exact stmt_of_all_three (by simpa [mersenne] using prime_131071)
      ⟨⟨8, rfl⟩, by simpa using prime_43691⟩ ⟨4, by decide⟩
  · exact stmt_of_all_three (by simpa [mersenne] using prime_524287)
      ⟨⟨9, rfl⟩, by simpa using prime_174763⟩ ⟨2, by decide⟩
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 47) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 233) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_all_three
      (by rw [show mersenne 31 = 2147483647 by decide +kernel]; exact prime_M31)
      ⟨⟨15, rfl⟩, by rw [show (2 ^ 31 + 1) / 3 = 715827883 by decide +kernel]; exact prime_W31⟩
      ⟨5, by decide⟩
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 223) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 13367) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 431) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 2351) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 6361) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 179951) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_all_three
      (by rw [show mersenne 61 = 2305843009213693951 by decide +kernel]; exact prime_M61)
      ⟨⟨30, rfl⟩, by rw [show (2 ^ 61 + 1) / 3 = 768614336404564651 by decide +kernel]; exact prime_W61⟩
      ⟨3, by decide⟩
  · exact stmt_of_not_M_not_W
      (not_prime_mersenne_of_dvd (d := 193707721) (by decide) (by decide +kernel) (by decide +kernel))
      (not_prime_wagstaff_of_dvd (d := 7327657) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 228479) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 439) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 2687) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 167) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_W (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_wagstaff_of_dvd (d := 179) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 11447) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 7432339208719) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 2550183799) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_W (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_wagstaff_of_dvd (d := 643) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 745988807) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_not_special_not_M (not_isSpecialForm_of_le_127 (by decide) (by decide))
      (not_prime_mersenne_of_dvd (d := 3391) (by decide) (by decide +kernel) (by decide +kernel))
  · exact stmt_of_all_three
      (by rw [show mersenne 127 = 170141183460469231731687303715884105727 by decide +kernel]; exact prime_M127)
      ⟨⟨63, rfl⟩, by rw [show (2 ^ 127 + 1) / 3 = 56713727820156410577229101238628035243 by decide +kernel]; exact prime_W127⟩
      ⟨7, by decide⟩

end OMA.P_Mersenne_new_mersenne_conjecture_variants_prime_R3_H1

theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R3.H1 :=
  OMA.P_Mersenne_new_mersenne_conjecture_variants_prime_R3_H1.main

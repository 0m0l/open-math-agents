import OMAStatements.S_oeis_a234937

-- Reduction oeis-a234937.R1 of A234937: Lehmer's conjecture, Ramanujan's tau function never vanishes.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lehmer's conjecture reduces to prime arguments

Lehmer (1947) observed that the least `m` with `tau m = 0`, if there is one, is prime. This file
formalizes that reduction with integer arithmetic only (no Deligne bound, no roots of unity).

* `H1` is Mordell's theorem (1917): `tau` is multiplicative and
  `tau (p ^ (k + 1)) = tau p * tau (p ^ k) - p ^ 11 * tau (p ^ (k - 1))`. Known, not in Mathlib.
* `H2` is the open core: `tau p ≠ 0` for every prime `p`.
* `H3` is a finite computation: `tau 1 = 1`, `tau 2 = -24`, `tau 3 = 252`.

Fix a prime `p`, put `t = tau p ≠ 0`, `q = p ^ 11` and `u k = tau (p ^ k)`, so `u 0 = 1`, `u 1 = t`
and `u (k + 2) = t * u (k + 1) - q * u k`. Write `t = p ^ v * s` with `p ∤ s`.

* If `v ≤ 5`, then by induction `u k = p ^ (k * v) * w` with `p ∤ w`, because `q * u k` carries
  the extra factor `p ^ (11 - 2 * v)`. So `u k ≠ 0`.
* If `v ≥ 6`, then `t ^ 2 = q * c` with `c = p ^ (2 * v - 11) * s ^ 2`, and by induction
  `u (2 * j) = q ^ j * f`, `u (2 * j + 1) = t * q ^ j * g` with `f' = c * g - f`, `g' = f' - g`.
  For `c ≥ 4` the invariant `0 < g ≤ f ≤ 2 * g` is preserved, so `u k ≠ 0`. And `c ≤ 3` forces
  `t ^ 2 = p ^ 12` with `p = 2` or `p = 3`, that is `tau 2 = ± 64` or `tau 3 = ± 729`, which `H3`
  excludes.

Multiplicativity then gives `tau m ≠ 0` for every `m ≥ 1`.
-/

namespace OMA.R_oeis_a234937_R1

open OMA.S_oeis_a234937

/-- Mordell's theorem: `tau` is multiplicative and satisfies the Hecke recurrence at prime powers. -/
def H1 : Prop :=
  (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → tau (m * n) = tau m * tau n) ∧
  ∀ p k : ℕ, p.Prime → 1 ≤ k →
    tau (p ^ (k + 1)) = tau p * tau (p ^ k) - (p : ℤ) ^ 11 * tau (p ^ (k - 1))

/-- Open core: Lehmer's conjecture for prime arguments. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → tau p ≠ 0

/-- Finite computation: three values of `tau`. -/
def H3 : Prop := tau 1 = 1 ∧ tau 2 = -24 ∧ tau 3 = 252

lemma seq_ne_zero (p : ℕ) (hp : p.Prime) (t : ℤ) (u : ℕ → ℤ) (ht : t ≠ 0)
    (h0 : u 0 = 1) (h1 : u 1 = t)
    (hrec : ∀ k, u (k + 2) = t * u (k + 1) - (p : ℤ) ^ 11 * u k)
    (hex : (p = 2 ∨ p = 3) → t ^ 2 ≠ (p : ℤ) ^ 12) : ∀ k, u k ≠ 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨v, s, hs, hts⟩ : ∃ v : ℕ, ∃ s : ℤ, ¬ (p : ℤ) ∣ s ∧ t = (p : ℤ) ^ v * s := by
    obtain ⟨v, s, hs, h⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr ht) p hp.ne_one
    have hd : ((p : ℤ) ^ v) ∣ t := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, h]
      exact dvd_mul_right _ _
    obtain ⟨s', hs'⟩ := hd
    refine ⟨v, s', ?_, hs'⟩
    rintro ⟨r, hr⟩
    apply hs
    have h3 : p ^ (v + 1) ∣ t.natAbs := by
      rw [hs', hr, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact ⟨r.natAbs, by ring⟩
    rw [h, pow_succ] at h3
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp h3
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (dvd_zero _)
  rcases Nat.lt_or_ge v 6 with hv | hv
  · have key : ∀ k, (∃ w, u k = (p : ℤ) ^ (k * v) * w ∧ ¬ (p : ℤ) ∣ w) ∧
        (∃ w, u (k + 1) = (p : ℤ) ^ ((k + 1) * v) * w ∧ ¬ (p : ℤ) ∣ w) := by
      intro k
      induction k with
      | zero => exact ⟨⟨1, by simp [h0], hpZ.not_dvd_one⟩, ⟨s, by simp [h1, hts], hs⟩⟩
      | succ k ih =>
        obtain ⟨⟨w0, e0, n0⟩, ⟨w1, e1, n1⟩⟩ := ih
        refine ⟨⟨w1, e1, n1⟩, ⟨s * w1 - (p : ℤ) ^ (11 - 2 * v) * w0, ?_, ?_⟩⟩
        · have e11 : (p : ℤ) ^ 11 = (p : ℤ) ^ (11 - 2 * v) * (p : ℤ) ^ (2 * v) := by
            rw [← pow_add]; congr 1; omega
          rw [show k + 1 + 1 = k + 2 from rfl, hrec k, e0, e1, e11, hts]
          ring
        · intro hd
          have h2 : (p : ℤ) ∣ (p : ℤ) ^ (11 - 2 * v) * w0 :=
            Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
          have h3 : (p : ℤ) ∣ s * w1 := by
            have := dvd_add hd h2
            simpa using this
          rcases hpZ.dvd_or_dvd h3 with h | h
          · exact hs h
          · exact n1 h
    intro k hk
    obtain ⟨⟨w, e, n⟩, _⟩ := key k
    rw [e] at hk
    rcases mul_eq_zero.mp hk with h | h
    · exact pow_ne_zero _ hpZ.ne_zero h
    · exact n (h ▸ dvd_zero _)
  · obtain ⟨e, rfl⟩ : ∃ e, v = 6 + e := ⟨v - 6, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (p : ℤ) ^ (2 * e + 1) * s ^ 2 := ⟨_, rfl⟩
    have htc : t * t = (p : ℤ) ^ 11 * c := by rw [hts, hc]; ring
    have hs1 : 0 < s ^ 2 := by positivity
    have hc4 : 4 ≤ c := by
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he
        have hc' : c = p * s ^ 2 := by rw [hc]; ring
        by_cases hs2 : s ^ 2 = 1
        · have ht12 : t ^ 2 = (p : ℤ) ^ 12 := by rw [hts, mul_pow, hs2]; ring
          have hp5 : 5 ≤ p := by
            by_contra hlt
            have hp2' := hp.two_le
            have hp4 : p < 5 := by omega
            interval_cases p
            · exact hex (Or.inl rfl) ht12
            · exact hex (Or.inr rfl) ht12
            · exact absurd hp (by norm_num)
          have : (5 : ℤ) ≤ p := by exact_mod_cast hp5
          rw [hc', hs2]; linarith
        · have hs4 : 4 ≤ s ^ 2 := by
            have : s ≤ -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ 2 ≤ s := by omega
            rcases this with h | h | h | h | h
            · nlinarith
            · exact absurd (by rw [h]; norm_num) hs2
            · exact absurd h hs0
            · exact absurd (by rw [h]; norm_num) hs2
            · nlinarith
          rw [hc']; nlinarith
      · have h8 : (8 : ℤ) ≤ (p : ℤ) ^ (2 * e + 1) := by
          calc (8 : ℤ) = 2 ^ 3 := by norm_num
            _ ≤ (p : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
            _ ≤ (p : ℤ) ^ (2 * e + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        rw [hc]; nlinarith
    have key : ∀ j, ∃ f g : ℤ, u (2 * j) = ((p : ℤ) ^ 11) ^ j * f ∧
        u (2 * j + 1) = t * ((p : ℤ) ^ 11) ^ j * g ∧ 0 < g ∧ g ≤ f ∧ f ≤ 2 * g := by
      intro j
      induction j with
      | zero => exact ⟨1, 1, by simp [h0], by simp [h1], by norm_num, le_refl _, by norm_num⟩
      | succ j ih =>
        obtain ⟨f, g, ef, eg, hg, hgf, hfg⟩ := ih
        have e1 : u (2 * (j + 1)) = ((p : ℤ) ^ 11) ^ (j + 1) * (c * g - f) := by
          have h3 : t * (t * ((p : ℤ) ^ 11) ^ j * g) = (t * t) * ((p : ℤ) ^ 11) ^ j * g := by ring
          rw [show 2 * (j + 1) = 2 * j + 2 by ring, hrec, eg, ef, h3, htc]
          ring
        have e2 : u (2 * (j + 1) + 1) = t * ((p : ℤ) ^ 11) ^ (j + 1) * (c * g - f - g) := by
          rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, hrec,
            show 2 * j + 1 + 1 = 2 * (j + 1) by ring, e1, eg]
          ring
        have hcg : 4 * g ≤ c * g := by nlinarith
        exact ⟨c * g - f, c * g - f - g, e1, e2, by linarith, by linarith, by linarith⟩
    intro k
    have hq : ∀ j, ((p : ℤ) ^ 11) ^ j ≠ 0 := fun j => pow_ne_zero _ (pow_ne_zero _ hpZ.ne_zero)
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · obtain ⟨f, g, ef, _, hg, hgf, _⟩ := key j
      rw [ef]
      exact mul_ne_zero (hq j) (by omega)
    · obtain ⟨f, g, _, eg, hg, _, _⟩ := key j
      rw [eg]
      exact mul_ne_zero (mul_ne_zero ht (hq j)) (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a234937.main := by
  rintro ⟨hmul, hrec⟩ h2 ⟨t1, t2, t3⟩
  have hpp : ∀ p : ℕ, p.Prime → ∀ k, tau (p ^ k) ≠ 0 := by
    intro p hp
    apply seq_ne_zero p hp (tau p) (fun k => tau (p ^ k)) (h2 p hp)
    · simpa using t1
    · simp
    · intro k
      have := hrec p (k + 1) hp (by omega)
      simpa using this
    · rintro (rfl | rfl)
      · rw [t2]; norm_num
      · rw [t3]; norm_num
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn => exact fun _ => hpp p hp n
  | zero => intro h; omega
  | one => intro _; rw [t1]; norm_num
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [hmul a b (by omega) (by omega) hab]
    exact mul_ne_zero (iha (by omega)) (ihb (by omega))

end OMA.R_oeis_a234937_R1

import OMAReductions.R_oeis_a351832_R1
import Mathlib

/-!
# Locally soluble sextics for A351832

For the residue class left by @Cameron-Lyons in oeis-a351832.R1.H2.

For every n congruent to 3 mod 4, choose arbitrarily large D = y^6 - n
such that X^6 + D is Eisenstein. A product of selected primes gives an
even input whose value is a unit modulo any prescribed modulus. Dirichlet's
theorem then gives a sum of two squares in that class. This proves H1
(normalization), and represented_in_progression gives actual solutions
for arbitrarily large integers in every progression through n.

H2, still open here, is a sufficient sieve assertion for this family of
one-variable polynomials. It allows any number of primes congruent to
1 mod 4 and at most one distinct prime congruent to 3 mod 4. The latter
can be removed in pairs. A special case of the Bunyakovsky conjecture
would suffice for H2, as shown in of_prime_values. No prime-value
conjecture is assumed in the proof of H1 or the progression result.
-/

namespace OMA.R_oeis_a351832_R1_H2_R1

open Polynomial Finset

theorem good_factors {m : ℕ}
    (h : ¬ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m) :
    ∃ a b : ℕ, m = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h3
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact (h ⟨p, hpr, h3, hd⟩).elim

theorem square_residue (a : ℕ) : a ^ 2 % 4 ≤ 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> decide

theorem one_bad_factor (m : ℕ) (hm : m % 4 = 1)
    (hu : ∀ p q : ℕ, p.Prime → q.Prime → p % 4 = 3 → q % 4 = 3 →
      p ∣ m → q ∣ m → p = q) : ∃ a b : ℕ, m = a ^ 2 + b ^ 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m
    · obtain ⟨p, hp, h3, hd⟩ := he
      obtain ⟨r, hr⟩ := hd
      have hr3 : r % 4 = 3 := by
        rw [hr, Nat.mul_mod, h3] at hm
        omega
      have hd' : p ∣ r := by
        by_contra hn
        have hg : ¬ ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ r := by
          rintro ⟨q, hq, hq3, hqr⟩
          have heq := hu p q hp hq h3 hq3 (by rw [hr]; exact dvd_mul_right _ _)
            (by rw [hr]; exact dvd_mul_of_dvd_right hqr _)
          exact hn (heq.symm ▸ hqr)
        obtain ⟨a, b, hab⟩ := good_factors hg
        rw [hab, Nat.add_mod] at hr3
        have ha := square_residue a
        have hb := square_residue b
        omega
      obtain ⟨s, hs⟩ := hd'
      have hs1 : s % 4 = 1 := by
        rw [hs, Nat.mul_mod, h3] at hr3
        omega
      have hs0 : 0 < s := by omega
      have hlt : s < m := by
        rw [hr, hs]
        have h₁ := Nat.mul_le_mul_right s hp.two_le
        have h₂ := Nat.mul_le_mul_right (p * s) hp.two_le
        omega
      have hsm : s ∣ m := by rw [hr, hs]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      obtain ⟨a, b, hab⟩ := ih s hlt hs1 (fun u v pu pv u3 v3 du dv =>
        hu u v pu pv u3 v3 (du.trans hsm) (dv.trans hsm))
      exact ⟨p * a, p * b, by rw [hr, hs, hab]; ring⟩
    · exact good_factors he

theorem eisenstein_six {q D : ℕ} (hp : q.Prime) (hd : q ∣ D) (hs : ¬ q ^ 2 ∣ D) :
    Irreducible ((X : Polynomial ℤ) ^ 6 + C (D : ℤ)) := by
  have hi : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hm := monic_X_pow_add_C (D : ℤ) (by decide : 6 ≠ 0)
  refine irreducible_of_eisenstein_criterion hi ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact hi.one_notMem
  · intro i h
    rw [degree_X_pow_add_C (by decide : 0 < 6)] at h
    have hil : i < 6 := by exact_mod_cast h
    rw [coeff_add, coeff_X_pow, coeff_C, if_neg hil.ne, zero_add]
    split
    · rw [Ideal.mem_span_singleton]
      exact_mod_cast hd
    · exact Ideal.zero_mem _
  · rw [degree_X_pow_add_C (by decide : 0 < 6)]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa [coeff_X_pow, coeff_C] using (show ¬ (q : ℤ) ^ 2 ∣ (D : ℤ) by exact_mod_cast hs)

theorem lift_six {q k D : ℕ} (hp : q.Prime) (hk : ¬ q ∣ k) (h6 : ¬ q ∣ 6)
    (hd : q ∣ D) :
    ∃ y E : ℕ, k ≤ y ∧ Even (y - k) ∧ D ≤ E ∧ y ^ 6 + D = k ^ 6 + E ∧
      q ∣ E ∧ ¬ q ^ 2 ∣ E := by
  by_cases hs : q ^ 2 ∣ D
  · let u := 60*k^4 + 160*k^3*q + 240*k^2*q^2 + 192*k*q^3 + 64*q^4
    let E := D + q * (12 * k^5) + q^2 * u
    refine ⟨k + 2*q, E, by omega, by rw [Nat.add_sub_cancel_left]; exact even_two_mul q,
      by unfold E; omega, by unfold E u; ring, ?_, ?_⟩
    · exact dvd_add (dvd_add hd (dvd_mul_right _ _))
        (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) _)
    · intro h
      have hmul := (Nat.dvd_add_right hs).mp
        ((Nat.dvd_add_left (dvd_mul_right (q^2) u)).mp h)
      rw [sq] at hmul
      rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hmul) with h12 | hpow
      · exact h6 (hp.dvd_of_dvd_pow (h12.trans (by decide : 12 ∣ 6 ^ 2)))
      · exact hk (hp.dvd_of_dvd_pow hpow)
  · exact ⟨k, D, le_rfl, by simp, le_rfl, rfl, hd, hs⟩

theorem even_sixth {t : ℕ} (ht : Even t) : t ^ 6 % 4 = 0 := by
  obtain ⟨u, rfl⟩ := ht
  exact Nat.mod_eq_zero_of_dvd ⟨16 * u ^ 6, by ring⟩

theorem avoid_factors (D M : ℕ) (hd : D % 4 = 1) (hm : 0 < M) :
    ∃ t : ℕ, Even t ∧ Nat.Coprime (t ^ 6 + D) (4 * M) := by
  let S := (4 * M).primeFactors.filter (fun p => ¬ p ∣ D)
  let t := ∏ q ∈ S, q
  have hmem (p : ℕ) (hp : p.Prime) (hpm : p ∣ 4 * M) (hpd : ¬ p ∣ D) : p ∈ S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, by positivity⟩, hpd⟩
  have hdvd (p : ℕ) (hp : p ∈ S) : p ∣ t := dvd_prod_of_mem (fun q => q) hp
  refine ⟨t, even_iff_two_dvd.mpr (hdvd 2 (hmem 2 Nat.prime_two
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) M) (by omega))), ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hval hpm
  by_cases hpd : p ∣ D
  · have hpt := hp.dvd_of_dvd_pow ((Nat.dvd_add_left hpd).mp hval)
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp hpt
    obtain ⟨hqM, hqD⟩ := mem_filter.mp hq
    have hqp := (Nat.mem_primeFactors.mp hqM).1
    rcases (Nat.dvd_prime hqp).mp hpq with h | h
    · exact hp.ne_one h
    · exact hqD (h ▸ hpd)
  · have hpt := hdvd p (hmem p hp hpm hpd)
    exact hpd ((Nat.dvd_add_right (dvd_pow hpt (by decide : 6 ≠ 0))).mp hval)

theorem local_norm (D M : ℕ) (hd : D % 4 = 1) (hm : 0 < M) :
    ∃ t a b : ℕ, Even t ∧ Nat.Coprime (t ^ 6 + D) M ∧
      a ^ 2 + b ^ 2 ≡ t ^ 6 + D [MOD M] := by
  obtain ⟨t, ht, hc⟩ := avoid_factors D M hd hm
  obtain ⟨p, _, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by positivity) hc
  have he4 := he.of_dvd (dvd_mul_right 4 M)
  change p % 4 = (t ^ 6 + D) % 4 at he4
  rw [Nat.add_mod, even_sixth ht, hd] at he4
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact ⟨t, a, b, ht, hc.of_dvd_right (dvd_mul_left M 4),
    by rw [hab]; exact he.of_dvd (dvd_mul_left M 4)⟩

theorem large_shift (n B : ℕ) (hn : n % 4 = 3) :
    ∃ y D : ℕ, B ≤ D ∧ n + D = y ^ 6 ∧ D % 4 = 1 ∧
      Irreducible ((X : Polynomial ℤ) ^ 6 + C (D : ℤ)) := by
  let c := 6 * (B + 1)
  let k := c * n
  let f := c ^ 6 * n ^ 5 - 1
  have hn3 : 3 ≤ n := by omega
  have hc : 6 ≤ c := by unfold c; omega
  have hk : n + B ≤ k := by unfold k c; nlinarith
  have hb : 3 ≤ c ^ 6 * n ^ 5 := by
    have h₁ := Nat.le_self_pow (by decide : 6 ≠ 0) c
    have h₂ := Nat.le_self_pow (by decide : 5 ≠ 0) n
    nlinarith
  have hf : f + 1 = c ^ 6 * n ^ 5 := by unfold f; omega
  obtain ⟨q, hp, hq⟩ := Nat.exists_prime_and_dvd (show f ≠ 1 by omega)
  have h6k : 6 ∣ k := ⟨(B + 1) * n, by unfold k c; ring⟩
  have hqk : ¬ q ∣ k := by
    intro h
    have h' : k ∣ f + 1 := ⟨c ^ 5 * n ^ 4, by rw [hf]; unfold k; ring⟩
    exact hp.not_dvd_one ((Nat.dvd_add_right hq).mp (h.trans h'))
  have hid : n + n * f = k ^ 6 := by
    calc
      _ = n * (f + 1) := by ring
      _ = k ^ 6 := by rw [hf]; unfold k; ring
  have hB : B ≤ n * f := by
    have := Nat.le_self_pow (by decide : 6 ≠ 0) k
    omega
  obtain ⟨y, D, hky, hev, hD, he, hqd, hsq⟩ :=
    lift_six hp hqk (fun h => hqk (h.trans h6k)) (dvd_mul_of_dvd_right hq n)
  have hy : Even y := by
    have hk2 := even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans h6k)
    simpa [Nat.sub_add_cancel hky] using hev.add hk2
  have hny : n + D = y ^ 6 := by omega
  refine ⟨y, D, hB.trans hD, hny, ?_, eisenstein_six hp hqd hsq⟩
  have h := even_sixth hy
  rw [← hny] at h
  omega

def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → ∀ B : ℕ,
    ∃ y D : ℕ, B ≤ D ∧ n + D = y ^ 6 ∧ D % 4 = 1 ∧
      Irreducible ((X : Polynomial ℤ) ^ 6 + C (D : ℤ)) ∧
      ∀ M : ℕ, 0 < M → ∃ t a b : ℕ, Even t ∧ Nat.Coprime (t ^ 6 + D) M ∧
        a ^ 2 + b ^ 2 ≡ t ^ 6 + D [MOD M]

theorem normalization : H1 := by
  intro n hn B
  obtain ⟨y, D, hb, he, hd, hi⟩ := large_shift n B hn
  exact ⟨y, D, hb, he, hd, hi, fun M hm => local_norm D M hd hm⟩

/-- Unconditional progress on the original representation problem:
every progression through n contains arbitrarily large represented integers.
The two squares can be fixed while the first sixth power grows. -/
theorem represented_in_progression (n M : ℕ) (hn : n % 4 = 3) (hm : 0 < M) :
    ∃ y a b : ℕ, ∀ K : ℕ, ∃ r x : ℕ, K < r ∧ r ≡ n [MOD M] ∧
      r + (a ^ 2 + b ^ 2) = x ^ 6 + y ^ 6 := by
  obtain ⟨y, D, _, he, _, _, hl⟩ := normalization n hn 0
  obtain ⟨t, a, b, _, _, ht⟩ := hl M hm
  refine ⟨y, a, b, ?_⟩
  intro K
  let s := a ^ 2 + b ^ 2
  let x := t + M * (K + s + 1)
  have htx : t ≡ x [MOD M] := by
    apply (Nat.modEq_iff_dvd' (by unfold x; omega)).mpr
    rw [show x - t = M * (K + s + 1) by unfold x; omega]
    exact dvd_mul_right _ _
  have hbig : K + s < x ^ 6 + y ^ 6 := by
    have hle := Nat.mul_le_mul_right (K + s + 1) hm
    have hx := Nat.le_self_pow (by decide : 6 ≠ 0) x
    unfold x at *
    omega
  let r := x ^ 6 + y ^ 6 - s
  have hr : r + s = x ^ 6 + y ^ 6 := by unfold r; omega
  refine ⟨r, x, by unfold r; omega, ?_, hr⟩
  have hu : s ≡ x ^ 6 + D [MOD M] := ht.trans ((htx.pow 6).add_right D)
  have hv : n + s ≡ r + s [MOD M] := by
    rw [hr, ← he, show x ^ 6 + (n + D) = n + (x ^ 6 + D) by ring]
    exact hu.add_left n
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl s) hv).symm

/-- A sieve problem for one-variable sextics. Only one distinct prime
congruent to 3 modulo 4 may occur, with no restriction on other primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ D : ℕ, B ≤ D → D % 4 = 1 →
    Irreducible ((X : Polynomial ℤ) ^ 6 + C (D : ℤ)) →
    (∀ M : ℕ, 0 < M → ∃ t a b : ℕ, Even t ∧ Nat.Coprime (t ^ 6 + D) M ∧
      a ^ 2 + b ^ 2 ≡ t ^ 6 + D [MOD M]) →
    ∃ t : ℕ, Even t ∧ ∀ p q : ℕ, p.Prime → q.Prime → p % 4 = 3 → q % 4 = 3 →
      p ∣ t ^ 6 + D → q ∣ t ^ 6 + D → p = q

/-- A sufficient prime-value assumption, not used as an unconditional theorem. -/
theorem of_prime_values (hpv : ∀ D : ℕ, 3 ≤ D → D % 4 = 1 →
    Irreducible ((X : Polynomial ℤ) ^ 6 + C (D : ℤ)) →
    (∀ M : ℕ, 0 < M → ∃ t : ℕ, Nat.Coprime (t ^ 6 + D) M) →
    ∃ t : ℕ, (t ^ 6 + D).Prime) : H2 := by
  refine ⟨3, ?_⟩
  intro D hD hd hi hlocal
  obtain ⟨t, ht⟩ := hpv D hD hd hi (by
    intro M hm
    obtain ⟨u, _, _, _, hc, _⟩ := hlocal M hm
    exact ⟨u, hc⟩)
  refine ⟨t, ?_, ?_⟩
  · rw [Nat.even_iff]
    by_contra hn
    have ho : t % 2 = 1 := by omega
    have he : 2 ∣ t ^ 6 + D := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.pow_mod, ho, one_pow]
      omega
    rcases (Nat.dvd_prime ht).mp he with h | h <;> omega
  · intro p q hpr hqr _ _ hpd hqd
    exact ((Nat.dvd_prime ht).mp hpd |>.resolve_left hpr.ne_one).trans
      ((Nat.dvd_prime ht).mp hqd |>.resolve_left hqr.ne_one).symm

theorem ordered_witness {n x y a b : ℕ} (he : n + (a ^ 2 + b ^ 2) = x ^ 6 + y ^ 6) :
    ∃ m x y z : ℕ, z ≤ m ∧ n + z ^ 2 + m ^ 2 = x ^ 6 + y ^ 6 := by
  rcases le_total a b with h | h
  · exact ⟨b, x, y, a, h, by omega⟩
  · exact ⟨a, x, y, b, h, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a351832_R1.H2 := by
  intro hnorm hsieve n hn
  obtain ⟨B, hB⟩ := hsieve
  obtain ⟨y, D, hb, he, hd, hi, hl⟩ := hnorm n (by omega) B
  obtain ⟨x, hx, hu⟩ := hB D hb hd hi hl
  have hres : (x ^ 6 + D) % 4 = 1 := by rw [Nat.add_mod, even_sixth hx, hd]
  obtain ⟨a, b, hab⟩ := one_bad_factor _ hres hu
  exact ordered_witness (x := x) (y := y) (a := a) (b := b) (by omega)

end OMA.R_oeis_a351832_R1_H2_R1

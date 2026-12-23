import OMAReductions.R_oeis_a309132_R1_H2_R1

/- OEIS A309132, Jonathan Sondow's 2019 prime-direction argument.
   For the cofactor step of the merged reduction in cfa7d5b367, isolate 1/p
   in the von Staudt–Clausen sum for an arbitrary denominator prime. -/

open Finset

private lemma rest_coprime {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≠ p) :
    ¬ p ∣ (∑ q ∈ s, (1 : ℚ) / q).den := by
  apply (hp.coprime_iff_not_dvd.mp _)
  apply Nat.Coprime.symm
  apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _)
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hprime, hne⟩ := hs q hq
  simpa [hprime.ne_zero] using (Nat.coprime_primes hprime hp).mpr hne

private lemma cofactor_of_integral {x : ℚ} {p : ℕ} (hp : p.Prime)
    (hd : p ∣ x.den) (hreg : ¬ p ∣ (x + 1 / (p : ℚ)).den) :
    ∃ b : ℕ, x.den = p * b ∧ ¬ p ∣ b ∧ (p : ℤ) ∣ x.num + (b : ℤ) := by
  obtain ⟨b, hb⟩ := hd
  let r := x + 1 / (p : ℚ)
  have hbp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : ((x.num : ℚ) + b) * r.den = p * ((b : ℚ) * r.num) := by
    rw [← Rat.mul_den_eq_num x, hb, Nat.cast_mul, ← Rat.mul_den_eq_num r]
    dsimp [r]
    field_simp
  have hz : (x.num + (b : ℤ)) * r.den = p * ((b : ℤ) * r.num) := by exact_mod_cast he
  have hu := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
    (show (p : ℤ) ∣ (x.num + (b : ℤ)) * r.den from ⟨_, hz⟩)
  have hsum := hu.resolve_right (fun h => hreg (Int.natCast_dvd_natCast.mp h))
  refine ⟨b, hb, ?_, hsum⟩
  intro hpb
  have hn := (dvd_add_left (Int.natCast_dvd_natCast.mpr hpb)).mp hsum
  exact hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) ⟨b, hb⟩)

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H2 := by
  intro k p _ hp hd
  let s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ s, (1 : ℚ) / q at hz
  have hmem : p ∈ s := by
    by_contra ha
    have he : bernoulli (2 * k) = z - ∑ q ∈ s, (1 : ℚ) / q := by linarith
    rw [he, Rat.intCast_sub_den] at hd
    exact rest_coprime hp s (fun q hq => ⟨(mem_filter.mp hq).2.1, fun e => ha (e ▸ hq)⟩) hd
  apply cofactor_of_integral hp hd
  rw [← add_sum_erase s _ hmem] at hz
  have he : bernoulli (2 * k) + 1 / (p : ℚ) =
      z - ∑ q ∈ s.erase p, (1 : ℚ) / q := by linarith
  rw [he, Rat.intCast_sub_den]
  exact rest_coprime hp _ (fun q hq =>
    ⟨(mem_filter.mp (mem_erase.mp hq).2).2.1, (mem_erase.mp hq).1⟩)

import OMAReductions.R_oeis_a273875_R1

-- Reduction oeis-a273875.R1.H2.R2 of step oeis-a273875.R1.H2
-- Credit: @kmachi123day-ship-it

/-!
# A divisor test for the restricted four-square problem A273875

Scale all four coordinates by r³ to remove sixth powers from the norm.
For the remaining inputs factor the constraint as
  (x + 2z)(y + 4z) = c³ + 8z².
Negating the last three coordinates together lets us take a positive first
factor. A square test then recovers w. The zero cube has its own test, which
also covers every sum of two squares by taking z = 0.

In two residue classes c must be even. Writing c = 2k and splitting the
factor 8 between the two factors leaves just the divisors of k³ + z².
The converse below verifies that neither divisor test loses solutions.

Source: https://oeis.org/A273875
-/

namespace OMA.R_oeis_a273875_R1_H2_R2

open OMA.S_oeis_a273875

/-- Norms forcing an even cube. The possible ordered pairs (u,v) are
(1,8), (2,4), (4,2) and (8,1). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (∀ r : ℕ, 1 < r → ¬ r^6 ∣ n) →
    (n % 4 = 1 ∨ n % 8 = 0) →
    (¬ ∃ z d : ℤ, 0 < d ∧ d ∣ 8*z^2 ∧ d ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (d - 2*z)^2 - (8*z^2 / d - 4*z)^2)) →
    ∃ (k : ℕ) (z u v d : ℤ), 0 < k ∧ 8*(k : ℤ)^3 ≤ 3*n ∧ z^2 ≤ n ∧
      0 < u ∧ 0 < v ∧ u*v = 8 ∧ 0 < d ∧ d ∣ (k : ℤ)^3 + z^2 ∧ u*d ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (u*d - 2*z)^2 - (v*(((k : ℤ)^3 + z^2) / d) - 4*z)^2)

/-- Remaining norms. Search the positive divisors of c³ + 8z². -/
def H2 : Prop := ∀ n : ℕ, 0 < n → (∀ r : ℕ, 1 < r → ¬ r^6 ∣ n) →
    n % 4 ≠ 1 → n % 8 ≠ 0 →
    (¬ ∃ z d : ℤ, 0 < d ∧ d ∣ 8*z^2 ∧ d ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (d - 2*z)^2 - (8*z^2 / d - 4*z)^2)) →
    ∃ (c : ℕ) (z d : ℤ), 0 < c ∧ (c : ℤ)^3 ≤ 3*n ∧ z^2 ≤ n ∧
      0 < d ∧ d ∣ (c : ℤ)^3 + 8*z^2 ∧ d ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (d - 2*z)^2 - (((c : ℤ)^3 + 8*z^2) / d - 4*z)^2)

private theorem count_iff (n : ℕ) : 0 < a n ↔ ∃ w x y z, P n w x y z := by
  let I := Set.Icc (-(n : ℤ)) (n : ℤ)
  have bound (t : ℤ) (ht : t^2 ≤ n) : t ∈ I := by
    have hl := Int.le_self_sq (-t)
    rw [neg_sq] at hl
    exact ⟨by omega, (Int.le_self_sq t).trans ht⟩
  have fin : I.Finite := Set.finite_Icc _ _
  unfold a
  rw [Set.ncard_pos (s := {t : ℤ × ℤ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}) ?_]
  · constructor
    · rintro ⟨⟨w, x, y, z⟩, h⟩
      exact ⟨w, x, y, z, h⟩
    · rintro ⟨w, x, y, z, h⟩
      exact ⟨⟨w, x, y, z⟩, h⟩
  · apply (fin.prod (fin.prod (fin.prod fin))).subset
    rintro ⟨w, x, y, z⟩ h
    have hs : w^2 + x^2 + y^2 + z^2 = (n : ℤ) := h.2.2.2
    exact ⟨bound w (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]),
      bound x (by nlinarith [sq_nonneg w, sq_nonneg y, sq_nonneg z]),
      bound y (by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg z]),
      bound z (by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg y])⟩

/-- Restore the signs required in the OEIS statement. -/
private theorem reconstruct {n : ℕ} (c : ℕ) (z D E : ℤ)
    (hm : D*E = (c : ℤ)^3 + 8*z^2) (hx : D ≠ 2*z)
    (hs : IsSquare ((n : ℤ) - z^2 - (D - 2*z)^2 - (E - 4*z)^2)) : 0 < a n := by
  obtain ⟨w, hw⟩ := hs
  apply (count_iff n).mpr
  have hn : |w|^2 + (D - 2*z)^2 + (E - 4*z)^2 + z^2 = (n : ℤ) := by
    rw [sq_abs]
    linear_combination -hw
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨|w|, -(D - 2*z), -(E - 4*z), -z, abs_nonneg w, by omega, ⟨c, ?_⟩, ?_⟩
    · linear_combination hm
    · simpa only [neg_sq] using hn
  · refine ⟨|w|, D - 2*z, E - 4*z, z, abs_nonneg w, by omega, ⟨c, ?_⟩, hn⟩
    linear_combination hm

theorem scale_sixth {n r : ℕ} (hr : 0 < r) (h : 0 < a n) : 0 < a (r^6 * n) := by
  obtain ⟨w, x, y, z, hw, hx, ⟨c, hc⟩, hs⟩ := (count_iff n).mp h
  apply (count_iff _).mpr
  refine ⟨(r : ℤ)^3*w, (r : ℤ)^3*x, (r : ℤ)^3*y, (r : ℤ)^3*z,
    by positivity, by positivity, ⟨r^2*c, ?_⟩, ?_⟩
  · push_cast
    linear_combination (r : ℤ)^6 * hc
  · push_cast
    linear_combination (r : ℤ)^6 * hs

private theorem core (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n)
    (hf : ∀ r : ℕ, 1 < r → ¬ r^6 ∣ n) : 0 < a n := by
  by_cases hz : ∃ z d : ℤ, 0 < d ∧ d ∣ 8*z^2 ∧ d ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (d - 2*z)^2 - (8*z^2 / d - 4*z)^2)
  · obtain ⟨z, d, _, hd, hx, hs⟩ := hz
    exact reconstruct 0 z d _ (by simpa using Int.mul_ediv_cancel' hd) hx hs
  by_cases he : n % 4 = 1 ∨ n % 8 = 0
  · obtain ⟨k, z, u, v, d, _, _, _, _, _, huv, _, hd, hx, hs⟩ := h₁ n hn hf he hz
    apply reconstruct (2*k) z (u*d) (v*(((k : ℤ)^3 + z^2) / d)) _ hx hs
    rw [mul_mul_mul_comm, huv, Int.mul_ediv_cancel' hd]
    push_cast
    ring
  · obtain ⟨c, z, d, _, _, _, _, hd, hx, hs⟩ :=
      h₂ n hn hf (fun h => he (.inl h)) (fun h => he (.inr h)) hz
    exact reconstruct c z d _ (Int.mul_ediv_cancel' hd) hx hs

theorem all_norms (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : ∀ r : ℕ, 1 < r → ¬ r^6 ∣ n
    · exact core h₁ h₂ n hn hf
    push Not at hf
    obtain ⟨r, hr, m, rfl⟩ := hf
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hpow : 1 < r^6 := one_lt_pow₀ hr (by decide)
    exact scale_sixth (by omega) (ih m (lt_mul_of_one_lt_left hm hpow) hm)

private theorem square_residue (x : ℤ) :
    x^2 % 8 = 0 ∨ x^2 % 8 = 4 ∨ x^2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  interval_cases h : x % 8 <;> decide

private theorem odd_square (x : ℤ) (hx : ¬ Even x) : x^2 % 8 = 1 := by
  rw [Int.even_iff] at hx
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  interval_cases h : x % 8 <;> first | decide | omega

theorem force_even {w x y z c : ℤ} (hq : x*y + 2*y*z + 4*z*x = c^3)
    (h : (w^2+x^2+y^2+z^2)%4 = 1 ∨ (w^2+x^2+y^2+z^2)%8 = 0) : Even c := by
  by_contra hc
  have hxy : ¬ Even (x*y) := by
    rintro ⟨a, ha⟩
    have he : Even (c^3) := by
      refine ⟨a + y*z + 2*z*x, ?_⟩
      rw [← hq, ha]
      ring
    simp only [pow_succ, pow_zero, one_mul, Int.even_mul, hc, or_self] at he
  rw [Int.even_mul, not_or] at hxy
  have hx := odd_square x hxy.1
  have hy := odd_square y hxy.2
  rcases square_residue w with hw|hw|hw <;>
    rcases square_residue z with hz|hz|hz <;> omega

/-- Peel off one factor of two at a time, on whichever side it divides. -/
private theorem split_two (j : ℕ) (D E B : ℤ) (hD : 0 < D) (h : D*E = 2^j*B) :
    ∃ u v d e : ℤ, 0 < u ∧ 0 < v ∧ u*v = 2^j ∧ 0 < d ∧
      d*e = B ∧ D = u*d ∧ E = v*e := by
  induction j generalizing D E with
  | zero =>
    exact ⟨1, 1, D, E, by decide, by decide, by simp, hD, by simpa using h, by simp, by simp⟩
  | succ j ih =>
    have hd : (2 : ℤ) ∣ D*E := ⟨2^j*B, by rw [h, pow_succ]; ring⟩
    rcases Int.prime_two.dvd_or_dvd hd with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨u, v, d, e, hu, hv, hp, hd, hb, ha, he⟩ :=
        ih a E (by omega) (by rw [pow_succ] at h; nlinarith)
      exact ⟨2*u, v, d, e, by omega, hv, by rw [mul_assoc, hp, pow_succ, mul_comm],
        hd, hb, by rw [ha, mul_assoc], he⟩
    · obtain ⟨u, v, d, e, hu, hv, hp, hd, hb, hD', ha⟩ :=
        ih D a hD (by rw [pow_succ] at h; nlinarith)
      exact ⟨u, 2*v, d, e, hu, by omega, by rw [mul_left_comm, hp, pow_succ, mul_comm],
        hd, hb, hD', by rw [ha, mul_assoc]⟩

/-- Normalize the divisor to be positive. The cube bound follows by
expanding a sum of squares, without estimates on individual divisors. -/
private theorem factors {n : ℕ} (h : 0 < a n) :
    ∃ (c : ℕ) (z D E : ℤ), (c : ℤ)^3 ≤ 3*n ∧ z^2 ≤ n ∧
      ((n % 4 = 1 ∨ n % 8 = 0) → Even c) ∧
      0 < D ∧ D*E = (c : ℤ)^3 + 8*z^2 ∧ D ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (D - 2*z)^2 - (E - 4*z)^2) := by
  obtain ⟨w, x, y, z, _, hx, ⟨c, hq⟩, hn⟩ := (count_iff n).mp h
  have hc : (c : ℤ)^3 ≤ 3*n := by
    nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg y, sq_nonneg (x-y),
      sq_nonneg (y-z), sq_nonneg (z-x)]
  have hz : z^2 ≤ n := by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg y]
  have he (hr : n % 4 = 1 ∨ n % 8 = 0) : Even c := by
    have hem := force_even (w := w) hq (by rw [hn]; omega)
    exact_mod_cast hem
  have hp : (x + 2*z)*(y + 4*z) = (c : ℤ)^3 + 8*z^2 := by
    linear_combination hq
  have hd : x + 2*z ≠ 0 := by
    intro heq
    rw [heq, zero_mul] at hp
    nlinarith [sq_pos_of_ne_zero (show z ≠ 0 by omega), show 0 ≤ (c : ℤ)^3 by positivity]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨c, -z, -(x + 2*z), -(y + 4*z), hc, by rwa [neg_sq], he, by omega,
      by rw [neg_mul_neg, neg_sq, hp], by omega, w, ?_⟩
    linear_combination -hn
  · refine ⟨c, z, x + 2*z, y + 4*z, hc, hz, he, hpos, hp, by omega, w, ?_⟩
    linear_combination -hn

private theorem positive_factors {n : ℕ} (h : 0 < a n)
    (hz : ¬ ∃ z d : ℤ, 0 < d ∧ d ∣ 8*z^2 ∧ d ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (d - 2*z)^2 - (8*z^2 / d - 4*z)^2)) :
    ∃ (c : ℕ) (z D E : ℤ), 0 < c ∧ (c : ℤ)^3 ≤ 3*n ∧ z^2 ≤ n ∧
      ((n % 4 = 1 ∨ n % 8 = 0) → Even c) ∧
      0 < D ∧ D*E = (c : ℤ)^3 + 8*z^2 ∧ D ≠ 2*z ∧
      IsSquare ((n : ℤ) - z^2 - (D - 2*z)^2 - (E - 4*z)^2) := by
  obtain ⟨c, z, D, E, hc, hb, he, hd, hp, hx, hs⟩ := factors h
  refine ⟨c, z, D, E, ?_, hc, hb, he, hd, hp, hx, hs⟩
  by_contra! hzero
  have hc0 : c = 0 := by omega
  simp only [hc0, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_add] at hp
  apply hz
  refine ⟨z, D, hd, ⟨E, hp.symm⟩, hx, ?_⟩
  rwa [Int.ediv_eq_of_eq_mul_right hd.ne' hp.symm]

/-- The two tests together are equivalent to the full positive-norm conjecture. -/
theorem tests_iff : H1 ∧ H2 ↔ ∀ n : ℕ, 0 < n → 0 < a n := by
  refine ⟨fun h => all_norms h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · intro n hn _ hr hz
    obtain ⟨c, z, D, E, hpos, hc, hb, he, hd, hp, hx, hs⟩ :=
      positive_factors (h n hn) hz
    obtain ⟨k, rfl⟩ := he hr
    have hk : ((k + k : ℕ) : ℤ)^3 = 8*(k : ℤ)^3 := by push_cast; ring
    rw [hk] at hc hp
    obtain ⟨u, v, d, e, hu, hv, huv, hd', hb', rfl, rfl⟩ :=
      split_two 3 D E ((k : ℤ)^3 + z^2) hd (by rw [hp]; ring)
    refine ⟨k, z, u, v, d, by omega, hc, hb, hu, hv, huv, hd', ⟨e, hb'.symm⟩, hx, ?_⟩
    rwa [Int.ediv_eq_of_eq_mul_right hd'.ne' hb'.symm]
  · intro n hn _ _ _ hz
    obtain ⟨c, z, D, E, hpos, hc, hb, _, hd, hp, hx, hs⟩ :=
      positive_factors (h n hn) hz
    refine ⟨c, z, D, hpos, hc, hb, hd, ⟨E, hp.symm⟩, hx, ?_⟩
    rwa [Int.ediv_eq_of_eq_mul_right hd.ne' hp.symm]

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1.H2 := by
  intro h₁ h₂ n hn
  exact all_norms h₁ h₂ n (by omega)

end OMA.R_oeis_a273875_R1_H2_R2

import OMAReductions.R_oeis_a273826_R1_H2_R1_H2_R1

/-!
# Proof of `H1` of `reductions/oeis-a273826.R1.H2.R1.H2.R1.lean`

`H1`: every `N = u^2 + 2 v^2` is `g^2`, `2 g^2`, `p g^2` or `2 p g^2` (`p` prime), or a product
`(b^2 + 2 c^2) (d^2 + 2 e^2)` with `b, c, d, e > 0`. (Reduction PR 303117 by @ddanila.)
Own proof (YevhenDiachenko0):
* write `u = g u'`, `v = g v'` with `gcd(u', v') = 1` and `M = u'^2 + 2 v'^2`, so `N = g^2 M`;
  with `w v' ≡ 1 (mod M)` we get `M ∣ (u' w)^2 + 2`;
* Lagrange-Gauss reduction of forms of discriminant `-8` (strong induction on the leading
  coefficient) shows that every positive divisor of `r^2 + 2` is `a^2 + 2 b^2`;
* write `N = s^2 k` with `k` squarefree. If `k` has at most one odd prime factor then
  `k ∈ {1, 2, p, 2p}`. Otherwise take distinct odd primes `p, q ∣ k`: `p` has odd valuation in
  `N`, so `p ∣ M`, and `N = p · (g^2 (M / p))` with both factors norms; `q` has odd valuation in
  `g^2 (M / p)`, so neither factor is a square or twice a square, and all four coordinates are
  nonzero.
-/

namespace OMA.W56_oeis_a273826_R1_H2_R1_H2_R1_H1

/-- Reduction of binary quadratic forms of discriminant `-8`: every form `(a, b, c)` with
`a > 0` and `b^2 - 4ac = -8` is `SL₂(ℤ)`-equivalent to `X^2 + 2 Y^2`. The matrix
`(α β; γ δ)` of determinant 1 is returned explicitly. -/
theorem reduce_disc_neg8 : ∀ a : ℕ, ∀ b c : ℤ, 0 < a → b ^ 2 - 4 * a * c = -8 →
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ X Y : ℤ,
      (a : ℤ) * (α * X + β * Y) ^ 2 + b * (α * X + β * Y) * (γ * X + δ * Y) +
        c * (γ * X + δ * Y) ^ 2 = X ^ 2 + 2 * Y ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b c ha hd
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  -- translate `b` into `(-a, a]`
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -(a : ℤ) < b + 2 * a * k ∧ b + 2 * a * k ≤ a := by
    have h2a : (2 * (a : ℤ)) ≠ 0 := by omega
    have hdiv := Int.mul_ediv_add_emod ((a : ℤ) - b) (2 * a)
    have hr0 := Int.emod_nonneg ((a : ℤ) - b) h2a
    have hr1 := Int.emod_lt_of_pos ((a : ℤ) - b) (by omega : (0 : ℤ) < 2 * a)
    exact ⟨((a : ℤ) - b) / (2 * a), by linarith, by linarith⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ, b + 2 * a * k = b' := ⟨_, rfl⟩
  rw [hb'] at hk1 hk2
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ, (a : ℤ) * k ^ 2 + b * k + c = c' := ⟨_, rfl⟩
  have hd' : b' ^ 2 - 4 * a * c' = -8 := by
    rw [← hb', ← hc']
    linear_combination hd
  -- it suffices to reduce the translated form `(a, b', c')`
  suffices H : ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ X Y : ℤ,
      (a : ℤ) * (α * X + β * Y) ^ 2 + b' * (α * X + β * Y) * (γ * X + δ * Y) +
        c' * (γ * X + δ * Y) ^ 2 = X ^ 2 + 2 * Y ^ 2 by
    obtain ⟨α, β, γ, δ, hdet, hM⟩ := H
    refine ⟨α + k * γ, β + k * δ, γ, δ, by linear_combination hdet, ?_⟩
    intro X Y
    rw [← hM X Y, ← hb', ← hc']
    ring
  by_cases hca : c' < a
  · -- swap to `(c', -b', a)` and recurse on `c' < a`
    have hc'pos : 0 < c' := by nlinarith [sq_nonneg b']
    have hcast : ((c'.toNat : ℕ) : ℤ) = c' := Int.toNat_of_nonneg hc'pos.le
    have hlt : c'.toNat < a := by omega
    obtain ⟨α, β, γ, δ, hdet, hM⟩ := ih c'.toNat hlt (-b') a (by omega)
      (by rw [hcast]; linear_combination hd')
    refine ⟨-γ, -δ, α, β, by linear_combination hdet, ?_⟩
    intro X Y
    have h := hM X Y
    rw [hcast] at h
    rw [← h]
    ring
  · -- reduced form: then `a = 1`, `b' = 0`, `c' = 2`
    rw [not_lt] at hca
    have hb2 : b' ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have h3 : 3 * (a : ℤ) ^ 2 ≤ 8 := by nlinarith
    have ha1 : (a : ℤ) ≤ 1 := by nlinarith
    have ha1' : (a : ℤ) = 1 := by omega
    rw [ha1'] at hk1 hk2 hd'
    have hb01 : b' = 0 ∨ b' = 1 := by omega
    rcases hb01 with hb0 | hb1
    · subst hb0
      have hc2 : c' = 2 := by linarith
      subst hc2
      refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
      intro X Y
      rw [ha1']
      ring
    · subst hb1
      omega

/-- Every positive divisor of `r^2 + 2` is `a^2 + 2 b^2`. -/
theorem norm_of_dvd (m : ℕ) (r : ℤ) (hm : 0 < m) (hdvd : (m : ℤ) ∣ r ^ 2 + 2) :
    ∃ a b : ℕ, m = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨α, β, γ, δ, hdet, hM⟩ :=
    reduce_disc_neg8 m (2 * r) t hm (by linear_combination 4 * ht)
  have h := hM δ (-γ)
  have e1 : α * δ + β * -γ = 1 := by linear_combination hdet
  have e2 : γ * δ + δ * -γ = 0 := by ring
  rw [e1, e2] at h
  refine ⟨δ.natAbs, γ.natAbs, ?_⟩
  have : ((δ.natAbs ^ 2 + 2 * γ.natAbs ^ 2 : ℕ) : ℤ) = m := by
    push_cast
    rw [sq_abs, sq_abs]
    linear_combination (-1 : ℤ) * h
  exact_mod_cast this.symm

/-- An odd prime of odd valuation forces both coordinates of `X = d^2 + 2 e^2` to be nonzero. -/
theorem pos_of_odd_val (X q d e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hX : Odd (padicValNat q X)) (hrep : X = d ^ 2 + 2 * e ^ 2) : 0 < d ∧ 0 < e := by
  have := Fact.mk hq
  have h2 : padicValNat q 2 = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  rw [Nat.odd_iff] at hX
  constructor
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · exfalso
      rcases Nat.eq_zero_or_pos e with he | he
      · rw [hrep, hd, he] at hX
        simp at hX
      · have : X = 2 * e ^ 2 := by rw [hrep, hd]; ring
        rw [this, padicValNat.mul (by norm_num) (by positivity), padicValNat.pow, h2] at hX
        omega
    · exact hd
  · rcases Nat.eq_zero_or_pos e with he | he
    · exfalso
      have : X = d ^ 2 := by rw [hrep, he]; ring
      rw [this, padicValNat.pow] at hX
      omega
    · exact he

/-- A prime factor of the squarefree part has odd valuation. -/
theorem val_odd (k s N q : ℕ) (hq : q.Prime) (hk : Squarefree k) (hN : N = s ^ 2 * k)
    (hN0 : N ≠ 0) (hqk : q ∣ k) : Odd (padicValNat q N) := by
  have := Fact.mk hq
  have hk0 : k ≠ 0 := hk.ne_zero
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hN0
    rw [hN]
    ring
  have h1 : 1 ≤ padicValNat q k := one_le_padicValNat_of_dvd hk0 hqk
  have h2 : padicValNat q k < 2 := by
    by_contra hc
    rw [not_lt] at hc
    have hdv : q ^ 2 ∣ k := (padicValNat_dvd_iff_le hk0).mpr hc
    have hu := hk q (by rw [← sq]; exact hdv)
    exact hq.one_lt.ne' (Nat.isUnit_iff.mp hu)
  rw [hN, padicValNat.mul (pow_ne_zero 2 hs0) hk0, padicValNat.pow]
  exact ⟨padicValNat q s, by omega⟩

/-- A squarefree number with at most one odd prime factor is `1`, `2`, `p` or `2p`. -/
theorem sqfree_cases (k : ℕ) (hk : Squarefree k)
    (H : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ∣ k ∧ q ∣ k) :
    k = 1 ∨ k = 2 ∨ ∃ p, p.Prime ∧ (k = p ∨ k = 2 * p) := by
  obtain ⟨o, ho, hko⟩ : ∃ o, ¬ 2 ∣ o ∧ (k = o ∨ k = 2 * o) := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨j, ?_, Or.inr (by omega)⟩
      rintro ⟨i, hi⟩
      have hu := hk 2 ⟨i, by omega⟩
      exact absurd (Nat.isUnit_iff.mp hu) (by norm_num)
    · exact ⟨k, by omega, Or.inl rfl⟩
  have hok : o ∣ k := by
    rcases hko with h | h
    · rw [h]
    · rw [h]; exact dvd_mul_left o 2
  have hoSq : Squarefree o := hk.squarefree_of_dvd hok
  have hop : o = 1 ∨ o.Prime := by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hne1, hnp⟩ := hne
    have hpm := Nat.minFac_prime hne1
    obtain ⟨j, hj⟩ := Nat.minFac_dvd o
    have hj1 : j ≠ 1 := by
      intro h
      rw [h, mul_one] at hj
      exact hnp (hj ▸ hpm)
    have hqm := Nat.minFac_prime hj1
    have hqo : j.minFac ∣ o := by
      rw [hj]
      exact Dvd.dvd.mul_left (Nat.minFac_dvd j) _
    have hpo : o.minFac ∣ o := Nat.minFac_dvd o
    have hp2 : o.minFac ≠ 2 := fun h => ho (h ▸ hpo)
    have hq2 : j.minFac ≠ 2 := fun h => ho (h ▸ hqo)
    have hpq : o.minFac = j.minFac := by
      by_contra hpq
      exact H ⟨o.minFac, j.minFac, hpm, hqm, hpq, hp2, hq2, dvd_trans hpo hok,
        dvd_trans hqo hok⟩
    have hsq : o.minFac * o.minFac ∣ o := by
      conv_rhs => rw [hj]
      exact Nat.mul_dvd_mul_left _ (hpq ▸ Nat.minFac_dvd j)
    exact hpm.one_lt.ne' (Nat.isUnit_iff.mp (hoSq _ hsq))
  rcases hop with h1 | hp <;> rcases hko with h | h
  · left; omega
  · right; left; omega
  · right; right; exact ⟨o, hp, Or.inl h⟩
  · right; right; exact ⟨o, hp, Or.inr h⟩

theorem main : OMA.R_oeis_a273826_R1_H2_R1_H2_R1.H1 := by
  intro u v
  obtain ⟨N, hN⟩ : ∃ N, u ^ 2 + 2 * v ^ 2 = N := ⟨_, rfl⟩
  rw [hN]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · left
    exact ⟨0, Or.inl (by rw [hN0]; ring)⟩
  have hgpos : 0 < Nat.gcd u v := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rcases Nat.eq_zero_or_pos v with hv0 | hv0
      · exfalso
        rw [hu0, hv0] at hN
        omega
      · rw [Nat.gcd_comm]
        exact Nat.gcd_pos_of_pos_left u hv0
    · exact Nat.gcd_pos_of_pos_left v hu0
  obtain ⟨g, u', v', hg0, hcop, hu, hv⟩ := Nat.exists_coprime' hgpos
  obtain ⟨M, hM⟩ : ∃ M, u' ^ 2 + 2 * v' ^ 2 = M := ⟨_, rfl⟩
  have hNgM : N = g ^ 2 * M := by
    rw [← hN, ← hM, hu, hv]
    ring
  have hg0' : g ≠ 0 := hg0.ne'
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hNgM
    omega
  -- a square root of `-2` modulo `M`
  have hMZ : (M : ℤ) = (u' : ℤ) ^ 2 + 2 * (v' : ℤ) ^ 2 := by
    rw [← hM]
    push_cast
    ring
  have hcopZ : IsCoprime (v' : ℤ) (M : ℤ) := by
    have h1 : IsCoprime (v' : ℤ) (u' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have h3 : IsCoprime (v' : ℤ) ((u' : ℤ) ^ 2 + (v' : ℤ) * (2 * v')) :=
      h1.pow_right.add_mul_left_right (2 * (v' : ℤ))
    have e : (M : ℤ) = (u' : ℤ) ^ 2 + (v' : ℤ) * (2 * v') := by
      rw [hMZ]
      ring
    rw [e]
    exact h3
  obtain ⟨w, t, hwt⟩ := hcopZ
  have hroot : (M : ℤ) ∣ ((u' : ℤ) * w) ^ 2 + 2 :=
    ⟨w ^ 2 + 2 * t * (1 + w * v'), by linear_combination (-2 * (1 + w * (v' : ℤ))) * hwt - w ^ 2 * hMZ⟩
  have hrep : ∀ D : ℕ, 0 < D → D ∣ M → ∃ a b : ℕ, D = a ^ 2 + 2 * b ^ 2 := by
    intro D hD hDM
    exact norm_of_dvd D _ hD (dvd_trans (Int.natCast_dvd_natCast.mpr hDM) hroot)
  -- squarefree part
  obtain ⟨k, s, hks, hk⟩ := Nat.sq_mul_squarefree N
  by_cases H : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ∣ k ∧ q ∣ k
  · right
    obtain ⟨p, q, hp, hq, hpq, hp2, hq2, hpk, hqk⟩ := H
    have hvp := val_odd k s N p hp hk hks.symm hNpos.ne' hpk
    have hvq := val_odd k s N q hq hk hks.symm hNpos.ne' hqk
    have := Fact.mk hp
    have := Fact.mk hq
    have hpM : p ∣ M := by
      by_contra hnd
      have h0 : padicValNat p M = 0 := padicValNat.eq_zero_of_not_dvd hnd
      rw [hNgM, padicValNat.mul (pow_ne_zero 2 hg0') hM0, padicValNat.pow, h0,
        Nat.odd_iff] at hvp
      omega
    obtain ⟨B, hB⟩ := hpM
    have hB0 : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · exact absurd (by rw [hB, h, mul_zero]) hM0
      · exact h
    obtain ⟨b, c, hbc⟩ := hrep p hp.pos ⟨B, hB⟩
    obtain ⟨d, e, hde⟩ := hrep B hB0 ⟨p, by rw [hB, mul_comm]⟩
    have hX : N = p * (g ^ 2 * B) := by
      rw [hNgM, hB]
      ring
    have hX0 : g ^ 2 * B ≠ 0 := by positivity
    have hvqX : Odd (padicValNat q (g ^ 2 * B)) := by
      have hqp : padicValNat q p = 0 :=
        padicValNat.eq_zero_of_not_dvd
          (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
      rw [hX, padicValNat.mul hp.ne_zero hX0, hqp, zero_add] at hvq
      exact hvq
    have hpos1 := pos_of_odd_val p p b c hp hp2 (by rw [padicValNat_self]; exact odd_one) hbc
    have hrepX : g ^ 2 * B = (g * d) ^ 2 + 2 * (g * e) ^ 2 := by
      rw [hde]
      ring
    have hpos2 := pos_of_odd_val _ q (g * d) (g * e) hq hq2 hvqX hrepX
    exact ⟨b, c, g * d, g * e, hpos1.1, hpos1.2, hpos2.1, hpos2.2, by rw [hX, ← hbc, ← hrepX]⟩
  · left
    rcases sqfree_cases k hk H with h1 | h2 | ⟨p, hp, h3 | h4⟩
    · exact ⟨s, Or.inl (by rw [← hks, h1]; ring)⟩
    · exact ⟨s, Or.inr (Or.inl (by rw [← hks, h2]; ring))⟩
    · exact ⟨s, Or.inr (Or.inr ⟨p, hp, Or.inl (by rw [← hks, h3]; ring)⟩)⟩
    · exact ⟨s, Or.inr (Or.inr ⟨p, hp, Or.inr (by rw [← hks, h4]; ring)⟩)⟩

end OMA.W56_oeis_a273826_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a273826_R1_H2_R1_H2_R1.H1 :=
  OMA.W56_oeis_a273826_R1_H2_R1_H2_R1_H1.main

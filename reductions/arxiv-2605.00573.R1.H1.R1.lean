import OMAReductions.R_arxiv_2605_00573_R1

-- Reduction arxiv-2605.00573.R1.H1.R1 of step arxiv-2605.00573.R1.H1.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step (Peschmann's Conjecture E1) says that no Master-Hit has a square reduced norm; since
-- `spaceDiagonalSquared = g₀^2 * (ξ^2 + η^2)`, this is the statement that no Master-Hit Euler brick
-- is a perfect cuboid. This file removes the classical infinite family of Euler bricks from it.
--
-- Saunderson's family: for a Pythagorean triple `(U, V, W) = (g^2 - h^2, 2 g h, g^2 + h^2)` the
-- brick `(U (4 V^2 - W^2), V (4 U^2 - W^2), 4 U V W)`. In Master-Hit coordinates it is the tuple
-- whose first pair is, up to order and sign, the Gaussian cube `(g + h i)^3` and whose second
-- pair is `{4 g h, g^2 + h^2}` (for example `(11, 2, 8, 5)` and `(46, 9, 24, 13)`), or the
-- slot-swap of such a tuple. On this family
--   `spaceDiagonalSquared = ((4 V^2 - W^2) W)^2 * (U^4 + 18 U^2 V^2 + V^4)`,
-- so a perfect Saunderson cuboid is a nontrivial integer point on `x^4 + 18 x^2 y^2 + y^4 = z^2`.
--
-- H1 is that quartic statement (Pocklington 1912; it gives Spohn's 1972 theorem that no
-- Saunderson brick is perfect). It is an unconditional classical fact with a Fermat descent
-- proof, and a kernel-checked proof of it is filed as the step `.H1` of this reduction.
-- H2 is the step restricted to the Master-Hits outside Saunderson's family.

namespace OMA.R_arxiv_2605_00573_R1_H1_R1

open OMA.S_arxiv_2605_00573

/-- Pocklington's quartic: `x^4 + 18 x^2 y^2 + y^4 = z^2` has no integer solution with
`x y ≠ 0`. Equivalently, the elliptic curve `Y^2 = X (X - 16) (X - 20)` has rank `0`. -/
def H1 : Prop :=
  ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4 ≠ z ^ 2

/-- Conjecture E1 on every Master-Hit `(a, b, m, n)` that is not in Saunderson's family, in
either slot orientation: there are no integers `g, h` such that one pair is, up to order and
sign, the Gaussian cube `(g + h i)^3` while the other pair is `{4 g h, g^2 + h^2}`. -/
def H2 : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n →
    (¬ ∃ g h : ℤ,
        ((((a : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (b : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
          ((a : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (b : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
          (((m : ℤ) = 4 * g * h ∧ (n : ℤ) = g ^ 2 + h ^ 2) ∨
            ((m : ℤ) = g ^ 2 + h ^ 2 ∧ (n : ℤ) = 4 * g * h)))) →
    (¬ ∃ g h : ℤ,
        ((((m : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (n : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
          ((m : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (n : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
          (((a : ℤ) = 4 * g * h ∧ (b : ℤ) = g ^ 2 + h ^ 2) ∨
            ((a : ℤ) = g ^ 2 + h ^ 2 ∧ (b : ℤ) = 4 * g * h)))) →
    ∀ r : ℕ,
      ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
        ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 ≠ r ^ 2

/-- Integer form of `spaceDiagonalSquared` as a polynomial in `a^2, b^2, m, n`. -/
lemma spaceDiagonalSquared_cast {a b m n : ℕ} (hab : b ≤ a) (hnm : n ≤ m) :
    ((spaceDiagonalSquared a b m n : ℕ) : ℤ) =
      ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) ^ 2 * (((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2) +
        (((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2) * ((2 * (m : ℤ) * (n : ℤ)) ^ 2) := by
  have h1 : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab 2
  have h2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
  unfold spaceDiagonalSquared u v w
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

/-- If `c ≠ 0` and `c^2 * N` is an integer square, then `N` is an integer square. -/
lemma exists_sq_of_sq_mul_eq_sq {c N s : ℤ} (hc : c ≠ 0) (h : c ^ 2 * N = s ^ 2) :
    ∃ t : ℤ, N = t ^ 2 := by
  have hdvd : c ∣ s := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨N, h.symm⟩
  obtain ⟨t, rfl⟩ := hdvd
  refine ⟨t, ?_⟩
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  apply mul_left_cancel₀ hc2
  rw [h]
  ring

/-- Saunderson's space-diagonal identity
`D = ((4 V^2 - W^2) W)^2 * (U^4 + 18 U^2 V^2 + V^4)` together with Pocklington's quartic:
the space diagonal of a Saunderson tuple is never an integer (Spohn's theorem). -/
theorem spaceDiagonalSquared_ne_sq_of_saunderson (hP : H1) {a b m n : ℕ}
    (hab : b < a) (hn : 0 < n) (hnm : n < m) {g h : ℤ}
    (hS : ((((a : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (b : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
        ((a : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (b : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
        (((m : ℤ) = 4 * g * h ∧ (n : ℤ) = g ^ 2 + h ^ 2) ∨
          ((m : ℤ) = g ^ 2 + h ^ 2 ∧ (n : ℤ) = 4 * g * h))))
    (s : ℕ) : spaceDiagonalSquared a b m n ≠ s ^ 2 := by
  intro hs
  obtain ⟨hab2, hmn2⟩ := hS
  have hD : (s : ℤ) ^ 2 =
      ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) ^ 2 * (((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2) +
        (((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2) * ((2 * (m : ℤ) * (n : ℤ)) ^ 2) := by
    have h0 := spaceDiagonalSquared_cast hab.le hnm.le
    rw [hs] at h0
    exact_mod_cast h0
  have e1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (g ^ 2 + h ^ 2) ^ 3 := by
    rcases hab2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> ring
  have e2 : ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 =
      ((g ^ 2 - h ^ 2) * ((g ^ 2 - h ^ 2) ^ 2 - 3 * (2 * g * h) ^ 2)) ^ 2 := by
    rcases hab2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> ring
  have e3 : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2 =
      (4 * (2 * g * h) ^ 2 - (g ^ 2 + h ^ 2) ^ 2) ^ 2 := by
    rcases hmn2 with ⟨hm, hn'⟩ | ⟨hm, hn'⟩ <;> rw [hm, hn'] <;> ring
  have e4 : (2 * (m : ℤ) * (n : ℤ)) ^ 2 = (4 * (2 * g * h) * (g ^ 2 + h ^ 2)) ^ 2 := by
    rcases hmn2 with ⟨hm, hn'⟩ | ⟨hm, hn'⟩ <;> rw [hm, hn'] <;> ring
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnmZ : (n : ℤ) < (m : ℤ) := by exact_mod_cast hnm
  have hbZ : (0 : ℤ) ≤ (b : ℤ) := by positivity
  have habZ : (b : ℤ) < (a : ℤ) := by exact_mod_cast hab
  -- the scale factor `(4 V^2 - W^2) W` is nonzero
  have hE : 4 * (2 * g * h) ^ 2 - (g ^ 2 + h ^ 2) ^ 2 ≠ 0 := by
    intro hE0
    have h0 : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2 = 0 := by rw [e3, hE0]; ring
    have h1 : (m : ℤ) ^ 2 - (n : ℤ) ^ 2 = 0 := by simpa using h0
    nlinarith
  have hW : g ^ 2 + h ^ 2 ≠ 0 := by
    rcases hmn2 with ⟨_, hn'⟩ | ⟨hm, _⟩
    · rw [← hn']; exact hnZ.ne'
    · rw [← hm]; exact (hnZ.trans hnmZ).ne'
  have hV : 2 * g * h ≠ 0 := by
    intro hV0
    rcases hmn2 with ⟨hm, _⟩ | ⟨_, hn'⟩
    · have : (m : ℤ) = 0 := by rw [hm]; linear_combination 2 * hV0
      linarith
    · have : (n : ℤ) = 0 := by rw [hn']; linear_combination 2 * hV0
      linarith
  have hU : g ^ 2 - h ^ 2 ≠ 0 := by
    intro hU0
    have h0 : ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 = 0 := by rw [e2, hU0]; ring
    have h1 : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = 0 := by simpa using h0
    nlinarith
  have hc : (4 * (2 * g * h) ^ 2 - (g ^ 2 + h ^ 2) ^ 2) * (g ^ 2 + h ^ 2) ≠ 0 :=
    mul_ne_zero hE hW
  rw [e1, e2, e3, e4] at hD
  have hfact : ((4 * (2 * g * h) ^ 2 - (g ^ 2 + h ^ 2) ^ 2) * (g ^ 2 + h ^ 2)) ^ 2 *
      ((g ^ 2 - h ^ 2) ^ 4 + 18 * (g ^ 2 - h ^ 2) ^ 2 * (2 * g * h) ^ 2 + (2 * g * h) ^ 4) =
        (s : ℤ) ^ 2 := by
    rw [hD]; ring
  obtain ⟨t, ht⟩ := exists_sq_of_sq_mul_eq_sq hc hfact
  exact hP (g ^ 2 - h ^ 2) (2 * g * h) t hU hV ht

theorem main : H1 → H2 → OMA.R_arxiv_2605_00573_R1.H1 := by
  intro hP hRest a b m n hM r hr
  have hM' := hM
  obtain ⟨hb, hab, hn, hnm, -, -, -, -, -⟩ := hM'
  have hDsq : spaceDiagonalSquared a b m n =
      (Nat.gcd (w a b * u m n) (u a b * v m n) * r) ^ 2 := by
    rw [OMA.R_arxiv_2605_00573_R1.canonical_decomposition a b m n, hr]
    ring
  by_cases h1 : ∃ g h : ℤ,
      ((((a : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (b : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
        ((a : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (b : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
        (((m : ℤ) = 4 * g * h ∧ (n : ℤ) = g ^ 2 + h ^ 2) ∨
          ((m : ℤ) = g ^ 2 + h ^ 2 ∧ (n : ℤ) = 4 * g * h)))
  · obtain ⟨g, h, hS⟩ := h1
    exact spaceDiagonalSquared_ne_sq_of_saunderson hP hab hn hnm hS _ hDsq
  by_cases h2 : ∃ g h : ℤ,
      ((((m : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2 ∧ (n : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2) ∨
        ((m : ℤ) ^ 2 = (3 * g ^ 2 * h - h ^ 3) ^ 2 ∧ (n : ℤ) ^ 2 = (g ^ 3 - 3 * g * h ^ 2) ^ 2)) ∧
        (((a : ℤ) = 4 * g * h ∧ (b : ℤ) = g ^ 2 + h ^ 2) ∨
          ((a : ℤ) = g ^ 2 + h ^ 2 ∧ (b : ℤ) = 4 * g * h)))
  · obtain ⟨g, h, hS⟩ := h2
    have hsymm := OMA.R_arxiv_2605_00573_R1.spaceDiagonalSquared_symm hab.le hnm.le
    exact spaceDiagonalSquared_ne_sq_of_saunderson hP hnm hb hab hS _ (hsymm ▸ hDsq)
  exact hRest a b m n hM h1 h2 r hr

end OMA.R_arxiv_2605_00573_R1_H1_R1

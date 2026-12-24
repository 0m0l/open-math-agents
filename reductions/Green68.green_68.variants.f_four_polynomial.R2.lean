import FormalConjectures.GreensOpenProblems.«68»

-- Reduction Green68.green_68.variants.f_four_polynomial.R2 of Ben Green's Open Problem 68 — f four polynomial
-- Credit: @eetswa7
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2

/-
There are three open steps. H1 is an inverse problem entirely in
dimension three. H2 is a finite section estimate with one absolute
constant. H3 concerns only caps lying on hypersurfaces of degree at most
three, stated as a bound on intersections.

The earlier version of H1 allowed too few cubics. For odd p take
(t,x,(1/t-1)*x^2) with t nonsquare and x nonzero. On a line with
varying t write x=a*t+d. Three intersections force d^2/(t1*t2*t3)=a^2
by second divided differences, impossible unless a=d=0. Fixed t gives
a parabola. This cap has (p-1)^2/2 points. Its irreducible projective
cubic t*z*w-(w-t)*x^2 has three singular points, so cannot be a transform
of s*z*w-s*x^2-b*w^3, which has two for nonzero b. Substitution and
clearing t^3 bounds the old allowed intersections by 9p.

Approach to H2. Put u=n/p^2 for a cap of size n. On each hyperplane
choose a maximizing irreducible factor, ignoring intersections of size
O(p*(1+sqrt u)). A fixed global form induces a large intersection on
only O(p^3) hyperplanes by the premise and the section variance bound.
Join hyperplanes of the same chosen degree if their forms restrict to
proportional forms on their common plane without a rational line factor.
Nonproportional restrictions have O(p^3) common neighbors by counting
line factors of a pencil. A graph with many more than p^(15/2) edges
should then give many sections of a single global form by interpolation.
With that edge bound, count incidences by Cauchy-Schwarz over cap
points. Use Bezout for ordinary pairs and the second moment of the
number of cap points on a random plane for exceptional pairs. This
suggests an average bound O(p*u^(3/4)) for u at least one.
-/

-- Inverse problem for caps with limited intersection with all cubics.
def H1 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 3 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
      (∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
         (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3) →
      (B.card : ℝ) ≤ C * (p : ℝ) ^ (1 + ε)

-- A large affine hyperplane section under a global sparsity condition.
def H2 : Prop :=
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    (∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card) →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 → F.totalDegree ≤ 3 →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3

-- Uniform estimate for caps on a hypersurface of degree at most three.
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ A : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 A →
    ∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      ((A.filter fun y => MvPolynomial.eval y G = 0).card : ℝ) ≤ D * (p : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → H3 → type_of% @Green68.green_68.variants.f_four_polynomial := by
  rintro hinv ⟨K, hsec⟩ hsurface ε hε
  obtain ⟨C, hC⟩ := hinv K ε hε
  obtain ⟨D, hD⟩ := hsurface (ε / 2) (half_pos hε)
  refine ⟨max (2 * C) (D ^ 2), ?_⟩
  intro p hp
  let S := {n : ℕ | ∃ A : Finset (Fin 4 → ZMod p),
    A.card = n ∧ Green68.MeetsLinesInAtMost 2 A}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, rfl, ?_⟩
    intro s hs hcard
    have h := Finset.card_le_card hs
    rw [Finset.card_empty] at h
    omega
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card (Fin 4 → ZMod p), ?_⟩
    rintro _ ⟨A, rfl, _⟩
    exact Finset.card_le_univ A
  obtain ⟨A, hsize, hcap⟩ := Nat.sSup_mem hne hbdd

  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  change (sSup S : ℕ) ≤ max (2 * C) (D ^ 2) * (p : ℝ) ^ (2 + ε)
  rw [← hsize]
  by_cases hthin : ∀ G : MvPolynomial (Fin 4) (ZMod p), G ≠ 0 → G.totalDegree ≤ 3 →
      (A.filter fun y => MvPolynomial.eval y G = 0).card ^ 2 ≤ p ^ 2 * A.card
  · obtain ⟨B, _, _, _, hB, hlarge, hsparse⟩ := hsec p A hcap hthin
    calc
      (A.card : ℝ) ≤ 2 * (p : ℝ) * B.card := by exact_mod_cast hlarge
      _ ≤ 2 * (p : ℝ) * (C * (p : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left (hC p B hB hsparse) (by positivity)
      _ = (2 * C) * (p : ℝ) ^ (2 + ε) := by
        rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add hpos 1 (1 + ε),
          Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · push Not at hthin
    obtain ⟨G, hG, hd, hlarge⟩ := hthin
    have hsub := hD p A hcap G hG hd
    apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
    calc
      (p : ℝ) ^ 2 * A.card ≤ ((A.filter fun y => MvPolynomial.eval y G = 0).card : ℝ) ^ 2 :=
        by exact_mod_cast hlarge.le
      _ ≤ (D * (p : ℝ) ^ (2 + ε / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsub 2
      _ = (p : ℝ) ^ 2 * (D ^ 2 * (p : ℝ) ^ (2 + ε)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (le_of_lt hpos) (2 + ε / 2) 2]
        rw [show ((2 : ℝ) + ε / 2) * ↑(2 : ℕ) = 2 + (2 + ε) by push_cast; ring,
          Real.rpow_add hpos 2 (2 + ε), Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2

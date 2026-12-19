import OMAReductions.R_mo_200605_R1_H1_R1

/-!
# Fifth-power classes and a family of represented multipliers

The valuation floor root supplies the scaling factors explicitly. The family
uses the factorization of t⁵+1 with t=2M−1 and gives an unbounded collection
of fifth-power-free represented integers when M varies through the primes above five.
-/
private theorem root_val (x p : ℕ) :
    (Nat.floorRoot 5 x).factorization p = x.factorization p / 5 := by
  rw [Nat.factorization_floorRoot]
  rfl

private theorem scaled_val (s x p : ℕ) (hs : 0 < s) (hx : 0 < x) :
    (s ^ 5 * x).factorization p = 5 * s.factorization p + x.factorization p := by
  simp [Nat.factorization_mul (pow_ne_zero _ hs.ne') hx.ne', Nat.factorization_pow]

private theorem scale_iff : OMA.R_mo_200605_R1_H1_R1.H1 := by
  intro x y hx hy
  constructor
  · intro vals
    have rx : 0 < Nat.floorRoot 5 x := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hx.ne'⟩)
    have ry : 0 < Nat.floorRoot 5 y := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hy.ne'⟩)
    refine ⟨_, _, ry, rx, Nat.eq_of_factorization_eq (by positivity) (by positivity) ?_⟩
    intro p
    rw [scaled_val _ _ _ ry hx, scaled_val _ _ _ rx hy, root_val, root_val]
    by_cases hp : p.Prime
    · have h : x.factorization p % 5 = y.factorization p % 5 := vals p hp
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro ⟨s, t, hs, ht, eq⟩ p _
    have h := congrArg (fun m : ℕ => m.factorization p) eq
    change (s ^ 5 * x).factorization p = (t ^ 5 * y).factorization p at h
    rw [scaled_val _ _ _ hs hx, scaled_val _ _ _ ht hy] at h
    change x.factorization p % 5 = y.factorization p % 5
    omega

theorem OMA.solution : OMA.R_mo_200605_R1_H1_R1.H1 := scale_iff

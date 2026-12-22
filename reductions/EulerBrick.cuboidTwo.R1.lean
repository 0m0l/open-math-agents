import FormalConjectures.Wikipedia.EulerBrick

-- Reduction EulerBrick.cuboidTwo.R1 of Open questions regarding the existence of Euler bricks — cuboidTwo

/-!
# Second cuboid conjecture: Capelli lift, integer roots, quadratic factors

The second cuboid polynomial of Sharipov (arXiv:1108.5348) is even, so it is `Q(X ^ 2)` for a
monic integer quintic `Q` (the polynomial written out in `H1`, `H2`, `H3`).

* `H1` (Capelli lift, provable): for positive `a ≠ b`, irreducibility of the quintic `Q` implies
  irreducibility of the degree ten polynomial. The reason is that `Q(-b^4) > 0 > Q(0)`, so `Q`
  has a negative real root, which is not a square in its number field. The argument is the one of
  the merged reduction `EulerBrick.cuboidThree.R1`.
* `H2` (open): for coprime positive `a ≠ b` the quintic `Q` has no integer root.
* `H3` (open): for coprime positive `a ≠ b` the quintic `Q` has no monic quadratic divisor in
  `ℤ[X]`.

`main` does the degree bookkeeping: a nontrivial factorisation of a monic quintic over `ℤ` has a
monic factor of degree one or two, and a monic linear factor is an integer root. Together `H2` and
`H3` are equivalent to irreducibility of `Q`, which is the open core; nothing is known to me
that settles either of them in general.
-/

namespace OMA.R_EulerBrick_cuboidTwo_R1

open Polynomial

def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b →
    Irreducible (X ^ 5 + C (((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2) : ℤ)) * X ^ 4
      + C ((b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8 : ℤ)) * X ^ 3
      - C ((a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
        + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8) : ℤ)) * X ^ 2
      - C ((a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2) : ℤ)) * X
      - C ((b ^ 10 * a ^ 10 : ℤ)) : ℤ[X]) →
    EulerBrick.CuboidTwoFor a b

def H2 : Prop :=
  ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → a ≠ b → ∀ r : ℤ,
    r ^ 5 + ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2) : ℤ) * r ^ 4
      + (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8 : ℤ) * r ^ 3
      - (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
        + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8) : ℤ) * r ^ 2
      - (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2) : ℤ) * r
      - (b ^ 10 * a ^ 10 : ℤ) ≠ 0

def H3 : Prop :=
  ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    ∀ p : ℤ[X], p.Monic → p.natDegree = 2 →
    ¬ p ∣ (X ^ 5 + C (((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2) : ℤ)) * X ^ 4
      + C ((b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8 : ℤ)) * X ^ 3
      - C ((a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
        + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8) : ℤ)) * X ^ 2
      - C ((a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2) : ℤ)) * X
      - C ((b ^ 10 * a ^ 10 : ℤ)) : ℤ[X])

lemma quintic_specs (c4 c3 c2 c1 c0 : ℤ) :
    (X ^ 5 + C c4 * X ^ 4 + C c3 * X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0 : ℤ[X]).Monic ∧
    (X ^ 5 + C c4 * X ^ 4 + C c3 * X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0 : ℤ[X]).natDegree = 5 :=
  ⟨by monicity!, by compute_degree!⟩

lemma monic_divisor_of_dvd {f p : ℤ[X]} (hf : f.Monic) (hp : p ∣ f) :
    ∃ g : ℤ[X], g.Monic ∧ g.natDegree = p.natDegree ∧ g ∣ f := by
  obtain ⟨q, hq⟩ := hp
  have hu : IsUnit p.leadingCoeff :=
    IsUnit.of_mul_eq_one q.leadingCoeff (by rw [← leadingCoeff_mul, ← hq, hf.leadingCoeff])
  rcases Int.isUnit_iff.mp hu with hpos | hneg
  · exact ⟨p, hpos, rfl, ⟨q, hq⟩⟩
  · exact ⟨-p, by simp [Monic, hneg], by simp, neg_dvd.mpr ⟨q, hq⟩⟩

lemma irreducible_of_no_small_divisors {f : ℤ[X]} (hm : f.Monic)
    (hd : f.natDegree = 5)
    (h : ∀ p : ℤ[X], p.Monic → 0 < p.natDegree → p.natDegree ≤ 2 → ¬ p ∣ f) :
    Irreducible f := by
  refine irreducible_iff.mpr ⟨not_isUnit_of_natDegree_pos f (by omega), ?_⟩
  intro p q heq
  by_contra! hu
  have hp : p ∣ f := ⟨q, heq⟩
  have hq : q ∣ f := ⟨p, heq.trans (mul_comm p q)⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (heq.trans (zero_mul q))
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hm.ne_zero (heq.trans (mul_zero p))
  have hpdeg := natDegree_pos_of_not_isUnit_of_dvd_monic hm hu.1 hp
  have hqdeg := natDegree_pos_of_not_isUnit_of_dvd_monic hm hu.2 hq
  have hsum : p.natDegree + q.natDegree = 5 := by rw [← natDegree_mul hp0 hq0, ← heq, hd]
  obtain ⟨g, hg, hpos, hsmall⟩ : ∃ g : ℤ[X], g ∣ f ∧ 0 < g.natDegree ∧ g.natDegree ≤ 2 := by
    by_cases hpSmall : p.natDegree ≤ 2
    · exact ⟨p, hp, hpdeg, hpSmall⟩
    · exact ⟨q, hq, hqdeg, by omega⟩
  obtain ⟨g', hm', hd', hg'⟩ := monic_divisor_of_dvd hm hg
  exact h g' hm' (by rwa [hd']) (by rwa [hd']) hg'

theorem main : H1 → H2 → H3 → type_of% @EulerBrick.cuboidTwo := by
  intro hlift hroot hquad a b hcop ha hb hab
  apply hlift a b ha hb hab
  obtain ⟨hm, hd⟩ := quintic_specs ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2))
    (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8)
    (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8))
    (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) (b ^ 10 * a ^ 10)
  apply irreducible_of_no_small_divisors hm hd
  intro p hpMonic hpPos hpSmall
  have hpDeg : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
  rcases hpDeg with hpDeg | hpDeg
  · intro hpDvd
    have hr : p.IsRoot (-p.coeff 0) := by
      rw [hpMonic.eq_X_add_C hpDeg]
      simp
    have hEval := (hr.dvd hpDvd).eq_zero
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hEval
    exact hroot a b hcop ha hb hab _ hEval
  · exact hquad a b hcop ha hb hab p hpMonic hpDeg

end OMA.R_EulerBrick_cuboidTwo_R1

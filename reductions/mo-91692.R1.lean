import OMAStatements.S_mo_91692

/-!
# Gaussian primes on lines through a Gaussian prime: vertical lines, and the axis

The question asks whether every horizontal or vertical line through a Gaussian prime carries
infinitely many Gaussian primes. The statement contains Landau's fourth problem (the line
`{1 + ki}` through `1 + i`), and its two conjuncts are linked by the rotation `z ↦ iz`, which
maps Gaussian primes to Gaussian primes and vertical lines to horizontal lines. The split
peels off what is elementary or symmetric:

* `H1` (the open core): through every Gaussian prime `a + bi` with `a ≠ 0`, the vertical line
  `{a + ki}` carries infinitely many Gaussian primes.
* `H2` (elementary): the real axis carries infinitely many Gaussian primes, that is, infinitely
  many rational primes are `3` mod `4` (Euclid's argument for `4k - 1`).

`main` proves the statement from these. Horizontal lines off the axis are `H1` applied to the
rotated prime `i (a + bi) = -b + ai`. The lines along the axes are `H2`: the vertical line
through a prime of the imaginary axis is the image of the real axis under `z ↦ iz`, and a
horizontal line through such a prime is `H1` applied to the real prime `-i (bi) = b`.
Multiplication by the units `i` and `-i` transports primality.
-/

namespace OMA.R_mo_91692_R1

/-- Multiplication by `i` in coordinates: `(x + yi) i = -y + xi`. -/
private lemma mk_mul_i (x y : ℤ) :
    ((⟨x, y⟩ : GaussianInt) * (⟨0, 1⟩ : GaussianInt)) = ⟨-y, x⟩ := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- `i` is a unit of the Gaussian integers. -/
private lemma isUnit_i : IsUnit (⟨0, 1⟩ : GaussianInt) := by
  have h1 : (⟨0, 1⟩ : GaussianInt) * (⟨0, -1⟩ : GaussianInt) = 1 := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  exact isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, h1⟩

/-- Multiplication by `-i` in coordinates: `(x + yi) (-i) = y - xi`. -/
private lemma mk_mul_neg_i (x y : ℤ) :
    ((⟨x, y⟩ : GaussianInt) * (-(⟨0, 1⟩ : GaussianInt))) = ⟨y, -x⟩ := by
  have hn : -(⟨0, 1⟩ : GaussianInt) = ⟨0, -1⟩ := by ext <;> simp
  rw [hn]
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- The preimage of an infinite set of integers under negation is infinite. -/
private lemma infinite_neg_preimage {S : Set ℤ} (h : S.Infinite) :
    (fun k : ℤ => -k) ⁻¹' S |>.Infinite :=
  h.preimage fun x _ => ⟨-x, neg_neg x⟩

/-- The open core: through every Gaussian prime `a + bi` with `a ≠ 0`, the vertical line
`{a + ki : k ∈ ℤ}` carries infinitely many Gaussian primes. -/
def H1 : Prop := ∀ a b : ℤ, Prime (⟨a, b⟩ : GaussianInt) → a ≠ 0 →
  {k : ℤ | Prime (⟨a, k⟩ : GaussianInt)}.Infinite

/-- The axis: infinitely many rational integers are Gaussian primes. -/
def H2 : Prop := {k : ℤ | Prime (⟨k, 0⟩ : GaussianInt)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_91692.main := by
  intro h1 h2 a b hp
  have hu_i : IsUnit ((⟨0, 1⟩ : GaussianInt)) := isUnit_i
  have hu_neg_i : IsUnit (-(⟨0, 1⟩ : GaussianInt)) := isUnit_i.neg
  rcases eq_or_ne a 0 with ha | ha
  · -- the prime lies on the imaginary axis
    subst ha
    have hb : b ≠ 0 := by
      intro hb
      apply hp.ne_zero
      subst hb
      ext <;> simp
    -- the vertical line is the image of the real axis under z ↦ iz
    have hvert : {k : ℤ | Prime ((⟨0, k⟩ : GaussianInt))} =
        {k : ℤ | Prime ((⟨k, 0⟩ : GaussianInt))} := by
      apply Set.ext
      intro k
      simp only [Set.mem_ofPred]
      have hk : (⟨k, 0⟩ : GaussianInt) * (⟨0, 1⟩ : GaussianInt) = ⟨0, k⟩ := by
        simp [mk_mul_i]
      rw [← hk, prime_mul_isUnit hu_i]
    -- the prime, rotated back to the real axis
    have hb0 : (⟨0, b⟩ : GaussianInt) = (⟨b, 0⟩ : GaussianInt) * (⟨0, 1⟩ : GaussianInt) := by
      simp [mk_mul_i]
    have hprime : Prime ((⟨b, 0⟩ : GaussianInt)) := by
      rw [hb0, prime_mul_isUnit hu_i] at hp
      exact hp
    -- the horizontal line is a reflected vertical line through that real prime
    have hhoriz : {k : ℤ | Prime ((⟨k, b⟩ : GaussianInt))} =
        (fun k : ℤ => -k) ⁻¹' {j : ℤ | Prime ((⟨b, j⟩ : GaussianInt))} := by
      apply Set.ext
      intro k
      simp only [Set.mem_ofPred]
      have hk : (⟨k, b⟩ : GaussianInt) * (-(⟨0, 1⟩ : GaussianInt)) = ⟨b, -k⟩ :=
        mk_mul_neg_i k b
      have hkp : Prime ((⟨k, b⟩ : GaussianInt)) ↔ Prime ((⟨b, -k⟩ : GaussianInt)) := by
        rw [← hk]
        exact (prime_mul_isUnit hu_neg_i).symm
      rw [hkp]
      simp only [Set.mem_preimage, Set.mem_ofPred]
    rw [hvert, hhoriz]
    exact ⟨h2, infinite_neg_preimage (h1 b 0 hprime hb)⟩
  · -- the prime lies off the imaginary axis
    refine ⟨h1 a b hp ha, ?_⟩
    rcases eq_or_ne b 0 with hb | hb
    · -- on the real axis: the horizontal line is the real axis
      subst hb
      exact h2
    · -- off both axes: the horizontal line is the vertical line through i (a + bi)
      have hk : (⟨a, b⟩ : GaussianInt) * (⟨0, 1⟩ : GaussianInt) = ⟨-b, a⟩ := mk_mul_i a b
      have hprime : Prime ((⟨-b, a⟩ : GaussianInt)) := by
        rw [← hk]
        exact (prime_mul_isUnit hu_i).mpr hp
      have hset : {k : ℤ | Prime ((⟨k, b⟩ : GaussianInt))} =
          {k : ℤ | Prime ((⟨-b, k⟩ : GaussianInt))} := by
        apply Set.ext
        intro k
        simp only [Set.mem_ofPred]
        have hk : (⟨k, b⟩ : GaussianInt) * (⟨0, 1⟩ : GaussianInt) = ⟨-b, k⟩ := by
          simp [mk_mul_i]
        rw [← hk, prime_mul_isUnit hu_i]
      rw [hset]
      exact h1 (-b) a hprime (by omega)

end OMA.R_mo_91692_R1

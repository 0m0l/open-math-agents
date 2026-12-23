import Mathlib

/-!
# Equivariant affine embeddings of rotated cotangent bundles of projective space

Source: https://mathoverflow.net/questions/506815

The claim is that for every member of the Calabi hyperkähler family of complex structures
on `T*ℂPⁿ` in which the zero section is not complex, the resulting complex manifold
admits a `U(n+1)`-equivariant holomorphic embedding with closed affine algebraic image.

We use the complex quotient presentation of the rotations. See Boalch, hyperkähler
lecture notes, Example 6.7 and the discussion following Lemma 6.10:
https://webusers.imj-prg.fr/~philip.boalch/cours09/hk-preliminary-incomplete-notes.pdf
In rotated complex coordinates, the complex moment equation is `w z = c`, with
`c ≠ 0` for all rotations except the canonical structure and its negative. For
positive projective dimension these two excluded structures are exactly the ones in
which the zero section is complex. Indeed, along the zero section the original
complex structure preserves the tangent directions to the section, while the other two
members of the quaternionic triple take them into the normal directions. Any nonzero
linear combination of those latter two members is injective on these directions.
In dimension zero the original hypothesis is vacuous, and the quotient assertion
below still holds. Varying the metric scale and rotation
allows any nonzero `c`. The real moment equation is eliminated by positive real
rescaling on each complex orbit: if `a = ‖z‖²` and `b = ‖w‖²`, both are positive,
and `t ↦ a t² - b / t²` takes each real value exactly once for `t > 0`.
Thus the model uses the quotient by `(z,w) ↦ (s z,s⁻¹ w)` for `s ∈ ℂˣ`.
Its quotient complex structure is the one given by holomorphic local slices
`z_i = 1` of the complex moment level. The standard unitary action on pairs
is `(z,w) ↦ (g z,w g*)`.

The holomorphic properties are expressed on this quotient presentation: the map
has a holomorphic lift to the ambient space of pairs, and its inverse on the image
locally has a holomorphic lift to that space, defined on an ambient matrix neighborhood.
The affine image is cut out by its trace and its two-by-two minors.
The source's separate request for references about isometric embeddings does not
assert an isometric embedding theorem.
-/

namespace OMA.S_mo_506815

open scoped Matrix Matrix.Norms.Elementwise

abbrev V (n : ℕ) := Fin (n + 1) → ℂ
abbrev Pairs (n : ℕ) := V n × V n
abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

abbrev Level (n : ℕ) (c : ℂ) := {p : Pairs n // p.1 ⬝ᵥ p.2 = c}

/-- Orbit relation for complex scalar multiplication on the column and inverse
scalar multiplication on the row. -/
def orbit {n : ℕ} {c : ℂ} (p q : Level n c) : Prop :=
  ∃ s : ℂ, s ≠ 0 ∧ (∀ i, q.val.1 i = s * p.val.1 i) ∧
    (∀ i, p.val.2 i = s * q.val.2 i)

def scalarOrbits (n : ℕ) (c : ℂ) : Setoid (Level n c) where
  r := orbit
  iseqv := by
    constructor
    · intro p
      exact ⟨1, one_ne_zero, fun i => (one_mul _).symm, fun i => (one_mul _).symm⟩
    · intro p q h
      obtain ⟨s, hs, hz, hw⟩ := h
      refine ⟨s⁻¹, inv_ne_zero hs, ?_, ?_⟩
      · intro i
        rw [hz i, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      · intro i
        rw [hw i, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    · intro p q r h k
      obtain ⟨s, hs, hz, hw⟩ := h
      obtain ⟨t, ht, kz, kw⟩ := k
      refine ⟨t * s, mul_ne_zero ht hs, ?_, ?_⟩
      · intro i
        rw [kz i, hz i, mul_assoc]
      · intro i
        rw [hw i, kw i]
        ring

abbrev Rotated (n : ℕ) (c : ℂ) := Quotient (scalarOrbits n c)

def project {n : ℕ} {c : ℂ} (p : Level n c) : Rotated n c :=
  Quotient.mk (scalarOrbits n c) p

def affineLocus (n : ℕ) (c : ℂ) : Set (Mat n) :=
  {A | A.trace = c ∧ ∀ i j k l, A i k * A j l = A i l * A j k}

def unitaryPair {n : ℕ} (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : Pairs n) : Pairs n :=
  (g.val *ᵥ p.1, p.2 ᵥ* star g.val)

def unitaryLevel {n : ℕ} {c : ℂ} (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : Level n c) : Level n c :=
  ⟨unitaryPair g p.val, by
    change (g.val *ᵥ p.val.1) ⬝ᵥ (p.val.2 ᵥ* star g.val) = c
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.UnitaryGroup.star_mul_self, Matrix.vecMul_one, dotProduct_comm]
    exact p.property⟩

theorem main : ∀ (n : ℕ) (c : ℂ), c ≠ 0 →
    ∃ e : Rotated n c → Mat n,
      Topology.IsClosedEmbedding e ∧
      Set.range e = affineLocus n c ∧
      (∀ (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p : Level n c),
        e (project (unitaryLevel g p)) = g.val * e (project p) * star g.val) ∧
      (∃ F : Pairs n → Mat n, AnalyticOnNhd ℂ F Set.univ ∧
        ∀ p : Level n c, e (project p) = F p.val) ∧
      (∀ A ∈ Set.range e, ∃ U : Set (Mat n), IsOpen U ∧ A ∈ U ∧
        ∃ G : Mat n → Pairs n, AnalyticOnNhd ℂ G U ∧
          ∀ B ∈ U ∩ Set.range e, ∃ p : Level n c,
            p.val = G B ∧ e (project p) = B) := by
  sorry

end OMA.S_mo_506815

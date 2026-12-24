import Mathlib

/-!
# The homogeneous space of the two central identifications

Source: https://mathoverflow.net/questions/309566

This answers the first explicit question, the identification of the topological
left-coset space for N = 3. The second question asks for particular homotopy groups.
-/

namespace OMA.S_mo_309566

open scoped Matrix
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev U := Matrix.unitaryGroup (Fin 3) ℂ
abbrev SU := Matrix.specialUnitaryGroup (Fin 3) ℂ
abbrev G₀ := SU × SU × SU × Circle

def includeSU : SU →* U where
  toFun u := ⟨u.1, u.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def σ : SU →* SU where
  toFun u := ⟨u.1.map star, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.map_star_mem_unitaryGroup_iff.mpr u.2.1, by
      change ((starRingEnd ℂ).mapMatrix u.1).det = 1
      rw [← (starRingEnd ℂ).map_det, show u.1.det = 1 from u.2.2, map_one]⟩⟩
  map_one' := Subtype.ext ((starRingEnd ℂ).mapMatrix.map_one)
  map_mul' a b := Subtype.ext ((starRingEnd ℂ).mapMatrix.map_mul a.1 b.1)

def scalarU : Circle →* U where
  toFun z := ⟨Matrix.scalar (Fin 3) (z : ℂ), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]
    change Matrix.diagonal (fun _ : Fin 3 => (z : ℂ)) *
      (Matrix.diagonal (fun _ : Fin 3 => (z : ℂ)))ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp [Complex.mul_conj])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by change Matrix.scalar _ ((z : ℂ) * (w : ℂ)) = _; rw [map_mul]; rfl)

def roots (n : ℕ) : Subgroup Circle := (powMonoidHom n).ker

def scalarSU : roots 3 →* SU where
  toFun z := ⟨(scalarU z.1).1, ⟨(scalarU z.1).2, by
    change (Matrix.diagonal (fun _ : Fin 3 => (z.1 : ℂ))).det = 1
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Circle.coe_pow, show z.1 ^ 3 = 1 from z.2, Circle.coe_one]⟩⟩
  map_one' := Subtype.ext (congrArg (fun v : U => v.1) scalarU.map_one)
  map_mul' a b := Subtype.ext (congrArg (fun v : U => v.1) (scalarU.map_mul a.1 b.1))

def centerEmbedding : roots 3 × roots 3 →* G₀ where
  toFun z := (scalarSU z.1, scalarSU z.2, scalarSU z.2, (z.1.1 * z.2.1)⁻¹)
  map_one' := by simp
  map_mul' x y := by
    rcases x with ⟨r, s⟩
    rcases y with ⟨r', s'⟩
    ext <;> simp [mul_mul_mul_comm]
    ac_rfl

def K : Subgroup G₀ := centerEmbedding.range

instance : K.Normal where
  conj_mem x hx g := by
    obtain ⟨z, rfl⟩ := hx
    have hscalar (r : roots 3) (u : SU) :
        (scalarSU r) * u = u * scalarSU r := by
      apply Subtype.ext
      exact (Matrix.scalar_commute (r.1 : ℂ) (fun _ => Commute.all _ _) u.1).eq
    have hc : g * centerEmbedding z = centerEmbedding z * g := by
      rcases g with ⟨a, b, c, t⟩
      rcases z with ⟨r, s⟩
      exact Prod.ext (hscalar r a).symm
        (Prod.ext (hscalar s b).symm
          (Prod.ext (hscalar s c).symm (mul_comm _ _)))
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨z, rfl⟩

abbrev G := G₀ ⧸ K

def graphEmbedding : SU × roots 2 →* G₀ where
  toFun x := (x.1, σ x.1, σ x.1, x.2.1)
  map_one' := by simp
  map_mul' x y := by simp

def H : Subgroup G := ((QuotientGroup.mk' K).comp graphEmbedding).range

/-- The unit-circle element with angle 2π/3. -/
def rootOfUnity : roots 3 := by
  let h := Complex.isPrimitiveRoot_exp 3 (by decide)
  let z : Circle := ⟨Complex.exp (2 * Real.pi * Complex.I / 3),
    mem_sphere_zero_iff_norm.mpr (h.norm'_eq_one (by decide))⟩
  refine ⟨z, ?_⟩
  change z ^ 3 = 1
  apply Circle.ext
  rw [Circle.coe_pow, Circle.coe_one]
  exact h.pow_eq_one

/-- The canonical projection to the original left-coset space. -/
def project (a : G₀) : G ⧸ H :=
  QuotientGroup.mk (QuotientGroup.mk' K a)

/-- The normalized matrix coordinates on each left coset. -/
def coordinates (x : G₀) : U × SU :=
  (includeSU (x.2.1 * (σ x.1)⁻¹) * scalarU (x.2.2.2 ^ 2)⁻¹,
    x.2.2.1 * x.2.1⁻¹)

theorem main :
    K = Subgroup.closure {centerEmbedding (rootOfUnity, 1), centerEmbedding (1, rootOfUnity)} ∧
      (∀ z : Circle, z ∈ roots 2 ↔ z = 1 ∨ z = -1) ∧
      (∀ g : SU × roots 2, QuotientGroup.mk' K (graphEmbedding g) = 1 ↔
        ∃ r : roots 3, g.1 = scalarSU r ∧ g.2 = 1) ∧
      ∃ e : (G ⧸ H) ≃ₜ (U × SU), ∀ x, e (project x) = coordinates x := by
  sorry

end

end OMA.S_mo_309566

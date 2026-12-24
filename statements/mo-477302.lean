import Mathlib

/-!
For a finite extension L/K of p-adic fields the finite group in the
question is the relative Brauer group. In the local invariant description,
restriction multiplies the invariant by [L:K], so we use Br(K)[[L:K]].
We model Br(K) by continuous H²(G_K, Kbarˣ), with discrete coefficients.
Only the additive identification given in the question is supplied.
The group law of H² is written multiplicatively throughout.
-/
namespace OMA.S_mo_477302
noncomputable section
namespace LocalBrauer

variable (K : Type) [Field K]

abbrev G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev U := (AlgebraicClosure K)ˣ

def act (s : G K) : U K →* U K := Units.map s.toAlgHom.toMonoidHom

def cycles : Subgroup (LocallyConstant (G K × G K) (U K)) where
  carrier := {f | ∀ s t r : G K,
    f (s,t) * f (s*t,r) = act K s (f (t,r)) * f (s,t*r)}
  one_mem' := by intro s t r; simp
  mul_mem' := by
    intro f g hf hg s t r
    simp only [LocallyConstant.mul_apply, map_mul]
    rw [mul_mul_mul_comm, hf s t r, hg s t r, mul_mul_mul_comm]
  inv_mem' := by
    intro f hf s t r
    simp only [LocallyConstant.inv_apply, map_inv, ← mul_inv, hf s t r]

def boundaries : Subgroup (cycles K) where
  carrier := {f | ∃ b : LocallyConstant (G K) (U K), ∀ s t : G K,
    f.val (s,t) * b (s*t) = b s * act K s (b t)}
  one_mem' := by
    refine ⟨1, ?_⟩
    intro s t
    simp
  mul_mem' := by
    rintro f g ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨b*c, ?_⟩
    intro s t
    simp only [Subgroup.coe_mul, LocallyConstant.mul_apply, map_mul]
    rw [mul_mul_mul_comm, hb s t, hc s t, mul_mul_mul_comm]
  inv_mem' := by
    rintro f ⟨b,hb⟩
    refine ⟨b⁻¹, ?_⟩
    intro s t
    simp only [Subgroup.coe_inv, LocallyConstant.inv_apply, map_inv, ← mul_inv, hb s t]

abbrev H2 := (cycles K) ⧸ (boundaries K)
def cls : cycles K →* H2 K := QuotientGroup.mk' (boundaries K)
def torsion (n : ℕ) : Subgroup (H2 K) := (powMonoidHom (α := H2 K) n).ker

variable {K} {n : ℕ}

/-- For every choice of representatives, the pointwise m-th power of
the first differs from the second by a continuous coboundary. -/
def PowerRep (x y : torsion K n) (m : ℤ) : Prop :=
  ∀ c d : cycles K, cls K c = x.val → cls K d = y.val →
    ∃ b : LocallyConstant (G K) (U K), ∀ s t : G K,
      ((c.val (s,t) ^ m)⁻¹ * d.val (s,t)) * b (s*t) = b s * act K s (b t)

end LocalBrauer
open LocalBrauer

/-- Given the distinguished fundamental class u, compute x times y by
expressing x as a power of u modulo coboundaries and applying that
exponent to y. Every such exponent works. The final identity records
the invariance of the square under negation. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L]
      [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
      [Algebra K L] [FiniteDimensional K L],
    let n := Module.finrank K L
    ∀ (e : torsion K n ≃* Multiplicative (ZMod n)) (u : torsion K n),
      (e u).toAdd = 1 →
      ∃ prod : torsion K n → torsion K n → torsion K n,
        (∀ x y, (e (prod x y)).toAdd = (e x).toAdd * (e y).toAdd) ∧
        (∀ x, ∃ m : ℤ, PowerRep u x m) ∧
        (∀ x y z m, PowerRep u x m → (prod x y = z ↔ PowerRep y z m)) ∧
        (∀ x, prod x⁻¹ x⁻¹ = prod x x) := by sorry

end
end OMA.S_mo_477302

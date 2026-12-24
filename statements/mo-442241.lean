import Mathlib

/-!
Cartier coordinates for MO 442241. We work more generally on an integral
scheme with constant global functions, with any automorphism (so in
particular on a smooth irreducible projective variety with θ in Aut⁰).
K is a copy of the function field. R x is exactly the local ring inside K.
A rational trivialization makes an invertible sheaf a fractional ideal,
with stalk frame x * R x. Changing the frame by a unit does not change it.
-/
open AlgebraicGeometry Filter Topology
noncomputable section
namespace OMA.S_mo_442241
namespace CartierPhi

variable (k K : Type) [Field k] [Field K] [Algebra k K]
structure Space where
  X : Scheme.{0}
  integral : IsIntegral X
  fieldIso : letI := integral; K ≃+* X.functionField
  R : X → Subalgebra k K
  stalk : letI := integral
          ∀ x t, t ∈ R x ↔ fieldIso t ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)
  constants : ∀ t : K, (∀ x, t ∈ R x) → ∃ a : k, algebraMap k K a = t

variable {k K}
structure Bundle (S : Space k K) where
  frame : S.X → K
  nz : ∀ x, frame x ≠ 0
  localFrame : ∀ x, ∀ᶠ y in 𝓝 x, frame x / frame y ∈ S.R y ∧ frame y / frame x ∈ S.R y

variable {S : Space k K}
def Bundle.H (L : Bundle S) : Submodule k K where
  carrier := {s | ∀ x, s / L.frame x ∈ S.R x}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    rw [add_div]
    exact (S.R x).add_mem (ha x) (hb x)
  smul_mem' := by
    intro r a ha x
    rw [smul_div_assoc]
    exact (S.R x).smul_mem (ha x) r

/-- In rational frames the Picard identification O(D) ⊗ θ*M ≃ L is
multiplication by f, so the ideal of D has local generator f θ*m / l.
Q is the vector space underlying the projective linear system. -/
structure Point (S : Space k K) where
  L : Bundle S
  M : Bundle S
  n : ℕ
  positive : 1 ≤ n
  Q : Submodule k K
  sections : Q ≤ M.H
  dimension : Module.finrank k Q = n + 1
  θ : S.X ≃ₜ S.X
  pull : K ≃ₐ[k] K
  localIso : ∀ x t, pull t ∈ S.R x ↔ t ∈ S.R (θ x)
  f : K
  nonzero : f ≠ 0
  effective : ∀ x, f * pull (M.frame (θ x)) / L.frame x ∈ S.R x

def jet (x y : K) : DualNumber K := (x, y)

namespace Point
variable (P : Point S)
def a (x : S.X) := P.pull (P.M.frame (P.θ x))
def d (x : S.X) := P.f * P.a x / P.L.frame x

def imageMap : P.Q →ₗ[k] P.L.H where
  toFun q := ⟨P.f * P.pull q.val, by
    intro x
    have u := (P.localIso x _).mpr (P.sections q.property (P.θ x))
    rw [map_div₀] at u
    have h := (S.R x).mul_mem (P.effective x) u
    convert h using 1
    have hn : P.pull (P.M.frame (P.θ x)) ≠ 0 := (map_ne_zero P.pull).mpr (P.M.nz _)
    field_simp⟩
  map_add' := by intros; apply Subtype.ext; simp [mul_add]
  map_smul' := by intros; apply Subtype.ext; simp

abbrev W := P.imageMap.range

/-- Write the varying Picard identification as f(1+εc), and the
automorphism pullback as (1+εv)θ*. A lift consists of a regular vector
field and a rational c making the deformed divisor effective. -/
def lifts : Submodule k (Derivation k K K × K) where
  carrier := {p | (∀ x, ∀ t ∈ S.R x, p.1 t ∈ S.R x) ∧
    ∀ x, P.d x * (p.2 + p.1 (P.a x) / P.a x) ∈ S.R x}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    constructor
    · exact fun x t ht => (S.R x).add_mem (hp x t ht) (hq x t ht)
    · intro x
      convert (S.R x).add_mem (hp' x) (hq' x) using 1
      simp only [Prod.fst_add, Prod.snd_add, Derivation.add_apply]
      ring
  smul_mem' := by
    rintro r p ⟨hp, hp'⟩
    constructor
    · exact fun x t ht => (S.R x).smul_mem (hp x t ht) r
    · intro x
      convert (S.R x).smul_mem (hp' x) r using 1
      simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, Algebra.smul_def]
      ring

/-- The normal displacement of d+εh is h/d modulo R, since multiplying
the equation by 1+εb adds b to h/d. Picard compatibility says these
classes have simultaneous representatives c+v(a)/a with ONE rational c.
Taking the range forgets the Picard identification, retaining precisely
the divisor displacement and the automorphism velocity. -/
def forget : P.lifts →ₗ[k] Derivation k K K × ((x : S.X) → K ⧸ (S.R x).toSubmodule) where
  toFun p := (p.val.1, fun x => (S.R x).toSubmodule.mkQ
    (p.val.2 + p.val.1 (P.a x) / P.a x))
  map_add' := by
    intro p q
    refine Prod.ext rfl (funext fun x => ?_)
    change (S.R x).toSubmodule.mkQ ((p.val.2 + q.val.2) +
      (p.val.1 (P.a x) + q.val.1 (P.a x)) / P.a x) = _ + _
    rw [← map_add]
    congr 1
    ring
  map_smul' := by
    intro r p
    refine Prod.ext rfl (funext fun x => ?_)
    change (S.R x).toSubmodule.mkQ (r • p.val.2 + (r • p.val.1 (P.a x)) / P.a x) =
      r • (S.R x).toSubmodule.mkQ _
    rw [← map_smul (S.R x).toSubmodule.mkQ, smul_add, smul_div_assoc]

abbrev tangent := P.forget.range

/-- The full image plane over the dual numbers, including arbitrary
changes of lift q+εr in the constant system Q. -/
def plane (p : P.lifts) : Set (DualNumber K) :=
  {z | ∃ q r : P.Q, z = jet P.f (P.f * p.val.2) *
    jet (P.pull q.val) (p.val.1 (P.pull q.val) + P.pull r.val)}

/-- The deformed ideal times L equals the image of the pulled back
M under the rational isomorphism f(1+εc). The local units 1+εb
allow arbitrary generators reducing to the fixed equation d. -/
def compatible (v : Derivation k K K) (h : S.X → K) : Prop :=
  ∃ c : K, ∀ x, ∃ b ∈ S.R x,
    jet (P.d x) (h x) * jet 1 b * jet (P.L.frame x) 0 =
      jet P.f (P.f * c) * jet (P.a x) (v (P.a x))

end Point
end CartierPhi
open CartierPhi

/-- The differential is characterized by the Grassmann graph condition:
w+εz belongs to the moving plane exactly when [z] = dΦ(w).
The second clause evaluates this map on every generator. -/
theorem main : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
    (S : Space k K) (P : Point S),
    (∀ (v : Derivation k K K) (h : S.X → K),
      (∀ x, ∀ t ∈ S.R x, v t ∈ S.R x) → (∀ x, h x ∈ S.R x) →
      (P.compatible v h ↔
        (v, fun x => (S.R x).toSubmodule.mkQ (h x / P.d x)) ∈ P.tangent)) ∧
    ∃! δ : P.tangent →ₗ[k] (P.W →ₗ[k] (P.L.H ⧸ P.W)),
      ∀ p : P.lifts,
      (∀ (w : P.W) (z : P.L.H),
        jet w.val.val z.val ∈ P.plane p ↔
          P.W.mkQ z = δ (P.forget.rangeRestrict p) w) ∧
      (∀ q : P.Q, ∃ z : P.L.H,
        z.val = P.f * (p.val.2 * P.pull q.val + p.val.1 (P.pull q.val)) ∧
        δ (P.forget.rangeRestrict p) (P.imageMap.rangeRestrict q) = P.W.mkQ z) := by sorry

end OMA.S_mo_442241

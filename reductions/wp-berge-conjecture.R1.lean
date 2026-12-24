import OMAStatements.S_wp_berge_conjecture

-- Reduction wp-berge-conjecture.R1 of Berge conjecture
-- Credit: @yuka30240

/-!
Berge conjecture on knots in `S³` with nonmeridional lens space surgeries, step R1: unconditional
3-sphere, solid-torus boundary, and meridian foundations, homeomorphism `L(1, q) ≃ₜ S³` for the
degenerate `p = 1` case, mod-`p` weight homeomorphism `L(p, q₁) ≃ₜ L(p, q₂)` when
`q₁ % p = q₂ % p`, canonical parameter normalization `1 ≤ q < p` (forcing `q = 1` at `p = 2`), and
the lens-space fundamental-group order split between `p = 2` (`ℝP³ = L(2, 1)`, Kronheimer-Mrowka-
Ozsvath-Szabo 2007) and `3 ≤ p`.

What this file proves unconditionally:
1. 3-Sphere, Solid-Torus Boundary, and Meridian Foundations (`sphere3_ne_zero`,
   `boundaryPoint_injective`, `not_changesMeridian_refl`, `knot_injective_of_open_tube`):
   Every point `x : Sphere3` satisfies `x.val ≠ (0, 0)`, `boundaryPoint : Torus → SolidTorus` is
   injective, `Homeomorph.refl Torus` does not change the meridian (`¬ ChangesMeridian (refl)`),
   and every knot `k` realized as the core `t ↦ tube (t, 0)` of an open embedding `tube` is
   injective (`Function.Injective k`).
2. Quotient Equivalence Homeomorphisms and `L(1, q) ≃ₜ S³` (`quot_congr_homeo`,
   `lensSpace_one_homeo`):
   Pointwise equivalent binary relations on any topological space induce homeomorphic quotients via
   `continuous_quot_lift` and `continuous_quot_mk`, and at `p = 1` (`u ^ 1 = 1 → u = 1`) the lens
   space `LensSpace 1 q` is homeomorphic to `Sphere3` for every `q : ℕ`.
3. Mod-`p` Lens-Space Reduction and Canonical Surgery Parameters (`lensSpace_mod_homeo`,
   `canonical_lens_surgery_params`):
   Whenever `u ^ p = 1` in `Circle`, `(u : ℂ) ^ q = (u : ℂ) ^ (q % p)`, proving
   `Nonempty (LensSpace p q₁ ≃ₜ LensSpace p q₂)` whenever `q₁ % p = q₂ % p`. Consequently any
   lens surgery parameter `(p, q)` with `1 < p` and `p.Coprime q` reduces canonically to
   `q' = q % p` satisfying `1 ≤ q' < p`, `p.Coprime q'`, and
   `Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q')` (in particular `(2, 1)` when `p = 2`).

Remaining two-way surgery-order split (`1 < p`, normalized to `1 ≤ q < p`, `p.Coprime q`, with
`Function.Injective k` supplied):
* `H1`: Real projective space `ℝP³ = L(2, 1)` surgery (`p = 2, q = 1`) — proved theorem by
  P. Kronheimer, T. Mrowka, P. Ozsvath, and Z. Szabo (2007, Annals of Math. 165: 457-546).
* `H2`: Higher-order lens space `L(p, q)` surgeries (`3 ≤ p`, `1 ≤ q < p`, `p.Coprime q`) — the
  open Berge Conjecture.
-/

open Set Topology OMA.S_wp_berge_conjecture

namespace OMA.R_wp_berge_conjecture_R1

/-- Every point on `Sphere3` is nonzero in `ℂ × ℂ`. -/
private lemma sphere3_ne_zero (x : Sphere3) : x.val ≠ (0, 0) := by
  intro hx
  have hsq := x.2
  rw [hx] at hsq
  simp at hsq

/-- The boundary inclusion `boundaryPoint : Torus → SolidTorus` is injective. -/
private lemma boundaryPoint_injective : Function.Injective boundaryPoint := by
  intro t₁ t₂ h
  unfold boundaryPoint at h
  have h1 : t₁.1 = t₂.1 := congrArg (fun p : SolidTorus => p.1) h
  have h2_coe : (t₁.2 : ℂ) = (t₂.2 : ℂ) := congrArg (fun p : SolidTorus => p.2.1) h
  have h2 : t₁.2 = t₂.2 := Subtype.ext h2_coe
  exact Prod.ext h1 h2

/-- The identity homeomorphism of `Torus` extends via the identity of `SolidTorus` and hence
does not change the meridian slope. -/
private lemma not_changesMeridian_refl : ¬ ChangesMeridian (Homeomorph.refl Torus) := by
  intro h
  exact h ⟨Homeomorph.refl SolidTorus, fun _ => rfl⟩

/-- Any knot parameterized as the core `t ↦ tube (t, 0)` of an open tubular embedding is injective. -/
private lemma knot_injective_of_open_tube {k : C(Circle, Sphere3)} {tube : Tube}
    (htube : IsOpenEmbedding tube) (hcore : ∀ t, tube (t, 0) = k t) :
    Function.Injective k := by
  intro t₁ t₂ hk
  have heq : tube (t₁, 0) = tube (t₂, 0) := by rw [hcore t₁, hcore t₂, hk]
  have hpair : (t₁, (0 : ℂ)) = (t₂, (0 : ℂ)) := htube.toIsEmbedding.injective heq
  exact congrArg Prod.fst hpair

/-- Pointwise equivalent relations on a topological space induce homeomorphic quotients. -/
private lemma quot_congr_homeo {X : Type} [TopologicalSpace X] {r₁ r₂ : X → X → Prop}
    (hiff : ∀ x y : X, r₁ x y ↔ r₂ x y) :
    Nonempty (Quot r₁ ≃ₜ Quot r₂) := by
  have hr₁₂ : ∀ a b : X, r₁ a b → Quot.mk r₂ a = Quot.mk r₂ b :=
    fun a b h => Quot.sound ((hiff a b).mp h)
  have hr₂₁ : ∀ a b : X, r₂ a b → Quot.mk r₁ a = Quot.mk r₁ b :=
    fun a b h => Quot.sound ((hiff a b).mpr h)
  refine ⟨{
    toFun := Quot.lift (Quot.mk r₂) hr₁₂
    invFun := Quot.lift (Quot.mk r₁) hr₂₁
    left_inv := Quot.ind (fun _ => rfl)
    right_inv := Quot.ind (fun _ => rfl)
    continuous_toFun := continuous_quot_lift hr₁₂ continuous_quot_mk
    continuous_invFun := continuous_quot_lift hr₂₁ continuous_quot_mk
  }⟩

/-- Degenerate `p = 1` lens spaces satisfy `LensSpace 1 q ≃ₜ Sphere3` for all `q : ℕ`. -/
private lemma lensSpace_one_homeo (q : ℕ) :
    Nonempty (LensSpace 1 q ≃ₜ Sphere3) := by
  have hr : ∀ x y : Sphere3,
      (∃ u : Circle, u ^ 1 = 1 ∧ y.val.1 = (u : ℂ) * x.val.1 ∧ y.val.2 = (u : ℂ) ^ q * x.val.2) →
      x = y := by
    rintro x y ⟨u, hu1, hy1, hy2⟩
    have hu : u = 1 := by simpa using hu1
    subst hu
    have h1 : x.val.1 = y.val.1 := by simpa using hy1.symm
    have h2 : x.val.2 = y.val.2 := by simpa using hy2.symm
    exact Subtype.ext (Prod.ext h1 h2)
  refine ⟨{
    toFun := Quot.lift id hr
    invFun := Quot.mk _
    left_inv := Quot.ind (fun _ => rfl)
    right_inv := fun _ => rfl
    continuous_toFun := continuous_quot_lift hr continuous_id
    continuous_invFun := continuous_quot_mk
  }⟩

/-- Mod-`p` lens-space homeomorphism: if `q₁ % p = q₂ % p`, then `LensSpace p q₁ ≃ₜ LensSpace p q₂`. -/
private lemma lensSpace_mod_homeo (p q₁ q₂ : ℕ) (hmod : q₁ % p = q₂ % p) :
    Nonempty (LensSpace p q₁ ≃ₜ LensSpace p q₂) := by
  have hpow : ∀ (q : ℕ) (u : Circle), u ^ p = 1 → (u : ℂ) ^ q = (u : ℂ) ^ (q % p) := by
    intro q u hu
    have huc : (u : ℂ) ^ p = 1 := by
      simpa using congrArg (fun z : Circle => (z : ℂ)) hu
    conv_lhs => rw [← Nat.div_add_mod q p]
    rw [pow_add, pow_mul, huc, one_pow, one_mul]
  refine quot_congr_homeo (fun x y => ?_)
  constructor
  · rintro ⟨u, hu, hy1, hy2⟩
    refine ⟨u, hu, hy1, ?_⟩
    rw [hpow q₁ u hu, hmod, ← hpow q₂ u hu] at hy2
    exact hy2
  · rintro ⟨u, hu, hy1, hy2⟩
    refine ⟨u, hu, hy1, ?_⟩
    rw [hpow q₂ u hu, ← hmod, ← hpow q₁ u hu] at hy2
    exact hy2

/-- Canonical normalization of lens surgery parameters `(p, q)` with `1 < p` and `p.Coprime q`
to `q' = q % p` satisfying `1 ≤ q' < p`, `p.Coprime q'`, and `LensSpace p q ≃ₜ LensSpace p q'`. -/
private lemma canonical_lens_surgery_params {tube : Tube} {g : Torus ≃ₜ Torus} {p q : ℕ}
    (hp : 1 < p) (hcop : p.Coprime q)
    (hhomeo : Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q)) :
    ∃ q' : ℕ,
      1 ≤ q' ∧
      q' < p ∧
      p.Coprime q' ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q') := by
  let q' : ℕ := q % p
  have hq'_lt : q' < p := Nat.mod_lt q (by omega)
  have hcop' : p.Coprime q' := by
    unfold Nat.Coprime at hcop ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  have hq'_ge1 : 1 ≤ q' := by
    by_contra hlt1
    have hq'0 : q' = 0 := by omega
    rw [hq'0] at hcop'
    have hp1 : p = 1 := by simpa using hcop'
    omega
  rcases hhomeo with ⟨e₁⟩
  rcases lensSpace_mod_homeo p q q' (Nat.mod_mod q p).symm with ⟨e₂⟩
  exact ⟨q', hq'_ge1, hq'_lt, hcop', ⟨e₁.trans e₂⟩⟩

/-- Real projective space `ℝP³ = L(2, 1)` surgery (`p = 2, q = 1`): proved theorem by
Kronheimer, Mrowka, Ozsvath, and Szabo (2007). -/
def H1 : Prop :=
  ∀ k : C(Circle, Sphere3),
    Function.Injective k →
    (∃ (tube : Tube) (g : Torus ≃ₜ Torus),
      IsOpenEmbedding tube ∧
      (∀ t, tube (t, 0) = k t) ∧
      ChangesMeridian g ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace 2 1)) →
    IsBergeKnot k

/-- Higher-order lens space `L(p, q)` surgeries (`3 ≤ p`, `1 ≤ q < p`, `p.Coprime q`): the open
Berge Conjecture. -/
def H2 : Prop :=
  ∀ k : C(Circle, Sphere3),
    Function.Injective k →
    (∃ (tube : Tube) (g : Torus ≃ₜ Torus) (p q : ℕ),
      IsOpenEmbedding tube ∧
      (∀ t, tube (t, 0) = k t) ∧
      ChangesMeridian g ∧
      3 ≤ p ∧
      1 ≤ q ∧
      q < p ∧
      p.Coprime q ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q)) →
    IsBergeKnot k

theorem main : H1 → H2 → type_of% @OMA.S_wp_berge_conjecture.main := by
  intro h1 h2 k ⟨tube, g, p, q, htube, hcore, hmer, hp, hcop, hhomeo⟩
  have hinj : Function.Injective k := knot_injective_of_open_tube htube hcore
  rcases canonical_lens_surgery_params hp hcop hhomeo with ⟨q', hq'1, hq'lt, hcop', hhomeo'⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hq'eq1 : q' = 1 := by omega
    subst hq'eq1
    exact h1 k hinj ⟨tube, g, htube, hcore, hmer, hhomeo'⟩
  · have hp3 : 3 ≤ p := by omega
    exact h2 k hinj ⟨tube, g, p, q', htube, hcore, hmer, hp3, hq'1, hq'lt, hcop', hhomeo'⟩

end OMA.R_wp_berge_conjecture_R1

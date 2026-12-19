import OMAStatements.S_mo_285146

-- Reduction mo-285146.R1 of "Noetherian rings as homomorphic images of finite direct
-- products of Noetherian domains" (MO 285146; Hungerford-PIR analogue).
-- Credit: @El-Mallakh
-- The target is equivalent to its CONNECTED case: a Noetherian commutative ring decomposes
-- into a finite product of connected Noetherian factors (H0 — the decomposition theorem is
-- missing from Mathlib: no IsNoetherianRing+idempotent-finiteness lemma exists there), a
-- surjection onto a connected ring factors through one factor, and per-factor domain covers
-- assemble over the product (H2 — the open core: does a CONNECTED Noetherian ring exist
-- that is not a quotient of a single Noetherian domain? The MO counterexample, a product of
-- fields, is disconnected and does not refute the product version: k×k is the identity
-- image of k×k). Roadmap note #1632032; probe results in PLAN note #1633274.

namespace OMA.R_mo_285146_R1

/-- H1 (decomposition; missing from Mathlib): every Noetherian commutative ring is
ring-isomorphic to a finite product of connected Noetherian commutative rings. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    ∃ (n : ℕ) (C : Fin n → Type) (instC : ∀ i, CommRing (C i))
      (noeth : ∀ i, IsNoetherianRing (C i)) (e : RingEquiv R (∀ i, C i)),
      ∀ i, ∀ x : C i, x * x = x → x = 0 ∨ x = 1

/-- H2 (open core): every connected Noetherian commutative ring is a surjective image of a
single Noetherian domain. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (∀ e : R, e * e = e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f

theorem main : H1 → H2 → type_of% @OMA.S_mo_285146.main := by
  intro h1 h2 R _ _
  obtain ⟨n, C, instC, noethC, e, connC⟩ := h1 R
  -- Per factor, H2 gives a Noetherian domain and a surjection onto it.
  have key : ∀ i : Fin n, ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D)
      (instN : IsNoetherianRing D) (f : D →+* C i), Function.Surjective f :=
    fun i => h2 (C i) (connC i)
  choose! D instCR instD instND g hg using key
  -- Pointwise product map, then transport along the decomposition equivalence.
  let gπ : (∀ i, D i) →+* (∀ i, C i) :=
    { toFun := fun x i => g i (x i)
      map_one' := by ext i; simp
      map_mul' := by intro x y; ext i; simp [map_mul]
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp [map_add] }
  refine ⟨n, D, instCR, instD, instND, e.symm.toRingHom.comp gπ, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := e.symm.surjective y
  choose x hx using fun i => hg i (z i)
  use fun i => x i
  have hgx : gπ (fun i => x i) = z := by ext i; exact hx i
  rw [RingHom.comp_apply, hgx]
  exact hz

end OMA.R_mo_285146_R1
-- retrigger check-proof resync 20261208T102342Z

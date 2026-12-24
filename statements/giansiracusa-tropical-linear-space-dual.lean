import Mathlib

namespace OMA.S_giansiracusa_tropical_linear_space_dual

noncomputable section

/-- The min-plus tropical semifield, with additive identity ∞. -/
abbrev 𝕋 := Tropical (WithTop ℝ)

/-- A valuated matroid in the min-plus convention.
The basis valuation is extended by ∞ to all nonbases. -/
structure ValuatedMatroid (E : Type*) [DecidableEq E] where
  rank : ℕ
  p : Finset E → 𝕋
  hasBasis : ∃ B, p B ≠ 0
  basisCard : ∀ B, p B ≠ 0 → B.card = rank
  exchange : ∀ A B, p A ≠ 0 → p B ≠ 0 →
    ∀ i ∈ A \ B, ∃ j ∈ B \ A,
      p (insert j (A.erase i)) * p (insert i (B.erase j)) ≤ p A * p B

variable {E : Type*} [DecidableEq E] (M : ValuatedMatroid E)

/-- On sets of size rank + 1 these are representatives of the valuated
circuits, with the zero vector when the set contains no basis. -/
def circuitVector (S : Finset E) : E → 𝕋 :=
  fun i => if i ∈ S then M.p (S.erase i) else 0

/-- Delete the term indexed by i from a tropical linear form. -/
def omitTerm (c : E → 𝕋) (i : E) : E → 𝕋 :=
  Function.update c i 0

/-- A semimodule congruence contains all the circuit bend relations. -/
def containsBends (C : ModuleCon 𝕋 (E → 𝕋)) : Prop :=
  ∀ S : Finset E, S.card = M.rank + 1 → ∀ i ∈ S,
    C.r (circuitVector M S) (omitTerm (circuitVector M S) i)

/-- The intersection of all semimodule congruences containing the circuit bends. -/
def bendCongruence : ModuleCon 𝕋 (E → 𝕋) where
  r a b := ∀ C : ModuleCon 𝕋 (E → 𝕋), containsBends M C → C.r a b
  iseqv := ⟨fun a C _ => C.iseqv.refl a,
    fun h C hC => C.iseqv.symm (h C hC),
    fun h k C hC => C.iseqv.trans (h C hC) (k C hC)⟩
  add' h k C hC := C.add' (h C hC) (k C hC)
  smul t _ _ h C hC := C.smul t (h C hC)

/-- The free tropical module modulo the circuit bend congruence. -/
abbrev bendQuotient := (bendCongruence M).Quotient

/-- The class of a tropical linear form in the bend quotient. -/
def classOf (a : E → 𝕋) : bendQuotient M :=
  Quotient.mk (bendCongruence M).toSetoid a

variable [Fintype E]

/-- The common bend locus of the valuated circuits in the free tropical module. -/
def tropicalLinearSpace : Submodule 𝕋 (E → 𝕋) :=
  ⨅ (S : Finset E) (_ : S.card = M.rank + 1) (i : E) (_ : i ∈ S),
    LinearMap.eqLocus (dotProductEquiv 𝕋 E (circuitVector M S))
      (dotProductEquiv 𝕋 E (omitTerm (circuitVector M S) i))

/-- The canonical tropical evaluation map identifies the bend quotient
with the tropical linear dual of the tropical linear space. -/
theorem main :
    ∀ (E : Type*) [Fintype E] [DecidableEq E] (M : ValuatedMatroid E),
      ∃ Φ : bendQuotient M ≃ₗ[𝕋] Module.Dual 𝕋 (tropicalLinearSpace M),
        ∀ (a : E → 𝕋) (x : tropicalLinearSpace M),
          Φ (classOf M a) x = ∑ i, a i * x.val i := by sorry

end

end OMA.S_giansiracusa_tropical_linear_space_dual

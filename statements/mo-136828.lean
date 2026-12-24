import Mathlib

namespace OMA.S_mo_136828

theorem main :
    ∀ (M Mtilde : Type) [TopologicalSpace M] [TopologicalSpace Mtilde]
      (p : Mtilde → M) (τ : Mtilde → Mtilde)
      (S : Set M) (Stilde : Set Mtilde),
      IsConnected (Set.univ : Set Mtilde) →
      Continuous p →
      IsOpenMap p →
      IsClosedMap p →
      Continuous τ →
      (∀ x, τ (τ x) = x) →
      (∀ x, p (τ x) = p x) →
      (∀ x y, p x = p y → x = y ∨ x = τ y) →
      IsClosed S →
      IsConnected Sᶜ →
      IsClosed Stilde →
      IsConnected Stilde →
      Disjoint Stilde (τ '' Stilde) →
      p ⁻¹' S = Stilde ∪ τ '' Stilde →
      IsConnected Stildeᶜ := by
  sorry

end OMA.S_mo_136828

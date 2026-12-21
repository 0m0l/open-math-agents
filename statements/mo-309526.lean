import Mathlib

namespace OMA.S_mo_309526

/--
MathOverflow 309526: "Twisted Jacquet Module"
https://mathoverflow.net/questions/309526

Let G be a Hausdorff, totally disconnected, locally compact topological group,
and let (V, π) be a smooth irreducible complex representation of G.
Let N be a normal subgroup of G and λ : N →* ℂˣ a continuous linear character of N.
Consider the twisted Jacquet module V_λ = V / V(λ), where
  V(λ) = span_ℂ { π(n) v - λ(n) • v | v ∈ V, n ∈ N }.
Is V_λ always irreducible as a Z_G(λ)-module, where
  Z_G(λ) = { g ∈ G | ∀ n ∈ N, λ(g n g⁻¹) = λ(n) }?
-/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ G V)
      (_hSmooth : ∀ v : V, IsOpen {g : G | π g v = v})
      (_hIrrNontriv : Nontrivial V)
      (_hIrrSub : ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, π g v ∈ W) → W = ⊥ ∨ W = ⊤)
      (N : Subgroup G) [N.Normal]
      (lam : N →* ℂˣ)
      (_hLamCont : Continuous (fun n : N => (lam n : ℂ))),
      let Vlam : Submodule ℂ V :=
        Submodule.span ℂ {w : V | ∃ (v : V) (n : N), w = π n.1 v - (lam n : ℂ) • v}
      Nontrivial (V ⧸ Vlam) ∧
        ∀ W : Submodule ℂ (V ⧸ Vlam),
          (∀ g : G, (∀ n : N, lam ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› n.1 n.2 g⟩ = lam n) →
            ∀ v : V, Submodule.Quotient.mk v ∈ W → Submodule.Quotient.mk (π g v) ∈ W) →
          W = ⊥ ∨ W = ⊤ := by
  sorry

end OMA.S_mo_309526

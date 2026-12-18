import Mathlib

/-!
# Why a discrete amenable group satisfy Følner condition?

Source: https://mathoverflow.net/questions/486646
Credit: @Yatima1984

The question states (quoted):
`A discrete group $G$ satisfying Følner condition means that there exists a net $(F_j)_{j \in J}$
of nonempty finite subsets of $G$ such that $\lim_j \frac{|F_j \triangle g F_j|}{|F_j|} = 0$ for
all $g \in G$. (This net is called Følner net, and the discrete group $G$ may not be countable.)
A discrete group $G$ is called amenable if there exist a left-invariant mean on $G$.
Question. Why a discrete amenable group satisfy Følner condition?`

Reading choices, all standard:
* `ℓ^∞(G)` is modeled by `lp (fun _ : G => ℝ) ⊤`, the Banach space of bounded real-valued
  functions on `G`.
* A left-invariant mean on `G` is a real linear functional `m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ`
  that is normalized (`m(1) = 1`), positive (`f ≥ 0 → m(f) ≥ 0`), and left-invariant
  (`m(g · f) = m(f)` where `(g · f)(x) = f(g⁻¹ * x)`).
* A Følner net is a family `F : J → Finset G` of nonempty finite subsets indexed by a nonempty
  directed preorder `J`, such that for every `g : G`, `|F j △ g · F j| / |F j| → 0` along `atTop`.

There was no posted answer on MathOverflow. The proof in the paired submission is our own.
-/

namespace OMA.S_mo_486646

open scoped Classical

/-- A discrete group `G` is amenable if it admits a left-invariant mean on `ℓ^∞(G)`. -/
def IsAmenable (G : Type) [Group G] : Prop :=
  ∃ m : lp (fun _ : G => ℝ) ⊤ →ₗ[ℝ] ℝ,
    (∀ f : lp (fun _ : G => ℝ) ⊤, (∀ x : G, f x = 1) → m f = 1) ∧
    (∀ f : lp (fun _ : G => ℝ) ⊤, (∀ x : G, 0 ≤ f x) → 0 ≤ m f) ∧
    (∀ (g : G) (f₁ f₂ : lp (fun _ : G => ℝ) ⊤), (∀ x : G, f₂ x = f₁ (g⁻¹ * x)) → m f₂ = m f₁)

/-- A discrete group `G` satisfies the Følner condition if there exists a net `(F_j)_{j ∈ J}` of
nonempty finite subsets of `G` with `|F_j △ g F_j| / |F_j| → 0` for every `g ∈ G`. -/
def HasFolnerNet (G : Type) [Group G] : Prop :=
  ∃ (J : Type) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J) (F : J → Finset G),
    (∀ j : J, (F j).Nonempty) ∧
    ∀ g : G, Filter.Tendsto
      (fun j : J => ((symmDiff (F j) ((F j).image (g * ·))).card : ℝ) / ((F j).card : ℝ))
      Filter.atTop (nhds 0)

theorem main : ∀ (G : Type) [Group G], IsAmenable G → HasFolnerNet G := by
  sorry

end OMA.S_mo_486646

import Mathlib

/-!
# Generating-bijective groups

Source: https://mathoverflow.net/questions/237908
Credit: @MBMMurad

The question: two finitely generated groups `G` and `H` are called generating-bijective "when
there exist homomorphisms φ : G → H and ψ : H → G such that, for each ordered generating sets 𝔤
and 𝔥 of G and H, resp. we can find ordered generating sets 𝔥' and 𝔤' of H and G resp. such that
φ(𝔤') = 𝔥, ψ(𝔥') = 𝔤". "Do there exist finitely generated groups G and H along with
epimorphisms φ : G → H and ψ : H → G, such that G and H aren't generating-bijective?" No answer
has been posted.

Formalization notes:
* In the comments Yves Cornulier restates the lifting condition for subsets: every generating set
  of `H` is the one-to-one image under `φ` of a generating set of `G`. The asker agrees, noting
  that the one-to-one requirement records the size of the generating set, which is why the
  question speaks of ordered generating sets. `LiftsGeneratingSets f` is this condition, and
  `GeneratingBijective G H` asks for `φ` and `ψ` that both satisfy it.
* (The restatement in the comments asks for epimorphisms `G → H → G` with no lifting `G → H`;
  swapping `G` and `H` shows that this is equivalent to `main`.)
* Groups live in `Type`; finitely generated groups are countable, so this loses nothing.
-/

namespace OMA.S_mo_237908

/-- Every generating set of `H` is the one-to-one image under `f` of a generating set of `G`. -/
def LiftsGeneratingSets {G H : Type} [Group G] [Group H] (f : G →* H) : Prop :=
  ∀ S : Set H, Subgroup.closure S = ⊤ →
    ∃ T : Set G, Subgroup.closure T = ⊤ ∧ Set.InjOn f T ∧ f '' T = S

/-- `G` and `H` are generating-bijective. -/
def GeneratingBijective (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (φ : G →* H) (ψ : H →* G), LiftsGeneratingSets φ ∧ LiftsGeneratingSets ψ

/-- Some finitely generated groups with epimorphisms both ways are not generating-bijective. -/
theorem main : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    Group.FG G ∧ Group.FG H ∧
      (∃ φ : G →* H, Function.Surjective φ) ∧ (∃ ψ : H →* G, Function.Surjective ψ) ∧
      ¬ GeneratingBijective G H := by
  sorry

end OMA.S_mo_237908

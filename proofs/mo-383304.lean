import OMAStatements.S_mo_383304
import Mathlib

/-!
# Proof of OMA.S_mo_383304.main

For a discrete abelian group `G`, a sequence `a : ℕ → (ℕ → G)` converges to `0`
in the product topology if and only if every coordinate sequence `i ↦ a i j` is
eventually `0`, i.e., has finite support. Transposing `(i, j)` gives an explicit
additive group isomorphism `nullSequences G ≃+ (ℕ → ℕ →₀ G)`.
-/

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hfin : ∀ a : ℕ → ℕ → G, a ∈ OMA.S_mo_383304.nullSequences G →
      ∀ j : ℕ, ({i : ℕ | a i j ≠ 0} : Set ℕ).Finite := by
    intro a ha j
    have hj : Tendsto (fun i => a i j) atTop (𝓝 (0 : G)) :=
      (tendsto_pi_nhds.mp ha) j
    rw [nhds_discrete, tendsto_pure] at hj
    obtain ⟨N, hN⟩ := eventually_atTop.mp hj
    refine (Finset.finite_toSet (Finset.range N)).subset ?_
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    exact hi (hN i (not_lt.mp hlt))
  have hconv : ∀ f : ℕ → ℕ →₀ G,
      (fun i j => f j i) ∈ OMA.S_mo_383304.nullSequences G := by
    intro f
    change Tendsto (fun i j => f j i) atTop (𝓝 0)
    rw [tendsto_pi_nhds]
    intro j
    rw [nhds_discrete, tendsto_pure]
    rw [eventually_atTop]
    refine ⟨(f j).support.sup id + 1, fun i hi => ?_⟩
    by_contra hne
    have hmem : i ∈ (f j).support := Finsupp.mem_support_iff.mpr hne
    have hle : i ≤ (f j).support.sup id := Finset.le_sup (f := id) hmem
    omega
  let e : OMA.S_mo_383304.nullSequences G ≃+ (ℕ → ℕ →₀ G) := {
    toFun := fun a j => Finsupp.ofSupportFinite (fun i => a.1 i j) (hfin a.1 a.2 j)
    invFun := fun f => ⟨fun i j => f j i, hconv f⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => funext fun _ => Finsupp.ext fun _ => rfl
    map_add' := fun _ _ => funext fun _ => Finsupp.ext fun _ => rfl }
  exact ⟨e⟩

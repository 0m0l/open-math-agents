import OMAReductions.R_opg_c_r_stability_conjecture_R1_H2_R1

/-!
# Periodic density from local closing and persistence of gaps

Choose a nearby map at which gaps in the periodic set persist locally.
It is still structurally stable because the original conjugacy neighborhood
contains a neighborhood of the chosen map. At any nonperiodic nonwandering
point we can exclude every prescribed finite list of short returns, so the
closing hypothesis need only treat arbitrarily long returns.
-/

namespace OMA.R_opg_c_r_stability_conjecture_R1_H2_R1_H1_R1

open Manifold OMA.S_opg_c_r_stability_conjecture
open scoped ContDiff Manifold

private theorem long_returns {M : Type} [TopologicalSpace M] [T2Space M]
    {f : M → M} (hf : Continuous f) {x : M} (hn : x ∈ nonwandering f)
    (hp : x ∉ periodic f) (U : Set M) (ho : IsOpen U) (hx : x ∈ U) (N : ℕ) :
    ∃ n > N, ∃ y ∈ U, (f^[n]) y ∈ U := by
  induction N generalizing U with
  | zero => exact hn U ho hx
  | succ k ih =>
    have hne : x ≠ (f^[k+1]) x := fun h => hp ⟨k+1, Nat.succ_pos _, h.symm⟩
    obtain ⟨V,W,hV,hW,hxV,hxW,hd⟩ := t2_separation hne
    obtain ⟨n,hnk,y,⟨⟨hy,hyV⟩,hyW⟩,⟨⟨hz,hzV⟩,_⟩⟩ :=
      ih ((U ∩ V) ∩ (f^[k+1]) ⁻¹' W) ((ho.inter hV).inter (hW.preimage (hf.iterate _)))
        ⟨⟨hx,hxV⟩,hxW⟩
    have hne' : n ≠ k + 1 := by
      rintro rfl
      exact Set.disjoint_left.mp hd hzV hyW
    exact ⟨n, by omega, y, hy, hz⟩

private theorem nearby_stable {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Space d) M] (A : AmbientModel d e M) {r : ℕ∞}
    (f : Diffeomorphism d M r) (hs : IsStructurallyStable A f) :
    ∃ (k : ℕ) (δ : ℝ), (k : ℕ∞) ≤ r ∧ 0 < δ ∧
      ∀ g : Diffeomorphism d M r, A.Close k δ f.equiv g.equiv → IsStructurallyStable A g := by
  obtain ⟨k, ε, hk, he, h⟩ := hs
  refine ⟨k, ε/2, hk, half_pos he, ?_⟩
  intro g hg
  obtain ⟨u, hu⟩ := h g (fun x j hj => (hg x j hj).trans (half_lt_self he))
  refine ⟨k, ε/2, hk, half_pos he, ?_⟩
  intro q hq
  have hfq : A.Close k ε f.equiv q.equiv := by
    intro x j hj
    have ht := add_lt_add (hg x j hj) (hq x j hj)
    rw [add_halves] at ht
    simp only [← dist_eq_norm] at ht ⊢
    exact lt_of_le_of_lt (dist_triangle _ _ _) ht
  obtain ⟨v, hv⟩ := h q hfq
  refine ⟨u.symm.trans v, fun x => ?_⟩
  change v (u.symm (g.equiv x)) = q.equiv (v (u.symm x))
  rw [← hv]
  apply congrArg v
  apply u.injective
  rw [u.apply_symm_apply, hu, u.apply_symm_apply]

/-- Density of maps where every point outside the periodic closure has a
neighborhood free of periodic points for all sufficiently small perturbations. -/
def H1 : Prop :=
  ∀ (d e : ℕ), 1 ≤ d → d + 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
    ∀ (A : AmbientModel d e M) (r : ℕ∞), 2 ≤ r →
      ∀ (f : Diffeomorphism d M r) (k : ℕ) (ε : ℝ), (k : ℕ∞) ≤ r → 0 < ε →
        ∃ g : Diffeomorphism d M r, A.Close k ε f.equiv g.equiv ∧
          ∀ x ∉ closure (periodic g.equiv), ∃ (U : Set M) (j : ℕ) (δ : ℝ),
            IsOpen U ∧ x ∈ U ∧ (j : ℕ∞) ≤ r ∧ 0 < δ ∧
              ∀ q : Diffeomorphism d M r, A.Close j δ g.equiv q.equiv →
                Disjoint U (periodic q.equiv)

/-- Local closing only at stable maps, at points with arbitrarily long local returns. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 1 ≤ d → d + 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
    ∀ (A : AmbientModel d e M) (r : ℕ∞), 2 ≤ r →
      ∀ g : Diffeomorphism d M r, IsStructurallyStable A g →
        ∀ x : M, x ∉ periodic g.equiv →
          (∀ V : Set M, IsOpen V → x ∈ V →
            ∀ N : ℕ, ∃ n > N, ∃ y ∈ V, (g.equiv^[n]) y ∈ V) →
          ∀ U : Set M, IsOpen U → x ∈ U →
          ∀ (j : ℕ) (δ : ℝ), (j : ℕ∞) ≤ r → 0 < δ →
            ∃ q : Diffeomorphism d M r, A.Close j δ g.equiv q.equiv ∧
              ∃ z ∈ U, z ∈ periodic q.equiv

theorem main : H1 → H2 → OMA.R_opg_c_r_stability_conjecture_R1_H2_R1.H1 := by
  intro hdense hclose d e hd he M _ _ _ _ _ _ A r hr f hs k ε hk hε
  obtain ⟨j, δ, hj, hδ, hstable⟩ := nearby_stable A f hs
  have hmax : ((max k j : ℕ) : ℕ∞) ≤ r := by
    rcases le_total k j with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨g, hg, hgap⟩ := hdense d e hd he M A r hr f (max k j) (min ε δ)
    hmax (lt_min hε hδ)
  have hsg := hstable g (fun x i hi => (lt_min_iff.mp (hg x i (le_max_of_le_right hi))).2)
  refine ⟨g, fun x i hi => (lt_min_iff.mp (hg x i (le_max_of_le_left hi))).1, ?_⟩
  intro x hx
  by_contra h
  obtain ⟨U, m, η, ho, hU, hm, hη, hfree⟩ := hgap x h
  have hp : x ∉ periodic g.equiv := fun hper => h (subset_closure hper)
  obtain ⟨q, hq, z, hz, hper⟩ := hclose d e hd he M A r hr g hsg x hp
    (long_returns g.smooth.continuous hx hp) U ho hU m η hm hη
  exact Set.disjoint_left.mp (hfree q hq) hz hper

end OMA.R_opg_c_r_stability_conjecture_R1_H2_R1_H1_R1

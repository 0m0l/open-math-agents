import OMAStatements.S_mo_390566
import Mathlib

open scoped Manifold ContDiff Topology in
open OMA.S_mo_390566 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_390566.main := by
  intro G E V S _ _ _ _ _ _ _ _ _ _ _ _ _ _ r s j hjinj hjc hrc hint hsm A hA hjA hAj h4 h5
  have hrg : ∀ g, Continuous (fun v => r g v) := fun g =>
    hrc.comp (continuous_const.prodMk continuous_id)
  have F1 : ∀ (W : ClosedInv r) (v : V), v ∈ W.1 → ∀ n, j (A n v) ∈ W.1 := by
    intro W v hv n
    have hsub : closure (↑(Submodule.span ℝ (Set.range (fun g => r g v))) : Set V) ⊆
        (W.1 : Set V) :=
      closure_minimal (Submodule.span_le.mpr (by
        rintro _ ⟨g, rfl⟩
        exact W.2.2 g v hv)) W.2.1
    exact hsub (h4 n v)
  have F2 : ∀ (U : ClosedInv s) (x : S), x ∈ U.1 → ∀ n, A n (j x) ∈ U.1 := by
    intro U x hx n
    have hsub : closure (↑(Submodule.span ℝ (Set.range (fun g => s g x))) : Set S) ⊆
        (U.1 : Set S) :=
      closure_minimal (Submodule.span_le.mpr (by
        rintro _ ⟨g, rfl⟩
        exact U.2.2 g x hx)) U.2.1
    exact hsub (h5 n x)
  let fwd : ClosedInv r → ClosedInv s := fun W =>
    ⟨W.1.comap j, W.2.1.preimage hjc, fun g x hx => by
      show j (s g x) ∈ W.1
      rw [hint]
      exact W.2.2 g _ hx⟩
  let bwd : ClosedInv s → ClosedInv r := fun U =>
    ⟨(U.1.map j).topologicalClosure, Submodule.isClosed_topologicalClosure _, fun g v hv => by
      show r g v ∈ closure ((U.1.map j : Submodule ℝ V) : Set V)
      refine map_mem_closure (hrg g) hv ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨s g u, U.2.2 g u hu, hint g u⟩⟩
  have P1 : ∀ W : ClosedInv r, (bwd (fwd W)).1 = W.1 := by
    intro W
    ext v
    show v ∈ closure (((W.1.comap j).map j : Submodule ℝ V) : Set V) ↔ v ∈ W.1
    constructor
    · intro hv
      refine (closure_minimal ?_ W.2.1) hv
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro hv
      exact mem_closure_of_tendsto (hjA v)
        (Filter.Eventually.of_forall fun n => ⟨A n v, F1 W v hv n, rfl⟩)
  have P2 : ∀ U : ClosedInv s, (fwd (bwd U)).1 = U.1 := by
    intro U
    ext x
    show j x ∈ closure ((U.1.map j : Submodule ℝ V) : Set V) ↔ x ∈ U.1
    constructor
    · intro hx
      have hAn : ∀ n, A n (j x) ∈ (U.1 : Set S) := by
        intro n
        have h6 : A n (j x) ∈ closure (U.1 : Set S) := by
          refine map_mem_closure (hA n) hx ?_
          rintro _ ⟨u, hu, rfl⟩
          exact F2 U u hu n
        rwa [U.2.1.closure_eq] at h6
      exact U.2.1.mem_of_tendsto (hAj x) (Filter.Eventually.of_forall hAn)
    · intro hx
      exact subset_closure ⟨x, hx, rfl⟩
  have fwd_mono : ∀ W W' : ClosedInv r, W.1 ≤ W'.1 → (fwd W).1 ≤ (fwd W').1 :=
    fun W W' h => Submodule.comap_mono h
  have bwd_mono : ∀ U U' : ClosedInv s, U.1 ≤ U'.1 → (bwd U).1 ≤ (bwd U').1 :=
    fun U U' h => Submodule.topologicalClosure_mono (Submodule.map_mono h)
  have Fe : ClosedInv r ↪o ClosedInv s := OrderEmbedding.ofMapLEIff fwd (fun W W' =>
    ⟨fun h => by
      show W.1 ≤ W'.1
      rw [← P1 W, ← P1 W']
      exact bwd_mono _ _ h, fun h => fwd_mono W W' h⟩)
  have Be : ClosedInv s ↪o ClosedInv r := OrderEmbedding.ofMapLEIff bwd (fun U U' =>
    ⟨fun h => by
      show U.1 ≤ U'.1
      rw [← P2 U, ← P2 U']
      exact fwd_mono _ _ h, fun h => bwd_mono U U' h⟩)
  unfold topLength
  apply le_antisymm
  · exact iSup_le fun n => iSup_le fun ⟨e⟩ => le_iSup₂_of_le n ⟨e.trans Fe⟩ le_rfl
  · exact iSup_le fun n => iSup_le fun ⟨e⟩ => le_iSup₂_of_le n ⟨e.trans Be⟩ le_rfl

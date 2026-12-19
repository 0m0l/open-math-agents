import OMAStatements.S_mo_506936
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.MetricSpace.Kuratowski

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_506936_R1

open Bundle Set TopologicalSpace
open OMA.S_mo_506936 (CechVanishesAbove FiniteOpenCover)

universe u v

/-- The totally disconnected case needs positive rank but no cohomological hypothesis.
The small-universe formulation suffices by re-presenting the base and fibers. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    (k : ℕ), 0 < k →
    ∀ (E : X → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
      [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (Fin k → ℂ) E)]
      [FiberBundle (Fin k → ℂ) E] [VectorBundle ℂ (Fin k → ℂ) E],
      ∃ s : ∀ x : X, E x,
        Continuous (fun x => (⟨x, s x⟩ : TotalSpace (Fin k → ℂ) E)) ∧ ∀ x, s x ≠ 0

/-- The complementary case over bases and fibers in the small universe. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    ¬ TotallyDisconnectedSpace X →
    ∀ (d k : ℕ), d < 2 * k → CechVanishesAbove X d →
    ∀ (E : X → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
      [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (Fin k → ℂ) E)]
      [FiberBundle (Fin k → ℂ) E] [VectorBundle ℂ (Fin k → ℂ) E],
      ∃ s : ∀ x : X, E x,
        Continuous (fun x => (⟨x, s x⟩ : TotalSpace (Fin k → ℂ) E)) ∧ ∀ x, s x ≠ 0

/-- Refine the trivialization domains to disjoint clopens and use a fixed
nonzero vector in local coordinates on each clopen. -/
theorem totallyDisconnectedCase : H1 := by
  classical
  intro X _ _ _ k hk E _ _ _ _ _ _
  let e (x : X) := trivializationAt (Fin k → ℂ) E x
  let U (x : X) : Opens X := ⟨(e x).baseSet, (e x).open_baseSet⟩
  have hc : IsOpenCover U := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    exact (le_iSup U x) (show x ∈ U x from mem_baseSet_trivializationAt (Fin k → ℂ) E x)
  obtain ⟨n, W, hW, hcover, hd⟩ := hc.exists_finite_nonempty_disjoint_clopen_cover
  choose a ha using fun i => (hW i).2
  have hmem (x : X) : ∃ i, x ∈ (W i : Set X) :=
    mem_iUnion.mp (hcover (mem_univ x))
  let idx (x : X) := (hmem x).choose
  have hidx (x : X) : x ∈ (W (idx x) : Set X) := (hmem x).choose_spec
  have hunique (i : Fin n) (x : X) (hx : x ∈ (W i : Set X)) : idx x = i := by
    by_contra hne
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hne)) (hidx x) hx
  let w : Fin k → ℂ := fun _ => 1
  have hw : w ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0, hk⟩)
  let s (x : X) := (e (a (idx x))).symmL ℂ x w
  refine ⟨s, ?_, ?_⟩
  · refine continuous_of_continuousOn_iUnion_of_isOpen (s := fun i => (W i : Set X))
      (fun i => ?_) (fun i => (W i).isClopen.isOpen) (eq_univ_of_univ_subset hcover)
    have hl := (e (a i)).continuousOn_symm.comp
      (continuous_id.prodMk (continuous_const (y := w))).continuousOn
      (fun x hx => show (x, w) ∈ (e (a i)).baseSet ×ˢ univ from ⟨ha i hx, mem_univ w⟩)
    refine hl.congr ?_
    intro x hx
    change (⟨x, s x⟩ : TotalSpace (Fin k → ℂ) E) = _
    simp only [s, hunique i x hx, (e (a i)).symmL_apply (R := ℂ) (ha i hx)]
    rfl
  · intro x hx
    apply hw
    have h := (e (a (idx x))).continuousLinearMapAt_symmL (R := ℂ) (ha (idx x) (hidx x)) w
    change (e (a (idx x))).continuousLinearMapAt ℂ x (s x) = w at h
    simpa only [hx, map_zero] using h.symm

/-- Transport absolute Čech vanishing by pulling covers and their refinements
back along the two inverse homeomorphisms. The index tuples are unchanged. -/
private theorem cech_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (d : ℕ)
    (h : CechVanishesAbove X d) : CechVanishesAbove Y d := by
  intro q hq U c hc
  let U' : FiniteOpenCover X :=
    ⟨U.size, fun i => f ⁻¹' U.sets i, fun i => (U.isOpen_sets i).preimage f.continuous,
      fun x => U.covers (f x)⟩
  let tu {l : ℕ} (i : U'.Tuple l) : U.Tuple l :=
    ⟨i.val, by obtain ⟨x, hx⟩ := i.property; exact ⟨f x, hx⟩⟩
  have hc' (i : U'.Tuple (q + 2)) : U'.coboundary (fun j => c (tu j)) i = 0 := by
    exact hc (tu i)
  obtain ⟨V', r, hr, b, hb⟩ := h q hq U' (fun j => c (tu j)) hc'
  let V : FiniteOpenCover Y :=
    ⟨V'.size, fun i => f.symm ⁻¹' V'.sets i,
      fun i => (V'.isOpen_sets i).preimage f.symm.continuous, fun y => V'.covers (f.symm y)⟩
  have hr' (i : Fin V.size) : V.sets i ⊆ U.sets (r i) := by
    intro y hy
    have hy' : f (f.symm y) ∈ U.sets (r i) := hr i hy
    simpa only [f.apply_symm_apply] using hy'
  let tv {l : ℕ} (i : V.Tuple l) : V'.Tuple l :=
    ⟨i.val, by obtain ⟨y, hy⟩ := i.property; exact ⟨f.symm y, hy⟩⟩
  exact ⟨V, r, hr', fun i => b (tv i), fun i => hb (tv i)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_506936.main := by
  classical
  intro h1 h2 X _ _ d k hdim hC E _ _ _ _ _ _
  obtain ⟨g, hg⟩ := KuratowskiEmbedding.exists_isometric_embedding X
  let Y : Type := range g
  let f : X ≃ₜ Y := hg.isometryEquivOnRange.toHomeomorph
  letI : CompactSpace Y := f.compactSpace
  let F := Fin k → ℂ
  let e (i : X) := trivializationAt F E i
  let Z : VectorBundleCore ℂ Y F X :=
    { baseSet := fun i => f.symm ⁻¹' (e i).baseSet
      isOpen_baseSet := fun i => (e i).open_baseSet.preimage f.symm.continuous
      indexAt := f.symm
      mem_baseSet_at := fun y => mem_baseSet_trivializationAt F E (f.symm y)
      coordChange := fun i j y => (e i).coordChangeL ℂ (e j) (f.symm y)
      coordChange_self := by
        intro i y hy w
        rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change (e i) (e i) ⟨hy, hy⟩]
        exact (e i).continuousLinearEquivAt ℂ (f.symm y) hy |>.apply_symm_apply w
      continuousOn_coordChange := fun i j =>
        (continuousOn_coordChange (R := ℂ) (e i) (e j)).comp
          f.symm.continuous.continuousOn (fun _ hy => hy)
      coordChange_comp := by
        intro i j l y hy w
        rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change (e i) (e j) ⟨hy.1.1, hy.1.2⟩,
          ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change (e j) (e l) ⟨hy.1.2, hy.2⟩,
          ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change (e i) (e l) ⟨hy.1.1, hy.2⟩]
        let p := (e i).continuousLinearEquivAt ℂ (f.symm y) hy.1.1
        let q := (e j).continuousLinearEquivAt ℂ (f.symm y) hy.1.2
        let r := (e l).continuousLinearEquivAt ℂ (f.symm y) hy.2
        change r (q.symm (q (p.symm w))) = r (p.symm w)
        rw [q.symm_apply_apply] }
  have hs : ∃ s : ∀ y : Y, Z.Fiber y,
      Continuous (fun y => (⟨y, s y⟩ : TotalSpace F Z.Fiber)) ∧ ∀ y, s y ≠ 0 := by
    by_cases ht : TotallyDisconnectedSpace Y
    · letI : TotallyDisconnectedSpace Y := ht
      exact h1 Y k (by omega) Z.Fiber
    · exact h2 Y ht d k hdim (cech_homeomorph f d hC) Z.Fiber
  obtain ⟨s, hs, hs0⟩ := hs
  have hbase (x : X) : x ∈ (e x).baseSet := mem_baseSet_trivializationAt F E x
  let t (x : X) : E x := ((e x).continuousLinearEquivAt ℂ x (hbase x)).symm (s (f x))
  refine ⟨t, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro x₀
    apply (FiberBundle.continuousAt_section (F := F) (s := t) x₀).mpr
    let A := (e x₀).baseSet
    have hA : A ∈ nhds x₀ := (e x₀).open_baseSet.mem_nhds (hbase x₀)
    have hl : ContinuousOn (fun x : X => ((Z.localTriv x₀) ⟨f x, s (f x)⟩).2) A := by
      have hmap : MapsTo (fun x : X => (⟨f x, s (f x)⟩ : TotalSpace F Z.Fiber))
          A (Z.localTriv x₀).source := by
        intro x hx
        apply (Z.mem_localTriv_source (i := x₀) _).mpr
        change f.symm (f x) ∈ (e x₀).baseSet
        simpa only [f.symm_apply_apply] using hx
      exact ((Z.localTriv x₀).continuousOn.comp (hs.comp f.continuous).continuousOn hmap).snd
    apply (hl x₀ (hbase x₀)).continuousAt hA |>.congr_of_eventuallyEq
    filter_upwards [hA] with x hx
    rw [Z.localTriv_apply]
    simp only [Z, f.symm_apply_apply]
    rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change (e x) (e x₀) ⟨hbase x, hx⟩]
    exact (congrFun ((e x₀).continuousLinearEquivAt_apply ℂ x hx) (t x)).symm
  · intro x hx
    apply hs0 (f x)
    let p := (e x).continuousLinearEquivAt ℂ x (hbase x)
    have hz : p (p.symm (s (f x))) = (0 : F) := by
      change p (t x) = 0
      rw [hx, map_zero]
    exact (p.apply_symm_apply (s (f x))).symm.trans hz

end OMA.R_mo_506936_R1

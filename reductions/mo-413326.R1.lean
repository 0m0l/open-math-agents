import OMAStatements.S_mo_413326

/-! Credit: @bigdegenenergy.
The hypotheses are stated in `Type`. The combination proof transports a finite CW
structure to a homeomorphic model in that universe, preserving the cell dimensions.
-/

namespace OMA.R_mo_413326_R1

open Set

/-- The torus case has a single globally injective continuous map. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] [Topology.CWComplex.Finite (univ : Set X)],
    (Nonempty (Topology.CWComplex.cell (univ : Set X) n) ∧
      (∀ m : ℕ, n < m → IsEmpty (Topology.CWComplex.cell (univ : Set X) m))) →
    Nonempty (X ≃ₜ (Fin n → Circle)) →
    ∃ f : ContinuousMap X (EuclideanSpace ℝ (Fin (2 * n))), Function.Injective f

/-- The remaining finite CW complexes, with no torus homeomorphism. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] [Topology.CWComplex.Finite (univ : Set X)],
    (Nonempty (Topology.CWComplex.cell (univ : Set X) n) ∧
      (∀ m : ℕ, n < m → IsEmpty (Topology.CWComplex.cell (univ : Set X) m))) →
    (¬ Nonempty (X ≃ₜ (Fin n → Circle))) →
    ∃ f : ContinuousMap X (EuclideanSpace ℝ (Fin (2 * n))), IsLocallyInjective f

/-- Take the real and imaginary parts in each circle factor and reindex the coordinates. -/
theorem torus_case : H1 := by
  intro n X _ _ _ _ _ hX
  obtain ⟨e⟩ := hX
  let idx : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
  let g : (Fin n → Circle) → Fin (2 * n) → ℝ := fun z j ↦
    if (idx.symm j).1 = 0 then (z (idx.symm j).2 : ℂ).re else (z (idx.symm j).2 : ℂ).im
  have hg : Continuous g := by
    apply continuous_pi
    intro j
    have hc : Continuous (fun z : Fin n → Circle ↦ (z (idx.symm j).2 : ℂ)) :=
      continuous_subtype_val.comp (continuous_apply (idx.symm j).2)
    dsimp only [g]
    split
    · exact Complex.continuous_re.comp hc
    · exact Complex.continuous_im.comp hc
  have hi : Function.Injective g := by
    intro z w h
    funext i
    apply Circle.coe_injective
    apply Complex.ext
    · simpa [g] using congrFun h (idx (0, i))
    · simpa [g] using congrFun h (idx (1, i))
  let eucl := (PiLp.homeomorph 2 (fun _ : Fin (2 * n) ↦ ℝ)).symm
  exact ⟨⟨eucl ∘ g ∘ e, eucl.continuous.comp (hg.comp e.continuous)⟩,
    eucl.injective.comp (hi.comp e.injective)⟩

/-- Transport the topology and characteristic maps to a small carrier. -/
private theorem small_cw_model (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] [Topology.CWComplex.Finite (univ : Set X)]
    (hd : Nonempty (Topology.CWComplex.cell (univ : Set X) n) ∧
      ∀ m : ℕ, n < m → IsEmpty (Topology.CWComplex.cell (univ : Set X) m)) :
    ∃ (Y : Type) (t : TopologicalSpace Y) (c : @Topology.CWComplex Y t univ),
      @Topology.RelCWComplex.Finite Y t univ ∅ (@Topology.CWComplex.instRelCWComplex Y t univ c) ∧
      Nonempty (@Homeomorph X Y _ t) ∧
      Nonempty (@Topology.CWComplex.cell Y t univ c n) ∧
      ∀ m : ℕ, n < m → IsEmpty (@Topology.CWComplex.cell Y t univ c m) := by
  classical
  let C : Set X := univ
  let A (m : ℕ) := Fin (Nat.card (Topology.CWComplex.cell C m))
  let k (m : ℕ) : A m ≃ Topology.CWComplex.cell C m :=
    (@Finite.equivFin (Topology.CWComplex.cell C m)
      (Topology.CWComplex.FiniteType.finite_cell (C := C) m)).symm
  let p : (Σ m, A m × (Fin m → ℝ)) → X :=
    fun s ↦ Topology.CWComplex.map s.1 (k s.1 s.2.1) s.2.2
  have cover (x : X) : ∃ m j v, v ∈ Metric.closedBall 0 1 ∧ Topology.CWComplex.map (C := C) m j v = x := by
    have hx : x ∈ ⋃ (m : ℕ) (j : Topology.CWComplex.cell C m),
        Topology.CWComplex.map m j '' Metric.closedBall 0 1 := by
      rw [Topology.CWComplex.union' (C := C)]
      trivial
    simpa only [mem_iUnion, mem_image] using hx
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨m, j, v, _, hv⟩ := cover x
    exact ⟨⟨m, (k m).symm j, v⟩, by simpa [p] using hv⟩
  letI : Small.{0} X := small_of_surjective hp
  let Y := Shrink.{0} X
  let d : Y ≃ X := (equivShrink X).symm
  letI t : TopologicalSpace Y := TopologicalSpace.induced d inferInstance
  let e : X ≃ₜ Y := (d.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  let q (m : ℕ) (j : A m) := (Topology.CWComplex.map m (k m j)).transEquiv e.toEquiv
  have himage (m : ℕ) (j : A m) (s : Set (Fin m → ℝ)) :
      q m j '' s = e '' (Topology.CWComplex.map m (k m j) '' s) := by
    exact (image_image e (Topology.CWComplex.map m (k m j)) s).symm
  have hA (m : ℕ) (hm : n < m) : IsEmpty (A m) :=
    ⟨fun j ↦ (hd.2 m hm).false (k m j)⟩
  have hempty : ∀ᶠ m in Filter.atTop, IsEmpty (A m) :=
    Filter.eventually_atTop.2 ⟨n + 1, fun m hm ↦ hA m hm⟩
  have hfin (m : ℕ) : Finite (A m) := inferInstanceAs (Finite (Fin _))
  have hsource (m : ℕ) (j : A m) : (q m j).source = Metric.ball 0 1 :=
    Topology.CWComplex.source_eq m (k m j)
  have hcont (m : ℕ) (j : A m) : ContinuousOn (q m j) (Metric.closedBall 0 1) :=
    e.continuous.comp_continuousOn (Topology.CWComplex.continuousOn m (k m j))
  have hsymm (m : ℕ) (j : A m) : ContinuousOn (q m j).symm (q m j).target :=
    (Topology.CWComplex.continuousOn_symm m (k m j)).comp e.symm.continuous.continuousOn (fun _ h ↦ h)
  have hdisj : (univ : Set (Σ m, A m)).PairwiseDisjoint (fun s ↦ q s.1 s.2 '' Metric.ball 0 1) := by
    intro a _ b _ hab
    change Disjoint (q a.1 a.2 '' _) (q b.1 b.2 '' _)
    rw [himage, himage]
    apply disjoint_image_of_injective e.injective
    let K := Equiv.sigmaCongrRight k
    have h := Topology.CWComplex.pairwiseDisjoint' (C := C)
    exact @h (K a) (mem_univ _) (K b) (mem_univ _) (fun h ↦ hab (K.injective h))
  have hattach (m : ℕ) (j : A m) : MapsTo (q m j) (Metric.sphere 0 1)
      (⋃ (l : ℕ) (_ : l < m) (i : A l), q l i '' Metric.closedBall 0 1) := by
    intro v hv
    obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo' (C := C) m (k m j)
    have h := hI hv
    simp only [mem_iUnion, mem_image] at h ⊢
    obtain ⟨l, hl, i, _, w, hw, heq⟩ := h
    exact ⟨l, hl, (k l).symm i, w, hw, by simpa [q] using congrArg e heq⟩
  have hunion : (⋃ (m : ℕ) (j : A m), q m j '' Metric.closedBall 0 1) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨m, j, v, hv, heq⟩ := cover x
    simp only [mem_iUnion, mem_image]
    exact ⟨m, (k m).symm j, v, hv, by simpa [q] using congrArg e heq⟩
  let c := Topology.CWComplex.mkFinite (univ : Set Y) A q hempty hfin hsource hcont hsymm hdisj hattach hunion
  refine ⟨Y, t, c, Topology.CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _, ⟨e⟩, ?_, hA⟩
  exact hd.1.map (k n).symm

/-- Split by torus homeomorphism and weaken global injectivity in the torus case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_413326.main := by
  intro h1 h2 n X _ _ _ _ hd
  classical
  obtain ⟨Y, t, c, hfin, ⟨e⟩, hdim⟩ := small_cw_model n X hd
  letI : TopologicalSpace Y := t
  letI : Topology.CWComplex (univ : Set Y) := c
  haveI : Topology.CWComplex.Finite (univ : Set Y) := hfin
  haveI : T2Space Y := e.t2Space
  have he : ∃ f : ContinuousMap Y (EuclideanSpace ℝ (Fin (2 * n))), IsLocallyInjective f := by
    by_cases ht : Nonempty (Y ≃ₜ (Fin n → Circle))
    · obtain ⟨f, hf⟩ := h1 n Y hdim ht
      exact ⟨f, hf.IsLocallyInjective⟩
    · exact h2 n Y hdim ht
  obtain ⟨f, hf⟩ := he
  exact ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩, hf.comp_right e.continuous e.injective⟩

end OMA.R_mo_413326_R1

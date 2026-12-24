import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1
import Mathlib

-- Credit: @chenran818
-- Newmans first (local) and second (rigidity) theorems, via prime-order Cauchy reduction.
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H2_R1
open Set Filter Metric
open scoped Topology
noncomputable section

theorem uniform_chart_open {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (K : Set X) (hK : IsCompact K) (hKs : K ⊆ e.source) (δ : ℝ) :
    IsOpen {c : C(X,X) | ∀ y ∈ K, c y ∈ e.source ∧ dist (e (c y)) (e y) < δ} := by
  rw [isOpen_iff_mem_nhds]
  intro c hc
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have hcy := hc y hy
  have heval : Continuous (fun z : C(X,X) × X => z.1 z.2) := continuous_eval
  have hsrc : ∀ᶠ z : C(X,X) × X in 𝓝 (c,y), z.1 z.2 ∈ e.source :=
    heval.continuousAt (e.open_source.mem_nhds hcy.1)
  have hfirst : ContinuousAt (fun z : C(X,X) × X => e (z.1 z.2)) (c,y) :=
    ContinuousAt.comp (f := fun z : C(X,X) × X => z.1 z.2) (x := (c,y))
      (e.continuousAt hcy.1) heval.continuousAt
  have hsecond : ContinuousAt (fun z : C(X,X) × X => e z.2) (c,y) :=
    (e.continuousAt (hKs hy)).comp continuous_snd.continuousAt
  have hdist : ContinuousAt (fun z : C(X,X) × X => dist (e (z.1 z.2)) (e z.2)) (c,y) :=
    continuous_dist.continuousAt.comp (hfirst.prodMk hsecond)
  have hclose : ∀ᶠ z : C(X,X) × X in 𝓝 (c,y), dist (e (z.1 z.2)) (e z.2) < δ :=
    hdist (isOpen_Iio.mem_nhds hcy.2)
  exact hsrc.and hclose

theorem exists_prime_perm {X : Type} (F : Subgroup (Equiv.Perm X)) [Finite F]
    (h : F ≠ ⊥) :
    ∃ p : ℕ, ∃ g ∈ F, p.Prime ∧ orderOf g = p := by
  have : Nontrivial F := F.nontrivial_iff_ne_bot.mpr h
  have hc : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show Nat.card F ≠ 1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := F) p hpd
  refine ⟨p,g.1,g.2,hp,?_⟩
  exact (orderOf_injective F.subtype Subtype.val_injective g).trans hg

/-- Newman local small-orbit theorem. On the inner ball of a chart, prime-period actions
which move every point of the outer ball by less than one quarter of its inner radius fix
the entire inner ball. It is enough to apply Newman's first theorem on a saturated
open ball about each point of the inner ball. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (a : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
    0 < r → closedBall a (2*r) ⊆ e.target →
    ∀ (p : ℕ) (g : Equiv.Perm X), p.Prime → g^p = 1 →
      (∀ i < p, Continuous ((g^i : Equiv.Perm X) : X → X)) →
      (∀ i < p, ∀ y ∈ e.symm '' closedBall a (2*r),
        (g^i) y ∈ e.source ∧ dist (e ((g^i) y)) (e y) < r/4) →
      ∀ y ∈ e.source ∩ e ⁻¹' ball a r, g y = y

/-- Newman's second theorem: a prime-period homeomorphism fixing an open set is trivial. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) (g : Equiv.Perm X),
    p.Prime → g^p = 1 →
    (∀ i < p, Continuous ((g^i : Equiv.Perm X) : X → X)) →
    (∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, g y = y) → g = 1

theorem main : H1 → H2 →
    OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1.H2 := by
  intro h1 h2 X _ _ _ _
  let E := EuclideanSpace ℝ (Fin 3)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let e := chartAt E x
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds E x)
  let r := ε/3
  have hr : 0 < r := by dsimp [r]; positivity
  have hball : closedBall (e x) (2*r) ⊆ e.target :=
    (closedBall_subset_ball (show 2*r < ε by dsimp [r]; linarith)).trans hεsub
  let K : Set X := e.symm '' closedBall (e x) (2*r)
  have hK : IsCompact K := (isCompact_closedBall (e x) (2*r)).image_of_continuousOn (e.continuousOn_symm.mono hball)
  have hKs : K ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (hball hy)
  let U : Set C(X,X) := {c | ∀ y ∈ K, c y ∈ e.source ∧ dist (e (c y)) (e y) < r/4}
  have hU : IsOpen U := uniform_chart_open e K hK hKs (r/4)
  have hid : ContinuousMap.id X ∈ U := by
    intro y hy
    exact ⟨hKs hy, by change dist (e y) (e y) < r/4; rw [dist_self]; linarith⟩
  refine ⟨U,hU,hid,?_⟩
  intro F hF hFU
  by_contra hne
  let : Finite F := hF
  obtain ⟨p,g,hg,hp,horder⟩ := exists_prime_perm F hne
  have hpw : g^p = 1 := horder ▸ pow_orderOf_eq_one g
  have hcont : ∀ i < p, Continuous ((g^i : Equiv.Perm X) : X → X) := by
    intro i hi
    obtain ⟨c,hc,hcU⟩ := hFU _ (F.pow_mem hg i)
    rw [←hc]
    exact c.continuous
  have hsmall : ∀ i < p, ∀ y ∈ K, (g^i) y ∈ e.source ∧ dist (e ((g^i) y)) (e y) < r/4 := by
    intro i hi y hy
    obtain ⟨c,hc,hcU⟩ := hFU _ (F.pow_mem hg i)
    have hh := hcU y hy
    change c y ∈ e.source ∧ dist (e (c y)) (e y) < r/4 at hh
    rw [show c y = (g^i) y from congrFun hc y] at hh
    exact hh
  let V : Set X := e.source ∩ e ⁻¹' ball (e x) r
  have hV : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hxV : x ∈ V := ⟨mem_chart_source E x, mem_ball_self hr⟩
  have hfix : ∀ y ∈ V, g y = y := h1 X e (e x) r hr hball p g hp hpw hcont hsmall
  have hgOne := h2 X p g hp hpw hcont ⟨V,hV,⟨x,hxV⟩,hfix⟩
  rw [hgOne,orderOf_one] at horder
  exact hp.ne_one horder.symm

end
end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H2_R1

import OMAReductions.R_mo_430658_R1
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Nat


namespace OMA.MO430658

open Set Filter
open scoped Topology

private def cylinder {K : Type*} (x : ℕ → K) (m : ℕ) : Set (ℕ → K) :=
  (Finset.range m : Set ℕ).pi fun i => {x i}

private theorem mem_cylinder {K : Type*} {x y : ℕ → K} {m : ℕ} :
    y ∈ cylinder x m ↔ ∀ i < m, y i = x i := by
  simp [cylinder, Set.mem_pi]

private theorem cylinder_self {K : Type*} (x : ℕ → K) (m : ℕ) : x ∈ cylinder x m :=
  mem_cylinder.mpr (fun _ _ => rfl)

private theorem cylinder_congr {K : Type*} {x y : ℕ → K} {m k : ℕ}
    (h : y ∈ cylinder x m) (hk : k ≤ m) : cylinder x k = cylinder y k := by
  ext z
  simp only [mem_cylinder]
  constructor
  · intro h' i hi
    rw [h' i hi, mem_cylinder.mp h i (hi.trans_le hk)]
  · intro h' i hi
    rw [h' i hi, mem_cylinder.mp h i (hi.trans_le hk)]

private theorem cylinder_open {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    (x : ℕ → K) (m : ℕ) : IsOpen (cylinder x m) :=
  isOpen_set_pi (Finset.finite_toSet _) fun _ _ => isOpen_discrete _

private theorem cylinder_exists {K : Type*} [TopologicalSpace K] {U : Set (ℕ → K)}
    (hU : IsOpen U) {x : ℕ → K} (hx : x ∈ U) : ∃ m, cylinder x m ⊆ U := by
  obtain ⟨I,v,hv,hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I.sup id + 1, fun y hy => hsub (Set.mem_pi.mpr fun i hi => ?_)⟩
  have hit : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [mem_cylinder.mp hy i (by omega)]
  exact (hv i hi).2

private def leastPrefix {K : Type*} (U : Set (ℕ → K)) (x : ℕ → K) (m : ℕ) : Prop :=
  cylinder x m ⊆ U ∧ ∀ k < m, ¬ cylinder x k ⊆ U

private theorem leastPrefix_unique {K : Type*} {U : Set (ℕ → K)} {x : ℕ → K}
    {i j : ℕ} (hi : leastPrefix U x i) (hj : leastPrefix U x j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 i h hi.1).elim
  · exact h
  · exact (hi.2 j h hj.1).elim

private theorem leastPrefix_congr {K : Type*} (U : Set (ℕ → K)) {x y : ℕ → K} {m : ℕ}
    (h : y ∈ cylinder x m) : leastPrefix U x m ↔ leastPrefix U y m := by
  unfold leastPrefix
  rw [cylinder_congr h le_rfl]
  exact and_congr_right (fun _ => forall₂_congr fun k hk => by rw [cylinder_congr h hk.le])

private def recorded {K : Type*} (U : ℕ → Set (ℕ → K)) : Set ((ℕ → K) × (ℕ → ℕ)) :=
  {p | ∀ n : ℕ, leastPrefix (U n) p.1 (p.2 n)}

private theorem recorded_closed {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    (U : ℕ → Set (ℕ → K)) : IsClosed (recorded U) := by
  have h : recorded U = ⋂ n, {p : (ℕ → K) × (ℕ → ℕ) | leastPrefix (U n) p.1 (p.2 n)} := by
    ext p
    simp [recorded]
  rw [h]
  apply isClosed_iInter
  intro n
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let V : Set (ℕ → ℕ) := (fun f : ℕ → ℕ => f n) ⁻¹' {p.2 n}
  have hV : IsOpen V := (isOpen_discrete _).preimage (continuous_apply n)
  have hb : (cylinder p.1 (p.2 n) ×ˢ V) ∈ 𝓝 p :=
    ((cylinder_open _ _).prod hV).mem_nhds ⟨cylinder_self _ _, rfl⟩
  refine Filter.mem_of_superset hb ?_
  rintro q ⟨hq,hVq⟩ htest
  apply hp
  have he : q.2 n = p.2 n := hVq
  change leastPrefix (U n) q.1 (q.2 n) at htest
  rw [he] at htest
  exact (leastPrefix_congr (U n) hq).mpr htest

/-- A countable intersection of open subsets has a closed graph of unique finite-prefix
witnesses, with continuous bijective projection onto the intersection. -/
theorem gd_closed_graph {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    {S : Set (ℕ → K)} (hS : IsGδ S) :
    ∃ (F : Set ((ℕ → K) × (ℕ → ℕ))) (f : F → S),
      IsClosed F ∧ Continuous f ∧ Function.Bijective f := by
  obtain ⟨U,hU,rfl⟩ := hS.eq_iInter_nat
  let f (z : recorded U) : (⋂ n, U n : Set (ℕ → K)) :=
    ⟨z.val.1, Set.mem_iInter.mpr fun n => (z.property n).1 (cylinder_self _ _)⟩
  refine ⟨recorded U, f, recorded_closed U,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
  · intro x y he
    have hxy : x.val.1 = y.val.1 := congrArg Subtype.val he
    apply Subtype.ext
    refine Prod.ext hxy (funext fun n => ?_)
    exact leastPrefix_unique (x.property n) (hxy ▸ y.property n)
  · intro y
    classical
    have hex (n : ℕ) : ∃ m : ℕ, cylinder y.val m ⊆ U n :=
      cylinder_exists (hU n) (Set.mem_iInter.mp y.property n)
    let w (n : ℕ) := Nat.find (hex n)
    have hw (n : ℕ) : leastPrefix (U n) y.val (w n) :=
      ⟨Nat.find_spec (hex n), fun _ hk => Nat.find_min (hex n) hk⟩
    exact ⟨⟨(y.val,w),hw⟩,Subtype.ext rfl⟩

end OMA.MO430658


namespace OMA.MO430658

open Cardinal Set

/-- Pair the discrete symbols coordinatewise. -/
noncomputable def encodeProduct {K : Type} [TopologicalSpace K] [DiscreteTopology K]
    (hK : ℵ₀ ≤ #K) : ((ℕ → K) × (ℕ → ℕ)) ≃ₜ (ℕ → K) := by
  have hcard : #(K × ℕ) = #K := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
      Cardinal.mul_aleph0_eq hK]
  let e : (K × ℕ) ≃ₜ K := (Classical.choice (Cardinal.eq.mp hcard)).toHomeomorphOfDiscrete
  exact
    { toFun := fun p n => e (p.1 n, p.2 n)
      invFun := fun w => (fun n => (e.symm (w n)).1, fun n => (e.symm (w n)).2)
      left_inv := by
        intro p
        exact Prod.ext (funext fun n => by simp) (funext fun n => by simp)
      right_inv := by
        intro w
        funext n
        simpa only [Prod.mk.eta] using e.apply_symm_apply (w n)
      continuous_toFun := continuous_pi fun n =>
        e.continuous.comp (((continuous_apply n).comp continuous_fst).prodMk
          ((continuous_apply n).comp continuous_snd))
      continuous_invFun :=
        (continuous_pi fun n => continuous_fst.comp (e.symm.continuous.comp (continuous_apply n))).prodMk
          (continuous_pi fun n => continuous_snd.comp (e.symm.continuous.comp (continuous_apply n))) }

/-- A closed source remains closed after encoding the additional coordinates. -/
theorem transportClosedSource {K : Type} [TopologicalSpace K] [DiscreteTopology K]
    (hK : ℵ₀ ≤ #K) {Y : Type*} [TopologicalSpace Y]
    {F₀ : Set ((ℕ → K) × (ℕ → ℕ))} (hF₀ : IsClosed F₀)
    {f : F₀ → Y} (hf : Continuous f) (hbij : Function.Bijective f) :
    ∃ (F : Set (ℕ → K)) (g : F → Y), IsClosed F ∧ Continuous g ∧ Function.Bijective g := by
  let e := encodeProduct hK
  let eF := (e.image F₀).symm
  exact ⟨e '' F₀, f ∘ eF, e.isClosed_image.mpr hF₀, hf.comp eF.continuous, hbij.comp eF.bijective⟩

end OMA.MO430658

theorem OMA.solution : OMA.R_mo_430658_R1.H1 := by
  intro K _ _ hK A hA
  obtain ⟨F,f,hF,hf,hbij⟩ := OMA.MO430658.gd_closed_graph hA
  exact OMA.MO430658.transportClosedSource hK hF hf hbij

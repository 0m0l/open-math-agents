import OMAReductions.R_mo_510489_R2_H2_R1

namespace OMA.R_mo_510489_R2_H2_R1_H1_R1
open Set Metric OMA.S_mo_510489

-- Compact refinement argument adapted from the exhaustion construction in #226957.
private theorem exists_nested_exhaustion_of_compact_refinement {U : Set Plane} (hU : IsOpen U)
    (Good : Set Plane → Prop)
    (refineK : ∀ K : Set Plane, IsCompact K → K ⊆ U →
      ∃ P : Set Plane, Good P ∧ IsOpen P ∧ K ⊆ P ∧
        IsCompact (closure P) ∧ closure P ⊆ U) :
    ∃ P : ℕ → Set Plane, (∀ n, Good (P n) ∧ IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set Plane := Subtype.val '' compactCovering U n
  have hKc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hKcover (x : Plane) (hx : x ∈ U) : ∃ n, x ∈ K n := by
    let z : U := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (iUnion_compactCovering U) z
    exact ⟨n, z, hn, rfl⟩
  let State := {P : Set Plane // Good P ∧ IsOpen P ∧
    IsCompact (closure P) ∧ closure P ⊆ U}
  have hex (n : ℕ) (L : Set Plane) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ p : State, K n ∪ L ⊆ p.val := by
    obtain ⟨P, hG, hPo, hsub, hPc, hPU⟩ :=
      refineK (K n ∪ L) ((hKc n).union hL) (union_subset (hKU n) hLU)
    exact ⟨⟨P, hG, hPo, hPc, hPU⟩, hsub⟩
  let state : ℕ → State := Nat.rec (Classical.choose (hex 0 ∅ isCompact_empty (empty_subset U)))
    (fun n p => Classical.choose (hex (n + 1) (closure p.val) p.property.2.2.1 p.property.2.2.2))
  have hnest (n : ℕ) : K (n + 1) ∪ closure (state n).val ⊆ (state (n + 1)).val :=
    Classical.choose_spec (hex (n + 1) (closure (state n).val)
      (state n).property.2.2.1 (state n).property.2.2.2)
  refine ⟨fun n => (state n).val, fun n => ⟨(state n).property.1, (state n).property.2.1,
    (state n).property.2.2.1⟩, fun n => subset_union_right.trans (hnest n), ?_⟩
  apply subset_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (state n).property.2.2.2 (subset_closure hn)
  · intro x hx
    obtain ⟨n, hn⟩ := hKcover x hx
    refine mem_iUnion.mpr ⟨n, ?_⟩
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 ∅ isCompact_empty (empty_subset U))) (Or.inl hn)
    | succ n => exact hnest n (Or.inl hn)

/-- Enclose just one compact set, with a connected interior and connected complement.
No simple connectedness of the enclosure is required here. -/
def H1 : Prop :=
  ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
    ∀ K : Set Plane, IsCompact K → K ⊆ U →
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected Vᶜ ∧
      ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
        3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
        ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
          (segment ℝ (γ (t i.castSucc)) (γ (t i.succ)))

/-- The topological step is only needed for bounded domains with a simple
polygonal frontier. It does not require extending a prescribed homeomorphism. -/
def H2 : Prop :=
  ∀ V : Set Plane, IsOpen V → Bornology.IsBounded V → IsConnected V → IsConnected Vᶜ →
    (∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
        3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
        ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
          (segment ℝ (γ (t i.castSucc)) (γ (t i.succ)))) →
    OMA.S_mo_510489.IsSimplyConnected V

theorem main : H1 → H2 → OMA.R_mo_510489_R2_H2_R1.H1 := by
  intro enclose contract U ho hs
  let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  have step : ∀ K : Set Plane, IsCompact K → K ⊆ U →
      ∃ V : Set Plane, polygon V ∧ IsOpen V ∧ K ⊆ V ∧
        IsCompact (closure V) ∧ closure V ⊆ U := by
    intro K hc hsub
    obtain ⟨V, hv, hKV, hvc, hvu, hcon, hext, hpoly⟩ := enclose U ho hs K hc hsub
    have hb := hvc.isBounded.subset (subset_closure : V ⊆ closure V)
    exact ⟨V, ⟨hv, hb, contract V hv hb hcon hext hpoly, hpoly⟩, hv, hKV, hvc, hvu⟩
  obtain ⟨P, hp, hn, hu⟩ := exists_nested_exhaustion_of_compact_refinement ho polygon step
  exact ⟨P, fun i => (hp i).1, fun i => (hp i).2, hn, hu⟩
end OMA.R_mo_510489_R2_H2_R1_H1_R1

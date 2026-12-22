import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2

/-! Count the incidences between monochromatic cliques and sets of sampled vertices. -/

open Finset SimpleGraph
open scoped Classical

private def monochromatic {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  H.IsClique (S : Set V) ∨ Hᶜ.IsClique (S : Set V)

private theorem map_monochromatic {V W : Type*} (H : SimpleGraph W) (e : V ↪ W)
    {S : Finset V} (h : monochromatic (H.comap e) S) : monochromatic H (S.map e) := by
  rcases h with h | h
  · left
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact h ha hb (fun hab => hxy (congrArg e hab))
  · right
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    have hab : a ≠ b := fun hab => hxy (congrArg e hab)
    exact (H.compl_adj _ _).2 ⟨hxy, (((H.comap e).compl_adj a b).1 (h ha hb hab)).2⟩

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  classical
  intro M m k B H hkm hmM hbound
  let host : Finset (Finset (Fin M)) :=
    (univ.powersetCard k).filter (fun S : Finset (Fin M) =>
      H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M)))
  let samples : Finset (Finset (Fin M)) := univ.powersetCard m
  let extensions := (M - k).choose (m - k)
  change m.choose k * host.card ≤ B * M.choose k at hbound
  have nsamples : samples.card = M.choose m := by simp [samples]
  have balance : M.choose m * m.choose k = M.choose k * extensions :=
    Nat.choose_mul hkm
  have total : host.card * extensions ≤ M.choose m * B := by
    have scaled : m.choose k * (host.card * extensions) ≤ m.choose k * (M.choose m * B) := calc
      _ = (m.choose k * host.card) * extensions := by ac_rfl
      _ ≤ (B * M.choose k) * extensions := Nat.mul_le_mul_right _ hbound
      _ = B * (M.choose k * extensions) := Nat.mul_assoc _ _ _
      _ = B * (M.choose m * m.choose k) := by rw [balance]
      _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left scaled (Nat.choose_pos hkm)
  obtain ⟨T, hT, hsmall⟩ : ∃ T ∈ samples, (host.filter (· ⊆ T)).card ≤ B := by
    by_contra! hall
    have degree (S : Finset (Fin M)) (hS : S ∈ host) :
        (samples.filter (S ⊆ ·)).card = extensions := by
      have size := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      have count := card_filter_powersetCard_subset S (univ : Finset (Fin M)) m
        (subset_univ _) (size.trans_le hkm)
      simpa [samples, extensions, size] using count
    have incident : samples.card * (B + 1) ≤ host.card * extensions :=
      card_mul_le_card_mul (fun (T S : Finset (Fin M)) => S ⊆ T)
        (fun T hT => Nat.succ_le_of_lt (hall T hT))
        (fun S hS => (degree S hS).le)
    rw [nsamples, Nat.mul_add, Nat.mul_one] at incident
    have positive := Nat.choose_pos hmM
    omega
  have sizeT := (mem_powersetCard.mp hT).2
  let e := (T.orderEmbOfFin sizeT).toEmbedding
  refine ⟨H.comap e, le_trans ?_ hsmall⟩
  apply card_le_card_of_injOn (Finset.map e) ?_ (Finset.map_injective e).injOn
  intro S hS
  obtain ⟨hk, hc⟩ := mem_filter.mp hS
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, map_monochromatic H e hc⟩, ?_⟩
  · simpa using (mem_powersetCard.mp hk).2
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact T.orderEmbOfFin_mem sizeT i

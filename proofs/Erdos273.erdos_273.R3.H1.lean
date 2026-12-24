import OMAReductions.R_Erdos273_erdos_273_R3
import Mathlib

-- Step Erdos273.erdos_273.R3.H1: finite Hall lemma with multiplicities: k distinct representatives per label, via the marriage theorem on the sigma index
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R3.H1 := by
  intro s k B h
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : ((q : ↥s) × Fin (k q.val)) => B i.1.val)).mp fun T => ?_
  have hus : T.image (fun i => i.1.val) ⊆ s := fun q hq => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact i.1.2
  have hc1 : T.card ≤ ∑ q ∈ T.image (fun i => i.1.val), k q := by
    rw [← Finset.sum_congr rfl (fun q _ => Finset.card_range (k q)), ← Finset.card_sigma (σ := fun _ => ℕ)]
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.1.val, i.2.val⟩) (fun i hi => ?_) ?_
    · exact Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hi, by simp⟩
    · rintro ⟨⟨a, ha⟩, b⟩ - ⟨⟨c, hc⟩, d⟩ - hij
      simp at hij
      obtain ⟨rfl, h2⟩ := hij
      rw [Fin.ext h2]
  refine hc1.trans ((h _ hus).trans (Finset.card_le_card fun x hx => ?_))
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
  exact Finset.mem_biUnion.2 ⟨i, hi, hxq⟩

import OMAStatements.S_mo_192279

/- With `d = n + 1`: the words `(-(y₁ + ⋯ + yₙ), y₁, …, yₙ)` (sum zero in `Fin q`) form an independent
set of size `q ^ n`, since two of them differing in exactly one place would have different sums; and
on an independent set, dropping the first letter is injective. -/
open Finset OMA.S_mo_192279 in
theorem OMA.solution : type_of% @OMA.S_mo_192279.main := by
  rintro (_ | n) q hd hq
  · omega
  have : NeZero q := ⟨by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨⟨univ.image fun y => Fin.cons (-∑ i, y i) y, fun x hx y hy h => ?_, ?_⟩, fun A hA => ?_⟩
  · simp only [mem_image, mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨i, hi⟩ := card_eq_one.1 h
    have hs (y : Fin n → Fin q) : ∑ i, (Fin.cons (-∑ i, y i) y : Fin (n + 1) → Fin q) i = 0 := by
      simp [Fin.sum_univ_succ]
    have e := congrArg₂ (· - ·) (hs a) (hs b)
    have m : ∀ j, j ∈ univ.filter (fun i => (Fin.cons (-∑ i, a i) a : Fin (n + 1) → Fin q) i ≠
        (Fin.cons (-∑ i, b i) b : Fin (n + 1) → Fin q) i) ↔ j = i := by simp [hi]
    simp only [← sum_sub_distrib] at e
    rw [sum_eq_single i (fun j _ hj => sub_eq_zero.2 (by simpa [hj] using m j)) (by simp)] at e
    exact (by simpa using m i : _ ≠ _) (sub_eq_zero.1 (by simpa using e))
  · rw [card_image_of_injective _ fun a b h => funext fun i => by simpa using congrFun h i.succ]
    simp
  · have : Set.InjOn Fin.tail (A : Set (Fin (n + 1) → Fin q)) := by
      intro x hx y hy h
      by_contra hne
      apply hA x hx y hy
      rw [card_eq_one]
      refine ⟨0, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun h0 => hne ?_⟩, fun i => ?_⟩⟩
      · exact funext fun i => Fin.cases h0 (fun j => congrFun h j) i
      · exact Fin.cases (fun _ => rfl) (fun j hj => absurd (congrFun h j) (mem_filter.1 hj).2) i
    simpa using card_le_card_of_injOn (t := univ) _ (by intro _ _; simp) this

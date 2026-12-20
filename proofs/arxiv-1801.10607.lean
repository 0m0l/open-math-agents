import OMAStatements.S_arxiv_1801_10607

open Nat Finset Function Fin Fintype
-- Credit: @Oceanswave
/-! Direct proof of `arxiv-1801.10607`: rook-covering bounds in `[n]^{k+1}` via a hyperplane witness and volume union bound. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_10607.main := by
  intro n k l hn hl hlk
  let P : ℕ → Prop := fun m => ∃ S directions,
    OMA.S_arxiv_1801_10607.Covers (n := n) (k := k + 1) l S directions ∧ S.card = m
  have hex : P (n ^ k) := by
    let S₀ : Finset (Fin (k + 1) → Fin n) := univ.image (cons (α := fun _ => Fin n) ⟨0, hn⟩)
    let dirs₀ : Finset (Fin (k + 1)) := univ.image (castLE hlk)
    refine ⟨S₀, fun _ => dirs₀, ⟨fun _ _ => ?_, fun y => ?_⟩, ?_⟩
    · rw [card_image_of_injective _ (castLE_injective hlk), Finset.card_univ, Fintype.card_fin]
    · refine ⟨cons ⟨0, hn⟩ (tail y), mem_image_of_mem _ (mem_univ _),
        Or.inr ⟨0, Finset.mem_image.mpr ⟨⟨0, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩, y 0, ?_⟩⟩
      rw [update_cons_zero, cons_self_tail]
    · rw [card_image_of_injective _ (cons_right_injective (α := fun _ => Fin n) ⟨0, hn⟩),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  classical
  have hne : ∃ m, P m := ⟨n ^ k, hex⟩
  refine ⟨Nat.find hne, ⟨Nat.find_spec hne, fun _ h => Nat.find_min' hne h⟩, ?_, Nat.find_min' hne hex⟩
  obtain ⟨S, dirs, ⟨hdir, hcov⟩, hScard⟩ := Nat.find_spec hne
  let ball (x : Fin (k + 1) → Fin n) : Finset (Fin (k + 1) → Fin n) :=
    insert x ((dirs x).biUnion fun i => (univ.erase (x i)).image (update x i))
  have hsub : (univ : Finset (Fin (k + 1) → Fin n)) ⊆ S.biUnion ball := fun y _ => by
    obtain ⟨x, hxS, rfl | ⟨i, hi, a, rfl⟩⟩ := hcov y
    · exact mem_biUnion.mpr ⟨y, hxS, mem_insert_self _ _⟩
    · by_cases ha : a = x i
      · refine mem_biUnion.mpr ⟨x, hxS, ?_⟩
        rw [ha, update_eq_self]; exact mem_insert_self _ _
      · exact mem_biUnion.mpr ⟨x, hxS, mem_insert_of_mem
          (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ _⟩, rfl⟩⟩)⟩
  have hball : ∀ x ∈ S, (ball x).card ≤ l * (n - 1) + 1 := fun x hx =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (by
      calc ∑ i ∈ dirs x, ((univ.erase (x i)).image (update x i)).card
          ≤ ∑ _ ∈ dirs x, (n - 1) := sum_le_sum fun i _ => card_image_le.trans_eq
            (by rw [card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin])
        _ = l * (n - 1) := by rw [Finset.sum_const, hdir x hx, smul_eq_mul])) 1)
  calc n ^ (k + 1) = (univ : Finset (Fin (k + 1) → Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ (S.biUnion ball).card := card_le_card hsub
    _ ≤ ∑ x ∈ S, (ball x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, (l * (n - 1) + 1) := sum_le_sum hball
    _ = Nat.find hne * (l * (n - 1) + 1) := by rw [Finset.sum_const, hScard, smul_eq_mul]

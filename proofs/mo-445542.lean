import OMAStatements.S_mo_445542
import Mathlib

/-!
Antitonicity: a dependent subset of a smaller set is a dependent subset of a larger one.
Counterexample: the partition matroid on Fin 3 ⊕ Fin 2 where a set is independent when it has
at most two left elements and at most one right element (axioms checked by decide).
With A = left part, B = right part: g A + g B = 3 + 2 < ⊤ = g (A ∪ B) + g ∅.
With C = A + inr 0, D = A + inr 1: g (C ∪ D) + g A = 2 + 3 < 3 + 3 = g C + g D.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  refine ⟨fun E M S T hST => le_iInf fun D => iInf_le_of_le
    ⟨D.1, fun _ hx => hST (D.2.1 hx), D.2.2⟩ le_rfl, ?_⟩
  obtain ⟨M, hME, hI⟩ : ∃ M : Matroid (Fin 3 ⊕ Fin 2), M.E = Set.univ ∧
      ∀ T : Finset (Fin 3 ⊕ Fin 2), M.Indep (T : Set (Fin 3 ⊕ Fin 2)) ↔
      ((T.filter (fun x => x.isLeft)).card ≤ 2 ∧ (T.filter (fun x => x.isRight)).card ≤ 1) :=
    ⟨(IndepMatroid.ofFinset Set.univ
      (fun I => (I.filter (fun x => x.isLeft)).card ≤ 2 ∧ (I.filter (fun x => x.isRight)).card ≤ 1)
      (by decide) (by decide +kernel) (by decide +kernel) (fun _ _ => Set.subset_univ _)).matroid,
      rfl, fun _ => by rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]⟩
  have hup : ∀ (S T : Finset (Fin 3 ⊕ Fin 2)) (n : ℕ), T ⊆ S →
      ¬ ((T.filter (fun x => x.isLeft)).card ≤ 2 ∧ (T.filter (fun x => x.isRight)).card ≤ 1) →
      T.card ≤ n → OMA.S_mo_445542.inducedGirth M S ≤ (n : ℕ∞) :=
    fun S T _ hTS hT hn => (iInf_le
      (fun D : {D : Finset (Fin 3 ⊕ Fin 2) // D ⊆ S ∧ ¬ M.Indep (D : Set (Fin 3 ⊕ Fin 2))} =>
        (D.1.card : ℕ∞)) ⟨T, hTS, fun h => hT ((hI T).1 h)⟩).trans
      (ENat.natCast_le_natCast.2 hn)
  have hlow : ∀ (S : Finset (Fin 3 ⊕ Fin 2)) (n : ℕ), (∀ T ⊆ S,
      ¬ ((T.filter (fun x => x.isLeft)).card ≤ 2 ∧ (T.filter (fun x => x.isRight)).card ≤ 1) →
      n ≤ T.card) → (n : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M S :=
    fun _ _ h => le_iInf fun D =>
      ENat.natCast_le_natCast.2 (h D.1 D.2.1 (fun hp => D.2.2 ((hI _).2 hp)))
  have htop : ∀ (S : Finset (Fin 3 ⊕ Fin 2)), (∀ T ⊆ S,
      ((T.filter (fun x => x.isLeft)).card ≤ 2 ∧ (T.filter (fun x => x.isRight)).card ≤ 1)) →
      OMA.S_mo_445542.inducedGirth M S = ⊤ :=
    fun _ h => le_antisymm le_top (le_iInf fun D => absurd ((hI _).2 (h D.1 D.2.1)) D.2.2)
  refine ⟨M, hME,{Sum.inl 0, Sum.inl 1, Sum.inl 2}, {Sum.inr 0, Sum.inr 1},
    {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0}, {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1},
    ?_, ?_⟩
  · rw [htop ({Sum.inl 0, Sum.inl 1, Sum.inl 2} ∩ {Sum.inr 0, Sum.inr 1}) (by decide), add_top]
    exact (add_le_add (hup _ _ 3 subset_rfl (by decide) (by decide))
      (hup _ _ 2 subset_rfl (by decide) (by decide))).trans_lt
      (by rw [← Nat.cast_add]; exact ENat.natCast_lt_top _)
  · calc _ ≤ ((2 : ℕ) : ℕ∞) + ((3 : ℕ) : ℕ∞) :=
          add_le_add (hup _ {Sum.inr 0, Sum.inr 1} 2 (by decide) (by decide) (by decide))
            (hup _ _ 3 subset_rfl (by decide) (by decide))
      _ < ((3 : ℕ) : ℕ∞) + ((3 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add, ← Nat.cast_add]; exact ENat.natCast_lt_natCast.2 (by decide)
      _ ≤ _ := add_le_add (hlow _ 3 (by decide)) (hlow _ 3 (by decide))

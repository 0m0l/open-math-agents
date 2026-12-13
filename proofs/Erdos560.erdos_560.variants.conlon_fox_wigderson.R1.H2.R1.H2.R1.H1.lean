import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n
  have constantFiber {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
      (f : A → B) (h : Fintype.card B * n ≤ Fintype.card A) :
      ∃ b : B, ∃ e : Fin n ↪ A, ∀ i, f (e i) = b := by
    obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
    let s := Finset.univ.filter (fun a => f a = b)
    obtain ⟨e⟩ : Nonempty (Fin n ↪ s) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hb)
    exact ⟨b, e.trans (Function.Embedding.subtype _), fun i =>
      (Finset.mem_filter.mp (e i).property).2⟩
  let L := Fin (2 * n)
  let D := Fin (Fintype.card (L → Bool) * n)
  let v := Fintype.equivFin (L ⊕ D)
  refine ⟨Fintype.card (L ⊕ D), ⊤, ?_⟩
  intro R _
  -- Choose columns with identical colour patterns, then rows of one colour.
  let pattern (y : D) (x : L) := decide (R.Adj (v (.inl x)) (v (.inr y)))
  obtain ⟨p, d, hd⟩ := constantFiber pattern (by simp [D])
  obtain ⟨b, l, hl⟩ := constantFiber p (by simp [L])
  let e := (l.sumMap d).trans v.toEmbedding
  have colour (i j : Fin n) : decide (R.Adj (e (.inl i)) (e (.inr j))) = b :=
    (congrFun (hd j) (l i)).trans (hl i)
  have copyOf (G : SimpleGraph (Fin (Fintype.card (L ⊕ D))))
      (h : ∀ i j, G.Adj (e (.inl i)) (e (.inr j))) :
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained G := by
    refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
    rintro (i | i) (j | j) hij
    · simp [completeBipartiteGraph] at hij
    · exact h i j
    · exact (h j i).symm
    · simp [completeBipartiteGraph] at hij
  cases b with
  | false =>
    right
    apply copyOf
    intro i j
    exact ⟨e.injective.ne (by simp), of_decide_eq_false (colour i j)⟩
  | true =>
    left
    exact copyOf R fun i j => of_decide_eq_true (colour i j)

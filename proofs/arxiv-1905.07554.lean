import OMAStatements.S_arxiv_1905_07554

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hbr h0 n xs hlen hxs y hy
  have key : ∀ (ys : List L), (∀ x ∈ ys, x ∈ G 0) → ∀ m (y : L), y ∈ G m → ys.length ≤ m →
      ys.foldr (fun x z => ⁅x, z⁆) y ∈ G (m - ys.length) := by
    intro ys
    induction ys with
    | nil => intro _ m y hy _; simpa using hy
    | cons a t ih =>
      intro hs m y hy hl
      simp only [List.length_cons] at hl ⊢
      have hz := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) m y hy (by omega)
      have := hbr 0 (m - t.length) (Or.inr (by omega)) a (hs a List.mem_cons_self) _ hz
      rw [List.foldr_cons]
      convert this using 2
      omega
  obtain ⟨a, t, rfl⟩ : ∃ a t, xs = a :: t := by
    cases xs with
    | nil => simp at hlen
    | cons a t => exact ⟨a, t, rfl⟩
  simp only [List.length_cons] at hlen
  have hz := key t (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) n y hy (by omega)
  rw [show n - t.length = 0 by omega] at hz
  rw [List.foldr_cons]
  exact h0 a (hxs a List.mem_cons_self) _ hz

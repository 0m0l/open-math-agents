import OMAStatements.S_arxiv_1905_07554

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hstep hzero n xs hlen hxs y hy
  have hdrop : ∀ (ys : List L), (∀ x ∈ ys, x ∈ G 0) →
      ∀ (m : ℕ), ys.length ≤ m → ∀ z : L, z ∈ G m →
      ys.foldr (fun x w => ⁅x, w⁆) z ∈ G (m - ys.length) := by
    intro ys
    induction ys with
    | nil =>
      intro _ m _ z hz
      simpa using hz
    | cons x t ih =>
      intro hxt m hm z hz
      simp only [List.length_cons] at hm ⊢
      have ht_mem : t.foldr (fun x w => ⁅x, w⁆) z ∈ G (m - t.length) :=
        ih (fun a ha => hxt a (List.mem_cons_of_mem x ha)) m (by omega) z hz
      have hpos : 0 < 0 ∨ 0 < m - t.length := Or.inr (by omega)
      have hbr := hstep 0 (m - t.length) hpos x (hxt x (List.mem_cons_self)) _ ht_mem
      have heq : 0 + (m - t.length) - 1 = m - (t.length + 1) := by omega
      rwa [heq] at hbr
  cases xs with
  | nil => simp at hlen
  | cons x t =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ht_mem : t.foldr (fun a w => ⁅a, w⁆) y ∈ G (n - t.length) :=
      hdrop t (fun a ha => hxs a (List.mem_cons_of_mem x ha)) n (by omega) y hy
    have h0 : n - t.length = 0 := by omega
    rw [h0] at ht_mem
    exact hzero x (hxs x (List.mem_cons_self)) _ ht_mem

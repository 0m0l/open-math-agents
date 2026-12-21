import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1

/-!
An orthogonal mate of a reference square partitions its cells into `n`
transversals. Fewer than `n` changed cells leave at least one of those
transversals intact. Removing any one entry from that transversal yields a
near-transversal that can be completed in its missing row and column.
-/

open LatinSquare

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H2_R1

private def changes {n : ℕ} (L M : LatinSquare n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => L.mat p.1 p.2 ≠ M.mat p.1 p.2

/-- A square fewer than `n` cells away from one with an orthogonal mate has a transversal. -/
theorem transversal_of_near_mate {n : ℕ} (L M : LatinSquare n)
    (hm : ∃ N : LatinSquare n, M.Orthogonal N) (hclose : (changes L M).card < n) :
    ∃ full, IsTransversal L full := by
  classical
  obtain ⟨trans, htrans, hpart⟩ :=
    (OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1.mate_iff_partition M).mp hm
  let rowPerm (i : Fin n) : Fin n ≃ Fin n := Equiv.ofBijective (fun s => trans s i) (hpart i)
  let owner (p : Fin n × Fin n) : Fin n := (rowPerm p.1).symm p.2
  let hit := (changes L M).image owner
  have hcard : hit.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt hclose
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have agree (i : Fin n) : L.mat i (trans s i) = M.mat i (trans s i) := by
    by_contra h
    have hc : (i, trans s i) ∈ changes L M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    apply hs
    refine Finset.mem_image.mpr ⟨(i, trans s i), hc, ?_⟩
    change (rowPerm i).symm (trans s i) = s
    exact (rowPerm i).symm_apply_apply s
  refine ⟨trans s, (htrans s).1, ?_⟩
  intro i j h
  exact (htrans s).2 ((agree i).symm.trans (h.trans (agree j)))

private theorem compatible_near {n : ℕ} (hn : Odd n) (L : LatinSquare n)
    (h : ∃ full, IsTransversal L full) :
    ∃ (ρ σ : Fin (n - 1) → Fin n) (row col : Fin n), IsNearTransversal L ρ σ ∧
      (∀ i, ρ i ≠ row) ∧ (∀ i, σ i ≠ col) ∧
      ∀ i, L.mat (ρ i) (σ i) ≠ L.mat row col := by
  obtain ⟨full, hfull⟩ := h
  cases n with
  | zero => simp at hn
  | succ k =>
    have hcast : Function.Injective (Fin.castSucc : Fin k → Fin (k + 1)) := by
      intro i j h
      exact Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h)
    have hlast (i : Fin k) : i.castSucc ≠ Fin.last k := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = k at hv
      exact (ne_of_lt i.isLt) hv
    exact ⟨Fin.castSucc, full ∘ Fin.castSucc, Fin.last k, full (Fin.last k),
      ⟨hcast, hfull.1.comp hcast, hfull.2.comp hcast⟩,
      hlast, fun i e => hlast i (hfull.1 e), fun i e => hlast i (hfull.2 e)⟩

/-- Boundary case: the closest reference square with a mate differs in exactly `n` cells. -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → (∃ ρ σ, IsNearTransversal L ρ σ) →
    (∀ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) →
      n ≤ (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card) →
    (∃ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) ∧
      (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card = n) →
    ∃ (ρ σ : Fin (n - 1) → Fin n) (row col : Fin n), IsNearTransversal L ρ σ ∧
      (∀ i, ρ i ≠ row) ∧ (∀ i, σ i ≠ col) ∧
      ∀ i, L.mat (ρ i) (σ i) ≠ L.mat row col

/-- Every reference square with an orthogonal mate differs in more than `n` cells. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin n ≃ G) (γ : G ≃ Fin n),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    (¬ ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, L.mat (rows i) (cols j) = L.mat (rows j) (cols i)) →
    (¬ ∃ M : LatinSquare n, L.Orthogonal M) → (∃ ρ σ, IsNearTransversal L ρ σ) →
    (∀ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) →
      n < (Finset.univ.filter (fun p : Fin n × Fin n => L.mat p.1 p.2 ≠ M.mat p.1 p.2)).card) →
    ∃ (ρ σ : Fin (n - 1) → Fin n) (row col : Fin n), IsNearTransversal L ρ σ ∧
      (∀ i, ρ i ≠ row) ∧ (∀ i, σ i ≠ col) ∧
      ∀ i, L.mat (ρ i) (σ i) ≠ L.mat row col

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn L hgroup hsym hmate hnear
  by_cases hc : ∃ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) ∧ (changes L M).card < n
  · obtain ⟨M, hm, hc⟩ := hc
    exact compatible_near hn L (transversal_of_near_mate L M hm hc)
  · have hfar (M : LatinSquare n) (hm : ∃ N : LatinSquare n, M.Orthogonal N) : n ≤ (changes L M).card :=
      le_of_not_gt (fun h => hc ⟨M, hm, h⟩)
    by_cases he : ∃ M : LatinSquare n, (∃ N : LatinSquare n, M.Orthogonal N) ∧ (changes L M).card = n
    · exact h1 n hn L hgroup hsym hmate hnear hfar he
    · exact h2 n hn L hgroup hsym hmate hnear (fun M hm =>
        lt_of_le_of_ne (hfar M hm) (fun h => he ⟨M, hm, h.symm⟩))

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R1_H2_R1_H2_R1

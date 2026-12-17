import OMAStatements.S_arxiv_2003_14233

open Filter

-- (->) f o bchrom o s tends to infinity, and comap f atTop <= atTop on N (cofinite), so bchrom o s does.
-- (<-) per-k bound by contradiction: a sequence with constant bchrom k and grundy > n contradicts h.
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14233.main := fun _ a b =>
  ⟨fun ⟨f, h⟩ s q => (tendsto_atTop_mono (fun n => h _) q).of_tendsto_comp (Nat.cofinite_eq_atTop ▸ comap_cofinite_le f),
  fun h => by
    choose f r using fun k => by_contra fun (H : ¬∃ m, ∀ g, b g = k → a g ≤ m) => by
      choose s q using by simpa using H
      exact not_tendsto_const_atTop k _ ((h s (tendsto_atTop_mono (q · |>.2.le) tendsto_id)).congr (q · |>.1))
    exact ⟨f, (r _ · rfl)⟩⟩

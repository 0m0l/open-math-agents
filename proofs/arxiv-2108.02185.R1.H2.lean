import OMAReductions.R_arxiv_2108_02185_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open Finset

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1.H2 := by
  intro n e δ D hd hD he hs
  classical
  let f (U : Finset (Fin n)) := e U - (1+δ) * (U.card:ℝ)
  obtain ⟨U, _, hU⟩ := exists_max_image (univ : Finset (Finset (Fin n))) f univ_nonempty
  have hmax (V : Finset (Fin n)) : f V ≤ f U := hU V (mem_univ _)
  intro V
  by_contra! hbad
  have hpos : 0 < f U := lt_of_lt_of_le (by dsimp [f]; linarith : 0 < f V) (hmax V)
  have hne : U.Nonempty := by
    by_contra! h
    have : U = ∅ := h
    simp [f, this, he] at hpos
  obtain ⟨r, hr, hballs⟩ := hs
  obtain ⟨B, hB0, hB⟩ := hballs U hne
  have step (i : ℕ) (hi : i < r) :
      (1 + δ / D) * ((B i).card:ℝ) ≤ ((B (i+1)).card:ℝ) := by
    obtain ⟨hsub, hdiff⟩ := hB i hi
    have hcomp := hmax (U \ B i)
    have hcard : ((U \ B i).card:ℝ) + (B i).card = U.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    dsimp [f] at hcomp
    have hh : δ * ((B i).card:ℝ) ≤ D * (((B (i+1)).card:ℝ) - (B i).card) := by
      have hc := congrArg (fun x : ℝ => (1+δ)*x) hcard
      linarith
    apply (le_of_sub_nonneg ?_)
    have hh' := (div_le_iff₀ hD).2 (show δ * ((B i).card:ℝ) ≤
      (((B (i+1)).card:ℝ) - (B i).card) * D by nlinarith only [hh])
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    linarith
  have hg (i : ℕ) (hi : i ≤ r) : (1 + δ / D)^i ≤ ((B i).card:ℝ) := by
    induction i with
    | zero => simpa using (show (1:ℝ) ≤ (B 0).card by exact_mod_cast hB0.card_pos)
    | succ i ih =>
      rw [pow_succ]
      calc
        (1 + δ / D)^i * (1 + δ / D) ≤ ((B i).card:ℝ) * (1 + δ / D) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
        _ = (1 + δ / D) * ((B i).card:ℝ) := mul_comm _ _
        _ ≤ _ := step i (by omega)
  have hcard : ((B r).card:ℝ) ≤ n := by
    exact_mod_cast (show (B r).card ≤ n by simpa using card_le_univ (B r))
  exact (not_lt_of_ge (le_trans (hg r le_rfl) hcard) hr).elim

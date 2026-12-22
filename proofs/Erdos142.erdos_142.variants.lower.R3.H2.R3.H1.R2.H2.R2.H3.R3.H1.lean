import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R2_H3_R3

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R2.H3.R3
-- Credit: @zepedroc
-- The covering argument below is adapted from the lemmas cover_of_count and translate_cover of
-- reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.lean (credit @yuka30240).
-- Each uncovered point has (q - |E|)^r bad shift tuples, so q (q - |E|)^r < q^r leaves a good
-- tuple; r = ceil(q / |E| * (1 + log q)) makes this count work, and it is at most
-- q / |E| * (2 + log q) because q / |E| is at least 1.

namespace OMA.Erdos142TranslateCover

open Finset Real

/-- The bad `r`-tuples for each uncovered point have exactly `(p - |B|)^r` elements. -/
lemma cover_of_count {p r : ℕ} [NeZero p] (B : Finset (ZMod p))
    (h : p * (p - B.card) ^ r < p ^ r) :
    ∃ shifts : Fin r → ZMod p, ∀ x, ∃ j, x + shifts j ∈ B := by
  classical
  let missing (x : ZMod p) := Bᶜ.map (Equiv.addLeft x).symm.toEmbedding
  let bad (x : ZMod p) := Fintype.piFinset (fun _ : Fin r => missing x)
  have card_bad (x : ZMod p) : (bad x).card = (p - B.card) ^ r := by
    simp [bad, missing, Fintype.card_piFinset, card_compl, ZMod.card]
  have smaller : (univ.biUnion bad).card < (univ : Finset (Fin r → ZMod p)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    simpa [card_bad, Fintype.card_fun, ZMod.card] using h
  obtain ⟨shifts, _, hshifts⟩ := exists_mem_notMem_of_card_lt_card smaller
  refine ⟨shifts, fun x => ?_⟩
  by_contra! hmiss
  apply hshifts
  refine mem_biUnion.mpr ⟨x, mem_univ _, Fintype.mem_piFinset.mpr (fun j => ?_)⟩
  simpa [missing, mem_map_equiv] using hmiss j

/-- Independent random shifts cover every point once `r` exceeds the usual
logarithmic covering threshold. -/
lemma translate_cover {p : ℕ} [NeZero p] (B : Finset (ZMod p)) (hB : 0 < B.card) :
    ∃ (r : ℕ) (shifts : Fin r → ZMod p),
      (r : ℝ) ≤ (p : ℝ) / B.card * (2 + log (p : ℝ)) ∧
      ∀ x, ∃ j, x + shifts j ∈ B := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hle : B.card ≤ p := by simpa [ZMod.card] using B.card_le_univ
  have hratio : (1 : ℝ) ≤ p / (B.card : ℝ) := (one_le_div hb).mpr (by exact_mod_cast hle)
  have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast NeZero.one_le)
  let r := ⌈(p : ℝ) / B.card * (1 + log (p : ℝ))⌉₊
  have hcard : (p : ℝ) / B.card * (1 + log (p : ℝ)) ≤ r := Nat.le_ceil _
  have hforecast : 1 + log (p : ℝ) ≤ (r : ℝ) * (B.card / (p : ℝ)) := by
    calc
      _ = ((p : ℝ) / B.card * (1 + log (p : ℝ))) * (B.card / (p : ℝ)) := by field_simp
      _ ≤ _ := by gcongr
  have hprob : ((p - B.card : ℕ) : ℝ) / p ≤ exp (-(B.card / (p : ℝ))) := by
    rw [Nat.cast_sub hle, sub_div, div_self hp.ne']
    linarith [Real.add_one_le_exp (-(B.card / (p : ℝ)))]
  have hmiss : (p : ℝ) * (((p - B.card : ℕ) : ℝ) / p) ^ r < 1 := by
    calc
      _ ≤ (p : ℝ) * exp (-(B.card / (p : ℝ))) ^ r := by gcongr
      _ < (p : ℝ) * exp (-log (p : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ hp
        rw [← exp_nat_mul, exp_lt_exp, mul_neg]
        linarith only [hforecast]
      _ = 1 := by rw [exp_neg, exp_log hp, mul_inv_cancel₀ hp.ne']
  rw [div_pow, ← mul_div_assoc] at hmiss
  have hcount : p * (p - B.card) ^ r < p ^ r := by
    exact_mod_cast (div_lt_one (pow_pos hp r)).mp hmiss
  obtain ⟨shifts, hshifts⟩ := cover_of_count B hcount
  refine ⟨r, shifts, ?_, hshifts⟩
  have hr : (r : ℝ) < (p : ℝ) / B.card * (1 + log (p : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith only [hr, hratio]


end OMA.Erdos142TranslateCover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R2_H3_R3.H1 := by
  intro q _ E hE
  obtain ⟨r, shifts, hr, hcov⟩ := OMA.Erdos142TranslateCover.translate_cover E hE.card_pos
  exact ⟨r, hr, shifts, hcov⟩

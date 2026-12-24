import OMAStatements.S_arxiv_2201_07847
import Mathlib

open OMA.S_arxiv_2201_07847

lemma OMA.S2201.gt_one : ∀ xs : List ℕ, xs ≠ [] → (∀ a ∈ xs, 2 ≤ a) → 1 < hjValue xs
  | [], h, _ => absurd rfl h
  | a :: tail, _, h => by
    have ha : (2 : ℚ) ≤ a := by exact_mod_cast h a (List.mem_cons_self ..)
    rcases eq_or_ne tail [] with ht | ht
    · subst ht; simp [hjValue]; exact_mod_cast (by linarith : (1 : ℚ) < a)
    · have hv := OMA.S2201.gt_one tail ht (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [hjValue]
      have : (hjValue tail)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv
      linarith

lemma OMA.S2201.rep : ∀ k : ℕ, 1 ≤ k → hjValue (List.replicate k 2) = ((k : ℚ) + 1) / k
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [hjValue]; norm_num
  | k + 2, _ => by
    rw [List.replicate_succ, hjValue, OMA.S2201.rep (k + 1) (by omega)]
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_07847.main := by
  intro r hr xs
  constructor
  · rintro ⟨hne, hall, hv⟩
    induction xs generalizing r with
    | nil => exact absurd rfl hne
    | cons a tail ih =>
      have ha : (2 : ℚ) ≤ a := by exact_mod_cast hall a (List.mem_cons_self ..)
      have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
      have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
      simp only [hjValue] at hv
      rcases eq_or_ne tail [] with ht | ht
      · subst ht
        simp only [hjValue, inv_zero, sub_zero] at hv
        rw [eq_div_iff hr1.ne'] at hv
        have hr2 : (r : ℚ) = 2 := by nlinarith
        have hr2' : r = 2 := by exact_mod_cast hr2
        have ha2 : (a : ℚ) = 2 := by rw [hr2] at hv; linarith
        have ha2' : a = 2 := by exact_mod_cast ha2
        subst hr2' ha2'
        rfl
      · have hvt := OMA.S2201.gt_one tail ht (fun b hb => hall b (List.mem_cons_of_mem _ hb))
        have hinv0 : 0 < (hjValue tail)⁻¹ := inv_pos.2 (by linarith)
        have hinv1 : (hjValue tail)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hvt
        have hle2 : (r : ℚ) / ((r : ℚ) - 1) ≤ 2 := by
          rw [div_le_iff₀ hr1]; linarith
        have ha2 : (a : ℚ) = 2 := by
          by_contra hc
          have : (3 : ℚ) ≤ a := by
            have : (2 : ℕ) < a := by
              have h2 : 2 ≤ a := hall a (List.mem_cons_self ..)
              have : a ≠ 2 := fun h => hc (by rw [h]; norm_num)
              omega
            exact_mod_cast this
          linarith
        have ha2' : a = 2 := by exact_mod_cast ha2
        subst ha2'
        have hr3 : 3 ≤ r := by
          by_contra hc
          have : r = 2 := by omega
          subst this
          norm_num at hv
          linarith
        have hvt' : hjValue tail = ((r - 1 : ℕ) : ℚ) / (((r - 1 : ℕ) : ℚ) - 1) := by
          have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hcast]
          have hr3' : (3 : ℚ) ≤ r := by exact_mod_cast hr3
          have hvpos : 0 < hjValue tail := by linarith
          have : (hjValue tail)⁻¹ = ((r : ℚ) - 2) / ((r : ℚ) - 1) := by
            rw [eq_div_iff hr1.ne'] at hv ⊢
            push_cast at hv
            nlinarith
          rw [← inv_inv (hjValue tail), this, inv_div]
          ring
        have := ih (r - 1) (by omega) ht (fun b hb => hall b (List.mem_cons_of_mem _ hb)) hvt'
        rw [this]
        have : r - 1 = (r - 1 - 1) + 1 := by omega
        rw [this, List.replicate_succ]
        rfl
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · simp; omega
    · intro a ha
      rw [List.eq_of_mem_replicate ha]
    · rw [OMA.S2201.rep (r - 1) (by omega)]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring

import OMAStatements.S_mo_267151
import Mathlib

open OMA.S_mo_267151 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267151.main) := by
  classical
  intro h
  let f (x : ℝ) : ℝ := if Irrational x then 0 else 1
  have f0 (x : ℝ) : 0 ≤ f x := by dsimp [f]; split_ifs <;> norm_num
  have f1 (x : ℝ) : f x ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  have cfs {s : Set ℝ} (hs : IsClosed s) : IsFSigma s := ⟨fun _ => s, fun _ => hs, (Set.iUnion_const s).symm⟩
  obtain ⟨F, hF, hU⟩ := h ℝ f ⟨1, fun x => abs_le.2 ⟨by linarith [f0 x], f1 x⟩⟩ (1 / 2)
  have e : reg f ⁻¹' Set.Iio (1 / 2) = {x | Irrational x} := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
    by_cases hx : Irrational x
    · simp only [hx, iff_true]
      let b (z : ℝ) : ℝ := if z = x then 0 else 1
      have hb : SB2 b := fun c => cfs <| by
        by_cases h1 : 1 < c
        · rw [show b ⁻¹' Set.Iio c = Set.univ by ext z; simp only [b, Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]; split_ifs <;> linarith]
          exact isClosed_univ
        · by_cases h0 : 0 < c
          · rw [show b ⁻¹' Set.Iio c = {x} by ext z; simp only [b, Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]; exact ⟨fun hz => by by_contra hne; rw [if_neg hne] at hz; linarith, fun hz => by rw [if_pos hz]; exact h0⟩]
            exact isClosed_singleton
          · rw [show b ⁻¹' Set.Iio c = ∅ by ext z; simp only [b, Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]; split_ifs <;> linarith]
            exact isClosed_empty
      have hri : reg f x ≤ 0 := csInf_le ⟨0, fun _ ⟨_, _, hg, e⟩ => e ▸ (f0 x).trans (hg x)⟩
        ⟨b, hb, fun z => by by_cases hz : z = x; subst hz; simp [f, b, hx]; simp only [b, if_neg hz]; exact f1 z, by simp [b]⟩
      linarith
    · simp only [hx, iff_false, not_lt]
      have hc : SB2 (fun _ : ℝ => (1 : ℝ)) := fun c => cfs <| by
        by_cases h1 : (1 : ℝ) < c
        · rw [show (fun _ : ℝ => (1 : ℝ)) ⁻¹' Set.Iio c = Set.univ by ext z; simp [h1]]; exact isClosed_univ
        · rw [show (fun _ : ℝ => (1 : ℝ)) ⁻¹' Set.Iio c = ∅ by ext z; simp [h1]]; exact isClosed_empty
      have hrr : 1 ≤ reg f x := le_csInf ⟨1, fun _ => 1, hc, f1, rfl⟩
        fun _ ⟨_, _, hg, e⟩ => by subst e; simpa [f, hx] using hg x
      linarith
  rw [e] at hU
  have hG : IsGδ {x : ℝ | ¬ Irrational x} := by
    rw [show {x : ℝ | ¬ Irrational x} = ⋂ n, (F n)ᶜ by rw [← Set.compl_iUnion, ← hU]; rfl]
    exact IsGδ.iInter_of_isOpen fun n => (hF n).isOpen_compl
  have hD : Dense {x : ℝ | ¬ Irrational x} := Rat.denseRange_cast.mono (by rintro _ ⟨q, rfl⟩; exact Rat.not_irrational q)
  obtain ⟨x, h1, h2⟩ := (Dense.inter_of_Gδ IsGδ.setOfPred_irrational hG dense_irrational hD).nonempty
  exact h2 h1

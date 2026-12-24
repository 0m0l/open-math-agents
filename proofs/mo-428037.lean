import OMAStatements.S_mo_428037
import Mathlib

open OMA.S_mo_428037

private lemma posF (σ : ℕ → Bool) (k : ℕ) : 0 < f σ k := by
  apply (Set.ncard_pos).2
  exact ⟨fun i => σ i, 0, by simp⟩

private lemma mulF (σ : ℕ → Bool) (m n : ℕ) : f σ (m+n) ≤ f σ m * f σ n := by
  unfold f
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun w => (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i)))
  · rintro w ⟨a, ha⟩
    exact ⟨⟨a, fun i => ha _⟩, ⟨a+m, fun i => by simpa [Nat.add_assoc] using ha (Fin.natAdd m i)⟩⟩
  · intro u hu v hv h
    funext i
    exact Fin.addCases (fun j => congrFun (congrArg Prod.fst h) j) (fun j => congrFun (congrArg Prod.snd h) j) i

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have h : Subadditive (fun k => Real.logb 2 (f σ k)) := by
    intro m n
    dsimp
    rw [← Real.logb_mul (by exact_mod_cast (posF σ m).ne') (by exact_mod_cast (posF σ n).ne')]
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast posF σ (m+n))
    exact_mod_cast mulF σ m n
  refine ⟨h.lim, h.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast posF σ k)) (by positivity)

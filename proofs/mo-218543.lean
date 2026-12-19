import OMAStatements.S_mo_218543

open OMA.S_mo_218543
open scoped BigOperators

namespace OMA.P_mo_218543

lemma edgeLevel {n : ℕ} {m b : Fin n → ℝ} {u v : Fin n → Bool}
    (h : AboveEdge m b u v) : level u = level v + 1 := by
  obtain ⟨_, _, k, hu, hv, he⟩ := h
  have hk : k ∉ Finset.univ.filter (fun i : Fin n => v i = true) := by
    simp [hv]
  have hf : Finset.univ.filter (fun i : Fin n => u i = true) =
      insert k (Finset.univ.filter (fun i : Fin n => v i = true)) := by
    ext j
    by_cases hj : j = k
    · subst j
      simp [hu]
    · simp [hj, he j hj]
  unfold level
  rw [hf, Finset.card_insert_of_notMem hk]

lemma pathLevel {n : ℕ} {m b : Fin n → ℝ} {u v : Fin n → Bool} {L : ℕ}
    (h : DirPath m b u v L) : level u = level v + L := by
  induction h with
  | refl u => simp
  | step e p ih =>
    have h₁ := edgeLevel e
    omega

lemma realizedExtremes {n : ℕ} (m b : Fin n → ℝ) :
    IsRealized m b (topCell n) ∧ IsRealized m b (botCell n) := by
  let S : ℝ := ∑ i : Fin n, |b i|
  have hs (i : Fin n) : |b i| ≤ S := by
    exact Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
  constructor
  · refine ⟨0, S + 1, fun i => ⟨fun _ => ?_, fun h => ?_⟩⟩
    · have hi := (le_abs_self (b i)).trans (hs i)
      simp only [mul_zero, zero_add]
      linarith
    · simp [topCell] at h
  · refine ⟨0, -S - 1, fun i => ⟨fun h => ?_, fun _ => ?_⟩⟩
    · simp [botCell] at h
    · have hi := (neg_le_abs (b i)).trans (hs i)
      simp only [mul_zero, zero_add]
      linarith

end OMA.P_mo_218543

open OMA.P_mo_218543

theorem OMA.solution : type_of% @OMA.S_mo_218543.main := by
  refine ⟨fun m b u v h => edgeLevel h, fun m b u v L h => pathLevel h, ?_, ?_⟩
  · intro n m b u L hL h
    have hp := pathLevel h
    omega
  · intro n m b
    obtain ⟨ht, hb⟩ := realizedExtremes m b
    refine ⟨ht, hb, ?_, ?_, ?_⟩
    · intro u h
      obtain ⟨_, _, k, _, hk, _⟩ := h
      simp [topCell] at hk
    · intro v h
      obtain ⟨_, _, k, hk, _, _⟩ := h
      simp [botCell] at hk
    · intro L h
      have hp := pathLevel h
      simpa [level, topCell, botCell] using hp.symm

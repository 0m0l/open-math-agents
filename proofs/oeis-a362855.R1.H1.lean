import OMAReductions.R_oeis_a362855_R1

-- Step oeis-a362855.R1.H1
-- Credit: @KOTATOYADA

open OMA.S_oeis_a362855

private theorem multiplier_pos (a b : ℕ) : 0 < kOf a b := by
  unfold kOf
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp hp).1).pos

private theorem fresh (L : List ℕ) : next L ∉ L := by
  let k := kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
  have hk : 0 < k := multiplier_pos _ _
  have hlarge : L.sum + 1 ≤ k * (L.sum + 1) := by
    simpa using Nat.mul_le_mul_right (L.sum + 1) (show 1 ≤ k by omega)
  have hset : {m : ℕ | 0 < m ∧ m ∉ L ∧ k ∣ m}.Nonempty := by
    refine ⟨k * (L.sum + 1), ?_, ?_, dvd_mul_right _ _⟩
    · omega
    · intro hm
      have := List.le_sum_of_mem hm
      omega
  exact (Nat.sInf_mem hset).2.1

private theorem tab_length (k : ℕ) : (tab k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tab, ih] <;> omega

private theorem tab_nodup (k : ℕ) : (tab k).Nodup := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    change (tab k ++ [next (tab k)]).Nodup
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb he
    have hb' : b = next (tab k) := List.mem_singleton.mp hb
    exact fresh (tab k) ((he.trans hb') ▸ ha)

private theorem entry {k K i : ℕ} (hk : k ≤ K) (hi : i < k + 3) :
    (tab K).getD i 0 = (tab k).getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ K ih =>
    by_cases h : k = K + 1
    · subst k
      rfl
    · change (tab K ++ [next (tab K)]).getD i 0 = _
      rw [List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
      exact ih (by omega)

theorem OMA.solution : OMA.R_oeis_a362855_R1.H1 := by
  intro i j hi hj h
  let K := max i j
  unfold a at h
  rw [← entry (k := i) (K := K) (i := i - 1) (by omega) (by omega),
      ← entry (k := j) (K := K) (i := j - 1) (by omega) (by omega)] at h
  have hiK : i - 1 < (tab K).length := by rw [tab_length]; omega
  have hjK : j - 1 < (tab K).length := by rw [tab_length]; omega
  rw [List.getD_eq_getElem _ _ hiK, List.getD_eq_getElem _ _ hjK] at h
  have he := (List.Nodup.getElem_inj_iff (tab_nodup K)).mp h
  omega

import OMAStatements.S_oeis_a131937

open OMA.S_oeis_a131937

private theorem step_gap {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) (n : ℕ) :
    step a n + 1 < step a (n + 1) := by
  have : complementTerm a 0 < complementTerm a (n + 1) := Nat.nth_strictMono ha n.succ_pos
  have : 0 < complementTerm a 0 := (Nat.nth_mem_of_infinite ha 0).1
  simp only [step, Finset.sum_range_succ _ (n + 1)]
  omega

private theorem step_mono {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    StrictMono (step a) :=
  strictMono_nat_of_lt_succ fun n => (Nat.lt_succ_self _).trans (step_gap ha n)

private theorem step_inf {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    (positiveComplement (step a)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m =>
    ⟨step a m + 1, ⟨by omega, ?_⟩, by have : m ≤ step a m := (step_mono ha).id_le m; omega⟩
  rintro ⟨j, hj⟩
  rcases le_or_gt j m with h | h
  · have := (step_mono ha).monotone h; omega
  · have : step a (m + 1) ≤ step a j := (step_mono ha).monotone h; have := step_gap ha m; omega

private theorem first {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    step a 0 = 1 ↔ 1 ∉ Set.range a := by
  have h : complementTerm a 0 ∈ positiveComplement a := Nat.nth_mem_of_infinite ha 0
  rw [step, Finset.sum_range_one]
  refine ⟨fun e => (e ▸ h).2, fun h1 => le_antisymm ?_ h.1⟩
  rw [complementTerm, Nat.nth_zero]
  exact Nat.sInf_le ⟨one_pos, h1⟩

private theorem one_mem {a : ℕ → ℕ} (ha : (positiveComplement a).Infinite) :
    1 ∈ Set.range (step a) ↔ 1 ∉ Set.range a := by
  rw [← first ha]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, h⟩⟩
  rcases n with _ | n
  · exact hn
  have := (step_mono ha).monotone (by omega : 1 ≤ n + 1)
  have : step a 0 + 1 < step a 1 := step_gap ha 0
  omega

private theorem inv {seed : ℕ → ℕ} (hs : (positiveComplement seed).Infinite)
    (k : ℕ) : (positiveComplement (aIter seed k)).Infinite ∧
      (1 ∈ Set.range (aIter seed k) ↔ 1 ∈ Set.range seed) := by
  induction k with
  | zero => exact ⟨hs, Iff.rfl⟩
  | succ k ih =>
    have := step_inf ih.1
    rw [aIter, one_mem this, one_mem ih.1, not_not, ih.2]
    exact ⟨step_inf this, Iff.rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131937.main) := by
  rintro ⟨_, b, _, hlimits⟩
  have hodd : (positiveComplement (2 * · + 1)).Infinite :=
    Set.infinite_of_forall_exists_gt fun m => ⟨2 * m + 2, ⟨by omega, fun ⟨j, hj⟩ => by simp at hj; omega⟩, by omega⟩
  have heven : (positiveComplement (2 * · + 2)).Infinite :=
    Set.infinite_of_forall_exists_gt fun m => ⟨2 * m + 3, ⟨by omega, fun ⟨j, hj⟩ => by simp at hj; omega⟩, by omega⟩
  obtain ⟨i, hi⟩ := (hlimits _ (by simp) hodd).2 0
  obtain ⟨j, hj⟩ := (hlimits _ (by simp) heven).2 0
  have := (inv hodd i).2
  have := (inv heven j).2
  have h1 := (first (inv heven j).1).2 (by simp_all)
  have h2 := (first (inv hodd i).1).1 ((hi i le_rfl).trans ((hj j le_rfl).symm.trans h1))
  simp_all

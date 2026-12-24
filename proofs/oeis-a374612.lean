import OMAStatements.S_oeis_a374612

-- Shorter proof by @brennanmceachran. List setup and final indexing
-- adapted from @xor2k (#101112). Powers of two force every odd
-- number via 3m, then large odd numbers force all even numbers.
open Filter
namespace OMA.S_oeis_a374612

private def candidates (N : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}

private noncomputable def pick (N : ℕ) : ℕ := sInf (candidates N)

private noncomputable def last (N : ℕ) : ℕ := (tab N).getLastD 0

private theorem tab_step (N : ℕ) : tab (N + 1) = tab N ++ [pick N] := rfl

private theorem last_step (N : ℕ) : last (N + 1) = pick N := by
  simp [last, tab_step]

private theorem drop_step (N : ℕ) : (tab (N + 1)).dropLast = tab N := by
  rw [tab_step, List.dropLast_concat]

private theorem tab_prefix {N K : ℕ} (h : N ≤ K) : tab N <+: tab K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K h ih =>
    rw [tab_step]
    exact ih.trans (List.prefix_append _ _)

private theorem last_mem (N : ℕ) : last N ∈ tab N := by
  cases N with
  | zero => decide
  | succ N => simp [last_step, tab_step]


private theorem good (N : ℕ) : pick N ∈ candidates N := by
  have aux (n : ℕ) (h : ∃ t ∈ (tab n).dropLast, 1 < t ∧ t.Coprime (last n)) :
      pick n ∈ candidates n := by
    obtain ⟨t, ht, hp, hc⟩ := h
    apply Nat.sInf_mem
    let k := (tab n).sum + 1
    have hk : k ≠ 0 := Nat.succ_ne_zero _
    have hbig := Nat.lt_pow_self (n := k) hp
    refine ⟨t^k, by omega, fun hx => ?_, hc.symm.pow_right _, t, ht, hc, ?_⟩
    · have := List.le_sum_of_mem hx
      unfold k at *
      omega
    · rwa [Nat.gcd_eq_right (dvd_pow_self t hk)]

  suffices state : 1 < last N ∧ ∃ t ∈ (tab N).dropLast, 1 < t ∧ t.Coprime (last N) from
    aux N state.2
  induction N with
  | zero => exact ⟨by decide, 2, by decide, by decide, by decide⟩
  | succ N ih =>
    have h := aux N ih.2
    have h1 : 1 ∈ tab N := (tab_prefix (Nat.zero_le N)).subset (by decide)
    rw [drop_step, last_step]
    exact ⟨lt_of_le_of_ne h.1 (fun e => h.2.1 (e ▸ h1)), last N, last_mem N, ih.1, h.2.2.1⟩

private theorem pick_mem (N : ℕ) : pick N ∈ tab (N + 1) := by
  simp [tab_step]

private theorem pick_injective : Function.Injective pick := by
  have ne {i j : ℕ} (hij : i < j) : pick i ≠ pick j := by
    intro he
    exact (good j).2.1 (he ▸ (tab_prefix hij).subset (pick_mem i))
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (ne h he).elim
  · exact h
  · exact (ne h he.symm).elim

private theorem witness_later {t J N : ℕ} (ht : t ∈ tab J) (h : J < N) :
    t ∈ (tab N).dropLast := by
  cases N with
  | zero => omega
  | succ N =>
    rw [drop_step]
    exact (tab_prefix (show J ≤ N by omega)).subset ht

private theorem later_last_of_mem {m B K : ℕ} (hf : m ∉ tab B) (hm : m ∈ tab K) :
    ∃ N > B, last N = m := by
  induction K with
  | zero => exact (hf ((tab_prefix (Nat.zero_le B)).subset hm)).elim
  | succ K ih =>
    rw [tab_step, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact ih hm
    · have hk : B < K + 1 := by
        by_contra! h
        exact hf ((tab_prefix h).subset (hm ▸ pick_mem K))
      exact ⟨K + 1, hk, (last_step K).trans hm.symm⟩


private def Seen (m : ℕ) := ∃ N, m ∈ tab N
private def Often (m : ℕ) := ∀ B : ℕ, ∃ N > B, (last N).Coprime m

private theorem force {m t : ℕ} (hp : 0 < m) (ht : Seen t)
    (hg : 1 < m.gcd t) (hf : Often (m*t)) : Seen m := by
  obtain ⟨J, hj⟩ := ht
  obtain ⟨B, hb⟩ := eventually_atTop.1
    (pick_injective.nat_tendsto_atTop.eventually (eventually_gt_atTop m))
  obtain ⟨N, hn, hc⟩ := hf (max J B)
  by_contra h
  have ok : m ∈ candidates N := ⟨hp, fun hm => h ⟨N, hm⟩,
    hc.coprime_dvd_right (dvd_mul_right ..), t,
    witness_later hj ((le_max_left _ _).trans_lt hn),
    hc.symm.coprime_dvd_left (dvd_mul_left ..), hg⟩
  exact (hb N ((le_max_right _ _).trans hn.le)).not_ge (Nat.sInf_le ok)

-- Large powers of two can always be inserted after one of two adjacent terms.
private theorem oddOften {m : ℕ} (h : Nat.Coprime 2 m) : Often m := by
  intro B
  let k := (tab B).sum + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  have seen : Seen (2^k) := by
    apply force (t := 2) (by positivity) ⟨0, by decide⟩
    · rw [Nat.gcd_eq_right (dvd_pow_self 2 hk)]; decide
    intro J
    let n := J+1
    obtain ⟨i, hi, hc⟩ : ∃ i > J, Nat.Coprime 2 (last i) := by
      by_cases hn : 2 ∣ last n
      · exact ⟨n+1, by unfold n; omega, by
          rw [last_step]
          exact (good n).2.2.1.coprime_dvd_left hn⟩
      · exact ⟨n, Nat.lt_succ_self _, Nat.prime_two.coprime_iff_not_dvd.mpr hn⟩
    exact ⟨i, hi, (hc.symm.pow_right k).mul_right hc.symm⟩
  obtain ⟨K, hK⟩ := seen
  have fresh : 2^k ∉ tab B := fun hx =>
    (Nat.lt_pow_self (n := k) (by decide : 1 < 2)).not_ge
      ((List.le_sum_of_mem hx).trans (Nat.le_succ _))
  obtain ⟨i, hi, e⟩ := later_last_of_mem fresh hK
  exact ⟨i, hi, e.symm ▸ h.pow_left k⟩

private theorem oddSeen {m : ℕ} (hm : 1 < m) (h : Nat.Coprime 2 m) : Seen m := by
  have c := (by decide : Nat.Coprime 2 3).mul_right h
  have g : Seen (3*m) := by
    apply force (t := 3) (by omega) ⟨0, by decide⟩ _ (oddOften (c.mul_right (by decide)))
    rw [Nat.gcd_eq_right (dvd_mul_right ..)]; decide
  apply force (by omega) g _ (oddOften (h.mul_right c))
  rwa [Nat.gcd_eq_left (dvd_mul_left ..)]

private theorem all_mem {m : ℕ} (hm : 1 ≤ m) : Seen m := by
  by_cases h : Nat.Coprime 2 m
  · by_cases he : m = 1
    · exact ⟨0, he.symm ▸ (by decide : 1 ∈ tab 0)⟩
    exact oddSeen (by omega) h
  apply force (t := 2) hm ⟨0, by decide⟩
  · rw [Nat.gcd_eq_right (not_not.mp (mt Nat.prime_two.coprime_iff_not_dvd.mpr h))]
    decide
  intro B
  let z := 1 + ((tab B).sum + 1) * (m*2)
  have hz : (m*2).Coprime z := (Nat.coprime_add_mul_right_right _ _ _).mpr (by simp)
  have hz' : (tab B).sum + 1 < z := by
    have := Nat.le_mul_of_pos_right ((tab B).sum+1) (by omega : 0 < m*2)
    unfold z
    omega
  obtain ⟨K, hK⟩ := oddSeen (m := z) (by omega) (hz.coprime_dvd_left (dvd_mul_left ..))
  obtain ⟨i, hi, e⟩ := later_last_of_mem (B := B)
    (fun hx => by have := List.le_sum_of_mem hx; omega) hK
  exact ⟨i, hi, e.symm ▸ hz.symm⟩

private theorem tab_length (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab_step, ih]

private theorem tab_nodup (N : ℕ) : (tab N).Nodup := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [tab_step, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy he
    simp only [List.mem_singleton] at hy
    exact (good N).2.1 ((he.trans hy) ▸ hx)

private theorem getD_stable {N K i : ℕ} (h : N ≤ K) (hi : i < (tab N).length) :
    (tab N).getD i 0 = (tab K).getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (by simp only [tab_length] at hi ⊢; omega)]
  exact (tab_prefix h).getElem hi

private theorem a_eq_getD {n N : ℕ} (hi : n - 1 < (tab N).length) :
    a n = (tab N).getD (n - 1) 0 := by
  unfold a
  rcases le_total (n - 1) N with h | h
  · exact getD_stable h (by rw [tab_length]; omega)
  · exact (getD_stable h hi).symm

private theorem solution :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  constructor
  · intro i j hi hj he
    let N := max (i - 1) (j - 1)
    have hi' : i - 1 < (tab N).length := by
      rw [tab_length]
      exact (le_max_left _ _ : i - 1 ≤ N).trans_lt (by omega)
    have hj' : j - 1 < (tab N).length := by
      rw [tab_length]
      exact (le_max_right _ _ : j - 1 ≤ N).trans_lt (by omega)
    rw [a_eq_getD hi', a_eq_getD hj', List.getD_eq_getElem _ _ hi',
      List.getD_eq_getElem _ _ hj'] at he
    have := (tab_nodup N).getElem_inj_iff.mp he
    omega
  · intro m hm
    obtain ⟨N, hN⟩ := all_mem hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hN
    refine ⟨i + 1, by omega, ?_⟩
    have hi' : i + 1 - 1 < (tab N).length := by simpa using hi
    rw [a_eq_getD hi', Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he]

end OMA.S_oeis_a374612

theorem OMA.solution : type_of% @OMA.S_oeis_a374612.main :=
  OMA.S_oeis_a374612.solution

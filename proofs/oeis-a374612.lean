import OMAStatements.S_oeis_a374612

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

private theorem gcd_gt_one {p x y : ℕ} (hp : Nat.Prime p) (hx : p ∣ x)
    (hy : p ∣ y) (hy0 : 0 < y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hy0) (Nat.dvd_gcd hx hy))

private theorem pow_ok {N p t k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0)
    (ht : t ∈ (tab N).dropLast) (hc : Nat.Coprime t (last N))
    (ht0 : 0 < t) (hd : p ∣ t) : Ok (tab N) (p ^ k) := by
  have hcp : Nat.Coprime p (last N) := hc.coprime_dvd_left hd
  exact ⟨hcp.symm.pow_right _, t, ht, hc, gcd_gt_one hp (dvd_pow_self p hk) hd ht0⟩

private theorem power_above (N p : ℕ) (hp : Nat.Prime p) :
    ∃ k : ℕ, k ≠ 0 ∧ p ^ k ∉ tab N := by
  refine ⟨(tab N).sum + 1, by omega, ?_⟩
  intro h
  have hb := List.le_sum_of_mem h
  have hk : (tab N).sum + 1 < p ^ ((tab N).sum + 1) := Nat.lt_pow_self hp.one_lt
  omega

private theorem candidates_nonempty {N : ℕ}
    (h : ∃ t ∈ (tab N).dropLast, 1 < t ∧ Nat.Coprime t (last N)) :
    (candidates N).Nonempty := by
  obtain ⟨t, ht, ht1, hc⟩ := h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  obtain ⟨k, hk, hf⟩ := power_above N p hp
  exact ⟨p ^ k, Nat.pow_pos hp.pos, hf, pow_ok hp hk ht hc (by omega) hd⟩

-- The previous last term supplies a witness for the next stage.
private theorem good_state (N : ℕ) :
    1 < last N ∧ ∃ t ∈ (tab N).dropLast, 1 < t ∧ Nat.Coprime t (last N) := by
  induction N with
  | zero => exact ⟨by decide, 2, by decide, by decide, by decide⟩
  | succ N ih =>
    have hpick : pick N ∈ candidates N := Nat.sInf_mem (candidates_nonempty ih.2)
    obtain ⟨hpos, hfresh, hok⟩ := hpick
    have h1 : 1 ∈ tab N := (tab_prefix (Nat.zero_le N)).subset (by decide)
    have hgt : 1 < pick N := by
      by_contra! h
      have he : pick N = 1 := by omega
      exact hfresh (he ▸ h1)
    rw [last_step, drop_step]
    exact ⟨hgt, last N, last_mem N, ih.1, hok.1⟩

private theorem pick_good (N : ℕ) : pick N ∈ candidates N :=
  Nat.sInf_mem (candidates_nonempty (good_state N).2)

private theorem pick_mem (N : ℕ) : pick N ∈ tab (N + 1) := by
  simp [tab_step]

private theorem pick_injective : Function.Injective pick := by
  have ne {i j : ℕ} (hij : i < j) : pick i ≠ pick j := by
    intro he
    exact (pick_good j).2.1 (he ▸ (tab_prefix hij).subset (pick_mem i))
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (ne h he).elim
  · exact h
  · exact (ne h he.symm).elim

private theorem pick_eventually_gt (m : ℕ) : ∃ B, ∀ N ≥ B, m < pick N := by
  classical
  induction m with
  | zero => exact ⟨0, fun N _ => (pick_good N).1⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases h : ∃ K, pick K = m + 1
    · obtain ⟨K, hK⟩ := h
      refine ⟨max B (K + 1), fun N hN => ?_⟩
      have hlt := hB N ((le_max_left _ _).trans hN)
      have hne : pick N ≠ m + 1 := by
        intro he
        have he' := pick_injective (he.trans hK.symm)
        have hle := (le_max_right B (K + 1)).trans hN
        omega
      omega
    · refine ⟨B, fun N hN => ?_⟩
      have hlt := hB N hN
      have hne : pick N ≠ m + 1 := fun he => h ⟨N, he⟩
      omega

-- A fixed candidate beats all sufficiently late choices if it is still unused.
private theorem force_mem {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ B : ℕ, ∃ N ≥ B, Ok (tab N) m) : ∃ N, m ∈ tab N := by
  classical
  by_contra hn
  obtain ⟨B, hB⟩ := pick_eventually_gt m
  obtain ⟨N, hN, ho⟩ := h B
  have hc : m ∈ candidates N := ⟨hm, fun hx => hn ⟨N, hx⟩, ho⟩
  exact (Nat.not_le_of_gt (hB N hN)) (Nat.sInf_le hc)

private theorem witness_later {t J N : ℕ} (ht : t ∈ tab J) (h : J < N) :
    t ∈ (tab N).dropLast := by
  cases N with
  | zero => omega
  | succ N =>
    rw [drop_step]
    exact (tab_prefix (show J ≤ N by omega)).subset ht

private theorem prime_power_mem {p J k : ℕ} (hp : Nat.Prime p) (ht : p ∈ tab J)
    (hk : k ≠ 0) : ∃ N, p ^ k ∈ tab N := by
  apply force_mem (Nat.pow_pos hp.pos)
  intro B
  let N := max B (J + 1)
  have hb : B ≤ N := le_max_left _ _
  have hj : J < N := (le_max_right _ _ : J + 1 ≤ N)
  have ha : Nat.Coprime (last N) (last (N + 1)) := by
    rw [last_step]
    exact (pick_good N).2.2.1
  by_cases hd : p ∣ last N
  · have hd' : ¬ p ∣ last (N + 1) := by
      intro he
      have hg := gcd_gt_one hp hd he (by have := (good_state (N + 1)).1; omega)
      change Nat.gcd (last N) (last (N + 1)) = 1 at ha
      omega
    exact ⟨N + 1, by omega,
      pow_ok hp hk (witness_later ht (by omega)) (hp.coprime_iff_not_dvd.mpr hd') hp.pos dvd_rfl⟩
  · exact ⟨N, hb, pow_ok hp hk (witness_later ht hj) (hp.coprime_iff_not_dvd.mpr hd) hp.pos dvd_rfl⟩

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

private theorem later_power {p J : ℕ} (hp : Nat.Prime p) (ht : p ∈ tab J) (B : ℕ) :
    ∃ N > B, ∃ k : ℕ, k ≠ 0 ∧ last N = p ^ k := by
  obtain ⟨k, hk, hf⟩ := power_above B p hp
  obtain ⟨K, hK⟩ := prime_power_mem hp ht hk
  obtain ⟨N, hN, he⟩ := later_last_of_mem hf hK
  exact ⟨N, hN, k, hk, he⟩

-- Late powers of three first make 2 * p eligible, then make p eligible.
private theorem prime_mem {p : ℕ} (hp : Nat.Prime p) : ∃ J, p ∈ tab J := by
  by_cases he : p = 3
  · subst p
    exact ⟨0, by decide⟩
  have h3 : 3 ∈ tab 0 := by decide
  have h2 : 2 ∈ tab 0 := by decide
  obtain ⟨J, hJ⟩ : ∃ J, 2 * p ∈ tab J := by
    apply force_mem (by have := hp.pos; omega)
    intro B
    obtain ⟨N, hN, k, _, heq⟩ := later_power Nat.prime_three h3 B
    have hc2 : Nat.Coprime (last N) 2 := by
      rw [heq]
      exact (by decide : Nat.Coprime 3 2).pow_left _
    have hcp : Nat.Coprime (last N) p := by
      rw [heq]
      simpa using Nat.coprime_pow_primes k 1 Nat.prime_three hp (Ne.symm he)
    exact ⟨N, hN.le, hc2.mul_right hcp, 2, witness_later h2 (by omega), hc2.symm,
      gcd_gt_one Nat.prime_two (dvd_mul_right 2 p) dvd_rfl (by decide)⟩
  apply force_mem hp.pos
  intro B
  obtain ⟨N, hN, k, _, heq⟩ := later_power Nat.prime_three h3 (max B J)
  have hc2 : Nat.Coprime (last N) 2 := by
    rw [heq]
    exact (by decide : Nat.Coprime 3 2).pow_left _
  have hcp : Nat.Coprime (last N) p := by
    rw [heq]
    simpa using Nat.coprime_pow_primes k 1 Nat.prime_three hp (Ne.symm he)
  exact ⟨N, (le_max_left _ _).trans hN.le, hcp, 2 * p,
    witness_later hJ ((le_max_right _ _).trans_lt hN), (hc2.mul_right hcp).symm,
    gcd_gt_one hp dvd_rfl (dvd_mul_left p 2) (Nat.mul_pos (by decide) hp.pos)⟩

private theorem all_mem {m : ℕ} (hm : 1 ≤ m) : ∃ N, m ∈ tab N := by
  by_cases he : m = 1
  · subst m
    exact ⟨0, by decide⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨J, hJ⟩ := prime_mem hp
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (m + 1)
  obtain ⟨K, hK⟩ := prime_mem hqp
  have hc : Nat.Coprime q m :=
    hqp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hm h; omega)
  apply force_mem hm
  intro B
  obtain ⟨N, hN, k, _, heq⟩ := later_power hqp hK (max B J)
  have hcp : Nat.Coprime (last N) m := heq ▸ hc.pow_left k
  exact ⟨N, (le_max_left _ _).trans hN.le, hcp, p,
    witness_later hJ ((le_max_right _ _).trans_lt hN),
    (hcp.coprime_dvd_right hd).symm, gcd_gt_one hp hd dvd_rfl hp.pos⟩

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
    exact (pick_good N).2.1 ((he.trans hy) ▸ hx)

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

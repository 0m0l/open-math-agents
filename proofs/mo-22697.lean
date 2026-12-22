import OMAStatements.S_mo_22697

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hpos hK hs1 hsumm hle
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ n, G n = g n := ⟨_, fun _ => rfl⟩
  have hGp : ∀ n, 0 < G n := fun n => by rw [hG]; exact hpos _
  have hG0 : g 0 = G 0 := by rw [hG]; simp
  have hG1 : g 1 = G 1 := by rw [hG]; simp
  set i0 : Fin d := ⟨0, hd⟩
  have hL : ∀ c : ℤ,
      OMA.S_mo_22697.latticeNorm (Pi.single i0 c : Fin d → ℤ) = c.natAbs := by
    intro c
    unfold OMA.S_mo_22697.latticeNorm
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  let emb : ℕ ↪ (Fin d → ℤ) := ⟨fun k => Pi.single i0 (k : ℤ), fun a b h => by
    have := congrFun h i0
    simpa using this⟩
  have hemb : ∀ k : ℕ, emb k = Pi.single i0 (k : ℤ) := fun k => rfl
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), G (m - k) * G k ≤ K * G m := by
    intro m
    have h1 := (hsumm (Pi.single i0 (m : ℤ)) 0).sum_le_tsum ((Finset.range (m + 1)).map emb)
      (fun _ _ => (mul_pos (hpos _) (hpos _)).le)
    have h2 := hle (Pi.single i0 (m : ℤ)) 0
    rw [Finset.sum_map] at h1
    refine le_trans (le_of_eq ?_) (h1.trans (h2.trans (le_of_eq ?_)))
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := by simp at hk; omega
      have e1 : ((m : ℤ) - (k : ℤ)).natAbs = m - k := by
        rw [← Nat.cast_sub hk']; simp
      rw [hemb]
      rw [← Pi.single_sub, sub_zero, hL, hL, e1, hG, hG]
      simp
    · rw [sub_zero, hL, hG]; simp
  have h2 := key 2
  simp [Finset.sum_range_succ] at h2
  have hc : 2 * G 0 < K := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h (hGp 2).le
    nlinarith [mul_pos (hGp 1) (hGp 1)]
  have rel : ∀ n, ∑ k ∈ Finset.range (n + 1), G (k + 1) * G (n - k + 1) ≤
      (K - 2 * G 0) * G (n + 2) := by
    intro n
    have h := key (n + 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
    have e : ∑ k ∈ Finset.range (n + 1), G (n + 2 - (k + 1)) * G (k + 1) =
        ∑ k ∈ Finset.range (n + 1), G (k + 1) * G (n - k + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simp at hk; omega
      rw [show n + 2 - (k + 1) = n - k + 1 by omega, mul_comm]
    rw [e, Nat.sub_zero, Nat.sub_self] at h
    linarith
  have cat : ∀ n, (catalan n : ℝ) * G 1 ^ (n + 1) / (K - 2 * G 0) ^ n ≤ G (n + 1) := by
    set c := K - 2 * G 0 with hcdef
    have hc0 : 0 < c := by linarith
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      rcases n with _ | n
      · simp
      · have hcat : (catalan (n + 1) : ℝ) =
            ∑ k ∈ Finset.range (n + 1), (catalan k : ℝ) * catalan (n - k) := by
          rw [catalan_succ,
            ← Fin.sum_univ_eq_sum_range (fun k => (catalan k : ℝ) * catalan (n - k)) (n + 1)]
          push_cast
          rfl
        have hterm : ∀ k ∈ Finset.range (n + 1),
            (catalan k : ℝ) * catalan (n - k) * G 1 ^ (n + 2) / c ^ n ≤
              G (k + 1) * G (n - k + 1) := by
          intro k hk
          have hk' : k ≤ n := by simp at hk; omega
          have h1 := IH k (by omega)
          have h2 := IH (n - k) (by omega)
          have e1 : G 1 ^ (n + 2) = G 1 ^ (k + 1) * G 1 ^ (n - k + 1) := by
            rw [← pow_add]; congr 1; omega
          have e2 : c ^ n = c ^ k * c ^ (n - k) := by
            rw [← pow_add]; congr 1; omega
          calc (catalan k : ℝ) * catalan (n - k) * G 1 ^ (n + 2) / c ^ n
              = ((catalan k : ℝ) * G 1 ^ (k + 1) / c ^ k) *
                  ((catalan (n - k) : ℝ) * G 1 ^ (n - k + 1) / c ^ (n - k)) := by
                rw [e1, e2, div_mul_div_comm]; ring
            _ ≤ G (k + 1) * G (n - k + 1) := mul_le_mul h1 h2
                (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_pos (hGp 1) _).le)
                  (pow_pos hc0 _).le) (hGp _).le
        rw [pow_succ c n, ← div_div, div_le_iff₀ hc0]
        calc (catalan (n + 1) : ℝ) * G 1 ^ (n + 1 + 1) / c ^ n
            = ∑ k ∈ Finset.range (n + 1),
                (catalan k : ℝ) * catalan (n - k) * G 1 ^ (n + 2) / c ^ n := by
              rw [← Finset.sum_div, ← Finset.sum_mul, ← hcat]
          _ ≤ ∑ k ∈ Finset.range (n + 1), G (k + 1) * G (n - k + 1) :=
              Finset.sum_le_sum hterm
          _ ≤ c * G (n + 2) := rel n
          _ = G (n + 1 + 1) * c := mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hG0]; exact hc
  · intro n
    have h := key (n + 1)
    have hsingle := Finset.single_le_sum (f := fun k => G (n + 1 - k) * G k)
      (fun k _ => (mul_pos (hGp _) (hGp _)).le) (show 1 ∈ Finset.range (n + 1 + 1) by simp)
    simp only [Nat.add_sub_cancel] at hsingle
    rw [hG1, ← hG (n + 1), ← hG n, div_le_div_iff₀ hK (hGp n)]
    nlinarith
  · intro n
    rw [hG1, hG0, ← hG (n + 1)]
    exact cat n

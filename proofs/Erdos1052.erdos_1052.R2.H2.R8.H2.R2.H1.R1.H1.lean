import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R8.H2.R2.H1.R1.H1

Induction on the iteration count `k` of `peel`, recording each strictly decreasing
peeled prime `p` into the Finset `P` and maintaining the balance identity.
-/

private lemma peel_zero_iter (f : ℕ × ℕ → ℕ × ℕ) (h0 : f (0, 0) = (0, 0)) :
    ∀ k : ℕ, (f^[k]) (0, 0) = (0, 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h0]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1.H1]
  set peel : ℕ × ℕ → ℕ × ℕ := fun s =>
    let p := (s.1.primeFactors \ {2, 3, 139}).sup id
    if p = 0 then s else if p < s.2 ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
    then (s.1 / p * (p + 1), p) else (0, 0)
  have hpeel0 : peel (0, 0) = (0, 0) := by
    simp [peel]
  intro n b k v hv
  induction k generalizing n b with
  | zero =>
    intro h
    simp only [Function.iterate_zero, id_eq] at h
    refine ⟨∅, by simp, ?_⟩
    simp [h]
  | succ k ih =>
    intro h
    rw [Function.iterate_succ_apply] at h
    dsimp only [peel] at h
    set S := n.primeFactors \ {2, 3, 139}
    set p := S.sup id
    by_cases hp0 : p = 0
    · rw [if_pos hp0] at h
      exact ih n b h
    · rw [if_neg hp0] at h
      by_cases hcond : p < b ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
      · rw [if_pos hcond] at h
        have hSne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hp0 (by simp [p, hempty])
        obtain ⟨q0, hq0S, hq0eq⟩ := Finset.exists_mem_eq_sup S hSne id
        have hpS : p ∈ S := by
          have : q0 = p := hq0eq.symm
          rwa [← this]
        have hp_pf : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hpS).1
        have hp_not1 : p ∉ ({2, 3, 139} : Finset ℕ) := (Finset.mem_sdiff.mp hpS).2
        have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
        have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_pf).2.1
        obtain ⟨P', hP'_prop, hP'_eq⟩ := ih (n / p * (p + 1)) p h
        have hp_notP' : p ∉ P' := fun hp' => Nat.lt_irrefl p (hP'_prop p hp').2.1
        refine ⟨insert p P', ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqP'
          · refine ⟨hp_prime, hcond.1, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not1 hcond ⊢
            tauto
          · have hq' := hP'_prop q hqP'
            exact ⟨hq'.1, hq'.2.1.trans hcond.1, hq'.2.2⟩
        · rw [Finset.prod_insert hp_notP', Finset.prod_insert hp_notP']
          have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
          calc n * ((p + 1) * ∏ q ∈ P', (q + 1))
              = p * (n / p) * ((p + 1) * ∏ q ∈ P', (q + 1)) := by rw [hmul]
            _ = p * (n / p * (p + 1) * ∏ q ∈ P', (q + 1)) := by ring
            _ = p * (v * ∏ q ∈ P', q) := by rw [hP'_eq]
            _ = v * (p * ∏ q ∈ P', q) := by ring
      · rw [if_neg hcond] at h
        change ((peel^[k]) (0, 0)).1 = v at h
        have hz : ((peel^[k]) (0, 0)).1 = 0 := by rw [peel_zero_iter peel hpeel0 k]
        omega

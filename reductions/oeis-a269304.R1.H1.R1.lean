import OMAReductions.R_oeis_a269304_R1

-- Reduction oeis-a269304.R1.H1.R1 of step oeis-a269304.R1.H1
-- Credit: @mintcookie7825-art

namespace OMA.R_oeis_a269304_R1_H1_R1

open OMA.S_oeis_a269304

private theorem step_gt (n : ℕ) : n < step n := by
  unfold step
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

private theorem prime_factor {n : ℕ} (hn : 1 < n) : ((max 1 (n.primeFactors.sup id))).Prime ∧ (max 1 (n.primeFactors.sup id)) ∣ n := by
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hP : (max 1 (n.primeFactors.sup id)) = p := by
    change n.primeFactors.sup id = p at hsup
    rw [hsup, max_eq_right hprime.one_le]
  rw [hP]
  exact ⟨hprime, Nat.dvd_of_mem_primeFactors hp⟩

private theorem trap_step {n : ℕ} (hn : n % 6 = 5) (hs : step n % 6 = 5) :
    (max 1 (n.primeFactors.sup id)) % 12 = 1 ∨ ((max 1 (n.primeFactors.sup id)) % 12 = 7 ∧ step n % 12 = 5) := by
  obtain ⟨hp, hd⟩ := prime_factor (show 1 < n by omega)
  have h2 : ¬ 2 ∣ (max 1 (n.primeFactors.sup id)) := fun h => by have := dvd_trans h hd; omega
  have h3 : ¬ 3 ∣ (max 1 (n.primeFactors.sup id)) := fun h => by have := dvd_trans h hd; omega
  have hres : (max 1 (n.primeFactors.sup id)) % 6 = 1 ∨ (max 1 (n.primeFactors.sup id)) % 6 = 5 := by omega
  have hformula : step n = ((max 1 (n.primeFactors.sup id)) + 1) * (n / (max 1 (n.primeFactors.sup id))) + 1 := by
    change n + n / (max 1 (n.primeFactors.sup id)) + 1 = _
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((max 1 (n.primeFactors.sup id))), Nat.div_mul_cancel hd]
  have hmod : (max 1 (n.primeFactors.sup id)) % 6 = 1 := by
    rcases hres with h | h
    · exact h
    · have hdiv : 6 ∣ (max 1 (n.primeFactors.sup id)) + 1 := by omega
      have := dvd_mul_of_dvd_left hdiv (n / (max 1 (n.primeFactors.sup id)))
      omega
  rcases (show (max 1 (n.primeFactors.sup id)) % 12 = 1 ∨ (max 1 (n.primeFactors.sup id)) % 12 = 7 by omega) with h | h
  · exact Or.inl h
  · have hdiv : 4 ∣ (max 1 (n.primeFactors.sup id)) + 1 := by omega
    have := dvd_mul_of_dvd_left hdiv (n / (max 1 (n.primeFactors.sup id)))
    exact Or.inr ⟨h, by omega⟩

/-- An orbit starting at eleven modulo twelve sees a greatest prime outside
one modulo twelve. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 12 = 11 → ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

/-- An arrival at five modulo twelve from five modulo six eventually leaves
five modulo six. -/
def H2 : Prop :=
  ∀ y : ℕ, y % 12 = 5 → (∃ n : ℕ, n % 6 = 5 ∧ step n = y) →
    ∃ i : ℕ, (step^[i]) y % 6 ≠ 5

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1.H1 := by
  intro hleave harrival a ha
  by_contra hescape
  have hg (i : ℕ) : a + i ≤ (step^[i]) a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have := step_gt ((step^[i]) a)
      omega
  have hfive (i : ℕ) : (step^[i]) a % 6 = 5 := by
    cases i with
    | zero => simpa using ha
    | succ i =>
      have hodd : (step^[i + 1]) a % 2 = 1 := by
        rw [Function.iterate_succ_apply']
        exact OMA.R_oeis_a269304_R1.odd_next (by have := hg i; omega)
      have := hg (i + 1)
      by_contra h
      apply hescape
      refine ⟨i + 1, ?_⟩
      change 7 ≤ (step^[i + 1]) a ∧ _
      exact ⟨by omega, by omega⟩
  have hnoarrival (i : ℕ) : step ((step^[i]) a) % 12 ≠ 5 := by
    intro hy
    obtain ⟨j, hj⟩ := harrival _ hy ⟨_, hfive i, rfl⟩
    apply hj
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
    exact hfive (j + 1 + i)
  have hprime (i : ℕ) : (max 1 (((step^[i]) a).primeFactors.sup id)) % 12 = 1 := by
    have hnext : step ((step^[i]) a) % 6 = 5 := by
      simpa only [Function.iterate_succ_apply'] using hfive (i + 1)
    rcases trap_step (hfive i) hnext with h | h
    · exact h
    · exact (hnoarrival i h.2).elim
  have hnext : step a % 12 = 11 := by
    have hf : step a % 6 = 5 := by simpa only [Function.iterate_one] using hfive 1
    have hn : step a % 12 ≠ 5 := by simpa only [Function.iterate_zero_apply] using hnoarrival 0
    omega
  obtain ⟨i, hi⟩ := hleave (step a) hnext
  apply hi
  rw [← Function.iterate_succ_apply]
  exact hprime (i + 1)

theorem hypotheses_of_escape (h : OMA.R_oeis_a269304_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn
    by_contra! hnoprime
    obtain ⟨i, hi⟩ := h n (by omega)
    have hfive (j : ℕ) : (step^[j]) n % 6 = 5 := by
      induction j with
      | zero => simpa using (show n % 6 = 5 by omega)
      | succ j ih =>
        let x := (step^[j]) n
        have hp := hnoprime j
        change (max 1 (x.primeFactors.sup id)) % 12 = 1 at hp
        obtain ⟨_, hd⟩ := prime_factor (show 1 < x by omega)
        have hc : (x / (max 1 (x.primeFactors.sup id))) % 6 = 5 := by
          have he := Nat.div_mul_cancel hd
          have hmod := Nat.mul_mod (x / (max 1 (x.primeFactors.sup id))) ((max 1 (x.primeFactors.sup id))) 6
          rw [he, show (max 1 (x.primeFactors.sup id)) % 6 = 1 by omega, Nat.mul_one, Nat.mod_mod] at hmod
          exact hmod.symm.trans ih
        rw [Function.iterate_succ_apply']
        change (x + x / (max 1 (x.primeFactors.sup id)) + 1) % 6 = 5
        omega
    have := hfive i
    dsimp at hi
    omega
  · intro y hy _
    obtain ⟨i, hi⟩ := h y (by omega)
    exact ⟨i, by dsimp at hi; omega⟩

end OMA.R_oeis_a269304_R1_H1_R1

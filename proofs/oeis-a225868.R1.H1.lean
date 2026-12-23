import OMAReductions.R_oeis_a225868_R1

open OMA.S_oeis_a225868

/-- At most three divisors larger than one leave only a prime, a semiprime, or a prime cube. -/
private theorem classify (N : ℕ) (hN : 1 < N) (S : Finset ℕ) (hcard : S.card ≤ 3)
    (hmem : ∀ d : ℕ, 1 < d → d ∣ N → d ∈ S) :
    N.Prime ∨ N.primeFactorsList.length = 2 ∨ ∃ q : ℕ, q.Prime ∧ N = q^3 := by
  have prod := Nat.prod_primeFactorsList (n := N) (by omega)
  rcases h : N.primeFactorsList with _ | ⟨a, l⟩
  · simp [h] at prod; omega
  rcases l with _ | ⟨b, l⟩
  · left
    have ha := Nat.prime_of_mem_primeFactorsList (n := N) (p := a) (by simp [h])
    have ea : a = N := by simpa [h] using prod
    exact ea ▸ ha
  rcases l with _ | ⟨c, tail⟩
  · exact Or.inr (Or.inl rfl)
  have ha := Nat.prime_of_mem_primeFactorsList (n := N) (p := a) (by simp [h])
  have hb := Nat.prime_of_mem_primeFactorsList (n := N) (p := b) (by simp [h])
  have hc := Nat.prime_of_mem_primeFactorsList (n := N) (p := c) (by simp [h])
  have habc : a*b*c ∣ N := ⟨tail.prod, by simpa [h, mul_assoc] using prod.symm⟩
  have hab : a*b ∣ N := (dvd_mul_right (a*b) c).trans habc
  have haN : a ∣ N := (dvd_mul_right a b).trans hab
  have h₁ : a < a*b := lt_mul_of_one_lt_right ha.pos hb.one_lt
  have h₂ : a*b < a*b*c := lt_mul_of_one_lt_right (Nat.mul_pos ha.pos hb.pos) hc.one_lt
  have h₃ : a*b*c ≤ N := Nat.le_of_dvd (by omega) habc
  have setEq : ({a,a*b,N} : Finset ℕ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hmem _ ha.one_lt haN
      · exact hmem _ (ha.one_lt.trans h₁) hab
      · exact hmem _ hN dvd_rfl
    · simpa [ne_of_lt h₁, show a ≠ N by omega, show a*b ≠ N by omega] using hcard
  have candidates (d : ℕ) (hd : 1 < d) (hdv : d ∣ N) : d = a ∨ d = a*b ∨ d = N := by
    have mem := hmem d hd hdv
    rw [← setEq] at mem
    simpa using mem
  have prime_eq (d : ℕ) (hd : d.Prime) (hdv : d ∣ N) : a = d := by
    apply (Nat.prime_dvd_prime_iff_eq ha hd).mp
    rcases candidates d hd.one_lt hdv with rfl | rfl | rfl
    · exact dvd_rfl
    · exact dvd_mul_right _ _
    · exact haN
  have eb := prime_eq b hb ((dvd_mul_left b a).trans hab)
  have ec := prime_eq c hc ((dvd_mul_left c (a*b)).trans habc)
  have last := candidates (a*b*c) ((ha.one_lt.trans h₁).trans h₂) habc
  have final : N = a*b*c := by omega
  exact Or.inr (Or.inr ⟨a, ha, by rw [final, ← eb, ← ec]; ring⟩)

theorem OMA.solution : OMA.R_oeis_a225868_R1.H1 := by
  intro m hm hp
  by_cases small : m < 6
  · interval_cases m <;> first | exact Or.inl (by decide) | exact Or.inr (Or.inl (by decide)) | contradiction
  let S := (m+2).divisors.filter (fun d => 1 < d ∧ 2 ∣ m+d)
  have bound : S.card ≤ 3 := by
    change cnt m 2 ≤ 3
    have hk : 2 ∈ Finset.Icc 2 ((m-2)/2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact (Finset.le_sup (f := cnt m) hk).trans_eq hm
  apply classify (m+2) (by omega) S bound
  intro d hd hdv
  have oddm := (hp.odd_of_ne_two (by omega))
  have oddN : ¬ 2 ∣ m + 2 := by rcases oddm with ⟨w, hw⟩; omega
  have oddD : ¬ 2 ∣ d := fun he => oddN (he.trans hdv)
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, by omega⟩, hd, by omega⟩

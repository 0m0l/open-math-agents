import OMAReductions.R_Erdos1108_erdos_1108_parts_ii_R1

/-! Dividing the factorial sum by 8 leaves a powerful quotient except when its
2-adic valuation is one. In that case dividing once more gives an odd powerful number. -/

-- Reduction Erdos1108.erdos_1108.parts.ii.R1.H2.R1 of step Erdos1108.erdos_1108.parts.ii.R1.H2
-- Credit: @GodGMN

namespace OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H2_R1

def H1 : Prop :=
  Set.Finite {b : ℕ | b.Powerful ∧ ∃ t, (∃ T : Finset ℕ, (∀ n ∈ T, 4 ≤ n) ∧ t = ∑ n ∈ T, n.factorial / 24) ∧ b = 1 + 3*t}

def H2 : Prop :=
  Set.Finite {b : ℕ | b % 2 = 1 ∧ b.Powerful ∧ ∃ t, (∃ T : Finset ℕ, (∀ n ∈ T, 4 ≤ n) ∧ t = ∑ n ∈ T, n.factorial / 24) ∧ 2*b = 1 + 3*t}

private theorem strip {k b : ℕ} (hb : 0 < b) (hp : (2^k * b).Powerful)
    (htwo : 2 ∣ b → 4 ∣ b) : b.Powerful := by
  intro p hmem
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hmem
  by_cases h : p = 2
  · subst p
    exact htwo hd
  · have hm : p ∈ (2^k * b).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_mul_of_dvd_right hd _, by positivity⟩
    exact (Nat.coprime_pow_primes 2 k hprime Nat.prime_two h).dvd_of_dvd_mul_left (hp p hm)

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_ii_R1.H2 := by
  intro h₁ h₂
  refine ((h₁.image (fun b => 8*b)).union (h₂.image (fun b => 16*b))).subset ?_
  rintro a ⟨S, hpos, hone, htwo, hthree, rfl, hp⟩
  let T := (S.erase 2).erase 3
  have hT : ∀ n ∈ T, 4 ≤ n := by
    intro n hn
    obtain ⟨hn3, hn2, hnS⟩ := (show n ≠ 3 ∧ n ≠ 2 ∧ n ∈ S by simpa [T] using hn)
    have := hpos n hnS
    have : n ≠ 1 := fun h => hone (h ▸ hnS)
    omega
  let t := ∑ n ∈ T, n.factorial / 24
  have ht : (∃ T : Finset ℕ, (∀ n ∈ T, 4 ≤ n) ∧ t = ∑ n ∈ T, n.factorial / 24) := ⟨T, hT, rfl⟩
  have he : 24*t = ∑ n ∈ T, n.factorial := by
    rw [show 24*t = ∑ n ∈ T, 24*(n.factorial / 24) by simp [t, Finset.mul_sum]]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.mul_comm, Nat.div_mul_cancel]
    exact Nat.factorial_dvd_factorial (hT n hn)
  have h3 : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, hthree⟩
  have hs := Finset.sum_erase_add _ Nat.factorial htwo
  have hs' := Finset.sum_erase_add _ Nat.factorial h3
  change (∑ n ∈ T, n.factorial) + 6 = _ at hs'
  change _ + 2 = _ at hs
  let b := 1 + 3*t
  have eqn : 8*b = ∑ n ∈ S, n.factorial := by dsimp [b]; omega
  rw [← eqn] at hp
  by_cases h : b % 4 = 2
  · let c := b/2
    have hc : 2*c = b := by dsimp [c]; omega
    have ho : c % 2 = 1 := by dsimp [c]; omega
    have hc' : (2^4*c).Powerful := by convert hp using 1 <;> omega
    exact Or.inr ⟨c, ⟨ho, strip (by omega) hc' (by omega), t, ht, hc⟩, by change 16*c = _; omega⟩
  · exact Or.inl ⟨b, ⟨strip (k := 3) (by dsimp [b]; omega) hp (by omega), t, ht, rfl⟩, eqn⟩

end OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H2_R1

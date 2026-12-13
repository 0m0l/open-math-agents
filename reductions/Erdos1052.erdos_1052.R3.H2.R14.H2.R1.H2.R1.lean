import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1

-- The even-index case of Bang-Zsigmondy. The exceptional shift is 2^3 + 1.
def H1 : Prop :=
  ∀ x k : ℕ, 2 ≤ x → 2 ≤ k → (x ≠ 2 ∨ k ≠ 3) →
    ∃ r : ℕ, r.Prime ∧ r ∣ x ^ k + 1 ∧
      orderOf (x : ZMod r) = 2 * k ∧ 2 * k ∣ r - 1

-- Bound the largest prime on configurations with both primitive divisors present.
-- The witnesses r and s may coincide, and r may be P.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 → 2 ≤ n.factorization P →
    r ∈ n.primeFactors → s ∈ n.primeFactors → s < P →
    orderOf (2 : ZMod r) = 2 * padicValNat 2 n →
    orderOf (P : ZMod s) = 2 * n.factorization P → P ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1.H2 := by
  intro prim bounded
  obtain ⟨B, hB⟩ := bounded
  refine ⟨max 3 B, ?_⟩
  intro n P hn
  dsimp only
  intro hP h5 hmax he hseed ha hdiv _ _ hsmooth _
  by_cases h3 : padicValNat 2 n = 3
  · rw [h3]
    exact le_max_left _ _
  obtain ⟨r, hr, hrd, hro, hrcong⟩ :=
    prim 2 (padicValNat 2 n) (by decide) ha (Or.inr h3)
  obtain ⟨s, hs, hsd, hso, _⟩ :=
    prim P (n.factorization P) (by omega) he (Or.inl (by omega))
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrd.trans hdiv, hn.2.ne'⟩
  obtain ⟨hsmem, hslt⟩ := hsmooth s hs (by simpa [add_comm] using hsd)
  have hpBound := hB n P r s hn hP h5 hmax hseed he hrmem hsmem hslt hro hso
  have hrBound := hmax r hrmem
  have hr2 := hr.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < r - 1) hrcong
  exact le_trans (by omega : padicValNat 2 n ≤ B) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1

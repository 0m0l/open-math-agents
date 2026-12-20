import OMAStatements.S_oeis_a119748

-- Credit: @TheBeems
namespace OMA.R_oeis_a119748_R1

open OMA.S_oeis_a119748

-- The following lemma is due to @Alewawa.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/661d4a038be6d0a7b76bce819897fa9f36ebfab8/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

-- More than half the fourth-root survivors also survive the cube-root cut.
-- D may overcount the former and A may undercount the latter.
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (¬ ∃ s : ℕ, s * s = m) →
    ∃ D A : Finset ℕ, D.card < 2 * A.card ∧
      (∀ v : ℕ, 1 < v → m < v.minFac ^ 4 →
        (∃ b : ℕ, 1 ≤ b ∧ v + b ^ 2 = m) → v ∈ D) ∧
      ∀ v ∈ A, 1 < v ∧ m < v.minFac ^ 3 ∧ ∃ b : ℕ, 1 ≤ b ∧ v + b ^ 2 = m

-- Count each balanced prime pair only once, including a possible diagonal.
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (¬ ∃ s : ℕ, s * s = m) →
    ∃ E : Finset ℕ, ∃ P : Finset (ℕ × ℕ), 2 * P.card ≤ E.card ∧
      (∀ v ∈ E, 1 < v ∧ m < v.minFac ^ 4 ∧ ∃ b : ℕ, 1 ≤ b ∧ v + b ^ 2 = m) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → m < p ^ 3 →
        (∃ b : ℕ, 1 ≤ b ∧ p * q + b ^ 2 = m) → (p, q) ∈ P

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119748.main := by
  intro h1 h2
  obtain ⟨M, hM⟩ := h1
  obtain ⟨N, hN⟩ := h2
  refine (Set.finite_Iio (max M N)).subset ?_
  intro m hm
  rcases hm with ⟨hns, hnr⟩
  change m < max M N
  by_contra hlt
  have hlarge : max M N ≤ m := le_of_not_gt hlt
  obtain ⟨D, A, ha, hd, hs⟩ := hM m ((le_max_left M N).trans hlarge) hns
  obtain ⟨E, P, hp, he, hc⟩ := hN m ((le_max_right M N).trans hlarge) hns
  have hsub : E ⊆ D := by
    intro v hv
    obtain ⟨h, hf, hb⟩ := he v hv
    exact hd v h hf hb
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have him : A ⊆ P.image f := by
    intro v hv
    obtain ⟨h, hf, b, hb, hsum⟩ := hs v hv
    have hcomp : ¬v.Prime := fun hpr => hnr ⟨v, b, 2, hpr, hb, le_rfl, hsum⟩
    have hr : v < v.minFac ^ 3 := lt_of_le_of_lt (by omega : v ≤ m) hf
    obtain ⟨q, hq, hle, hmul⟩ := semiprime_of_rough_composite h hcomp hr
    have hmem : (v.minFac, q) ∈ P :=
      hc v.minFac q (Nat.minFac_prime (by omega)) hq hle hf
        ⟨b, hb, by rw [← hmul, hsum]⟩
    exact Finset.mem_image.mpr ⟨(v.minFac, q), hmem, hmul.symm⟩
  have hED := Finset.card_le_card hsub
  have hAP : A.card ≤ P.card := (Finset.card_le_card him).trans Finset.card_image_le
  omega

end OMA.R_oeis_a119748_R1

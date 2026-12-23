import OMAStatements.S_oeis_a088259

-- Credit: @TheBeems
-- Uses: #1540933
namespace OMA.R_oeis_a088259_R1

open OMA.S_oeis_a088259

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

-- Sift square successors at the cube root of the upper bound.
def H1 : Prop :=
  ∀ B M : ℕ, ∃ m : ℕ, M ≤ m ∧ ∃ A : Finset ℕ,
    B + 2 ^ (3 * m) / (3 * m) < A.card ∧
    ∀ v ∈ A, (∃ x : ℕ, 2 ≤ x ∧ v = x ^ 2 + 1) ∧
      v ≤ (2 ^ (2 * m)) ^ 3 ∧ 2 ^ (2 * m) < v.minFac

-- Bound the number of ordered-by-size prime pairs whose product follows a square.
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ P : Finset (ℕ × ℕ),
    P.card ≤ 2 ^ (3 * m) / (3 * m) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → 2 ^ (2 * m) < p → p ≤ q →
      p * q ≤ (2 ^ (2 * m)) ^ 3 → (∃ x : ℕ, 2 ≤ x ∧ p * q = x ^ 2 + 1) →
      (p, q) ∈ P

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088259.main := by
  intro h1 h2 hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨M, hM⟩ := h2
  obtain ⟨m, hm, A, ha, hs⟩ := h1 (b + 2) M
  obtain ⟨P, hp, hP⟩ := hM m hm
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  have hsub : A ⊆ Finset.range (b + 2) ∪ P.image f := by
    intro v hv
    obtain ⟨⟨x, hx, he⟩, hu, ht⟩ := hs v hv
    apply Finset.mem_union.mpr
    by_cases h : v.Prime
    · left
      have hprime : (x ^ 2 + 1).Prime := by rwa [← he]
      have hit : IsTerm (x ^ 2) :=
        ⟨⟨x, 2, by omega, by decide, rfl⟩, Or.inr hprime⟩
      have hxle : x ^ 2 ≤ b := hb (show x ^ 2 ∈ {n : ℕ | IsTerm n} from hit)
      exact Finset.mem_range.mpr (by omega)
    · right
      have hxpos : 0 < x ^ 2 := pow_pos (by omega) _
      have hv1 : 1 < v := by omega
      have hrough : v < v.minFac ^ 3 := by
        apply lt_of_le_of_lt hu
        exact Nat.pow_lt_pow_left ht (by decide)
      obtain ⟨q, hq, hle, hmul⟩ := semiprime_of_rough_composite hv1 h hrough
      have hmem : (v.minFac, q) ∈ P :=
        hP v.minFac q (Nat.minFac_prime (by omega)) hq ht hle
          (hmul.symm.le.trans hu) ⟨x, hx, hmul.symm.trans he⟩
      exact Finset.mem_image.mpr ⟨(v.minFac, q), hmem, hmul.symm⟩
  have hbound : A.card ≤ b + 2 + P.card := calc
    A.card ≤ (Finset.range (b + 2) ∪ P.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (b + 2)).card + (P.image f).card := Finset.card_union_le _ _
    _ ≤ b + 2 + P.card := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left Finset.card_image_le _
  omega

end OMA.R_oeis_a088259_R1

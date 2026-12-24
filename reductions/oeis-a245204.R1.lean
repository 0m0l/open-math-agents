import OMAStatements.S_oeis_a245204

-- Credit: @TheBeems
-- Inverse squares: desk #1022020, Zhi-Hong Sun, arXiv:1407.0636 Lemma 2.2.
-- The p = 1019 instance is known (OEIS and desk #571411).
namespace OMA.R_oeis_a245204_R1

open OMA.S_oeis_a245204

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    let A := ∑ j ∈ Finset.Icc 1 (p / 4), (-1 : ℚ) ^ j / (j : ℚ) ^ 2
    (p : ℤ) ∣ 2 * A.num → (p : ℤ) ∣ (eulerQuarter (p - 3)).num

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    let A := ∑ j ∈ Finset.Icc 1 (p / 4), (-1 : ℚ) ^ j / (j : ℚ) ^ 2
    let B := fun r : ℕ => (-1 : ℤ) ^ r * ((p - 1).choose r : ℤ) * ((p + r).choose r : ℤ)
    (p : ℤ) ^ 3 ∣ (B (p / 8) - B (p / 4) ^ 2) * (A.den : ℤ) + (p : ℤ) ^ 2 * (2 * A.num)

def H3 : Prop :=
  ∀ M : ℕ, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ M < p ∧
    (let B := fun r : ℕ => (-1 : ℤ) ^ r * ((p - 1).choose r : ℤ) * ((p + r).choose r : ℤ)
     (p : ℤ) ^ 3 ∣ B (p / 8) - B (p / 4) ^ 2)

private theorem extractFactor {p d b a : ℤ} (hp : p ≠ 0)
    (h : p ^ 3 ∣ d * b + p ^ 2 * a) (hd : p ^ 3 ∣ d) : p ∣ a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hd
  refine ⟨u - v * b, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  calc
    p ^ 2 * a = p ^ 3 * u - d * b := by rw [← hu]; ring
    _ = p ^ 2 * (p * (u - v * b)) := by rw [hv]; ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a245204.main := by
  intro h1 h2 h3 hfin
  obtain ⟨M, hm⟩ := hfin.bddAbove
  obtain ⟨p, hp, hs, hbig, hd⟩ := h3 M
  have hn : (p : ℤ) ≠ 0 := by omega
  have he : (p : ℤ) ∣ (eulerQuarter (p - 3)).num :=
    h1 p hp hs (extractFactor hn (h2 p hp hs) hd)
  exact (not_le_of_gt hbig) (hm (show p ∈ {r : ℕ | r.Prime ∧ r ≠ 2 ∧
    (r : ℤ) ∣ (eulerQuarter (r - 3)).num} from ⟨hp, by omega, he⟩))

end OMA.R_oeis_a245204_R1

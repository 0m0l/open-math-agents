import OMAReductions.R_oeis_a394258_R1

namespace OMA.R_oeis_a394258_R1_H1_R3
open OMA.S_oeis_a394258
/-- In a window of length thirty, at most two prime-complete numbers above
216 can be multiples of six. -/
def H1 : Prop := ∀ q : ℕ, 216 ≤ q → ({m : ℕ | q < m ∧ m ≤ q+30 ∧ PrimeComplete m ∧ 6 ∣ m} : Set ℕ).ncard ≤ 2

/-- Every fiber with preceding value below 216 has cardinality at most two. -/
def H2 : Prop := ∀ q : ℕ, q < 216 → (fiber q).ncard ≤ 2

/-- A remaining triple must involve a power of two or come from a prime gap
wider than thirty. The small initial range is checked in the reduction. -/
def H3 : Prop := ∀ q : ℕ, 216 ≤ q → q.Prime →
  ((∃ k : ℕ, 2^k ∈ fiber q) ∨ (∀ r : ℕ, q < r → r ≤ q+30 → ¬ r.Prime)) →
  (fiber q).ncard ≤ 2

-- The elementary fiber bounds and power-of-two alternative follow
-- @xstreck1, lefttosolve2/open-math-agents PR 222068.
theorem fiber_bounds {q m r : ℕ} (hm : m ∈ fiber q) (hr : r.Prime) (hqr : q < r) :
    q < m ∧ m ≤ r := by
  obtain ⟨hm2, _, hprev⟩ := hm
  let S : Set ℕ := {p | p.Prime ∧ p < m}
  have eq : sSup S = q := hprev
  have bounded : BddAbove S := ⟨m, fun p hp => hp.2.le⟩
  have nonempty : S.Nonempty := ⟨2, Nat.prime_two,hm2⟩
  have lower : q ≤ m - 1 := eq ▸ csSup_le nonempty (fun p hp => by
    have := hp.2
    omega)
  refine ⟨by omega, ?_⟩
  by_contra! h
  have hh : r ≤ sSup S := le_csSup bounded (show r ∈ S from ⟨hr,h⟩)
  omega


theorem power_two_or_six {m : ℕ} (hm : PrimeComplete m) :
    (∃ k : ℕ, m = 2 ^ k) ∨ 6 ∣ m := by
  obtain ⟨hm1, hc⟩ := hm
  have h2 := hc m.minFac 2 (Nat.minFac_prime (by omega)) Nat.prime_two
    (Nat.minFac_prime (by omega : m ≠ 1)).two_le (Nat.minFac_dvd m)
  by_cases h3 : 3 ∣ m
  · exact Or.inr ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3)
  left
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp hd
  have := hp.two_le
  by_contra hne
  exact h3 (hc p 3 hp Nat.prime_three (by omega) hd)


theorem main : H1 → H2 → H3 → OMA.R_oeis_a394258_R1.H1 := by
  intro window initial remaining q hq
  by_cases small : q < 216
  · exact initial q small
  have large : 216 ≤ q := by omega
  by_cases hp : ∃ k : ℕ, 2^k ∈ fiber q
  · exact remaining q large hq (Or.inl hp)
  by_cases gap : ∀ r : ℕ, q < r → r ≤ q+30 → ¬ r.Prime
  · exact remaining q large hq (Or.inr gap)
  push_neg at gap
  obtain ⟨r, qr, rwid, hr⟩ := gap
  have sub : fiber q ⊆ ({m : ℕ | q < m ∧ m ≤ q+30 ∧ PrimeComplete m ∧ 6 ∣ m} : Set ℕ) := by
    intro m hm
    obtain ⟨lo,hi⟩ := fiber_bounds hm hr qr
    rcases power_two_or_six hm.2.1 with ⟨k,hk⟩|h6
    · exact False.elim (hp ⟨k,hk ▸ hm⟩)
    · exact ⟨lo,hi.trans rwid,hm.2.1,h6⟩
  have fin : ({m : ℕ | q < m ∧ m ≤ q+30 ∧ PrimeComplete m ∧ 6 ∣ m} : Set ℕ).Finite := (Set.finite_Iic (q+30)).subset fun _ h => h.2.1
  exact (Set.ncard_le_ncard sub fin).trans (window q large)
end OMA.R_oeis_a394258_R1_H1_R3

import OMAReductions.R_oeis_a087243_R2

/-!
An exact Buchstab subtraction for shifted primes. Start with the eighth-root
lower sieve and count the losses to the cube-root cutoff by their least
prime factor. The two analytic estimates use the parent normalization.
-/

-- Credit: @pRizz

namespace OMA.R_oeis_a087243_R2_H1_R1

open Filter Finset

private theorem rough_iff_minFac {m Y k : ℕ} (hm : 2 ≤ m) :
    (∀ q : ℕ, q.Prime → q ∣ m → Y < q ^ k) ↔ Y < m.minFac ^ k := by
  constructor
  · intro h
    exact h m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  · intro h q hq hdiv
    exact h.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hq.two_le hdiv) _)

/-- The sieve losses are exactly the fibers of the least prime factor in the
band between the two cutoffs. Both endpoints have their original strictness. -/
theorem buchstab_count (h X : ℕ) :
    let input := (range X).filter Nat.Prime
    let factor (p : ℕ) := (p + h).minFac
    let band := (range (X + h + 1)).filter fun q => q.Prime ∧ q ^ 3 ≤ X + h ∧ X + h < q ^ 8
    (input.filter (fun p => X + h < factor p ^ 8)).card =
      (input.filter (fun p => X + h < factor p ^ 3)).card +
        ∑ q ∈ band, (input.filter (fun p => factor p = q)).card := by
  dsimp only
  let input := (range X).filter Nat.Prime
  let factor (p : ℕ) := (p + h).minFac
  let band := (range (X + h + 1)).filter fun q => q.Prime ∧ q ^ 3 ≤ X + h ∧ X + h < q ^ 8
  let survivors := input.filter (fun p => X + h < factor p ^ 8)
  have hf {p : ℕ} (hp : p ∈ input) : (factor p).Prime ∧ factor p ≤ X + h := by
    obtain ⟨hpx, hprime⟩ := mem_filter.mp hp
    have hp2 : 2 ≤ p + h := hprime.two_le.trans (Nat.le_add_right p h)
    refine ⟨Nat.minFac_prime (by omega), ?_⟩
    exact (Nat.minFac_le (by omega : 0 < p + h)).trans
      (by have := mem_range.mp hpx; omega)
  have highs : survivors.filter (fun p => X + h < factor p ^ 3) =
      input.filter (fun p => X + h < factor p ^ 3) := by
    ext p
    simp only [survivors, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, h3⟩
      exact ⟨hp, h3⟩
    · rintro ⟨hp, h3⟩
      have hle : factor p ^ 3 ≤ factor p ^ 8 :=
        Nat.pow_le_pow_right ((hf hp).1.pos) (by decide)
      exact ⟨⟨hp, h3.trans_le hle⟩, h3⟩
  have lows : survivors.filter (fun p => ¬ X + h < factor p ^ 3) =
      input.filter (fun p => factor p ∈ band) := by
    ext p
    simp only [survivors, band, mem_filter, mem_range, not_lt]
    constructor
    · rintro ⟨⟨hp, h8⟩, h3⟩
      obtain ⟨hprime, hbound⟩ := hf hp
      exact ⟨hp, by omega, hprime, h3, h8⟩
    · rintro ⟨hp, _, _, h3, h8⟩
      exact ⟨⟨hp, h8⟩, h3⟩
  have hpart := card_filter_add_card_filter_not (s := survivors)
    (p := fun p => X + h < factor p ^ 3)
  rw [highs, lows, ← sum_card_fiberwise_eq_card_filter input band factor] at hpart
  exact hpart.symm

/-- A classical lower-sieve estimate at the eighth-root cutoff. At level
one half the limiting linear-sieve coefficient in this normalization is
(8 C_2 log 3), which is strictly larger than (23/4). -/
def H1 : Prop := by
  classical
  exact ∀ h : ℕ, 0 < h → Even h →
    let w : ℝ := ∏ q ∈ (range (h + 1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)
    ∀ᶠ X : ℕ in atTop,
      let A := (range X).filter fun p => p.Prime ∧ X + h < (p + h).minFac ^ 8
      (23 / 4 : ℝ) * (w * (X : ℝ) / (Real.log X) ^ 2) ≤ A.card

/-- An upper estimate for the survivors lost between the cutoffs. -/
def H2 : Prop := by
  classical
  exact ∀ h : ℕ, 0 < h → Even h →
    let w : ℝ := ∏ q ∈ (range (h + 1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)
    ∀ᶠ X : ℕ in atTop,
      let B := ∑ q ∈ (range (X + h + 1)).filter
        (fun q => q.Prime ∧ q ^ 3 ≤ X + h ∧ X + h < q ^ 8),
        ((range X).filter fun p => p.Prime ∧ (p + h).minFac = q).card
      (B : ℝ) ≤ (17 / 4 : ℝ) * (w * (X : ℝ) / (Real.log X) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a087243_R2.H1 := by
  classical
  intro hlower hloss h hh he
  filter_upwards [hlower h hh he, hloss h hh he] with X hlo hup
  let input := (range X).filter Nat.Prime
  let factor (p : ℕ) := (p + h).minFac
  let band := (range (X + h + 1)).filter fun q => q.Prime ∧ q ^ 3 ≤ X + h ∧ X + h < q ^ 8
  let A₈ := input.filter (fun p => X + h < factor p ^ 8)
  let A₃ := input.filter (fun p => X + h < factor p ^ 3)
  let B := ∑ q ∈ band, (input.filter (fun p => factor p = q)).card
  let w : ℝ := ∏ q ∈ (range (h + 1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
    ((q : ℝ) - 1) / ((q : ℝ) - 2)
  let scale := w * (X : ℝ) / (Real.log X) ^ 2
  have h8 : (23 / 4 : ℝ) * scale ≤ (A₈.card : ℝ) := by
    simpa only [scale, w, A₈, input, factor, filter_filter] using hlo
  have hband : (B : ℝ) ≤ (17 / 4 : ℝ) * scale := by
    simpa only [scale, w, B, band, input, factor, filter_filter] using hup
  have hcount : A₈.card = A₃.card + B := buchstab_count h X
  have hcountReal : (A₈.card : ℝ) = (A₃.card : ℝ) + (B : ℝ) := by exact_mod_cast hcount
  have h₃ : (3 / 2 : ℝ) * scale ≤ (A₃.card : ℝ) := by linarith
  have hA : (range X).filter
      (fun p => p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ p + h → X + h < q ^ 3) = A₃ := by
    ext p
    simp only [A₃, input, factor, mem_filter]
    constructor
    · rintro ⟨hp, hprime, hrough⟩
      exact ⟨⟨hp, hprime⟩, (rough_iff_minFac (hprime.two_le.trans (Nat.le_add_right p h))).mp hrough⟩
    · rintro ⟨⟨hp, hprime⟩, hmin⟩
      exact ⟨hp, hprime, (rough_iff_minFac (hprime.two_le.trans (Nat.le_add_right p h))).mpr hmin⟩
  simpa only [scale, w, hA] using h₃

end OMA.R_oeis_a087243_R2_H1_R1

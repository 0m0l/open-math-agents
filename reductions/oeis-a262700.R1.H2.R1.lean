import OMAReductions.R_oeis_a262700_R1
import Mathlib.Data.Nat.Factorization.Root

/-!
# Fourth-power products of prime counts at fourth powers

For a positive count v, a fourth power has this count exactly when the two
successive prime endpoints give different integer fourth roots after subtracting one.
The diagonal asks for this test at square indices. Away from the diagonal an
odd valuation forces a valuation congruent to three modulo four in one factor.
For each root z only the complementary divisor pairs of z^4 need to be tested.
-/

namespace OMA.R_oeis_a262700_R1_H2_R1

/-- No gap indexed by a square contains a fourth power. -/
def H1 : Prop := ∀ m : ℕ,
    (Nat.nth Nat.Prime (m^2-1)-1).sqrt.sqrt = (Nat.nth Nat.Prime (m^2)-1).sqrt.sqrt

/-- For each admissible divisor pair, at least one prime gap contains no fourth power. -/
def H2 : Prop := ∀ z u : ℕ, 0 < z → u ∈ (z^4).divisors →
    (∃ p : ℕ, p.Prime ∧ u.factorization p % 4 = 3) →
    let v := z^4/u
    (Nat.nth Nat.Prime (u-1)-1).sqrt.sqrt = (Nat.nth Nat.Prime u-1).sqrt.sqrt ∨
    (Nat.nth Nat.Prime (v-1)-1).sqrt.sqrt = (Nat.nth Nat.Prime v-1).sqrt.sqrt

private theorem le_fourth_root (x n : ℕ) : x ≤ n.sqrt.sqrt ↔ x ^ 4 ≤ n := by
  rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]

private theorem count_eq_iff_between (y v : ℕ) (hv : 0 < v) :
    (y ^ 4).primeCounting = v ↔ Nat.nth Nat.Prime (v - 1) ≤ y ^ 4 ∧ y ^ 4 < Nat.nth Nat.Prime v := by
  change Nat.count Nat.Prime (y ^ 4 + 1) = v ↔ _
  have hl : v - 1 < Nat.count Nat.Prime (y ^ 4 + 1) ↔ Nat.nth Nat.Prime (v - 1) < y ^ 4 + 1 :=
    Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime
  have hu : Nat.count Nat.Prime (y ^ 4 + 1) ≤ v ↔ y ^ 4 + 1 ≤ Nat.nth Nat.Prime v :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  omega

/-- The prime-gap predicate detects exactly the positive counts attained at fourth powers. -/
theorem fourth_root_gap_iff {v : ℕ} (hv : 0 < v) :
    (Nat.nth Nat.Prime (v-1)-1).sqrt.sqrt < (Nat.nth Nat.Prime v-1).sqrt.sqrt ↔ ∃ y : ℕ, 2 ≤ y ∧ (y ^ 4).primeCounting = v := by
  let a := Nat.nth Nat.Prime (v - 1)
  let b := Nat.nth Nat.Prime v
  have ha : 2 ≤ a := (Nat.prime_nth_prime _).two_le
  have hb : 2 ≤ b := (Nat.prime_nth_prime _).two_le
  change (a - 1).sqrt.sqrt < (b - 1).sqrt.sqrt ↔ _
  constructor
  · intro h
    let y := (a - 1).sqrt.sqrt + 1
    have hlow : ¬ y ≤ (a - 1).sqrt.sqrt := Nat.not_succ_le_self _
    have hupp : y ≤ (b - 1).sqrt.sqrt := h
    rw [le_fourth_root] at hlow hupp
    have hone : 1 ≤ (a - 1).sqrt.sqrt :=
      (le_fourth_root 1 _).mpr (by simpa using (show 1 ≤ a - 1 by omega))
    exact ⟨y, Nat.succ_le_succ hone, (count_eq_iff_between y v hv).mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨y, _, hy⟩
    obtain ⟨hl, hu⟩ : a ≤ y ^ 4 ∧ y ^ 4 < b := (count_eq_iff_between y v hv).mp hy
    have hlow : ¬ y ≤ (a - 1).sqrt.sqrt := by rw [le_fourth_root]; omega
    have hupp : y ≤ (b - 1).sqrt.sqrt := (le_fourth_root _ _).mpr (by omega)
    omega

lemma eq_power_of_factorization {m d : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → d ∣ m.factorization p) : ∃ z : ℕ, m = z ^ d := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / d), ?_⟩
  rw [← Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]

private lemma gaps_incompatible {z a b : ℕ} (pairs : H2) (hz : 0 < z) (ha : 0 < a)
    (hprod : a*b = z^4) (hval : ∃ p : ℕ, p.Prime ∧ a.factorization p % 4 = 3)
    (first : (Nat.nth Nat.Prime (a-1)-1).sqrt.sqrt < (Nat.nth Nat.Prime a-1).sqrt.sqrt)
    (second : (Nat.nth Nat.Prime (b-1)-1).sqrt.sqrt < (Nat.nth Nat.Prime b-1).sqrt.sqrt) :
    False := by
  have hd : a ∈ (z^4).divisors :=
    Nat.mem_divisors.mpr ⟨⟨b,hprod.symm⟩,pow_ne_zero 4 hz.ne'⟩
  have hquot : z^4/a = b := by rw [← hprod, Nat.mul_div_cancel_left _ ha]
  rcases pairs z a hz hd hval with h | h
  · exact first.ne h
  · change (Nat.nth Nat.Prime (z^4/a-1)-1).sqrt.sqrt = (Nat.nth Nat.Prime (z^4/a)-1).sqrt.sqrt at h
    rw [hquot] at h
    exact second.ne h

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1.H2 := by
  intro squares pairs x y hx hy
  let u := (x ^ 4).primeCounting
  let v := (y ^ 4).primeCounting
  have count_pos (a : ℕ) (ha : 2 ≤ a) : 0 < (a ^ 4).primeCounting := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (not_lt_of_ge (Nat.primeCounting_eq_zero_iff.mp h))
      (one_lt_pow₀ (by omega : 1 < a) (by decide))
  have hu : 0 < u := count_pos x hx
  have hv : 0 < v := count_pos y hy
  by_contra h
  have hsum (p : ℕ) (hp : p.Prime) : 4 ∣ u.factorization p + v.factorization p := by
    by_contra hbad
    exact h ⟨p, hp, hbad⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, u * v = z ^ 4 := by
    apply eq_power_of_factorization (Nat.mul_ne_zero hu.ne' hv.ne')
    intro p hp
    simpa [Nat.factorization_mul hu.ne' hv.ne'] using hsum p hp
  have first := (fourth_root_gap_iff hu).mpr ⟨x,hx,rfl⟩
  have second := (fourth_root_gap_iff hv).mpr ⟨y,hy,rfl⟩
  have hzpos : 0 < z := by
    by_contra! hh
    rw [show z=0 by omega] at hz
    exact (Nat.mul_ne_zero hu.ne' hv.ne') hz
  obtain ⟨p, hp, hodd⟩ : ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ u.factorization p := by
    by_contra! hall
    obtain ⟨w, hw⟩ := eq_power_of_factorization hu.ne' hall
    exact first.ne (by rw [hw]; exact squares w)
  have hadd := hsum p hp
  by_cases hx3 : u.factorization p % 4 = 3
  · exact gaps_incompatible pairs hzpos hu hz ⟨p,hp,hx3⟩ first second
  · have hy3 : v.factorization p % 4 = 3 := by omega
    exact gaps_incompatible pairs hzpos hv ((Nat.mul_comm v u).trans hz)
      ⟨p,hp,hy3⟩ second first

end OMA.R_oeis_a262700_R1_H2_R1

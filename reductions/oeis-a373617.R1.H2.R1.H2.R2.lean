import OMAReductions.R_oeis_a373617_R1_H2_R1

/-!
A square divisor of the discriminant gives a short CRT root. Start at the least
dyadic seed whose divisor sum plus one can absorb the square divisor's root,
then scale to the largest allowable window. The modular argument in shortIndex
is from para1lel's reduction #190417 (desk note #1191719).
-/

namespace OMA.R_oeis_a373617_R1_H2_R1_H2_R2

open OMA.S_oeis_a373617 PracticalTetradecagonal

private theorem shortIndex {d n : ℕ} (hd : 5 ≤ d) (hc : d.Coprime 6)
    (hdisc : d ^ 2 ∣ 24 * n + 25) (a : ℕ) :
    ∃ k < d * 2 ^ a, polygonal k ≡ n [MOD d ^ 2 * 2 ^ a] := by
  have hd0 : d ≠ 0 := by omega
  let : NeZero d := ⟨hd0⟩
  have hc2 : d.Coprime 2 := hc.of_dvd_right (by decide)
  have hc12 : d.Coprime 12 := hc.mul_right hc2
  have hc24 : d.Coprime 24 := hc.mul_right (hc2.pow_right 2)
  have hcop : d.Coprime (2 ^ a) := hc2.pow_right a
  obtain ⟨u, _, hu⟩ : ∃ u < 2 ^ a, polygonal u ≡ n [MOD 2 ^ a] := by
    simpa using index_surjective a 0 n
  let z : ZMod d := (12 : ZMod d)⁻¹ * 5
  have hz : 12 * (z.val : ZMod d) = 5 := by
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    rw [← mul_assoc, show (12 : ZMod d) * 12⁻¹ = 1 from
      ZMod.coe_mul_inv_eq_one 12 hc12.symm, one_mul]
  let k := Nat.chineseRemainder hcop z.val u
  refine ⟨k.val, Nat.chineseRemainder_lt_mul hcop z.val u hd0 (by positivity), ?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left 2)).mp
  constructor
  · have hk : 12 * (k.val : ZMod d) = 5 := by
      rw [(ZMod.natCast_eq_natCast_iff ..).mpr k.property.1]
      exact hz
    have hdiv : (d : ℤ) ∣ 12 * (k.val : ℤ) - 5 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
        sub_eq_zero.mpr hk
    have hsq : (12 * (k.val : ZMod (d ^ 2)) - 5) ^ 2 = 0 := by
      have hdivSq : ((d ^ 2 : ℕ) : ℤ) ∣ (12 * (k.val : ℤ) - 5) ^ 2 := by
        simpa only [Nat.cast_pow] using pow_dvd_pow_of_dvd hdiv 2
      simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hdivSq
    have hpoly : 24 * (polygonal k.val : ZMod (d ^ 2)) + 25 = 0 := by
      rw [cast_index, ← hsq]
      ring
    have hn : 24 * (n : ZMod (d ^ 2)) + 25 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff ..).mpr hdisc
    have hunit : IsUnit (24 : ZMod (d ^ 2)) :=
      (ZMod.isUnit_iff_coprime ..).mpr (hc24.pow_left 2).symm
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    exact hunit.mul_left_cancel (add_right_cancel (hpoly.trans hn.symm))
  · refine (Nat.ModEq.trans ?_ hu)
    have hk := (ZMod.natCast_eq_natCast_iff ..).mpr k.property.2
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index, cast_index, hk]

private theorem dyadicRange (A n : ℕ) (positive : 0 < A) (large : A ≤ n) :
    ∃ h : ℕ, A * 4 ^ h ≤ n ∧ n < (4 * A) * 4 ^ h := by
  let h := Nat.log 4 (n / A)
  have q : 0 < n / A := Nat.div_pos large positive
  have lower := Nat.pow_log_le_self 4 q.ne'
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / A)
  refine ⟨h, ?_, ?_⟩
  · simpa [h, Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp lower
  · have bound := (Nat.div_lt_iff_lt_mul positive).mp upper
    change n < 4 ^ (h + 1) * A at bound
    rw [pow_succ] at bound
    convert bound using 1 <;> ring

private theorem scale {d n : ℕ} (hd : 5 ≤ d) (enough : 6 * (d * 2 ^ Nat.log 2 d) ^ 2 ≤ n) :
    ∃ a : ℕ, d ≤ 2 * 2 ^ a ∧ 6 * (d * 2 ^ a) ^ 2 ≤ n ∧ n ≤ (d ^ 2 * 2 ^ a) ^ 2 := by
  let c := Nat.log 2 d
  let A := 6 * (d * 2 ^ c) ^ 2
  have dpos : 0 < d := by omega
  have Apos : 0 < A := by dsimp [A]; positivity
  obtain ⟨h, lower, upper⟩ := dyadicRange A n Apos enough
  have base : d ≤ 2 * 2 ^ c := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    change d < 2 ^ (c + 1) at hlog
    rw [pow_succ, Nat.mul_comm (2 ^ c) 2] at hlog
    exact hlog.le
  have inc : (2 : ℕ) ^ c ≤ 2 ^ (c + h) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have powSquare : ((2 : ℕ) ^ h) ^ 2 = 4 ^ h := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul] <;> rfl
  have lowerEq : 6 * (d * 2 ^ (c + h)) ^ 2 = A * 4 ^ h := by
    dsimp [A]
    rw [pow_add, ← powSquare]
    ring
  have upperEq : 24 * (d * 2 ^ (c + h)) ^ 2 = (4 * A) * 4 ^ h := by
    dsimp [A]
    rw [pow_add, ← powSquare]
    ring
  refine ⟨c + h, base.trans (Nat.mul_le_mul_left 2 inc), by rwa [lowerEq], ?_⟩
  have dSquare : 24 ≤ d ^ 2 := by
    have bound : 5 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
    omega
  calc
    n ≤ 24 * (d * 2 ^ (c + h)) ^ 2 := by rw [upperEq]; exact upper.le
    _ ≤ d ^ 2 * (d * 2 ^ (c + h)) ^ 2 := Nat.mul_le_mul_right _ dSquare
    _ = (d ^ 2 * 2 ^ (c + h)) ^ 2 := by ring

private theorem sigmaTwo (a : ℕ) :
    (∑ u ∈ ((2 : ℕ) ^ a).divisors, u) + 1 = 2 * 2 ^ a := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ 2 a]
    omega

private theorem self_le_sigma {m : ℕ} (hm : 0 < m) : m ≤ ∑ u ∈ m.divisors, u :=
  Finset.single_le_sum (f := fun u : ℕ => u) (fun u _ => Nat.zero_le u)
    (Nat.mem_divisors_self m hm.ne')

private theorem practicalSeed {d a : ℕ} (hd : 0 < d) (size : d ≤ 2 * 2 ^ a) :
    IsPractical (d ^ 2 * 2 ^ a) := by
  have first := practical_mul (practical_two_pow a) hd (by simpa only [sigmaTwo] using size)
  have hle : d ≤ (2 ^ a) * d :=
    Nat.le_mul_of_pos_left d (show 0 < (2 : ℕ) ^ a by positivity)
  have hs := self_le_sigma first.1
  have second := practical_mul first hd (by omega)
  convert second using 1 <;> ring

/-- A short CRT root and a practical seed cover the full dyadic window. -/
theorem squareDivisor {d n : ℕ} (hd : 5 ≤ d) (hc : d.Coprime 6)
    (enough : 6 * (d * 2 ^ Nat.log 2 d) ^ 2 ≤ n) (hdisc : d ^ 2 ∣ 24 * n + 25) :
    IsRepresentable n := by
  obtain ⟨a, size, lower, upper⟩ := scale hd enough
  obtain ⟨k, short, congruence⟩ := shortIndex hd hc hdisc a
  let m := d ^ 2 * 2 ^ a
  have practical : IsPractical m := practicalSeed (by omega : 0 < d) size
  have below : polygonal k < n := by
    rw [index_formula]
    have squares := Nat.pow_lt_pow_left short (by decide : 2 ≠ 0)
    have product := Nat.mul_le_mul_left k (Nat.sub_le (6 * k) 5)
    nlinarith only [squares, product, lower]
  obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' below.le).mp congruence
  change n - polygonal k = m * y at hy
  have equality : m * y + polygonal k = n := by omega
  have positive : 0 < y := by
    cases y with
    | zero => exact (below.ne (by simpa using equality)).elim
    | succ y => exact Nat.succ_pos _
  change n ≤ m ^ 2 at upper
  rw [pow_two] at upper
  have yBound : y ≤ m :=
    Nat.le_of_mul_le_mul_left (by omega : m * y ≤ m * m) practical.1
  have sumBound := self_le_sigma practical.1
  exact ⟨m * y, k, practical_mul practical positive (by omega), equality⟩

theorem squareThreshold_le {d : ℕ} (positive : 0 < d) :
    6 * (d * 2 ^ Nat.log 2 d) ^ 2 ≤ 6 * d ^ 4 := by
  have power : (2 : ℕ) ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 positive.ne'
  have scaled := Nat.mul_le_mul_left d power
  calc
    6 * (d * 2 ^ Nat.log 2 d) ^ 2 ≤ 6 * (d * d) ^ 2 :=
      Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left scaled 2)
    _ = 6 * d ^ 4 := by ring

/-- Squarefree discriminants are unchanged by the ramified-root construction. -/
def H1 : Prop := ∀ n : ℕ, 10 ^ 8 < n → (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3) →
  Squarefree (24 * n + 25) → IsRepresentable n

/-- A remaining squareful discriminant has no square divisor in the larger window. -/
def H2 : Prop := ∀ n : ℕ, 10 ^ 8 < n → (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3) →
  ¬ Squarefree (24 * n + 25) →
  (∀ d : ℕ, 5 ≤ d → d.Coprime 6 → d ^ 2 ∣ 24 * n + 25 → n < 6 * (d * 2 ^ Nat.log 2 d) ^ 2) →
  IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373617_R1_H2_R1.H2 := by
  intro free residual n large modFive
  by_cases squarefree : Squarefree (24 * n + 25)
  · exact free n large modFive squarefree
  by_cases covered : ∃ d : ℕ, 5 ≤ d ∧ d.Coprime 6 ∧ 6 * (d * 2 ^ Nat.log 2 d) ^ 2 ≤ n ∧
      d ^ 2 ∣ 24 * n + 25
  · obtain ⟨d, hd, cop, enough, divides⟩ := covered
    exact squareDivisor hd cop enough divides
  · exact residual n large modFive squarefree (fun d hd cop divides =>
      Nat.lt_of_not_ge (fun enough => covered ⟨d, hd, cop, enough, divides⟩))

end OMA.R_oeis_a373617_R1_H2_R1_H2_R2

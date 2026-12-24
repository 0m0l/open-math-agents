import OMAStatements.S_mo_501508

open OMA.S_mo_501508

namespace OMA.P_mo_501508

def lift : ℕ → ℤ
  | 0 => 2
  | n + 1 => lift n + (lift n ^ 2 + 1)

lemma lift_dvd (n : ℕ) :
    ((5 : ℤ) ^ (n + 1) ∣ lift n ^ 2 + 1) ∧ (5 : ℤ) ∣ lift n - 2 := by
  induction n with
  | zero =>
    exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  | succ n ih =>
    obtain ⟨⟨k, hk⟩, ⟨t, ht⟩⟩ := ih
    have hu : lift n = 2 + 5 * t := by linarith
    have hf : lift n ^ 2 + 2 * lift n + 2 = 5 * (2 + 6 * t + 5 * t ^ 2) := by
      rw [hu]
      ring
    constructor
    · refine ⟨k * (2 + 6 * t + 5 * t ^ 2), ?_⟩
      calc
        lift (n + 1) ^ 2 + 1 =
            (lift n ^ 2 + 1) * (lift n ^ 2 + 2 * lift n + 2) := by
          rw [lift]
          ring
        _ = 5 ^ (n + 1 + 1) * (k * (2 + 6 * t + 5 * t ^ 2)) := by
          rw [hk, hf, pow_succ]
          ring
    · refine ⟨t + 5 ^ n * k, ?_⟩
      change lift n + (lift n ^ 2 + 1) - 2 = _
      rw [hk, pow_succ, hu]
      ring

end OMA.P_mo_501508

open OMA.P_mo_501508

theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  refine ⟨?_, ?_, lift, rfl, ?_⟩
  · rintro ⟨x, y, z⟩ h
    change x ^ 2 + y ^ 2 + z ^ 2 = 0 at h
    have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    rw [sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz]
    rfl
  · refine ⟨(1, 0, 1), ?_, by norm_num [minus]⟩
    intro h
    have h1 : (1 : ℚ) = 0 := congrArg Prod.fst h
    exact one_ne_zero h1
  · intro n
    have hd := (lift_dvd n).1
    constructor
    · convert hd using 1
      change lift n + (lift n ^ 2 + 1) - lift n = _
      ring
    · intro A _ hA
      obtain ⟨k, hk⟩ := hd
      have hcast : (lift n : A) ^ 2 + 1 = 0 := by
        have h := congrArg (fun b : ℤ => (b : A)) hk
        simpa only [Int.cast_add, Int.cast_pow, Int.cast_one, Int.cast_mul,
          Int.cast_ofNat, hA, zero_mul] using h
      let a : A := (lift n : A)
      have ha : a ^ 2 = -1 := eq_neg_of_add_eq_zero_left hcast
      intro b p
      rcases p with ⟨x, y, z⟩
      change (x, y, -a * (a * z)) = (x, y, z) ∧
        (x, y, a * (-a * z)) = (x, y, z) ∧
        x ^ 2 + y ^ 2 - (a * z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
        x ^ 2 + y ^ 2 + (-a * z) ^ 2 = x ^ 2 + y ^ 2 - z ^ 2
      have hm : a * a = -1 := by simpa only [pow_two] using ha
      simp [neg_mul, ← mul_assoc, hm, mul_pow, ha, sub_eq_add_neg]

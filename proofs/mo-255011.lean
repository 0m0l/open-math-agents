import OMAStatements.S_mo_255011
import Mathlib

private lemma sum_sq_ne_mod8_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have hsq : ∀ u : ℤ, u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := fun u ↦ by
    have hr : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
        u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;>
      (rw [show u ^ 2 % 8 = ((u % 8) * (u % 8)) % 8 by rw [sq, Int.mul_emod], h]; norm_num)
  have hx := hsq x; have hy := hsq y; have hz := hsq z
  omega

private lemma sum_sq_ne_four_pow_seven : ∀ (a b : ℕ) (x y z : ℤ),
    x ^ 2 + y ^ 2 + z ^ 2 ≠ (4 : ℤ) ^ a * (8 * (b : ℤ) + 7) := by
  intro a
  induction a with
  | zero =>
    intro b x y z h
    have := sum_sq_ne_mod8_seven x y z
    omega
  | succ k ih =>
    intro b x y z h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      have : (4 : ℤ) ^ (k + 1) * (8 * (b : ℤ) + 7) =
          4 * ((4 : ℤ) ^ k * (8 * (b : ℤ) + 7)) := by ring
      omega
    have heven : ∀ u : ℤ, u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := fun u ↦ by
      rcases Int.even_or_odd u with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · left; rw [show (t + t) ^ 2 = 4 * t ^ 2 by ring]; omega
      · right; rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega
    have hx4 := heven x; have hy4 := heven y; have hz4 := heven z
    have hx2 : 2 ∣ x := by
      rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t, by ring⟩
      · have : (2 * t + 1) ^ 2 % 4 = 1 := by rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega
        omega
    have hy2 : 2 ∣ y := by
      rcases Int.even_or_odd y with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t, by ring⟩
      · have : (2 * t + 1) ^ 2 % 4 = 1 := by rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega
        omega
    have hz2 : 2 ∣ z := by
      rcases Int.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t, by ring⟩
      · have : (2 * t + 1) ^ 2 % 4 = 1 := by rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega
        omega
    obtain ⟨x', rfl⟩ := hx2; obtain ⟨y', rfl⟩ := hy2; obtain ⟨z', rfl⟩ := hz2
    exact ih b x' y' z' (by
      have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * ((4 : ℤ) ^ k * (8 * (b : ℤ) + 7)) := by
        have h1 : (2 * x') ^ 2 + (2 * y') ^ 2 + (2 * z') ^ 2 = 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by ring
        rw [h1] at h
        have h2 : (4 : ℤ) ^ (k + 1) = 4 * (4 : ℤ) ^ k := by ring
        rw [h2] at h
        linarith
      linarith)

private lemma r3_card_eq (n : ℤ) (S : Finset (ℤ × ℤ × ℤ))
    (hS : ∀ v : ℤ × ℤ × ℤ, v ∈ S ↔ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n) :
    Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n} = S.card := by
  let e : {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ)} ≃ S :=
    { toFun := fun v ↦ ⟨v.1, (hS v.1).mpr v.2⟩
      invFun := fun s ↦ ⟨s.1, (hS s.1).mp s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem OMA.solution : type_of% @OMA.S_mo_255011.main := by
  refine ⟨?_, ?_, fun a b x y z ↦ ⟨sum_sq_ne_mod8_seven x y z, sum_sq_ne_four_pow_seven a b x y z⟩, ?_⟩
  · intro α
    have hc : (0 : ℝ) < Real.pi / 2 := by positivity
    have h0 := isLittleO_rpow_exp_pos_mul_atTop α hc
    exact h0.tendsto_div_nhds_zero.congr fun t ↦ by
      rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r3_card_eq 0 {(0, 0, 0)} (fun ⟨x, y, z⟩ ↦ by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; norm_num
        · intro h
          exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
                 by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z],
                 by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]⟩)]; decide
    · rw [r3_card_eq 1 {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)}
        (fun ⟨x, y, z⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
          · intro h
            have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z]
            have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
            have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z]
            have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
            have hz1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
            have hz2 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
            interval_cases x <;> interval_cases y <;> interval_cases z <;> (try norm_num at h) <;> (try norm_num))]; decide
    · rw [r3_card_eq 3 {(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
                        (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)}
        (fun ⟨x, y, z⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
          · intro h
            have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z]
            have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
            have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z]
            have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
            have hz1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
            have hz2 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
            interval_cases x <;> interval_cases y <;> interval_cases z <;> (try norm_num at h) <;> (try norm_num))]; decide
    · rw [r3_card_eq 7 ∅ (fun ⟨x, y, z⟩ ↦ by
        simp only [Finset.notMem_empty, false_iff]
        intro h
        have := sum_sq_ne_mod8_seven x y z
        omega)]; simp
  · intro z hz
    have hnorm : ∀ n : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖ =
        Real.exp (-2 * Real.pi * (n : ℝ) ^ 2 * z.im) := fun n ↦ by
      rw [Complex.norm_exp]
      congr 1
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z).re =
          -2 * Real.pi * (n : ℝ) ^ 2 * z.im := by
        simp [Complex.mul_re, Complex.mul_im, sq]
      exact hre
    refine ⟨hnorm, ?_⟩
    set r : ℝ := Real.exp (-2 * Real.pi * z.im)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hbd : ∀ n : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖ ≤ r ^ n.natAbs := fun n ↦ by
      rw [hnorm n]
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natCast_natAbs, sq_abs]
      have hn : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
        rcases n.natAbs with _ | k
        · norm_num
        · push_cast; nlinarith
      have hc : 0 ≤ 2 * Real.pi * z.im := by nlinarith [Real.pi_pos]
      rw [← hsq]
      nlinarith [mul_le_mul_of_nonneg_left hn hc]
    refine Summable.of_norm ?_
    refine summable_of_sum_le (c := 2 * ∑' k : ℕ, r ^ k) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    have hsplit : ∑ n ∈ s, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖ =
        (∑ n ∈ s.filter (fun n : ℤ ↦ 0 ≤ n), ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖) +
        (∑ n ∈ s.filter (fun n : ℤ ↦ ¬ (0 ≤ n)), ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖) :=
      (Finset.sum_filter_add_sum_filter_not s (fun n : ℤ ↦ 0 ≤ n) _).symm
    have hside : ∀ (t : Finset ℤ), Set.InjOn Int.natAbs (t : Set ℤ) →
        ∑ n ∈ t, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖ ≤ ∑' k : ℕ, r ^ k := by
      intro t hinj
      calc ∑ n ∈ t, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖
          ≤ ∑ n ∈ t, r ^ n.natAbs := Finset.sum_le_sum fun n _ ↦ hbd n
        _ = ∑ k ∈ t.image Int.natAbs, r ^ k := (Finset.sum_image hinj).symm
        _ ≤ ∑' k : ℕ, r ^ k := hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _
    have h1 := hside (s.filter (fun n : ℤ ↦ 0 ≤ n)) fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega
    have h2 := hside (s.filter (fun n : ℤ ↦ ¬ (0 ≤ n))) fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega
    linarith

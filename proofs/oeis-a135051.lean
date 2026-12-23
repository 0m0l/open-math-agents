import OMAStatements.S_oeis_a135051

namespace R02A135051

open OMA.S_oeis_a135051

theorem sq_mod (s : ℕ) (h : s ^ 2 % 64 = 49) : s % 32 = 7 ∨ s % 32 = 25 := by
  have h1 : s ^ 2 % 64 = (s % 64) ^ 2 % 64 := Nat.pow_mod s 2 64
  have h2 : s % 64 < 64 := Nat.mod_lt s (by norm_num)
  have h4 : s % 32 = s % 64 % 32 := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = s % 64 := ⟨_, rfl⟩
  rw [← hr] at h1 h2 h4
  rw [h1, pow_two] at h
  rw [h4]
  interval_cases r <;> omega

theorem isTerm_iff (n : ℕ) : IsTerm n ↔
    ∃ t : ℕ, n = 128 * t ^ 2 + 56 * t + 7 ∨ n = 128 * t ^ 2 + 200 * t + 79 := by
  constructor
  · intro h
    unfold IsTerm at h
    obtain ⟨⟨k, hk⟩, hn⟩ := h
    obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' k
    · subst hs
      have e1 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      have hs2 : s ^ 2 = 8 * n - 7 := by omega
      have h64 : s ^ 2 % 64 = 49 := by omega
      rcases sq_mod s h64 with h7 | h25
      · obtain ⟨q, rfl⟩ : ∃ q, s = 32 * q + 7 := ⟨s / 32, by omega⟩
        have e2 : (32 * q + 7) ^ 2 = 1024 * q ^ 2 + 448 * q + 49 := by ring
        exact ⟨q, Or.inl (by omega)⟩
      · obtain ⟨q, rfl⟩ : ∃ q, s = 32 * q + 25 := ⟨s / 32, by omega⟩
        have e2 : (32 * q + 25) ^ 2 = 1024 * q ^ 2 + 1600 * q + 625 := by ring
        exact ⟨q, Or.inr (by omega)⟩
    · subst hs
      have e1 : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
      exfalso
      omega
  · intro h
    obtain ⟨t, rfl | rfl⟩ := h
    · unfold IsTerm
      have e : (64 * t + 14) ^ 2 = 4096 * t ^ 2 + 1792 * t + 196 := by ring
      exact ⟨⟨64 * t + 14, by omega⟩, by omega⟩
    · unfold IsTerm
      have e : (64 * t + 50) ^ 2 = 4096 * t ^ 2 + 6400 * t + 2500 := by ring
      exact ⟨⟨64 * t + 50, by omega⟩, by omega⟩

end R02A135051

open OMA.S_oeis_a135051 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135051.main := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ j, f j = if j % 2 = 0 then 128 * (j / 2) ^ 2 + 56 * (j / 2) + 7
      else 128 * (j / 2) ^ 2 + 200 * (j / 2) + 79 := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ t, f (2 * t) = 128 * t ^ 2 + 56 * t + 7 := by
    intro t
    rw [hf, if_pos (show 2 * t % 2 = 0 by omega), show 2 * t / 2 = t by omega]
  have hf1 : ∀ t, f (2 * t + 1) = 128 * t ^ 2 + 200 * t + 79 := by
    intro t
    rw [hf, if_neg (show ¬ ((2 * t + 1) % 2 = 0) by omega), show (2 * t + 1) / 2 = t by omega]
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [hf0 t, hf1 t]
      omega
    · rw [hf1 t, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, hf0 (t + 1)]
      have e : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
      omega
  have hrange : Set.range f = Set.ofPred IsTerm := by
    ext n
    constructor
    · intro h
      obtain ⟨j, rfl⟩ := Set.mem_range.mp h
      show IsTerm (f j)
      rw [R02A135051.isTerm_iff]
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
      · exact ⟨t, Or.inl (hf0 t)⟩
      · exact ⟨t, Or.inr (hf1 t)⟩
    · intro h
      have hP : IsTerm n := h
      rw [R02A135051.isTerm_iff] at hP
      obtain ⟨t, h1 | h1⟩ := hP
      · exact Set.mem_range.mpr ⟨2 * t, by rw [hf0 t, h1]⟩
      · exact Set.mem_range.mpr ⟨2 * t + 1, by rw [hf1 t, h1]⟩
  have hinf : (Set.ofPred IsTerm).Infinite := by
    rw [← hrange]
    exact Set.infinite_range_of_injective hmono.injective
  have hnth : Nat.nth IsTerm = f :=
    (StrictMono.range_inj (Nat.nth_strictMono hinf) hmono).mp
      (by rw [Nat.range_nth_of_infinite hinf, hrange])
  have ha : ∀ n : ℕ, 1 ≤ n → a n = f (n - 1) := by
    intro n hn
    rw [a, if_neg (show ¬ (n = 0) by omega), hnth]
  have hcz : ∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = 9 - 2 * (-1) ^ n + 4 * (-8 + (-1) ^ n) * n + 32 * n ^ 2 := by
    intro n hn
    rw [ha n hn]
    obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 1 ∨ n = 2 * t + 2 := ⟨(n - 1) / 2, by omega⟩
    · have hodd : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [show 2 * t + 1 - 1 = 2 * t by omega, hf0 t, hodd]
      push_cast
      ring
    · have hev : (-1 : ℤ) ^ (2 * t + 2) = 1 := by
        rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul]
        norm_num
      rw [show 2 * t + 2 - 1 = 2 * t + 1 by omega, hf1 t, hev]
      push_cast
      ring
  have coeff_a (n : ℕ) : (a n : ℚ) =
      if n = 0 then 0 else 9 - 2 * (-1 : ℚ) ^ n + 4 * (-8 + (-1) ^ n) * (n : ℚ) + 32 * (n : ℚ) ^ 2 := by
    split_ifs with hn
    · simp [hn, a]
    · exact_mod_cast hcz n (by omega)
  refine ⟨hcz, ?_⟩
  let A : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
  change A * ((1 - X) ^ 3 * (1 + X) ^ 2) = _
  rw [show A * ((1 - X) ^ 3 * (1 + X) ^ 2) =
        A - A * X ^ 1 - A * X ^ 2 * C 2 + A * X ^ 3 * C 2 + A * X ^ 4 - A * X ^ 5 by
      rw [map_ofNat C 2]; ring,
    show (X * (7 + 72 * X + 98 * X ^ 2 + 72 * X ^ 3 + 7 * X ^ 4) : ℚ⟦X⟧) =
      X ^ 1 * C 7 + X ^ 2 * C 72 + X ^ 3 * C 98 + X ^ 4 * C 72 + X ^ 5 * C 7 by
      simp only [map_ofNat]; ring]
  ext m
  simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow, A]
  rcases lt_or_ge m 6 with hm | hm
  · interval_cases m <;> norm_num [coeff_a]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp (disch := omega) only [if_pos, if_neg, coeff_a, Nat.add_sub_assoc, Nat.reduceSub]
    push_cast
    ring

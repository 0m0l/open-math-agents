import OMAStatements.S_oeis_a347687
import Mathlib

open OMA.S_oeis_a347687

theorem sp {u v : ℕ} (h : Nat.Coprime u v) (hv : 1 < v) : invMod u v < v ∧ u * invMod u v % v = 1 := by
  obtain ⟨m, hm, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨m, List.mem_range.2 hm, by simp [e, Nat.mod_eq_of_lt hv]⟩ :
    ((List.range v).find? fun r => u * r % v == 1 % v).isSome)
  have := List.find?_range_eq_some.1 hx
  simp [Nat.mod_eq_of_lt hv] at this
  simp [invMod, hx, this]

theorem F {n i : ℕ} (j) (hn : 2 ≤ n) (hi : 1 ≤ i) (hc : Nat.Coprime n i) :
    (f n (i + n * j) : ℤ) = if n < 2 * invMod i n then 1 + 2 * (i + n * j : ℕ) * (n - invMod i n : ℤ)
      else 2 * (i + n * j : ℕ) * invMod i n - 1 := by
  have : invMod i n = invMod (i + n * j) n := by simp [invMod, add_mul, mul_assoc]
  rw [this, f, if_pos (by simpa using hc), redInv, redInv]
  replace hc : Nat.Coprime n (i + n * j) := by simpa
  obtain ⟨hs, hs'⟩ := sp hc.symm (by omega)
  have : 0 < i + n * j := by omega
  generalize i + n * j = y at *
  generalize invMod y n = s at *
  rcases (by omega : y = 1 ∨ 1 < y) with rfl | hy
  · obtain rfl : s = 1 := by simpa [Nat.mod_eq_of_lt hs] using hs'
    simp [show invMod n 1 = 0 by rfl]
    omega
  obtain ⟨hr, hr'⟩ := sp hc hy
  generalize invMod n y = r at *
  have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hc).1
    ⟨(by simp [Nat.ModEq, hs', Nat.mod_eq_of_lt (a := 1) hn] : n * r + y * s ≡ 1 [MOD n]),
     (by simp [Nat.ModEq, hr', Nat.mod_eq_of_lt hy] : n * r + y * s ≡ 1 [MOD y])⟩
  have h4 := Nat.div_add_mod (n * r + y * s) (n * y)
  unfold Nat.ModEq at h3
  rw [h3, Nat.mod_eq_of_lt (by nlinarith : 1 < n * y)] at h4
  generalize (n * r + y * s) / (n * y) = q at h4
  have := Nat.mul_lt_mul_of_pos_left hr (by omega : 0 < n)
  have := Nat.mul_lt_mul_of_pos_left hs (by omega : 0 < y)
  have := Nat.le_mul_of_pos_right y (show 0 < s from Nat.pos_of_ne_zero (by rintro rfl; simp at hs'))
  have : q = 1 := by rcases q with _ | _ | q <;> nlinarith
  subst this
  split_ifs <;> push_cast [hr.le, hs.le] <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a347687.main := by
  intro n j i hn hi hin
  simp only [T, A347684]
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn
  · obtain rfl : i = 1 := by omega
    have (y) (h : 2 ≤ y) : f 1 y = 1 := by
      obtain ⟨hs, hs'⟩ := sp (Nat.coprime_one_left y) h
      rw [one_mul, Nat.mod_eq_of_lt hs] at hs'
      simp [f, redInv, hs', show invMod y 1 = 0 by rfl]
      omega
    rcases j with _ | j <;> simp [*, show f 1 1 = 0 by rfl]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ j : ℕ, (f n (i + n * (j + 1)) : ℤ) - f n (i + n * j) = 2 * n * c := by
    by_cases h : Nat.Coprime n i
    · exact ⟨if n < 2 * invMod i n then n - invMod i n else invMod i n, fun j => by
        rw [F _ hn hi h, F _ hn hi h]; split_ifs <;> push_cast <;> ring⟩
    · exact ⟨0, fun j => by simp_all [f, Nat.Coprime]⟩
  have := hc 0
  simp only [show ∀ k, k * n + i = i + n * k by intros; ring, zero_add, mul_one, mul_zero, add_zero] at *
  rw [add_comm n i, this, hc, Int.mul_ediv_cancel_left _ (by positivity)]
  simp

import OMAStatements.S_oeis_a252594

/-!
The statement is false: along the record positions the ratio does not tend to `5 / 12`, because
every power of two is a record position and the ratio there is at least `1 / 2`.

* `2 * countRoots m ≤ m` for every `m`.  If `m` is even, a solution `k` of `k ^ m ≡ 1 (mod m)` is
  odd, and there are `m / 2` odd numbers below `m`.  If `m` is odd, `k ↦ m - k` sends a solution to
  a non-solution, since `(m - k) ^ m ≡ -k ^ m ≡ -1`, and `-1 ≢ 1` modulo an odd `m ≥ 3`.
* `2 ^ e ≤ countRoots (2 ^ (e + 1))`: every odd `k` satisfies `k ^ (2 ^ (e + 1)) ≡ 1` modulo
  `2 ^ (e + 2)`, by induction on the exponent.

Hence `countRoots m ≤ m / 2 < 2 ^ e ≤ countRoots (2 ^ (e + 1))` for `m < 2 ^ (e + 1)`: the number
`2 ^ (e + 1)` is a record, with ratio at least `1 / 2 > 11 / 24`.
-/

open Finset Filter Topology
open OMA.S_oeis_a252594

namespace A252594

/-- For odd `k`, `2 ^ (e + 1)` divides `k ^ (2 ^ e) - 1`. -/
theorem dvd_pow_sub_one (k : ℤ) (hk : Odd k) (e : ℕ) : (2 : ℤ) ^ (e + 1) ∣ k ^ (2 ^ e) - 1 := by
  induction e with
  | zero =>
    obtain ⟨t, rfl⟩ := hk
    exact ⟨t, by norm_num⟩
  | succ e ih =>
    have h1 : k ^ (2 ^ (e + 1)) - 1 = (k ^ (2 ^ e) - 1) * (k ^ (2 ^ e) + 1) := by
      rw [pow_succ, pow_mul]
      ring
    have h2 : (2 : ℤ) ∣ k ^ (2 ^ e) + 1 := by
      obtain ⟨t, ht⟩ : Odd (k ^ (2 ^ e)) := hk.pow
      exact ⟨t + 1, by rw [ht]; ring⟩
    rw [h1, pow_succ]
    exact mul_dvd_mul ih h2

theorem odd_pow_mod (j e : ℕ) : (2 * j + 1) ^ (2 ^ (e + 1)) % 2 ^ (e + 1) = 1 := by
  have h := dvd_pow_sub_one (2 * (j : ℤ) + 1) ⟨j, rfl⟩ (e + 1)
  have h2 : (2 : ℤ) ^ (e + 1) ∣ (2 * (j : ℤ) + 1) ^ (2 ^ (e + 1)) - 1 :=
    (pow_dvd_pow 2 (Nat.le_succ (e + 1))).trans h
  have h3 : (2 * j + 1) ^ (2 ^ (e + 1)) ≡ 1 [MOD 2 ^ (e + 1)] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    have h4 := h2.neg_right
    rwa [neg_sub] at h4
  have h5 : 1 % 2 ^ (e + 1) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero e))
  exact Eq.trans h3 h5

theorem le_countRoots (e : ℕ) : 2 ^ e ≤ countRoots (2 ^ (e + 1)) := by
  have h : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, mul_comm]
  rw [countRoots]
  calc 2 ^ e = (range (2 ^ e)).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun j => 2 * j + 1)
      · intro j hj
        have hj1 : j < 2 ^ e := by simpa using hj
        have h1 : 2 * j + 1 ∈
            (range (2 ^ (e + 1))).filter (fun k => 0 < k ∧ k ^ 2 ^ (e + 1) % 2 ^ (e + 1) = 1) :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, odd_pow_mod j e⟩
        simpa using h1
      · intro a _ b _ hab
        simpa using hab

theorem odd_of_root {m k : ℕ} (hm : Even m) (hk : k < m) (h : k ^ m % m = 1) : k % 2 = 1 := by
  by_contra hc
  have hk2 : 2 ∣ k := by omega
  have h2m : 2 ∣ m := hm.two_dvd
  have h3 : 2 ∣ k ^ m := dvd_pow hk2 (by omega)
  have h4 : 2 ∣ k ^ m % m := (Nat.dvd_mod_iff h2m).mpr h3
  omega

theorem two_mul_countRoots_le (m : ℕ) : 2 * countRoots m ≤ m := by
  have hS : ∀ k ∈ (range m).filter (fun k => 0 < k ∧ k ^ m % m = 1),
      k < m ∧ 0 < k ∧ k ^ m % m = 1 := fun k hk => by simpa using hk
  rcases Nat.even_or_odd m with hm | hm
  · have h2m : 2 ∣ m := hm.two_dvd
    have h1 : countRoots m ≤ (range (m / 2)).card := by
      rw [countRoots]
      apply card_le_card_of_injOn (fun k => k / 2)
      · intro k hk
        obtain ⟨hk1, -, hk3⟩ := hS k (by simpa using hk)
        have hodd := odd_of_root hm hk1 hk3
        have h3 : k / 2 ∈ range (m / 2) := mem_range.mpr (by omega)
        simpa using h3
      · intro a ha b hb hab
        obtain ⟨ha1, -, ha3⟩ := hS a (by simpa using ha)
        obtain ⟨hb1, -, hb3⟩ := hS b (by simpa using hb)
        have hoa := odd_of_root hm ha1 ha3
        have hob := odd_of_root hm hb1 hb3
        have hab2 : a / 2 = b / 2 := hab
        omega
    rw [card_range] at h1
    omega
  · have hT : (((range m).filter (fun k => 0 < k ∧ k ^ m % m = 1)).image (fun k => m - k)).card =
        ((range m).filter (fun k => 0 < k ∧ k ^ m % m = 1)).card :=
      card_image_of_injOn (by
        intro a ha b hb hab
        have h1 := hS a (by simpa using ha)
        have h2 := hS b (by simpa using hb)
        have hab2 : m - a = m - b := hab
        omega)
    have hdisj : Disjoint ((range m).filter (fun k => 0 < k ∧ k ^ m % m = 1))
        (((range m).filter (fun k => 0 < k ∧ k ^ m % m = 1)).image (fun k => m - k)) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx2
      obtain ⟨hk1, hk2, hk3⟩ := hS k hk
      obtain ⟨-, -, hx3⟩ := hS _ hx
      have hm3 : 3 ≤ m := by
        obtain ⟨t, ht⟩ := hm
        omega
      have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      have e1 : ((k ^ m : ℕ) : ZMod m) = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff' (k ^ m) 1 m).mpr (by rw [hk3, h1m])
        simpa using h
      have e2 : (((m - k) ^ m : ℕ) : ZMod m) = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff' ((m - k) ^ m) 1 m).mpr (by rw [hx3, h1m])
        simpa using h
      have e3 : ((m - k : ℕ) : ZMod m) = -(k : ZMod m) := by
        rw [Nat.cast_sub hk1.le, ZMod.natCast_self, zero_sub]
      have h5 : (1 : ZMod m) = -1 := by
        calc (1 : ZMod m) = (((m - k) ^ m : ℕ) : ZMod m) := e2.symm
          _ = (-(k : ZMod m)) ^ m := by rw [Nat.cast_pow, e3]
          _ = -((k : ZMod m) ^ m) := hm.neg_pow _
          _ = -1 := by rw [← Nat.cast_pow, e1]
      have e4 : ((2 : ℕ) : ZMod m) = 0 := by
        push_cast
        linear_combination h5
      have h6 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp e4
      have h7 := Nat.le_of_dvd (by norm_num) h6
      omega
    have hsub : (range m).filter (fun k => 0 < k ∧ k ^ m % m = 1) ∪
        ((range m).filter (fun k => 0 < k ∧ k ^ m % m = 1)).image (fun k => m - k) ⊆ range m := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_range.mpr (hS x h).1
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
        have h1 := hS k hk
        exact mem_range.mpr (by omega)
    have h8 := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hT, card_range] at h8
    rw [countRoots]
    omega

end A252594

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252594.main) := by
  intro h
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 {n | IsRecord n}, (countRoots n : ℝ) / n < 11 / 24 :=
    h.eventually (eventually_lt_nhds (by norm_num))
  rw [eventually_inf_principal, eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  have h3 := A252594.le_countRoots N
  have h4 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ, mul_comm]
  have hrec : IsRecord (2 ^ (N + 1)) := by
    refine ⟨by positivity, fun m _ hm => ?_⟩
    have h2 := A252594.two_mul_countRoots_le m
    omega
  have hge : N ≤ 2 ^ (N + 1) := by
    have h5 := Nat.lt_two_pow_self (n := N + 1)
    omega
  have h6 := hN (2 ^ (N + 1)) hge hrec
  have h7 : (2 : ℝ) ^ N ≤ (countRoots (2 ^ (N + 1)) : ℝ) := by exact_mod_cast h3
  have h9 : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * 2 ^ N := by
    push_cast
    ring
  have h8 : (0 : ℝ) < 2 ^ N := by positivity
  rw [h9, div_lt_iff₀ (by positivity)] at h6
  linarith

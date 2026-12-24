import OMAStatements.S_mo_477262

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_477262_R2

open OMA.S_mo_477262 (Practical)

/-- The cone generated using `2`, `4/3`, and blocks with product `32/27`. -/
def H1 : Prop :=
  ∀ a b : ℕ, 5 * b ≤ 3 * a → 1 < (2 : ℚ)^a / (3 : ℚ)^b →
    ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map fun n : ℕ => ((n : ℚ) + 1) / n).prod = (2 : ℚ)^a / (3 : ℚ)^b

/-- The remaining positive `2,3`-smooth rationals greater than one. -/
def H2 : Prop :=
  ∀ r : ℚ, 1 < r →
    (∃ i j u v : ℕ, r.num.natAbs = 2^i * 3^j ∧ r.den = 2^u * 3^v) →
    (¬ ∃ a b : ℕ, 5 * b ≤ 3 * a ∧ r = (2 : ℚ)^a / (3 : ℚ)^b) →
    ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map fun n : ℕ => ((n : ℚ) + 1) / n).prod = r

/-- A prime other than `2` or `3` occurs in the reduced numerator or denominator. -/
def H3 : Prop :=
  ∀ r : ℚ, 1 < r →
    (¬ ∃ i j u v : ℕ, r.num.natAbs = 2^i * 3^j ∧ r.den = 2^u * 3^v) →
    ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map fun n : ℕ => ((n : ℚ) + 1) / n).prod = r

theorem practical_of_bounded (n : ℕ) (hn : 0 < n)
    (h : ∀ m : Fin (n + 1), 1 ≤ (m : ℕ) →
      ∃ s ∈ n.divisors.powerset, ∑ d ∈ s, d = (m : ℕ)) : Practical n := by
  refine ⟨hn, ?_⟩
  intro m hm hmn
  obtain ⟨s, hs, hsum⟩ := h ⟨m, Nat.lt_succ_of_le hmn⟩ hm
  exact ⟨s, Finset.mem_powerset.mp hs, hsum⟩

private theorem practical_two : Practical 2 :=
  practical_of_bounded 2 (by decide) (by decide)

private theorem practical_six : Practical 6 :=
  practical_of_bounded 6 (by decide) (by decide)

private theorem practical_eighteen : Practical 18 :=
  practical_of_bounded 18 (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical_thirty : Practical 30 :=
  practical_of_bounded 30 (by decide) (by decide)

private theorem repeat_block (l : List ℕ) (h : ∀ n ∈ l, 0 < n ∧ Practical (2 * n))
    (k : ℕ) : ∃ L : List ℕ, (∀ n ∈ L, 0 < n ∧ Practical (2 * n)) ∧
      (L.map fun n : ℕ => ((n : ℚ) + 1) / n).prod =
        (l.map fun n : ℕ => ((n : ℚ) + 1) / n).prod ^ k := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
    obtain ⟨L, hL, hprod⟩ := ih
    refine ⟨L ++ l, ?_, ?_⟩
    · intro n hn
      exact (List.mem_append.mp hn).elim (hL n) (h n)
    · rw [List.map_append, List.prod_append, hprod, pow_succ]

/-- If `b = 3k + t` with `t < 3`, then `a ≥ 5k + 2t`. Use `k` copies of
`(16/15)(10/9)`, `t` copies of `4/3`, and fill the excess exponent with `2`. -/
theorem h1_proved : H1 := by
  intro a b hab _
  let k := b / 3
  let t := b % 3
  have ht : t < 3 := Nat.mod_lt _ (by decide)
  have hb : 3 * k + t = b := by
    dsimp [k, t]
    omega
  have ha : 5 * k + 2 * t ≤ a := by
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with h | h | h <;> omega
  let c := a - (5 * k + 2 * t)
  have hc : c + 5 * k + 2 * t = a := by
    dsimp [c]
    omega
  have htwo : ∀ n ∈ ([1] : List ℕ), 0 < n ∧ Practical (2 * n) := by
    intro n hn
    simp only [List.mem_singleton] at hn
    subst n
    exact ⟨by decide, practical_two⟩
  have hblock : ∀ n ∈ ([15, 9] : List ℕ), 0 < n ∧ Practical (2 * n) := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨by decide, practical_thirty⟩
    · exact ⟨by decide, practical_eighteen⟩
  have hfour : ∀ n ∈ ([3] : List ℕ), 0 < n ∧ Practical (2 * n) := by
    intro n hn
    simp only [List.mem_singleton] at hn
    subst n
    exact ⟨by decide, practical_six⟩
  obtain ⟨L, hL, pL⟩ := repeat_block [1] htwo c
  obtain ⟨K, hK, pK⟩ := repeat_block [15, 9] hblock k
  obtain ⟨T, hT, pT⟩ := repeat_block [3] hfour t
  norm_num [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at pL pK pT
  refine ⟨(L ++ K) ++ T, ?_, ?_⟩
  · intro n hn
    simp only [List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact hL n hn
    · exact hK n hn
    · exact hT n hn
  · rw [List.map_append, List.prod_append, List.map_append, List.prod_append, pL, pK, pT]
    rw [show (32 : ℚ) / 27 = 2^5 / 3^3 by norm_num,
      show (4 : ℚ) / 3 = 2^2 / 3^1 by norm_num,
      div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      one_mul]
    calc
      _ = ((2 : ℚ)^c * 2^(5 * k) * 2^(2 * t)) / (3^(3 * k) * 3^t) := by
        field_simp <;> ring
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, hc, hb]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_477262.main := by
  intro h1 h2 h3 r hr
  by_cases hcone : ∃ a b : ℕ, 5 * b ≤ 3 * a ∧ r = (2 : ℚ)^a / (3 : ℚ)^b
  · obtain ⟨a, b, hab, rfl⟩ := hcone
    exact h1 a b hab hr
  · by_cases hsmooth : ∃ i j u v : ℕ, r.num.natAbs = 2^i * 3^j ∧ r.den = 2^u * 3^v
    · exact h2 r hr hsmooth hcone
    · exact h3 r hr hsmooth

end OMA.R_mo_477262_R2

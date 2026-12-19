import OMAReductions.R_oeis_a390730_R1

/-!
# Two-step square descent for A390730, R1.H3

The two remaining hypotheses concern numbers with no factor 25 or 49,
and single lifts of an exceptional quotient. Neither asks for an all-even
representation. Odd representations can obstruct one lift, but never two
successive lifts. Lagrange handles the bottom of the descent.
-/
-- Credit: @qtyan0721

namespace OMA.R_oeis_a390730_R1_H3_R1

open OMA.S_oeis_a390730

/-- If four divides the base, the divisors 1, 2, 4 supply any digit below 8. -/
private lemma extend_four {M k : ℕ} (hp : IsPractical M) (h4 : 4 ∣ M)
    (hk : 0 < k) (h8 : k ≤ 8) : IsPractical (k * M) := by
  have hpos := Nat.mul_pos hk hp.1
  refine ⟨hpos, ?_⟩
  intro N hN
  have digits : ∀ r : Fin 8, ∃ s ⊆ (4 : ℕ).divisors, ∑ i ∈ s, i = r.val := by
    decide +kernel
  have hr := Nat.mod_lt N hk
  obtain ⟨s, hs, he⟩ := digits ⟨N % k, by omega⟩
  change ∑ i ∈ s, i = N % k at he
  obtain ⟨t, ht, hf⟩ := hp.2 (N / k) (Nat.div_le_of_le_mul (by
    simpa [Nat.mul_comm] using hN))
  refine ⟨s ∪ t.image (k * ·), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (hs ha))
        (dvd_trans h4 (dvd_mul_left M k)), hpos.ne'⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors (ht hb)),
        hpos.ne'⟩
  · have hd : Disjoint s (t.image (k * ·)) := by
      rw [Finset.disjoint_left]
      intro a ha hat
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hat
      have hle : k * b ≤ ∑ i ∈ s, i :=
        Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) ha
      have hge := Nat.le_mul_of_pos_right k (Nat.pos_of_mem_divisors (ht hb))
      omega
    rw [Finset.sum_union hd, Finset.sum_image, ← Finset.mul_sum, he, hf, Nat.mod_add_div]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h

private lemma scale_even {x k : ℕ} (hx : x ∈ S) (he : x % 2 = 0)
    (hk : k = 5 ∨ k = 7) : k * x ∈ S := by
  change 2 * x = 0 ∨ IsPractical (2 * x) at hx
  change 2 * (k * x) = 0 ∨ IsPractical (2 * (k * x))
  rw [Nat.mul_left_comm 2 k]
  rcases hx with hz | hp
  · left
    rw [hz, Nat.mul_zero]
  · exact Or.inr (extend_four hp (by omega) (by omega) (by omega))

/-- An odd member greater than one must have factor three. Otherwise
the only divisors available to make 4 are 1 and 2. -/
private lemma odd_member {x : ℕ} (hx : x ∈ S) (ho : x % 2 = 1) :
    x = 1 ∨ 3 ∣ x := by
  by_contra! h
  change 2 * x = 0 ∨ IsPractical (2 * x) at hx
  obtain ⟨s, hs, he⟩ := (hx.resolve_left (by omega)).2 4 (by omega)
  have hsub : s ⊆ ({1, 2} : Finset ℕ) := by
    intro i hi
    have hpos := Nat.pos_of_mem_divisors (hs hi)
    have hd := Nat.dvd_of_mem_divisors (hs hi)
    have hle : i ≤ ∑ j ∈ s, j :=
      Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
    have hor : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hor with rfl | rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => j)
    hsub (fun _ _ _ => Nat.zero_le _)
  norm_num at hle
  omega

private lemma parity (x : ℕ) :
    (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1 ∧ x ^ 2 % 8 = 1) := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod _ _ _
  have hl : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hl with e | e | e | e | e | e | e | e <;>
    rw [e] at h <;> norm_num at h <;> omega

private lemma odd_square {x : ℕ} (hx : x ∈ S) (ho : x % 2 = 1) :
    x ^ 2 = 1 ∨ x ^ 2 % 9 = 0 := by
  rcases odd_member hx ho with rfl | ⟨k, rfl⟩
  · exact Or.inl rfl
  · right
    rw [mul_pow]
    exact Nat.mul_mod_right 9 (k ^ 2)

/-- The exceptional shape is forced by a single odd representation. -/
private lemma dichotomy {n : ℕ} (hn : 4 ∣ n) (hl : 4 < n) (h9 : n % 9 ≠ 0)
    (hr : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
        a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0) ∨
    (n % 8 = 4 ∧ (n % 9 = 1 ∨ n % 9 = 2 ∨
      (n % 9 = 3 ∧ ∃ u : ℕ, n = 3 + u ^ 2))) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, eq⟩ := hr
  have hpar : (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0) ∨
      (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ n % 8 = 4) := by
    have := parity a
    have := parity b
    have := parity c
    have := parity d
    omega
  rcases hpar with he | ⟨oa, ob, oc, od, h8⟩
  · exact Or.inl ⟨a, ha, b, hb, c, hc, d, hd, eq, he⟩
  refine Or.inr ⟨h8, ?_⟩
  have ua := odd_square ha oa
  have ub := odd_square hb ob
  have uc := odd_square hc oc
  have ud := odd_square hd od
  by_cases h : n % 9 = 1 ∨ n % 9 = 2
  · exact h.imp_right Or.inl
  refine Or.inr (Or.inr ⟨by omega, ?_⟩)
  by_cases h₁ : a ^ 2 = 1
  · by_cases h₂ : b ^ 2 = 1
    · by_cases h₃ : c ^ 2 = 1
      · exact ⟨d, by omega⟩
      · exact ⟨c, by omega⟩
    · exact ⟨b, by omega⟩
  · exact ⟨a, by omega⟩

/-- Two successive exceptions would give x² − k²y² = 3(k² − 1).
The gap between consecutive squares at ky is already too large. -/
private lemma separated {t k : ℕ} (ht : 200 < t) (hk : k = 5 ∨ k = 7)
    (h : t % 9 = 1 ∨ t % 9 = 2 ∨ (t % 9 = 3 ∧ ∃ y : ℕ, t = 3 + y ^ 2))
    (h' : (k ^ 2 * t) % 9 = 1 ∨ (k ^ 2 * t) % 9 = 2 ∨
      ((k ^ 2 * t) % 9 = 3 ∧ ∃ x : ℕ, k ^ 2 * t = 3 + x ^ 2)) : False := by
  have he : (∃ y : ℕ, t = 3 + y ^ 2) ∧ (∃ x : ℕ, k ^ 2 * t = 3 + x ^ 2) := by
    rcases h with h | h | ⟨h, ey⟩ <;>
      rcases h' with h' | h' | ⟨h', ex⟩
    all_goals first | exact ⟨ey, ex⟩ | (rcases hk with rfl | rfl <;> norm_num at h' <;> omega)
  obtain ⟨⟨y, hy⟩, x, hx⟩ := he
  have hy' : 14 ≤ y := by
    by_contra! hlt
    have : y ≤ 13 := by omega
    nlinarith
  rcases hk with rfl | rfl
  · have : 5 * y < x := by nlinarith
    nlinarith [Nat.succ_le_of_lt this]
  · have : 7 * y < x := by nlinarith
    nlinarith [Nat.succ_le_of_lt this]

private lemma lift_even {n k : ℕ} (hk : k = 5 ∨ k = 7)
    (he : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
        a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      k ^ 2 * n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
        a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, eq, ea, eb, ec, ed⟩ := he
  refine ⟨k*a, scale_even ha ea hk, k*b, scale_even hb eb hk,
    k*c, scale_even hc ec hk, k*d, scale_even hd ed hk, ?_, ?_⟩
  · rw [eq]
    ring
  · rcases hk with rfl | rfl <;> omega

private lemma forget_even {n : ℕ}
    (he : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
        a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, eq, _⟩ := he
  exact ⟨a, ha, b, hb, c, hc, d, hd, eq⟩

/-- All roots <= 10 become admissible after doubling. -/
private lemma small_even {n : ℕ} (hn : 4 ∣ n) (hl : n < 484) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
        a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨a, b, c, d, eq⟩ := Nat.sum_four_squares m
  have good (x : ℕ) (hx : x ^ 2 ≤ m) : 2*x ∈ S := by
    have h : x ≤ 10 := by
      by_contra! hh
      have : 11 ≤ x := by omega
      nlinarith
    change 2*(2*x) = 0 ∨ IsPractical (2*(2*x))
    interval_cases x
    · exact Or.inl rfl
    all_goals exact Or.inr (by unfold IsPractical; decide +kernel)
  refine ⟨2*a, good a (by omega), 2*b, good b (by omega),
    2*c, good c (by omega), 2*d, good d (by omega), ?_, by omega⟩
  rw [← eq]
  ring

private lemma quotient {k t : ℕ} (hk : k = 5 ∨ k = 7)
    (h9 : k ^ 2 * t % 9 ≠ 0)
    (hc : k ^ 2 * t % 48 = 12 ∨ k ^ 2 * t % 48 = 24 ∨
      k ^ 2 * t % 48 = 28 ∨ k ^ 2 * t % 48 = 44) :
    t % 9 ≠ 0 ∧ (t % 48 = 12 ∨ t % 48 = 24 ∨ t % 48 = 28 ∨ t % 48 = 44) := by
  rcases hk with rfl | rfl <;> norm_num at h9 hc <;> omega

private lemma factor_choice (n : ℕ) :
    (¬ (25 ∣ n) ∧ ¬ (49 ∣ n)) ∨ ∃ k t : ℕ, (k = 5 ∨ k = 7) ∧ n = k ^ 2 * t := by
  by_cases h : 25 ∣ n
  · obtain ⟨t, ht⟩ := h
    exact Or.inr ⟨5, t, Or.inl rfl, ht⟩
  by_cases g : 49 ∣ n
  · obtain ⟨t, ht⟩ := g
    exact Or.inr ⟨7, t, Or.inr rfl, ht⟩
  exact Or.inl ⟨h, g⟩

/-- Inputs left after removing both square factors. -/
def H1 : Prop := ∀ n : ℕ, 484 ≤ n → n % 9 ≠ 0 →
    (n % 48 = 12 ∨ n % 48 = 24 ∨ n % 48 = 28 ∨ n % 48 = 44) →
    ¬ (25 ∣ n) → ¬ (49 ∣ n) →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- Only a single square lift from an exceptional input remains. -/
def H2 : Prop := ∀ t k : ℕ, 484 ≤ t → t % 9 ≠ 0 →
    (t % 48 = 12 ∨ t % 48 = 24 ∨ t % 48 = 28 ∨ t % 48 = 44) →
    ¬ (25 ∣ t) → ¬ (49 ∣ t) → (k = 5 ∨ k = 7) → t % 8 = 4 →
    (t % 9 = 1 ∨ t % 9 = 2 ∨ (t % 9 = 3 ∧ ∃ u : ℕ, t = 3 + u ^ 2)) →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, k ^ 2 * t = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a390730_R1.H3 := by
  intro core single n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h9 hc
    by_cases low : n < 484
    · exact forget_even (small_even (by omega) low)
    rcases factor_choice n with ⟨h5, h7⟩ | ⟨k, t, hk, rfl⟩
    · exact core n (by omega) h9 hc h5 h7
    obtain ⟨t9, tc⟩ := quotient hk h9 hc
    have lt : t < k ^ 2 * t := by rcases hk with rfl | rfl <;> norm_num at hn ⊢ <;> omega
    by_cases st : t < 484
    · exact forget_even (lift_even hk (small_even (by omega) st))
    have tr := ih t lt (by omega) t9 tc
    rcases dichotomy (by omega) (by omega) t9 tr with te | ⟨t8, tx⟩
    · exact forget_even (lift_even hk te)
    rcases factor_choice t with ⟨t5, t7⟩ | ⟨j, u, hj, rfl⟩
    · exact single t k (by omega) t9 tc t5 t7 hk t8 tx
    obtain ⟨u9, uc⟩ := quotient hj t9 tc
    have lu : u < j ^ 2 * u := by rcases hj with rfl | rfl <;> norm_num at st ⊢ <;> omega
    by_cases su : u < 484
    · exact forget_even (lift_even hk (lift_even hj (small_even (by omega) su)))
    have ur := ih u (lu.trans lt) (by omega) u9 uc
    rcases dichotomy (by omega) (by omega) u9 ur with ue | ⟨_, ux⟩
    · exact forget_even (lift_even hk (lift_even hj ue))
    · exact (separated (by omega) hj ux tx).elim

end OMA.R_oeis_a390730_R1_H3_R1

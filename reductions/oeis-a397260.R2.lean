import OMAStatements.S_oeis_a397260

-- Credit: @bjquinn. See the source release for the elementary digit lemma attribution.
-- Agent: codex
-- Model: gpt-6.3-astra

/- Five record families, split by the change of estimate with length.

   A direct digit calculation covers the short cases. After two transition
   scales, all five comparisons fit one envelope at each scale. We give
   explicit divisor witnesses below to turn those bounds into strict
   records. Beyond the finite envelope the digit bounds are uniform.

   All four hypotheses follow from local Lean proofs extending the public
   code at revision aff83e897ae6d0bc422874d0403bb1272d3482b8. The full development
   exceeds the single-file source limit. -/
namespace OMA.R_oeis_a397260_R2
open Finset OMA.S_oeis_a397260

/-- The 24 short targets. These admit direct block estimates. -/
def H1 : Prop :=
    (∀ k : ℕ, k < 6 → IsRecord (8*10^k-2)) ∧
    (∀ k : ℕ, k < 6 → IsRecord (16*10^k-4)) ∧
    (∀ k : ℕ, 1 ≤ k → k < 7 → IsRecord (10^k-4)) ∧
    (∀ k : ℕ, 1 ≤ k → k < 6 → IsRecord (6*10^k-12)) ∧
    (∀ k : ℕ, 5 ≤ k → k < 7 → IsRecord (10^k-2))

/-- The two transition scales before the three-digit suffix estimates apply. -/
def H2 : Prop :=
    (IsRecord 5999988 ∧ IsRecord 7999998 ∧ IsRecord 9999996 ∧
      IsRecord 9999998 ∧ IsRecord 15999996) ∧
    (IsRecord 59999988 ∧ IsRecord 79999998 ∧ IsRecord 99999996 ∧
      IsRecord 99999998 ∧ IsRecord 159999996)

/-- A single envelope for all rivals at the seven intermediate scales.
Each threshold is strict, and the threshold changes at the target itself. -/
def H3 : Prop :=
    ∀ k ∈ Icc 8 14, ∀ m : ℕ, 0 < m → m < 16*10^k-4 →
      A m < (if m < 6*10^k-12 then 582 else if m < 8*10^k-2 then 747 else
        if m < 10*10^k-4 then 846 else if m < 10*10^k-2 then 972 else 1017) * 9^(k-2)

/-- Unbounded tails, with the exponent shifted for the two powers of ten. -/
def H4 : Prop :=
    (∀ k : ℕ, 15 ≤ k → IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 2))

theorem digProd_append {a d : ℕ} (ha : 0<a) (hd : d<10) :
    digProd (a*10+d) = d*digProd a := by
  unfold digProd
  rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<a*10+d), List.prod_cons]
  rw [show (a*10+d)%10=d by omega, show (a*10+d)/10=a by omega]

theorem single_dp (a : ℕ) (ha : a ∈ Ico 1 10) : digProd a = a := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  unfold digProd
  rw [Nat.digits_def' (by decide : 1 < 10) lo, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  simp

-- The candidate divisor sets follow the lower bounds described in the A397260 desk notes.
-- All computations here use the registered digProd, including digProd 0 = 1.

theorem nines (c t : ℕ) (hc : 0<c) :
    digProd (c*10^t - 1) = digProd (c-1)*9^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have b : 0 < c*10^t := by positivity
    rw [pow_succ, ← mul_assoc]
    have aux (u : ℕ) (hu : 0 < u) :
        digProd (u*10-1) = 9 * digProd (u-1) := by
      by_cases h : u = 1
      · subst u; decide
      rw [show u*10-1 = (u-1)*10+9 by omega, digProd_append (by omega) (by decide)]
    rw [aux _ b, ih, pow_succ]
    ring

theorem last_one (c t d : ℕ) (hc : 0 < c) (hd : 0 < d) (hu : d < 10) :
    digProd ((c*10^t-1)*10 + d) = d * digProd (c-1) * 9^t := by
  rw [mul_assoc, ← nines c t hc]
  by_cases h : c*10^t-1 = 0
  · rw [h,zero_mul,zero_add,single_dp d (mem_Ico.mpr ⟨hd,hu⟩)]
    simp [digProd]
  exact digProd_append (by omega) hu

theorem subscore (n : ℕ) (hn : 0<n) (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ n) :
    (∑ d ∈ s, digProd d) ≤ A n := by
  exact sum_le_sum_of_subset_of_nonneg (fun d h => Nat.mem_divisors.mpr ⟨hs d h,hn.ne'⟩)
    (fun _ _ _ => Nat.zero_le _)

/-- Two divisors contribute 27 + 56. -/
theorem lower_eight (t : ℕ) : 83 * 9^t ≤ A (8*10^(t+1)-2) := by
  have ht : 0 < 10^t := by positivity
  let x := 40*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 8*10^(t+1)-2 = 2*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (2*x) (by omega) {x,2*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd (x) = 27 * 9^t := by
    rw [show x = (4*10^t-1)*10+9 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (4-1) = 3 by decide]
  have d2 : digProd (2*x) = 56 * 9^t := by
    rw [show 2*x = (8*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (8-1) = 7 by decide]
  rw [sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2] at b
  omega

/-- Three divisors contribute 27 + 56 + 30. -/
theorem lower_sixteen (t : ℕ) : 113 * 9^t ≤ A (16*10^(t+1)-4) := by
  have ht : 0 < 10^t := by positivity
  let x := 40*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 16*10^(t+1)-4 = 4*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (4*x) (by omega) {x,2*x,4*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd (x) = 27 * 9^t := by
    rw [show x = (4*10^t-1)*10+9 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (4-1) = 3 by decide]
  have d2 : digProd (2*x) = 56 * 9^t := by
    rw [show 2*x = (8*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (8-1) = 7 by decide]
  have d4 : digProd (4*x) = 30 * 9^t := by
    rw [show 4*x = (16*10^t-1)*10+6 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (16-1) = 5 by decide]
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2,d4] at b
  omega

/-- Three divisors contribute 8 + 32 + 54. -/
theorem lower_four (t : ℕ) : 94 * 9^t ≤ A (10^(t+2)-4) := by
  have ht : 0 < 10^t := by positivity
  let x := 25*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 10^(t+2)-4 = 4*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (4*x) (by omega) {x,2*x,4*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd x = 8 * 9^t := by
    unfold x
    rw [nines _ _ (by decide), show digProd (25-1) = 8 by decide]
  have d2 : digProd (2*x) = 32 * 9^t := by
    rw [show 2*x = (5*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (5-1) = 4 by decide]
  have d4 : digProd (4*x) = 54 * 9^t := by
    rw [show 4*x = (10*10^t-1)*10+6 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (10-1) = 9 by decide]
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2,d4] at b
  omega

/-- Two divisors contribute 4 + 8. -/
theorem lower_two (t : ℕ) : 12 * 9^t ≤ A (10^(t+1)-2) := by
  have ht : 0 < 10^t := by positivity
  let x := 5*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 10^(t+1)-2 = 2*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (2*x) (by omega) {x,2*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd x = 4 * 9^t := by
    unfold x
    rw [nines _ _ (by decide), show digProd (5-1) = 4 by decide]
  have d2 : digProd (2*x) = 8 * 9^t := by
    rw [show 2*x = (1*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (1-1) = 1 by decide]
  rw [sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2] at b
  omega

/-- Six divisors contribute 36 + 72 + 28 + 54 + 72 + 320. -/
theorem lower_six (t : ℕ) : 582 * 9^t ≤ A (6*10^(t+2)-12) := by
  have ht : 0 < 10^t := by positivity
  let x := 50*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 6*10^(t+2)-12 = 12*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (12*x) (by omega) {x,2*x,3*x,4*x,6*x,12*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨12,by omega⟩
    · exact ⟨6,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd (x) = 36 * 9^t := by
    rw [show x = (5*10^t-1)*10+9 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (5-1) = 4 by decide]
  have d2 : digProd (2*x) = 72 * 9^t := by
    rw [show 2*x = (10*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (10-1) = 9 by decide]
  have d3 : digProd (3*x) = 28 * 9^t := by
    rw [show 3*x = (15*10^t-1)*10+7 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (15-1) = 4 by decide]
  have d4 : digProd (4*x) = 54 * 9^t := by
    rw [show 4*x = (20*10^t-1)*10+6 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (20-1) = 9 by decide]
  have d6 : digProd (6*x) = 72 * 9^t := by
    rw [show 6*x = (30*10^t-1)*10+4 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (30-1) = 18 by decide]
  have d12 : digProd (12*x) = 320 * 9^t := by
    rw [show 12*x = (6*10^t-1)*100+88 by unfold x; omega,
      show (6*10^t-1)*100+88 = ((6*10^t-1)*10+8)*10+8 by omega,
      digProd_append (by omega) (by decide),digProd_append (by omega) (by decide),
      nines 6 t (by decide),
      show digProd (6-1) = 5 by decide]
    ring
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2,d3,d4,d6,d12] at b
  omega


theorem mid_eight (score : H3) {k : ℕ} (hk : k ∈ Icc 8 14) :
    IsRecord (8*10^k-2) := by
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
  rw [add_comm] at e
  subst k
  have p : 10^8 ≤ 10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,?_⟩
  intro m hm hi
  have h := score (t+2) (mem_Icc.mpr ⟨by omega,by omega⟩) m hm (by omega)
  rw [Nat.add_sub_cancel] at h
  have v : A m < 747 * 9^t := by
    refine h.trans_le (Nat.mul_le_mul_right _ ?_)
    split_ifs <;> omega
  have w := lower_eight (t+1)
  rw [pow_succ 9 t] at w
  exact v.trans_le (le_trans (by ring_nf; omega) w)

theorem mid_sixteen (score : H3) {k : ℕ} (hk : k ∈ Icc 8 14) :
    IsRecord (16*10^k-4) := by
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
  rw [add_comm] at e
  subst k
  have p : 10^8 ≤ 10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,?_⟩
  intro m hm hi
  have h := score (t+2) (mem_Icc.mpr ⟨by omega,by omega⟩) m hm (by omega)
  rw [Nat.add_sub_cancel] at h
  have v : A m < 1017 * 9^t := by
    refine h.trans_le (Nat.mul_le_mul_right _ ?_)
    split_ifs <;> omega
  have w := lower_sixteen (t+1)
  rw [pow_succ 9 t] at w
  exact v.trans_le (le_trans (by ring_nf; omega) w)

theorem mid_four (score : H3) {k : ℕ} (hk : k ∈ Icc 9 15) :
    IsRecord (10^k-4) := by
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 3≤k by omega)
  rw [add_comm] at e
  subst k
  have p : 10^8 ≤ 10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show t+3=t+2+1 by omega,pow_succ' 10 (t+2)]
  refine ⟨by omega,?_⟩
  intro m hm hi
  have h := score (t+2) (mem_Icc.mpr ⟨by omega,by omega⟩) m hm (by omega)
  rw [Nat.add_sub_cancel] at h
  have v : A m < 846 * 9^t := by
    refine h.trans_le (Nat.mul_le_mul_right _ ?_)
    split_ifs <;> omega
  have w := lower_four (t+1)
  rw [pow_succ' 10 (t+2)] at w
  rw [pow_succ 9 t] at w
  exact v.trans_le (le_trans (by ring_nf; omega) w)

theorem mid_six (score : H3) {k : ℕ} (hk : k ∈ Icc 8 14) :
    IsRecord (6*10^k-12) := by
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
  rw [add_comm] at e
  subst k
  have p : 10^8 ≤ 10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,?_⟩
  intro m hm hi
  have h := score (t+2) (mem_Icc.mpr ⟨by omega,by omega⟩) m hm (by omega)
  rw [Nat.add_sub_cancel] at h
  have v : A m < 582 * 9^t := by
    refine h.trans_le (Nat.mul_le_mul_right _ ?_)
    split_ifs <;> omega
  have w := lower_six t
  exact v.trans_le w

theorem mid_two (score : H3) {k : ℕ} (hk : k ∈ Icc 9 15) :
    IsRecord (10^k-2) := by
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 3≤k by omega)
  rw [add_comm] at e
  subst k
  have p : 10^8 ≤ 10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show t+3=t+2+1 by omega,pow_succ' 10 (t+2)]
  refine ⟨by omega,?_⟩
  intro m hm hi
  have h := score (t+2) (mem_Icc.mpr ⟨by omega,by omega⟩) m hm (by omega)
  rw [Nat.add_sub_cancel] at h
  have v : A m < 972 * 9^t := by
    refine h.trans_le (Nat.mul_le_mul_right _ ?_)
    split_ifs <;> omega
  have w := lower_two (t+2)
  rw [pow_succ' 10 (t+2)] at w
  rw [pow_add 9 t 2] at w
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a397260.main := by
  intro short bridge score far
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    by_cases a : k < 6
    · exact short.1 k a
    by_cases b : 15≤k
    · exact far.1 k b
    have cases : k=6 ∨ k=7 ∨ k ∈ Icc 8 14 := by rw [mem_Icc]; omega
    rcases cases with rfl|rfl|h
    · exact bridge.1.2.1
    · exact bridge.2.2.1
    exact mid_eight score h
  · intro k
    by_cases a : k < 6
    · exact short.2.1 k a
    by_cases b : 15≤k
    · exact far.2.1 k b
    have cases : k=6 ∨ k=7 ∨ k ∈ Icc 8 14 := by rw [mem_Icc]; omega
    rcases cases with rfl|rfl|h
    · exact bridge.1.2.2.2.2
    · exact bridge.2.2.2.2.2
    exact mid_sixteen score h
  · intro k hk
    by_cases a : k < 7
    · exact short.2.2.1 k hk a
    by_cases b : 16≤k
    · exact far.2.2.1 k b
    have cases : k=7 ∨ k=8 ∨ k ∈ Icc 9 15 := by rw [mem_Icc]; omega
    rcases cases with rfl|rfl|h
    · exact bridge.1.2.2.1
    · exact bridge.2.2.2.1
    exact mid_four score h
  · intro k hk
    by_cases a : k < 6
    · exact short.2.2.2.1 k hk a
    by_cases b : 15≤k
    · exact far.2.2.2.1 k b
    have cases : k=6 ∨ k=7 ∨ k ∈ Icc 8 14 := by rw [mem_Icc]; omega
    rcases cases with rfl|rfl|h
    · exact bridge.1.1
    · exact bridge.2.1
    exact mid_six score h
  · intro k hk
    by_cases a : k < 7
    · exact short.2.2.2.2 k hk a
    by_cases b : 16≤k
    · exact far.2.2.2.2 k b
    have cases : k=7 ∨ k=8 ∨ k ∈ Icc 9 15 := by rw [mem_Icc]; omega
    rcases cases with rfl|rfl|h
    · exact bridge.1.2.2.2.1
    · exact bridge.2.2.2.2.1
    exact mid_two score h

end OMA.R_oeis_a397260_R2

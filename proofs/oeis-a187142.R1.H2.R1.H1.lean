import OMAReductions.R_oeis_a187142_R1_H2_R1

-- Step oeis-a187142.R1.H2.R1.H1
-- Credit: @MMexicann

/-!
Prescribe a palindromic period with positive even entries as in the
continued fraction construction of Friesen and Barbero et al.
(arXiv:2405.06430, Theorem 2 and Remark 3). Here we give all parameters
explicitly and check the period using the complete quotients themselves.

The word uses the m digits 2, 4, ..., 2m. An initial digit t > 2m
and the final periodic digit 2t contribute exactly two further values.
This proves existence without any assertion about the least radicand.
-/

namespace Period187

noncomputable def expand (L : List ℕ) (x : ℝ) : ℝ :=
  L.foldr (fun (a : ℕ) (z : ℝ) => (a : ℝ) + z⁻¹) x

-- Wrapping the word by one even digit on each side preserves symmetry
-- and determinant one. Record half of the off-diagonal entry as b.
set_option maxHeartbeats 600000 in
theorem matrix_word (m : ℕ) :
    ∃ (L : List ℕ) (A b D : ℕ),
      (∀ a, a ∈ L ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ a = 2 * j) ∧
      0 < A ∧ 0 < D ∧ A * D = 4 * b ^ 2 + 1 ∧
      ∀ x : ℝ, 1 < x →
        expand L x = ((A : ℝ) * x + 2 * b) / (2 * (b : ℝ) * x + D) := by
  induction m with
  | zero =>
    refine ⟨[], 1, 0, 1, ?_, by decide, by decide, by decide, ?_⟩
    · intro a
      constructor
      · intro ha
        exact (List.not_mem_nil ha).elim
      · rintro ⟨j, hj, hj0, _⟩
        omega
    · intro x _
      simp [expand]
  | succ m ih =>
    obtain ⟨L, A, b, D, hL, hA, hD, hdet, hF⟩ := ih
    refine ⟨2 * (m + 1) :: (L ++ [2 * (m + 1)]),
      D + 8 * (m + 1) * b + 4 * (m + 1) ^ 2 * A,
      b + (m + 1) * A, A, ?_, by positivity, hA, ?_, ?_⟩
    · intro a
      rw [List.mem_cons, List.mem_append, List.mem_singleton, hL]
      constructor
      · rintro (ha | ⟨j, hj, hjm, ha⟩ | ha)
        · exact ⟨m + 1, by omega, le_rfl, ha⟩
        · exact ⟨j, hj, by omega, ha⟩
        · exact ⟨m + 1, by omega, le_rfl, ha⟩
      · rintro ⟨j, hj, hjm, ha⟩
        by_cases he : j = m + 1
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨j, hj, by omega, ha⟩)
    · calc
        (D + 8 * (m + 1) * b + 4 * (m + 1) ^ 2 * A) * A =
            A * D + 8 * (m + 1) * b * A + 4 * (m + 1) ^ 2 * A ^ 2 := by ring
        _ = 4 * (b + (m + 1) * A) ^ 2 + 1 := by rw [hdet]; ring
    · intro x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hd : (1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 < 2 * (m + 1))
      have hy : 1 < ((2 * (m + 1) : ℕ) : ℝ) + x⁻¹ := by
        linarith [inv_pos.mpr hx0]
      have hwrap (d : ℕ) :
          expand (d :: (L ++ [d])) x = (d : ℝ) + (expand L ((d : ℝ) + x⁻¹))⁻¹ := by
        simp only [expand, List.foldr_cons, List.foldr_append, List.foldr_nil]
      rw [hwrap, hF _ hy, inv_div]
      push_cast
      field_simp
      ring

theorem realize (m : ℕ) {A b D : ℕ} (hA : 0 < A) (hD : 0 < D)
    (hdet : A * D = 4 * b ^ 2 + 1) :
    ∃ k t : ℕ, 0 < k ∧ 2 * m < t ∧ Real.sqrt k = (t : ℝ) +
      (((A : ℝ) * (Real.sqrt k + t) + 2 * b) /
        (2 * (b : ℝ) * (Real.sqrt k + t) + D))⁻¹ := by
  let s := 2 * m + 1
  let t := b * D + s * A
  let k := t ^ 2 + D ^ 2 + 4 * s * b
  have ht : 2 * m < t := (Nat.lt_succ_self (2 * m)).trans_le
    ((Nat.le_mul_of_pos_right s hA).trans (Nat.le_add_left _ _))
  refine ⟨k, t, by unfold k; positivity, ht, ?_⟩
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt ht
  have h₁ : (A : ℝ) * D = 4 * (b : ℝ) ^ 2 + 1 := by exact_mod_cast hdet
  have h₂ : (t : ℝ) = (b : ℝ) * D + (s : ℝ) * A := by simp [t]
  have h₃ : Real.sqrt k ^ 2 = (t : ℝ) ^ 2 + (D : ℝ) ^ 2 + 4 * (s : ℝ) * b := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [k]
  have hpos : (A : ℝ) * (Real.sqrt k + t) + 2 * b ≠ 0 := by positivity
  rw [inv_div, ← sub_eq_iff_eq_add', eq_div_iff hpos]
  linear_combination (A : ℝ) * h₃ + (D : ℝ) * h₁ - 4 * (b : ℝ) * h₂

def occursAt (x : ℝ) (i : ℕ) (u : ℝ) : Prop :=
  ∃ p, GenContFract.IntFractPair.stream x i = some p ∧ (p.b : ℝ) = u

lemma occursAt_zero (x u : ℝ) :
    occursAt x 0 u ↔ (⌊x⌋ : ℝ) = u := by
  constructor
  · rintro ⟨p, hp, he⟩
    rw [GenContFract.IntFractPair.stream_zero] at hp
    cases Option.some.inj hp
    exact he
  · intro he
    exact ⟨GenContFract.IntFractPair.of x, rfl, he⟩

lemma occursAt_cons (a : ℕ) {x : ℝ} (hx : 1 < x) (u : ℝ) :
    occursAt ((a : ℝ) + x⁻¹) 0 u ↔ (a : ℝ) = u := by
  have hp : 0 < x⁻¹ := inv_pos.mpr (zero_lt_one.trans hx)
  have hz : ⌊x⁻¹⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hp.le, inv_lt_one_of_one_lt₀ hx⟩
  rw [occursAt_zero, Int.floor_natCast_add, hz, add_zero, Int.cast_natCast]

lemma occursAt_next (a : ℕ) {x : ℝ} (hx : 1 < x) (i : ℕ) (u : ℝ) :
    occursAt ((a : ℝ) + x⁻¹) (i + 1) u ↔ occursAt x i u := by
  have hp : 0 < x⁻¹ := inv_pos.mpr (zero_lt_one.trans hx)
  have hf : Int.fract ((a : ℝ) + x⁻¹) = x⁻¹ := by
    rw [Int.fract_natCast_add]
    exact Int.fract_eq_self.mpr ⟨hp.le, inv_lt_one_of_one_lt₀ hx⟩
  have hne : Int.fract ((a : ℝ) + x⁻¹) ≠ 0 := by rw [hf]; exact hp.ne'
  have hs := GenContFract.IntFractPair.stream_succ hne i
  rw [hf, inv_inv] at hs
  simp only [occursAt, hs]

lemma expand_longer_than_one {x : ℝ} (hx : 1 < x) {L : List ℕ}
    (hL : ∀ a ∈ L, 0 < a) : 1 < expand L x := by
  induction L with
  | nil => exact hx
  | cons a L ih =>
    have ha : (1 : ℝ) ≤ a := by
      exact_mod_cast Nat.succ_le_of_lt (hL a (List.mem_cons_self ..))
    have htail := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    exact ha.trans_lt (lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans htail)))

lemma occursAt_skip {x : ℝ} (hx : 1 < x) {L : List ℕ}
    (hL : ∀ a ∈ L, 0 < a) (i : ℕ) (u : ℝ) :
    occursAt (expand L x) (L.length + i) u ↔ occursAt x i u := by
  induction L with
  | nil => simp [expand]
  | cons a L ih =>
    have htail : ∀ b ∈ L, 0 < b := fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, Nat.add_right_comm L.length 1 i]
    exact (occursAt_next a (expand_longer_than_one hx htail) (L.length + i) u).trans
      (ih htail)

lemma occursAt_prefix {x : ℝ} (hx : 1 < x) {L : List ℕ}
    (hL : ∀ a ∈ L, 0 < a) (u : ℝ) :
    (∃ i < L.length, occursAt (expand L x) i u) ↔ ∃ a ∈ L, (a : ℝ) = u := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have htail : ∀ b ∈ L, 0 < b := fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have hgt := expand_longer_than_one hx htail
    constructor
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact ⟨a, List.mem_cons_self .., (occursAt_cons a hgt u).mp h⟩
      | succ i =>
        obtain ⟨b, hb, he⟩ := (ih htail).mp
          ⟨i, Nat.lt_of_succ_lt_succ hi, (occursAt_next a hgt i u).mp h⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, he⟩
    · rintro ⟨b, hb, he⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨0, Nat.succ_pos _, (occursAt_cons _ hgt u).mpr he⟩
      · obtain ⟨i, hi, h⟩ := (ih htail).mpr ⟨b, hb, he⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, (occursAt_next a hgt i u).mpr h⟩

lemma occursAt_period {x : ℝ} (hx : 1 < x) {P : List ℕ}
    (hP : ∀ a ∈ P, 0 < a) (hlen : 0 < P.length) (hfix : expand P x = x) (u : ℝ) :
    (∃ i, occursAt x i u) ↔ ∃ a ∈ P, (a : ℝ) = u := by
  have hw := occursAt_prefix hx hP u
  rw [hfix] at hw
  constructor
  · rintro ⟨i, hi⟩
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hl : i < P.length
      · exact hw.mp ⟨i, hl, hi⟩
      have hstep := occursAt_skip hx hP (i - P.length) u
      rw [hfix, Nat.add_sub_of_le (le_of_not_gt hl)] at hstep
      exact ih (i - P.length) (by omega) (hstep.mp hi)
  · intro hu
    obtain ⟨i, _, hi⟩ := hw.mpr hu
    exact ⟨i, hi⟩

lemma cfTerms_stream (k : ℕ) (u : ℝ) :
    u ∈ OMA.S_oeis_a187142.cfTerms k ↔ ∃ i, occursAt (Real.sqrt k) i u := by
  change u = (GenContFract.of (Real.sqrt k)).h ∨
      (∃ i p, (GenContFract.of (Real.sqrt k)).s.get? i = some p ∧ p.b = u) ↔ _
  constructor
  · rintro (hu | ⟨i, p, hp, rfl⟩)
    · exact ⟨0, (occursAt_zero _ _).mpr hu.symm⟩
    · obtain ⟨q, hq, he⟩ :=
        GenContFract.IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hp
      exact ⟨i + 1, q, hq, he⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Or.inl ((occursAt_zero _ _).mp hi).symm
    | succ i =>
      obtain ⟨p, hp, he⟩ := hi
      exact Or.inr ⟨i, _, GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hp, he⟩

theorem cf_period {k t : ℕ} {L : List ℕ} (hk : 0 < k) (ht : 0 < t)
    (hL : ∀ a ∈ L, 0 < a)
    (he : Real.sqrt k = (t : ℝ) + (expand L (Real.sqrt k + (t : ℝ)))⁻¹) :
    OMA.S_oeis_a187142.cfTerms k =
      insert (t : ℝ) (insert ((↑(2*t) : ℝ)) ((fun a : ℕ => (a : ℝ)) '' {a | a ∈ L})) := by
  let x := Real.sqrt k + (t : ℝ)
  have hx : 1 < x := by
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht)
    have hk' : 0 < Real.sqrt k := by positivity
    dsimp [x]
    linarith
  have hy : 1 < expand L x := expand_longer_than_one hx hL
  have hlast : expand [2*t] (expand L x) = x := by
    change ((2*t : ℕ) : ℝ) + (expand L (Real.sqrt k + (t : ℝ)))⁻¹ = Real.sqrt k + (t : ℝ)
    push_cast
    linarith only [he]
  have hfix : expand (L ++ [2*t]) (expand L x) = expand L x := by
    have happ : expand (L ++ [2*t]) (expand L x) = expand L (expand [2*t] (expand L x)) := by
      simp only [expand, List.foldr_append]
    rw [happ, hlast]
  have hP : ∀ a ∈ L ++ [2*t], 0 < a := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hL a h
    · rw [List.mem_singleton] at h
      rw [h]
      positivity
  ext u
  have hcyc := occursAt_period hy hP (by simp) hfix u
  rw [cfTerms_stream]
  change _ ↔ u = (t : ℝ) ∨ u = ((2*t : ℕ) : ℝ) ∨ ∃ a ∈ L, (a : ℝ) = u
  constructor
  · rintro ⟨i, hi⟩
    rw [he] at hi
    cases i with
    | zero => exact Or.inl ((occursAt_cons t hy u).mp hi).symm
    | succ i =>
      obtain ⟨a, ha, hu⟩ := hcyc.mp ⟨i, (occursAt_next t hy i u).mp hi⟩
      rcases List.mem_append.mp ha with h | h
      · exact Or.inr (Or.inr ⟨a, h, hu⟩)
      · rw [List.mem_singleton] at h
        exact Or.inr (Or.inl (h ▸ hu.symm))
  · intro hu
    rw [he]
    rcases hu with hu | hu
    · exact ⟨0, (occursAt_cons t hy u).mpr hu.symm⟩
    · have hmem : ∃ a ∈ L ++ [2*t], (a : ℝ) = u := by
        rcases hu with hu | ⟨a, ha, hu⟩
        · exact ⟨2*t, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hu.symm⟩
        · exact ⟨a, List.mem_append.mpr (Or.inl ha), hu⟩
      obtain ⟨i, hi⟩ := hcyc.mpr hmem
      exact ⟨i + 1, (occursAt_next t hy i u).mpr hi⟩

lemma count_digits {m t : ℕ} {L : List ℕ}
    (hL : ∀ a, a ∈ L ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ a = 2 * j) (ht : 2 * m < t) :
    (insert (t : ℝ) (insert ((2*t : ℕ) : ℝ)
      ((fun a : ℕ => (a : ℝ)) '' {a | a ∈ L}))).ncard = m + 2 := by
  let F : ℕ → ℝ := fun j ↦ ((2 * j : ℕ) : ℝ)
  let U := (Finset.Icc 1 m : Finset ℕ)
  have hf : Function.Injective F := by
    intro a b hab
    have h : 2 * a = 2 * b := Nat.cast_injective (R := ℝ) hab
    omega
  have he : (fun a : ℕ => (a : ℝ)) '' {a | a ∈ L} = F '' (U : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, hj, hjm, rfl⟩ := (hL a).mp ha
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj, hjm⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj, hjm⟩ := Finset.mem_Icc.mp hj
      exact ⟨2 * j, (hL _).mpr ⟨j, hj, hjm, rfl⟩, rfl⟩
  have ho : ∀ a : ℕ, 2 * m < a → (a : ℝ) ∉ F '' (U : Set ℕ) := by
    rintro a ha ⟨j, hj, h⟩
    have hja : 2 * j = a := Nat.cast_injective (R := ℝ) h
    have := (Finset.mem_Icc.mp hj).2
    omega
  have ht' : (t : ℝ) ∉ insert ((2 * t : ℕ) : ℝ) (F '' (U : Set ℕ)) := by
    rintro (h | h)
    · have h' : t = 2 * t := Nat.cast_injective (R := ℝ) h
      omega
    · exact ho t ht h
  have hfin := U.finite_toSet.image F
  rw [he, Set.ncard_insert_of_notMem ht' (hfin.insert _),
    Set.ncard_insert_of_notMem (ho (2*t) (by omega)) hfin,
    Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]
  unfold U
  rw [Nat.card_Icc]
  omega

theorem exists_card (m : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (OMA.S_oeis_a187142.cfTerms k).ncard = m + 2 := by
  obtain ⟨L, A, b, D, hL, hA, hD, hdet, hw⟩ := matrix_word m
  obtain ⟨k, t, hk, ht, he⟩ := realize m hA hD hdet
  have ht' : 0 < t := by omega
  have hx : 1 < Real.sqrt k + (t : ℝ) := by
    have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht')
    have hk' : 0 < Real.sqrt k := by positivity
    linarith
  have hpos : ∀ a ∈ L, 0 < a := by
    intro a ha
    obtain ⟨j, hj, _, ha⟩ := (hL a).mp ha
    omega
  rw [← hw _ hx] at he
  exact ⟨k, hk, (congrArg Set.ncard (cf_period hk ht' hpos he)).trans (count_digits hL ht)⟩

end Period187

theorem OMA.solution : OMA.R_oeis_a187142_R1_H2_R1.H1 := by
  intro n hn
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ n)] using Period187.exists_card (n - 2)

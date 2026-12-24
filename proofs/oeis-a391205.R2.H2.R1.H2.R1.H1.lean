import OMAReductions.R_oeis_a391205_R2_H2_R1_H2_R1

/-! Coefficient isolation and multinomial indexing follow the preceding four-digit proof. -/

open OMA.R_oeis_a391205_R2 Finset

private abbrev Positions := Σ _ : ℕ, Σ _ : ℕ, ℕ

private def terms (k : ℕ) : Finset Positions :=
  (range (k + 1)).sigma fun i =>
    (range (k - i + 1)).sigma fun j => range (k - i - j + 1)

private theorem mem_terms {k : ℕ} {u : Positions} :
    u ∈ terms k ↔ u.1 + u.2.1 + u.2.2 ≤ k := by
  simp only [terms, mem_sigma, mem_range]
  omega

private def coeff (a b c d k : ℕ) (u : Positions) : ℕ :=
  k.choose u.1 * (k - u.1).choose u.2.1 * (k - u.1 - u.2.1).choose u.2.2 *
    a ^ u.1 * b ^ u.2.1 * c ^ u.2.2 * d ^ (k - u.1 - u.2.1 - u.2.2)

private def place (p q r : ℕ) (u : Positions) : ℕ :=
  u.1 * r + u.2.1 * q + u.2.2 * p

private theorem expansion (a b c d p q r k : ℕ) :
    (a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d) ^ k =
      ∑ u ∈ terms k, coeff a b c d k u * 10 ^ place p q r u := by
  rw [show a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d =
    a * 10 ^ r + (b * 10 ^ q + (c * 10 ^ p + d)) by ring]
  simp only [terms, sum_sigma]
  rw [add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [add_pow]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro l _
  simp only [coeff, place, Nat.cast_id, mul_pow, ← pow_mul, pow_add]
  ring

private theorem coefficient_budget {a b c d k : ℕ}
    (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) (hd : d ≤ 9) (hk : k ≤ 7) :
    (∑ u ∈ terms k, coeff a b c d k u) < 10 ^ 11 := by
  have eq := expansion a b c d 0 0 0 k
  simp [place] at eq
  rw [← eq]
  exact ((Nat.pow_le_pow_left (by omega : a + b + c + d ≤ 36) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 36) hk)).trans_lt (by decide)

/-- A coefficient separated from its neighbors occupies its own decimal block. -/
private theorem isolated {ι : Type} [DecidableEq ι] (s : Finset ι) (f ex : ι → ℕ)
    {u : ι} (hu : u ∈ s) {w : ℕ} (budget : (∑ t ∈ s, f t) < 10 ^ w)
    (far : ∀ t ∈ s, t ≠ u → ex t + w ≤ ex u ∨ ex u + w ≤ ex t)
    (hit : 7 ∈ Nat.digits 10 (f u)) :
    7 ∈ Nat.digits 10 (∑ t ∈ s, f t * 10 ^ ex t) := by
  let low := (s.erase u).filter fun t => ex t < ex u
  let high := (s.erase u).filter fun t => ¬ ex t < ex u
  let l := ∑ t ∈ low, f t * 10 ^ ex t
  let h := ∑ t ∈ high, f t * 10 ^ (ex t - (ex u + w))
  have coeff_lt : f u < 10 ^ w := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hu).trans_lt budget
  have hfarLow (t : ι) (ht : t ∈ low) : ex t + w ≤ ex u := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    exact (far t ht' hne).resolve_right (by omega)
  have hfarHigh (t : ι) (ht : t ∈ high) : ex u + w ≤ ex t := by
    obtain ⟨he, hlt⟩ := mem_filter.mp ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp he
    have alt := far t ht' hne
    by_cases hw : w = 0
    · omega
    · exact alt.resolve_left (by omega)
  have low_lt : l < 10 ^ ex u := by
    by_cases hw : w ≤ ex u
    · have hsum : (∑ t ∈ low, f t) < 10 ^ w := by
        exact (sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_of_mem_erase (mem_filter.mp ht).1) (fun _ _ _ => Nat.zero_le _)).trans_lt budget
      calc
        l ≤ ∑ t ∈ low, f t * 10 ^ (ex u - w) := sum_le_sum fun t ht =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := hfarLow t ht; omega))
        _ = (∑ t ∈ low, f t) * 10 ^ (ex u - w) := by rw [sum_mul]
        _ < 10 ^ w * 10 ^ (ex u - w) :=
          Nat.mul_lt_mul_of_pos_right hsum (by positivity)
        _ = 10 ^ ex u := by rw [← pow_add]; congr 1; omega
    · have he : low = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have := hfarLow t ht
        omega
      simp [l, he]
  have high_eq : (∑ t ∈ high, f t * 10 ^ ex t) = 10 ^ (ex u + w) * h := by
    unfold h
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have eq : ex u + w + (ex t - (ex u + w)) = ex t := by have := hfarHigh t ht; omega
    conv_lhs => rw [← eq, pow_add]
    ring
  have eq : (∑ t ∈ s, f t * 10 ^ ex t) = l + 10 ^ ex u * (f u + 10 ^ w * h) := by
    rw [← sum_erase_add _ _ hu, ← sum_filter_add_sum_filter_not (s := s.erase u)
      (p := fun t => ex t < ex u)]
    change l + (∑ t ∈ high, f t * 10 ^ ex t) + f u * 10 ^ ex u = _
    rw [high_eq, pow_add]
    ring
  rw [eq, append_block low_lt, append_block coeff_lt]
  exact Or.inr (Or.inl hit)



private theorem weighted_sum_lt {ι : Type} [DecidableEq ι] {s t : Finset ι}
    (f ex : ι → ℕ) {z w : ℕ} (ht : t ⊆ s) (hcap : ∀ i ∈ t, ex i ≤ z)
    (budget : (∑ i ∈ s, f i) < 10 ^ w) :
    (∑ i ∈ t, f i * 10 ^ ex i) < 10 ^ (w + z) := by
  have fbound : (∑ i ∈ t, f i) < 10 ^ w :=
    (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)).trans_lt budget
  calc
    (∑ i ∈ t, f i * 10 ^ ex i) ≤ ∑ i ∈ t, f i * 10 ^ z :=
      sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hcap i hi))
    _ = (∑ i ∈ t, f i) * 10 ^ z := by rw [sum_mul]
    _ < 10 ^ w * 10 ^ z := Nat.mul_lt_mul_of_pos_right fbound (by positivity)
    _ = _ := by rw [pow_add]

private theorem scaled_sum {ι : Type} (s : Finset ι) (f ex : ι → ℕ) (b : ℕ)
    (hb : ∀ i ∈ s, b ≤ ex i) :
    (∑ i ∈ s, f i * 10 ^ ex i) = 10 ^ b * ∑ i ∈ s, f i * 10 ^ (ex i - b) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have eq : b + (ex i - b) = ex i := by have := hb i hi; omega
  conv_lhs => rw [← eq, pow_add]
  ring

/-- Extract a collection of adjacent decimal blocks when the other terms
are separated from its initial and final exponents. -/
private theorem group_digit {ι : Type} [DecidableEq ι] (s : Finset ι) (f ex : ι → ℕ)
    {L U w : ℕ} (hLU : L ≤ U) (hw : 0 < w) (budget : (∑ i ∈ s, f i) < 10 ^ w)
    (far : ∀ i ∈ s, ex i + w ≤ L ∨ (L ≤ ex i ∧ ex i ≤ U) ∨ U + w ≤ ex i)
    (hit : 7 ∈ Nat.digits 10
      (∑ i ∈ s.filter (fun i => L ≤ ex i ∧ ex i ≤ U), f i * 10 ^ (ex i - L))) :
    7 ∈ Nat.digits 10 (∑ i ∈ s, f i * 10 ^ ex i) := by
  let low := s.filter (fun i => ex i < L)
  let rest := s.filter (fun i => ¬ ex i < L)
  let mid := rest.filter (fun i => ¬ U < ex i)
  let high := rest.filter (fun i => U < ex i)
  let fAbs := fun i => f i * 10 ^ ex i
  let fMid := fun i => f i * 10 ^ (ex i - L)
  let highTail := ∑ i ∈ high, f i * 10 ^ (ex i - (U + w))
  have mid_def : mid = s.filter (fun i => L ≤ ex i ∧ ex i ≤ U) := by
    ext i
    simp only [mid, rest, mem_filter, not_lt]
    tauto
  have hmid_lo : ∀ i ∈ mid, L ≤ ex i := by
    rw [mid_def]
    exact fun i hi => (mem_filter.mp hi).2.1
  have hmid_hi : ∀ i ∈ mid, ex i ≤ U := by
    rw [mid_def]
    exact fun i hi => (mem_filter.mp hi).2.2
  have hlow : ∀ i ∈ low, ex i + w ≤ L := by
    intro i hi
    have ⟨hs, hl⟩ := mem_filter.mp hi
    rcases far i hs with h | ⟨h, _⟩ | h
    · exact h
    · omega
    · omega
  have hhigh : ∀ i ∈ high, U + w ≤ ex i := by
    intro i hi
    have ⟨hr, hh⟩ := mem_filter.mp hi
    have ⟨hs, hm⟩ := mem_filter.mp hr
    rcases far i hs with h | ⟨_, h⟩ | h
    · omega
    · omega
    · exact h
  have low_lt : (∑ i ∈ low, fAbs i) < 10 ^ L := by
    by_cases h : low.Nonempty
    · obtain ⟨i, hi⟩ := h
      have hwL : w ≤ L := by have := hlow i hi; omega
      have hb := weighted_sum_lt f ex (t := low) (z := L - w) (Finset.filter_subset _ _)
        (fun i hi => by have := hlow i hi; omega) budget
      simpa only [show w + (L - w) = L by omega] using hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty]
      positivity
  have mid_lt : (∑ i ∈ mid, fMid i) < 10 ^ (w + (U - L)) :=
    weighted_sum_lt f (fun i => ex i - L) (t := mid) (z := U - L)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun i hi => Nat.sub_le_sub_right (hmid_hi i hi) L) budget
  have mid_scale : (∑ i ∈ mid, fAbs i) = 10 ^ L * ∑ i ∈ mid, fMid i :=
    scaled_sum mid f ex L hmid_lo
  have high_scale : (∑ i ∈ high, fAbs i) = 10 ^ (U + w) * highTail :=
    scaled_sum high f ex (U + w) hhigh
  have high_place : 10 ^ (U + w) = 10 ^ L * 10 ^ (w + (U - L)) := by
    rw [← pow_add, show L + (w + (U - L)) = U + w by omega]
  have pieces : (∑ i ∈ s, fAbs i) =
      (∑ i ∈ low, fAbs i) + ((∑ i ∈ mid, fAbs i) + (∑ i ∈ high, fAbs i)) := by
    have eq1 := (sum_filter_add_sum_filter_not (s := s) (p := fun i => ex i < L) fAbs).symm
    have eq2 := (sum_filter_add_sum_filter_not (s := rest) (p := fun i => ¬ U < ex i) fAbs).symm
    simpa [low, rest, mid, high] using eq1.trans (congrArg ((∑ i ∈ low, fAbs i) + ·) eq2)
  change 7 ∈ Nat.digits 10 (∑ i ∈ s, fAbs i)
  rw [pieces, mid_scale, high_scale, high_place]
  rw [show 10 ^ L * (∑ i ∈ mid, fMid i) +
      10 ^ L * 10 ^ (w + (U - L)) * highTail =
      10 ^ L * ((∑ i ∈ mid, fMid i) +
      10 ^ (w + (U - L)) * highTail) by ring]
  rw [append_block low_lt, append_block mid_lt]
  exact Or.inr (Or.inl (by simpa only [fMid, mid_def] using hit))


/-- Open interval of decimal exponents around a chosen center. -/
private def near (center width exponent : ℕ) : Prop :=
  center < exponent + width ∧ exponent < center + width

private instance (center width exponent : ℕ) : Decidable (near center width exponent) :=
  inferInstanceAs (Decidable (center < exponent + width ∧ exponent < center + width))

private def cubicIndex (i : Fin 7) : Positions :=
  match i.val with
  | 0 => ⟨0, 1, 0⟩
  | 1 => ⟨1, 0, 0⟩
  | 2 => ⟨0, 1, 1⟩
  | 3 => ⟨1, 0, 1⟩
  | 4 => ⟨0, 2, 0⟩
  | 5 => ⟨1, 1, 0⟩
  | _ => ⟨2, 0, 0⟩

private def admissiblePair (i j : Fin 7) : Bool :=
  (i == 1 && j == 2) || (i == 1 && j == 4) || (i == 3 && j == 4)

private theorem pair_geometry {p q r : ℕ} (_hp : 1000 ≤ p) (hq : p + 1000 ≤ q)
    (hr : q + 1000 ≤ r) {i j : Fin 7} (hij : i < j)
    (hi : near (3 * p) 132 (place p q r (cubicIndex i)))
    (hj : near (3 * p) 132 (place p q r (cubicIndex j))) : admissiblePair i j = true := by
  fin_cases i <;> fin_cases j <;> norm_num [near, place, cubicIndex, admissiblePair] at * <;>
    first | decide | omega

private def cubicLayouts : Finset (Finset (Fin 7)) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {1, 2}, {1, 4}, {3, 4}}

set_option maxHeartbeats 0 in
private theorem layout_table : ∀ s : Finset (Fin 7),
    (∀ i ∈ s, ∀ j ∈ s, i < j → admissiblePair i j = true) → s ∈ cubicLayouts := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem layout_card : ∀ s : Finset (Fin 7), s ∈ cubicLayouts → s.card ≤ 2 := by
  decide +kernel

private theorem cubic_layout {p q r w : ℕ} (hp : 1000 ≤ p) (hq : p + 1000 ≤ q)
    (hr : q + 1000 ≤ r) (hw : w ≤ 132) :
    (univ.filter fun i => near (3 * p) w (place p q r (cubicIndex i))) ∈ cubicLayouts := by
  apply layout_table
  intro i hi j hj order
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  unfold near at hi' hj'
  exact pair_geometry hp hq hr order (by unfold near; omega) (by unfold near; omega)

private theorem pick_window {ι : Type} [DecidableEq ι] (s : Finset ι) (ex : ι → ℕ) {center : ℕ}
    (hcard : s.card ≤ 2) :
    ∃ w ∈ ({22, 66, 110} : Finset ℕ), ∀ t ∈ s,
      near center w (ex t) ∨ ¬ near center (w + 22) (ex t) := by
  classical
  by_contra! h
  obtain ⟨a, ha, ha1, ha2⟩ := h 22 (by decide)
  obtain ⟨b, hb, hb1, hb2⟩ := h 66 (by decide)
  obtain ⟨c, hc', hc1, hc2⟩ := h 110 (by decide)
  have unequal {x y i j : ℕ} (hij : i + 22 ≤ j)
      (hx : near center (i + 22) x) (hy : ¬ near center j y) : x ≠ y := by
    unfold near at hx hy
    rintro rfl
    apply hy
    omega
  have ab : a ≠ b := fun eq => unequal (by decide : 22 + 22 ≤ 66) ha2 hb1 (congrArg ex eq)
  have ac : a ≠ c := fun eq => unequal (by decide : 22 + 22 ≤ 110) ha2 hc1 (congrArg ex eq)
  have bc : b ≠ c := fun eq => unequal (by decide : 66 + 22 ≤ 110) hb2 hc1 (congrArg ex eq)
  have sub : ({a, b, c} : Finset ι) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [card_insert_of_notMem (by simp [ab, ac]), card_insert_of_notMem (by simp [bc]),
    card_singleton] at card
  omega

private theorem place_lower {p q r : ℕ} (hpq : p ≤ q) (hpr : p ≤ r) (u : Positions) :
    (u.1 + u.2.1 + u.2.2) * p ≤ place p q r u := by
  unfold place
  rw [add_mul, add_mul]
  exact Nat.add_le_add_right
    (add_le_add (Nat.mul_le_mul_left _ hpr) (Nat.mul_le_mul_left _ hpq)) _

private theorem place_extra {p q r : ℕ} (hpq : p ≤ q) (hpr : p ≤ r) (u : Positions) :
    place p q r u = (u.1 + u.2.1 + u.2.2) * p + u.1 * (r - p) + u.2.1 * (q - p) := by
  have rq : p + (q - p) = q := by omega
  have rr : p + (r - p) = r := by omega
  unfold place
  conv_lhs => rw [← rq, ← rr]
  ring

private theorem cubic_position {p q r : ℕ} (hp : 1000 ≤ p) (hq : p + 1000 ≤ q)
    (hr : q + 1000 ≤ r) {u : Positions} (hu : near (3 * p) 132 (place p q r u)) :
    u = ⟨0, 0, 3⟩ ∨ ∃ i : Fin 7, u = cubicIndex i := by
  have low := place_lower (by omega : p ≤ q) (by omega : p ≤ r) u
  have hgrade : u.1 + u.2.1 + u.2.2 ≤ 3 := by
    by_contra! h
    have mul := Nat.mul_le_mul_right p h
    unfold near at hu
    omega
  by_cases h : u.1 + u.2.1 + u.2.2 = 3
  · have zero : u.1 = 0 ∧ u.2.1 = 0 := by
      have ex := place_extra (by omega : p ≤ q) (by omega : p ≤ r) u
      rw [h] at ex
      unfold near at hu
      by_cases hi : u.1 = 0
      · refine ⟨hi, ?_⟩
        by_contra hj
        have lb := Nat.le_mul_of_pos_left (q - p) (Nat.pos_of_ne_zero hj)
        omega
      · have lb := Nat.le_mul_of_pos_left (r - p) (Nat.pos_of_ne_zero hi)
        omega
    obtain ⟨i, j, l⟩ := u
    simp only at zero h
    rcases zero with ⟨rfl, rfl⟩
    have : l = 3 := by omega
    simp [this]
  · obtain ⟨i, j, l⟩ := u
    simp only at hgrade h
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    have hl : l ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases l
    all_goals first
      | exact Or.inr ⟨0, rfl⟩
      | exact Or.inr ⟨1, rfl⟩
      | exact Or.inr ⟨2, rfl⟩
      | exact Or.inr ⟨3, rfl⟩
      | exact Or.inr ⟨4, rfl⟩
      | exact Or.inr ⟨5, rfl⟩
      | exact Or.inr ⟨6, rfl⟩
      | norm_num [near, place] at hu <;> omega


set_option maxHeartbeats 0 in
private theorem edge_cert : ∀ a b : Fin 9,
    (a.val = 0 ∧ (b.val = 1 ∨ b.val = 3)) ∨
      ∃ k : Fin 14, let n := k.val + 1
        7 ∈ Nat.digits 10 ((a.val + 1) ^ n) ∨
        7 ∈ Nat.digits 10 (n * (b.val + 1) * (a.val + 1) ^ (n - 1)) := by
  decide +kernel

private def quadraticCenter (k : ℕ) : ℕ := 16 * k.choose 2

set_option maxHeartbeats 0 in
private theorem quadratic_local : ∀ digit : Fin 3, ∀ x : Fin 7,
    ∃ k : Fin 13, let n := k.val + 2
      7 ∈ Nat.digits 10 (quadraticCenter n * 10 ^ 3 + n * 2 ^ digit.val * 10 ^ x.val) := by
  decide +kernel

private def cubicCenter (k : ℕ) : ℕ := coeff 1 2 2 1 k ⟨0, 0, 3⟩

private def cubicNeighbor (i : Fin 7) (k : ℕ) : ℕ := coeff 1 2 2 1 k (cubicIndex i)

private theorem cubic_center_hit : 7 ∈ Nat.digits 10 (cubicCenter 9) := by decide

private theorem quadratic_center_hit : 7 ∈ Nat.digits 10 (quadraticCenter 9) := by decide

set_option maxHeartbeats 0 in
private theorem cubic_single_local : ∀ i : Fin 7, ∀ x : Fin 7,
    (i ≠ 0 ∨ x ≠ 4) →
    ∃ k : Fin 12, let n := k.val + 3
      7 ∈ Nat.digits 10 (cubicCenter n * 10 ^ 3 + cubicNeighbor i n * 10 ^ x.val) := by
  decide +kernel

private def pairLeft (t : Fin 3) : Fin 7 := ![1, 1, 3] t

private def pairRight (t : Fin 3) : Fin 7 := ![2, 4, 4] t

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cubic_pair_local : ∀ t : Fin 3, ∀ x y : Fin 13,
    ¬ ((t = 0 ∧ x = 8 ∧ y = 7) ∨ (t = 1 ∧ x = 7 ∧ y = 7)) →
    ∃ k : Fin 12, let n := k.val + 3
      7 ∈ Nat.digits 10 (cubicCenter n * 10 ^ 6 +
        cubicNeighbor (pairLeft t) n * 10 ^ x.val + cubicNeighbor (pairRight t) n * 10 ^ y.val) := by
  decide +kernel

private theorem cubic_coefficient_bound : ∀ i : Fin 7, ∀ k : Fin 15,
    cubicCenter k.val ≤ 3000 ∧ cubicNeighbor i k.val ≤ 750 := by
  decide +kernel

private theorem quadratic_coefficient_bound : ∀ k : Fin 15, quadraticCenter k.val ≤ 1500 := by
  decide +kernel


private theorem position_top {k p q r : ℕ} (hpr : p ≤ r) (hqr : q ≤ r)
    {u : Positions} (hu : u ∈ terms k) : place p q r u ≤ k * r := by
  have hg := mem_terms.mp hu
  unfold place
  calc
    _ ≤ u.1 * r + u.2.1 * r + u.2.2 * r := by
      gcongr
    _ = (u.1 + u.2.1 + u.2.2) * r := by ring
    _ ≤ k * r := Nat.mul_le_mul_right _ hg

private def actual (rev : Bool) (k r v : ℕ) : ℕ := if rev then k * r - v else v

private theorem actual_near (rev : Bool) {k r center e w : ℕ}
    (hc : center ≤ k * r) (he : e ≤ k * r) :
    near (actual rev k r center) w (actual rev k r e) ↔ near center w e := by
  cases rev <;> simp [actual, near] <;> omega

private def orientedBase (rev : Bool) (a b c d p q r : ℕ) : ℕ :=
  if rev then d * 10 ^ r + c * 10 ^ (r - p) + b * 10 ^ (r - q) + a
  else a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d

private theorem polynomial_power (a b c d k : ℕ) :
    (a + b + c + d) ^ k = ∑ u ∈ terms k, coeff a b c d k u := by
  rw [show a + b + c + d = a + (b + (c + d)) by ring]
  simp only [terms, sum_sigma]
  rw [add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [add_pow]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro l _
  simp only [coeff, Nat.cast_id]
  ring

private theorem oriented_expansion (rev : Bool) (a b c d p q r k : ℕ)
    (hpr : p ≤ r) (hqr : q ≤ r) :
    orientedBase rev a b c d p q r ^ k =
      ∑ u ∈ terms k, coeff a b c d k u * 10 ^ actual rev k r (place p q r u) := by
  cases rev
  · exact expansion a b c d p q r k
  · change (d * 10 ^ r + c * 10 ^ (r - p) + b * 10 ^ (r - q) + a) ^ k = _
    rw [show d * 10 ^ r + c * 10 ^ (r - p) + b * 10 ^ (r - q) + a =
      a + b * 10 ^ (r - q) + c * 10 ^ (r - p) + d * 10 ^ r by ring, polynomial_power]
    apply sum_congr rfl
    intro u hu
    have hg := mem_terms.mp hu
    have qp : r - q + q = r := by omega
    have pp : r - p + p = r := by omega
    have ex : u.2.1 * (r - q) + u.2.2 * (r - p) + (k - u.1 - u.2.1 - u.2.2) * r =
        k * r - place p q r u := by
      have sum_ex :
          u.2.1 * (r - q) + u.2.2 * (r - p) + (k - u.1 - u.2.1 - u.2.2) * r +
            place p q r u = k * r := by
        calc
          _ = (u.1 + u.2.1 + u.2.2 + (k - u.1 - u.2.1 - u.2.2)) * r := by
            unfold place
            calc
              _ = u.1 * r + u.2.1 * (r - q + q) + u.2.2 * (r - p + p) +
                  (k - u.1 - u.2.1 - u.2.2) * r := by ring
              _ = _ := by rw [qp, pp]; ring
          _ = _ := by congr 1; omega
      omega
    simp [actual, coeff, mul_pow, ← pow_mul]
    rw [← ex]
    simp only [pow_add, Nat.mul_comm (r - q) u.2.1, Nat.mul_comm (r - p) u.2.2,
      Nat.mul_comm r (k - u.1 - u.2.1 - u.2.2)]
    ring

private theorem reverse_base (a b c d p q r : ℕ) (hpr : p ≤ r) (hqr : q ≤ r) :
    orientedBase true d c b a (r - q) (r - p) r = orientedBase false a b c d p q r := by
  change a * 10 ^ r + b * 10 ^ (r - (r - q)) + c * 10 ^ (r - (r - p)) + d = _
  rw [Nat.sub_sub_self hpr, Nat.sub_sub_self hqr]
  rfl

private theorem full_budget {a b c d k : ℕ} (ha : a ≤ 9) (hb : b ≤ 9)
    (hc : c ≤ 9) (hd : d ≤ 9) (hk : k ≤ 14) :
    (∑ u ∈ terms k, coeff a b c d k u) < 10 ^ 22 := by
  rw [← polynomial_power]
  exact ((Nat.pow_le_pow_left (by omega : a + b + c + d ≤ 36) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 36) hk)).trans_lt (by decide)

private theorem window_hit {ι : Type} [DecidableEq ι] (s : Finset ι) (f ex : ι → ℕ)
    {C w : ℕ} (hw : 0 < w) (hC : w ≤ C) (budget : (∑ i ∈ s, f i) < 10 ^ 22)
    (gap : ∀ i ∈ s, near C w (ex i) ∨ ¬ near C (w + 22) (ex i))
    (hit : 7 ∈ Nat.digits 10
      (∑ i ∈ s.filter (fun i => near C w (ex i)), f i * 10 ^ (ex i - (C - w + 1)))) :
    7 ∈ Nat.digits 10 (∑ i ∈ s, f i * 10 ^ ex i) := by
  have g (i : ι) : near C w (ex i) ↔ C - w + 1 ≤ ex i ∧ ex i ≤ C + w - 1 := by
    unfold near
    omega
  apply group_digit s f ex (L := C - w + 1) (U := C + w - 1) (by omega) (by decide) budget
  · intro i hi
    rcases gap i hi with h | h
    · exact Or.inr (Or.inl ((g i).mp h))
    · unfold near at h
      omega
  · have eq : s.filter (fun i => near C w (ex i)) =
        s.filter (fun i => C - w + 1 ≤ ex i ∧ ex i ≤ C + w - 1) := by
      ext i
      simp only [mem_filter, g]
    simpa only [eq] using hit


private theorem shift_hit (L n : ℕ) :
    7 ∈ Nat.digits 10 (10 ^ L * n) ↔ 7 ∈ Nat.digits 10 n := by
  have zero : 7 ∉ Nat.digits 10 0 := by decide
  simpa only [zero_add, zero, false_or] using
    (append_block (x := 0) (u := n) (d := L) (by positivity))

private theorem scale_term {L x : ℕ} (a : ℕ) (h : L ≤ x) :
    10 ^ L * (a * 10 ^ (x - L)) = a * 10 ^ x := by
  rw [mul_left_comm, ← pow_add, show L + (x - L) = x by omega]

private theorem shift_pair {A B C x L : ℕ} (hC : L ≤ C) (hx : L ≤ x)
    (hit : 7 ∈ Nat.digits 10 (A * 10 ^ (C - L) + B * 10 ^ (x - L))) :
    7 ∈ Nat.digits 10 (A * 10 ^ C + B * 10 ^ x) := by
  simpa only [mul_add, scale_term A hC, scale_term B hx] using (shift_hit L _).mpr hit

private theorem shift_triple {A B D C x y L : ℕ} (hC : L ≤ C) (hx : L ≤ x) (hy : L ≤ y)
    (hit : 7 ∈ Nat.digits 10
      (A * 10 ^ (C - L) + B * 10 ^ (x - L) + D * 10 ^ (y - L))) :
    7 ∈ Nat.digits 10 (A * 10 ^ C + B * 10 ^ x + D * 10 ^ y) := by
  simpa only [mul_add, scale_term A hC, scale_term B hx, scale_term D hy] using (shift_hit L _).mpr hit

private theorem isolate_first_pair {A B C x : ℕ} (budget : A + B < 10 ^ 4)
    (far : x + 4 ≤ C ∨ C + 4 ≤ x) (hit : 7 ∈ Nat.digits 10 A) :
    7 ∈ Nat.digits 10 (A * 10 ^ C + B * 10 ^ x) := by
  let f : Fin 2 → ℕ := ![A, B]
  let ex : Fin 2 → ℕ := ![C, x]
  have hit' := isolated (ι := Fin 2) (u := 0) (w := 4) univ f ex (mem_univ _)
    (by simpa [f, Fin.sum_univ_two] using budget)
    (by intro i _ ne; fin_cases i <;> simp_all [ex]) hit
  simpa [f, ex, Fin.sum_univ_two] using hit'

private theorem isolate_first_triple {A B D C x y : ℕ} (budget : A + B + D < 10 ^ 4)
    (farx : x + 4 ≤ C ∨ C + 4 ≤ x) (fary : y + 4 ≤ C ∨ C + 4 ≤ y)
    (hit : 7 ∈ Nat.digits 10 A) :
    7 ∈ Nat.digits 10 (A * 10 ^ C + B * 10 ^ x + D * 10 ^ y) := by
  let f : Fin 3 → ℕ := ![A, B, D]
  let ex : Fin 3 → ℕ := ![C, x, y]
  have hit' := isolated (ι := Fin 3) (u := 0) (w := 4) univ f ex (mem_univ _)
    (by simpa [f, Fin.sum_univ_three] using budget)
    (by intro i _ ne; fin_cases i <;> simp_all [ex]) hit
  simpa [f, ex, Fin.sum_univ_three] using hit'

private theorem keep_pair {A B D C x y : ℕ} (budget : A + B + D < 10 ^ 4)
    (far : y + 4 ≤ min C x ∨ max C x + 4 ≤ y)
    (hit : 7 ∈ Nat.digits 10 (A * 10 ^ C + B * 10 ^ x)) :
    7 ∈ Nat.digits 10 (A * 10 ^ C + B * 10 ^ x + D * 10 ^ y) := by
  let f : Fin 3 → ℕ := ![A, B, D]
  let ex : Fin 3 → ℕ := ![C, x, y]
  let L := min C x
  let U := max C x
  have loC : L ≤ C := min_le_left _ _
  have lox : L ≤ x := min_le_right _ _
  have hiC : C ≤ U := le_max_left _ _
  have hix : x ≤ U := le_max_right _ _
  have sep : y + 4 ≤ L ∨ U + 4 ≤ y := far
  have eq : (univ : Finset (Fin 3)).filter (fun i => L ≤ ex i ∧ ex i ≤ U) = {0, 1} := by
    ext i
    fin_cases i <;> simp [ex, loC, lox, hiC, hix] <;> omega
  have normalized : 7 ∈ Nat.digits 10 (A * 10 ^ (C - L) + B * 10 ^ (x - L)) := by
    apply (shift_hit L _).mp
    simpa only [mul_add, scale_term A loC, scale_term B lox] using hit
  have result := group_digit (ι := Fin 3) univ f ex (L := L) (U := U) (w := 4)
    (loC.trans hiC) (by decide) (by simpa [f, Fin.sum_univ_three] using budget)
    (by intro i _; fin_cases i <;> simp [ex, loC, lox, hiC, hix] <;> omega)
    (by simpa [eq, f, ex] using normalized)
  simpa [f, ex, Fin.sum_univ_three] using result

private theorem quadratic_pair_hit (C x : ℕ) {digit : ℕ}
    (hC : 3 ≤ C) (hd : ∃ t : Fin 3, digit = 2 ^ t.val) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 14 ∧
      7 ∈ Nat.digits 10 (quadraticCenter k * 10 ^ C + k * digit * 10 ^ x) := by
  obtain ⟨d, rfl⟩ := hd
  by_cases close : near C 4 x
  · unfold near at close
    let z : Fin 7 := ⟨x - (C - 3), by omega⟩
    obtain ⟨k, hit⟩ := quadratic_local d z
    refine ⟨k.val + 2, by omega, by omega, shift_pair (L := C - 3) (by omega) (by omega) ?_⟩
    simpa only [show C - (C - 3) = 3 by omega] using hit
  · refine ⟨9, by decide, by decide, isolate_first_pair ?_ ?_ quadratic_center_hit⟩
    · revert d
      decide
    · unfold near at close
      omega

private theorem cubic_single_hit (i : Fin 7) (C x : ℕ) (hC : 3 ≤ C)
    (good : i ≠ 0 ∨ x ≠ C + 1) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 14 ∧
      7 ∈ Nat.digits 10 (cubicCenter k * 10 ^ C + cubicNeighbor i k * 10 ^ x) := by
  by_cases close : near C 4 x
  · unfold near at close
    let z : Fin 7 := ⟨x - (C - 3), by omega⟩
    have good' : i ≠ 0 ∨ z ≠ 4 := by
      rcases good with hi | hx
      · exact Or.inl hi
      · right
        intro hz
        have he : x - (C - 3) = 4 := congrArg Fin.val hz
        omega
    obtain ⟨k, hit⟩ := cubic_single_local i z good'
    refine ⟨k.val + 3, by omega, by omega, shift_pair (L := C - 3) (by omega) (by omega) ?_⟩
    simpa only [show C - (C - 3) = 3 by omega] using hit
  · have hb : cubicCenter 9 ≤ 3000 ∧ cubicNeighbor i 9 ≤ 750 := cubic_coefficient_bound i 9
    refine ⟨9, by decide, by decide, isolate_first_pair (by omega) ?_ cubic_center_hit⟩
    unfold near at close
    omega

private theorem cubic_double_hit (t : Fin 3) (C x y : ℕ) (hC : 6 ≤ C)
    (good : ¬ ((t = 0 ∧ x = C + 2 ∧ y = C + 1) ∨ (t = 1 ∧ x = C + 1 ∧ y = C + 1))) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 14 ∧
      7 ∈ Nat.digits 10 (cubicCenter k * 10 ^ C +
        cubicNeighbor (pairLeft t) k * 10 ^ x + cubicNeighbor (pairRight t) k * 10 ^ y) := by
  have sum_bound (k : ℕ) (hk : k ≤ 14) :
      cubicCenter k + cubicNeighbor (pairLeft t) k + cubicNeighbor (pairRight t) k < 10 ^ 4 := by
    have b1 := cubic_coefficient_bound (pairLeft t) ⟨k, by omega⟩
    have b2 := cubic_coefficient_bound (pairRight t) ⟨k, by omega⟩
    change cubicCenter k ≤ 3000 ∧ cubicNeighbor (pairLeft t) k ≤ 750 at b1
    change cubicCenter k ≤ 3000 ∧ cubicNeighbor (pairRight t) k ≤ 750 at b2
    omega
  have left_ne : pairLeft t ≠ 0 := by fin_cases t <;> decide
  have right_ne : pairRight t ≠ 0 := by fin_cases t <;> decide
  by_cases both : near C 7 x ∧ near C 7 y
  · have ⟨hl, hr⟩ := both
    unfold near at hl hr
    let l : Fin 13 := ⟨x - (C - 6), by omega⟩
    let r : Fin 13 := ⟨y - (C - 6), by omega⟩
    have hg : ¬ ((t = 0 ∧ l = 8 ∧ r = 7) ∨ (t = 1 ∧ l = 7 ∧ r = 7)) := by
      intro hb
      apply good
      rcases hb with ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩
      · have ex : x - (C - 6) = 8 := congrArg Fin.val hx
        have ey : y - (C - 6) = 7 := congrArg Fin.val hy
        exact Or.inl ⟨h, by omega, by omega⟩
      · have ex : x - (C - 6) = 7 := congrArg Fin.val hx
        have ey : y - (C - 6) = 7 := congrArg Fin.val hy
        exact Or.inr ⟨h, by omega, by omega⟩
    obtain ⟨k, hit⟩ := cubic_pair_local t l r hg
    refine ⟨k.val + 3, by omega, by omega, shift_triple (L := C - 6) (by omega) (by omega) (by omega) ?_⟩
    simpa only [show C - (C - 6) = 6 by omega] using hit
  · by_cases hx : near C 4 x
    · have hnot : ¬ near C 7 y := by unfold near at *; omega
      obtain ⟨k, hk, hk14, hit⟩ := cubic_single_hit (pairLeft t) C x (by omega) (Or.inl left_ne)
      refine ⟨k, hk, hk14, keep_pair (sum_bound k hk14) ?_ hit⟩
      unfold near at hx hnot
      omega
    · by_cases hy : near C 4 y
      · have hnot : ¬ near C 7 x := by unfold near at *; omega
        obtain ⟨k, hk, hk14, hit⟩ := cubic_single_hit (pairRight t) C y (by omega) (Or.inl right_ne)
        have r := keep_pair (A := cubicCenter k) (B := cubicNeighbor (pairRight t) k)
          (D := cubicNeighbor (pairLeft t) k) (y := x)
          (by have hb := sum_bound k hk14; omega) (by unfold near at hy hnot; omega) hit
        exact ⟨k, hk, hk14, by simpa only [add_assoc, add_comm, add_left_comm] using r⟩
      · refine ⟨9, by decide, by decide, isolate_first_triple (sum_bound 9 (by decide)) ?_ ?_ cubic_center_hit⟩
        · unfold near at hx; omega
        · unfold near at hy; omega


private theorem cubic_layout_hit (s : Finset (Fin 7)) (C : ℕ) (ex : Fin 7 → ℕ)
    (hC : 6 ≤ C) (layout : s ∈ cubicLayouts)
    (h0 : 0 ∈ s → ex 0 ≠ C + 1)
    (h12 : 1 ∈ s → 2 ∈ s → ¬ (ex 1 = C + 2 ∧ ex 2 = C + 1))
    (h14 : 1 ∈ s → 4 ∈ s → ¬ (ex 1 = C + 1 ∧ ex 4 = C + 1)) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 14 ∧
      7 ∈ Nat.digits 10 (cubicCenter k * 10 ^ C + ∑ i ∈ s, cubicNeighbor i k * 10 ^ ex i) := by
  have single {i : Fin 7} (eq : s = {i}) :
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ 14 ∧
        7 ∈ Nat.digits 10 (cubicCenter k * 10 ^ C + ∑ j ∈ s, cubicNeighbor j k * 10 ^ ex j) := by
    have good : i ≠ 0 ∨ ex i ≠ C + 1 := by
      by_cases hi : i = 0
      · subst i
        exact Or.inr (h0 (by simp [eq]))
      · exact Or.inl hi
    simpa only [eq, sum_singleton] using cubic_single_hit i C (ex i) (by omega) good
  have pair (t : Fin 3) (eq : s = {pairLeft t, pairRight t}) :
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ 14 ∧
        7 ∈ Nat.digits 10 (cubicCenter k * 10 ^ C + ∑ j ∈ s, cubicNeighbor j k * 10 ^ ex j) := by
    have good : ¬ ((t = 0 ∧ ex (pairLeft t) = C + 2 ∧ ex (pairRight t) = C + 1) ∨
        (t = 1 ∧ ex (pairLeft t) = C + 1 ∧ ex (pairRight t) = C + 1)) := by
      rintro (⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩)
      · exact h12 (by simp [eq, pairLeft]) (by simp [eq, pairRight]) ⟨h, h'⟩
      · exact h14 (by simp [eq, pairLeft]) (by simp [eq, pairRight]) ⟨h, h'⟩
    have distinct : pairLeft t ≠ pairRight t := by fin_cases t <;> decide
    simpa only [eq, sum_pair distinct, ← add_assoc] using
      cubic_double_hit t C (ex (pairLeft t)) (ex (pairRight t)) hC good
  simp only [cubicLayouts, mem_insert, mem_singleton] at layout
  rcases layout with h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨9, by decide, by decide, ?_⟩
    simpa [h, mul_comm] using (shift_hit C _).mpr cubic_center_hit
  · exact single h
  · exact single h
  · exact single h
  · exact single h
  · exact single h
  · exact single h
  · exact single h
  · exact pair 0 h
  · exact pair 1 h
  · exact pair 2 h

private def shifted (rev : Bool) (C e d : ℕ) : Prop :=
  if rev then e + d = C else e = C + d

private def cubicExceptional (rev : Bool) (p q r : ℕ) : Prop :=
  shifted rev (3 * p) q 1 ∨
    (shifted rev (3 * p) r 2 ∧ shifted rev (3 * p) (q + p) 1) ∨
    (shifted rev (3 * p) r 1 ∧ shifted rev (3 * p) (2 * q) 1)

private def relative (rev : Bool) (C w v : ℕ) : ℕ :=
  if rev then C + w - 1 - v else v + w - 1 - C

private theorem arithmetic_relative (rev : Bool) {k r C w v : ℕ}
    (hc : C ≤ k * r) (_hv : v ≤ k * r) (_hw : 0 < w)
    (hcw : w ≤ actual rev k r C) (hn : near C w v) :
    actual rev k r v - (actual rev k r C - w + 1) = relative rev C w v := by
  cases rev <;> simp [actual, relative, near] at * <;> omega

private theorem relative_shift (rev : Bool) {C w v d : ℕ} (hw : 0 < w)
    (h : near C w v) : relative rev C w v = w - 1 + d ↔ shifted rev C v d := by
  cases rev <;> simp [relative, shifted, near] at * <;> omega

private theorem cubic_grade : ∀ i : Fin 7,
    (cubicIndex i).1 + (cubicIndex i).2.1 + (cubicIndex i).2.2 ≤ 2 := by decide

private theorem cubic_injective : Function.Injective cubicIndex := by decide

private theorem cubic_distinct : ∀ i : Fin 7, cubicIndex i ≠ ⟨0, 0, 3⟩ := by decide

private theorem oriented_window {ι : Type} [Fintype ι] [DecidableEq ι]
    (rev : Bool) (a b c d p q r k w : ℕ) (mainTerm : Positions) (index : ι → Positions)
    (hpr : p ≤ r) (hqr : q ≤ r) (hw : 0 < w) (hwmax : w + 22 ≤ 132)
    (hmain : mainTerm ∈ terms k) (hmembers : ∀ i, index i ∈ terms k)
    (hinj : Function.Injective index) (hdiff : ∀ i, index i ≠ mainTerm)
    (hcenter : w ≤ actual rev k r (place p q r mainTerm))
    (budget : (∑ u ∈ terms k, coeff a b c d k u) < 10 ^ 22)
    (complete : ∀ u, near (place p q r mainTerm) 132 (place p q r u) →
      u = mainTerm ∨ ∃ i, u = index i)
    (gap : ∀ i, near (place p q r mainTerm) 132 (place p q r (index i)) →
      near (place p q r mainTerm) w (place p q r (index i)) ∨
      ¬ near (place p q r mainTerm) (w + 22) (place p q r (index i)))
    (hit : let C := place p q r mainTerm
      7 ∈ Nat.digits 10 (coeff a b c d k mainTerm * 10 ^ (w - 1) +
        ∑ i ∈ univ.filter (fun i => near C w (place p q r (index i))),
          coeff a b c d k (index i) * 10 ^ relative rev C w (place p q r (index i)))) :
    7 ∈ Nat.digits 10 (orientedBase rev a b c d p q r ^ k) := by
  let ex := place p q r
  let C := ex mainTerm
  let center := actual rev k r C
  change w ≤ center at hcenter
  let pos := fun u => actual rev k r (ex u)
  let chosen := univ.filter (fun i => near C w (ex (index i)))
  have hC : C ≤ k * r := position_top hpr hqr hmain
  have oriented {u : Positions} (hu : u ∈ terms k) (radius : ℕ) :
      near center radius (pos u) ↔ near C radius (ex u) :=
    actual_near rev hC (position_top hpr hqr hu)
  have mono {u : Positions} {radius : ℕ} (h : near C radius (ex u))
      (bound : radius ≤ 132) : near C 132 (ex u) := by
    unfold near at h ⊢
    omega
  have center_close : near C w (ex mainTerm) := by
    change near C w C
    unfold near
    omega
  have sep (u : Positions) (hu : u ∈ terms k) :
      near center w (pos u) ∨ ¬ near center (w + 22) (pos u) := by
    rw [oriented hu, oriented hu]
    by_cases close : near C (w + 22) (ex u)
    · have h := mono close hwmax
      rcases complete u h with eq | ⟨i, rfl⟩
      · exact Or.inl (eq.symm ▸ center_close)
      · exact gap i h
    · exact Or.inr close
  have setEq : (terms k).filter (fun u => near center w (pos u)) = insert mainTerm (chosen.image index) := by
    ext u
    constructor
    · intro hu
      obtain ⟨term, h⟩ := mem_filter.mp hu
      have near' := (oriented term w).mp h
      rcases complete u (mono near' (by omega)) with eq | ⟨i, rfl⟩
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, near'⟩, rfl⟩))
    · intro hu
      rcases mem_insert.mp hu with eq | hm
      · subst u
        exact mem_filter.mpr ⟨hmain, (oriented hmain w).mpr center_close⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        exact mem_filter.mpr ⟨hmembers i, (oriented (hmembers i) w).mpr (mem_filter.mp hi).2⟩
  have mainOut : mainTerm ∉ chosen.image index := by
    intro h
    obtain ⟨i, _, eq⟩ := mem_image.mp h
    exact hdiff i eq
  rw [oriented_expansion rev a b c d p q r k hpr hqr]
  apply window_hit (terms k) _ pos hw hcenter budget sep
  rw [setEq, sum_insert mainOut, sum_image (g := index) (fun _ _ _ _ eq => hinj eq)]
  have mexp : pos mainTerm - (center - w + 1) = w - 1 := by
    change center - (center - w + 1) = w - 1
    omega
  rw [mexp]
  have offsets :
      (∑ i ∈ chosen, coeff a b c d k (index i) *
        10 ^ (pos (index i) - (center - w + 1))) =
      ∑ i ∈ chosen, coeff a b c d k (index i) * 10 ^ relative rev C w (ex (index i)) := by
    apply sum_congr rfl
    intro i hi
    have eq := arithmetic_relative rev hC (position_top hpr hqr (hmembers i)) hw hcenter (mem_filter.mp hi).2
    change pos (index i) - (center - w + 1) = relative rev C w (ex (index i)) at eq
    rw [eq]
  rwa [offsets]


private theorem cubic_oriented (rev : Bool) {p q r : ℕ}
    (hp : 1000 ≤ p) (hq : p + 1000 ≤ q) (hr : q + 1000 ≤ r)
    (good : ¬ cubicExceptional rev p q r) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (orientedBase rev 1 2 2 1 p q r ^ k) := by
  let C := 3 * p
  let ex := place p q r
  let adjacent := (univ : Finset (Fin 7)).filter fun i => near C 132 (ex (cubicIndex i))
  have cap : adjacent.card ≤ 2 := layout_card _ (cubic_layout hp hq hr (by decide))
  obtain ⟨w, hw, gap⟩ := pick_window adjacent (fun i => ex (cubicIndex i)) cap
  have hwBounds : 22 ≤ w ∧ w ≤ 110 := by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  have hw0 : 0 < w := by omega
  let chosen := (univ : Finset (Fin 7)).filter fun i => near C w (ex (cubicIndex i))
  let offset := fun i : Fin 7 => relative rev C w (ex (cubicIndex i))
  have layout : chosen ∈ cubicLayouts := cubic_layout hp hq hr (by omega)
  have rel (i : Fin 7) (hi : i ∈ chosen) (d : ℕ) :
      offset i = w - 1 + d ↔ shifted rev C (ex (cubicIndex i)) d :=
    relative_shift rev hw0 (mem_filter.mp hi).2
  have h0 : 0 ∈ chosen → offset 0 ≠ w - 1 + 1 := by
    intro h eq
    exact good (Or.inl (by simpa [ex, place, cubicIndex] using (rel 0 h 1).mp eq))
  have h12 : 1 ∈ chosen → 2 ∈ chosen → ¬ (offset 1 = w - 1 + 2 ∧ offset 2 = w - 1 + 1) := by
    rintro h h' ⟨eq, eq'⟩
    apply good
    exact Or.inr (Or.inl ⟨by simpa [ex, place, cubicIndex] using (rel 1 h 2).mp eq,
      by simpa [ex, place, cubicIndex, add_comm] using (rel 2 h' 1).mp eq'⟩)
  have h14 : 1 ∈ chosen → 4 ∈ chosen → ¬ (offset 1 = w - 1 + 1 ∧ offset 4 = w - 1 + 1) := by
    rintro h h' ⟨eq, eq'⟩
    apply good
    exact Or.inr (Or.inr ⟨by simpa [ex, place, cubicIndex] using (rel 1 h 1).mp eq,
      by simpa [ex, place, cubicIndex] using (rel 4 h' 1).mp eq'⟩)
  obtain ⟨k, hk, hk14, hit⟩ := cubic_layout_hit chosen (w - 1) offset (by omega) layout h0 h12 h14
  let mainTerm : Positions := ⟨0, 0, 3⟩
  have mainPos : place p q r mainTerm = C := by simp [mainTerm, place, C]
  have mainMem : mainTerm ∈ terms k := mem_terms.mpr (by simpa [mainTerm] using hk)
  have memNeighbor (i : Fin 7) : cubicIndex i ∈ terms k :=
    mem_terms.mpr ((cubic_grade i).trans (by omega))
  have centerBig : w ≤ actual rev k r (place p q r mainTerm) := by
    rw [mainPos]
    cases rev
    · dsimp [actual, C]; omega
    · have hmul := Nat.mul_le_mul_right r hk
      simp [actual, C]
      omega
  refine ⟨k, hk14, oriented_window rev 1 2 2 1 p q r k w mainTerm cubicIndex
    (by omega) (by omega) hw0 (by omega) mainMem memNeighbor cubic_injective cubic_distinct centerBig
    (full_budget (by decide) (by decide) (by decide) (by decide) hk14) ?_ ?_ ?_⟩
  · intro u hu
    rw [mainPos] at hu
    exact cubic_position hp hq hr hu
  · intro i hi
    rw [mainPos] at hi ⊢
    exact gap i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  · dsimp only
    rw [mainPos]
    exact hit


private def quadraticIndex (i : Fin 2) : Positions := if i = 0 then ⟨0, 1, 0⟩ else ⟨1, 0, 0⟩

private def quadraticDigit (b : ℕ) (i : Fin 2) : ℕ := if i = 0 then b else 1

private theorem quadratic_position {p q r : ℕ} (hp : 1000 ≤ p) (hq : p + 1000 ≤ q)
    (hr : q + 1000 ≤ r) {u : Positions} (hu : near (2 * p) 132 (place p q r u)) :
    u = ⟨0, 0, 2⟩ ∨ ∃ i : Fin 2, u = quadraticIndex i := by
  have low := place_lower (by omega : p ≤ q) (by omega : p ≤ r) u
  have hgrade : u.1 + u.2.1 + u.2.2 ≤ 2 := by
    by_contra! h
    have mul := Nat.mul_le_mul_right p h
    unfold near at hu
    omega
  by_cases h : u.1 + u.2.1 + u.2.2 = 2
  · have zero : u.1 = 0 ∧ u.2.1 = 0 := by
      have ex := place_extra (by omega : p ≤ q) (by omega : p ≤ r) u
      rw [h] at ex
      unfold near at hu
      by_cases hi : u.1 = 0
      · refine ⟨hi, ?_⟩
        by_contra hj
        have lb := Nat.le_mul_of_pos_left (q - p) (Nat.pos_of_ne_zero hj)
        omega
      · have lb := Nat.le_mul_of_pos_left (r - p) (Nat.pos_of_ne_zero hi)
        omega
    obtain ⟨i, j, l⟩ := u
    simp only at zero h
    rcases zero with ⟨rfl, rfl⟩
    have : l = 2 := by omega
    simp [this]
  · obtain ⟨i, j, l⟩ := u
    simp only at hgrade h
    have hi : i ≤ 1 := by omega
    have hj : j ≤ 1 := by omega
    have hl : l ≤ 1 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases l
    all_goals first
      | exact Or.inr ⟨0, rfl⟩
      | exact Or.inr ⟨1, rfl⟩
      | norm_num [near, place] at hu <;> omega

private theorem quadratic_layout :
    ∀ s : Finset (Fin 2), ¬ (0 ∈ s ∧ 1 ∈ s) → s = ∅ ∨ s = {0} ∨ s = {1} := by decide

private theorem quadratic_oriented (rev : Bool) {b p q r : ℕ} (hb : b = 2 ∨ b = 4)
    (hp : 1000 ≤ p) (hq : p + 1000 ≤ q) (hr : q + 1000 ≤ r) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (orientedBase rev 1 b 4 1 p q r ^ k) := by
  let C := 2 * p
  let ex := place p q r
  obtain ⟨w, hw, gap⟩ := pick_window (univ : Finset (Fin 2)) (fun i => ex (quadraticIndex i))
    (center := C) (by decide)
  have hwBounds : 22 ≤ w ∧ w ≤ 110 := by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  let chosen := (univ : Finset (Fin 2)).filter fun i => near C w (ex (quadraticIndex i))
  let offset := fun i : Fin 2 => relative rev C w (ex (quadraticIndex i))
  have shape := quadratic_layout chosen (by
    intro ⟨h0, h1⟩
    have lo := (mem_filter.mp h0).2
    have hi := (mem_filter.mp h1).2
    simp [ex, quadraticIndex, place, C, near] at lo hi
    omega)
  have localHit :
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ 14 ∧ 7 ∈ Nat.digits 10
        (quadraticCenter k * 10 ^ (w - 1) +
          ∑ i ∈ chosen, k * quadraticDigit b i * 10 ^ offset i) := by
    have one {i : Fin 2} (eq : chosen = {i}) :
        ∃ k : ℕ, 2 ≤ k ∧ k ≤ 14 ∧ 7 ∈ Nat.digits 10
          (quadraticCenter k * 10 ^ (w - 1) +
            ∑ j ∈ chosen, k * quadraticDigit b j * 10 ^ offset j) := by
      have digit : ∃ t : Fin 3, quadraticDigit b i = 2 ^ t.val := by
        fin_cases i
        · rcases hb with rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
      simpa only [eq, sum_singleton] using quadratic_pair_hit (w - 1) (offset i) (by omega) digit
    rcases shape with eq | eq | eq
    · refine ⟨9, by decide, by decide, ?_⟩
      simpa [eq, mul_comm] using (shift_hit (w - 1) _).mpr quadratic_center_hit
    · exact one eq
    · exact one eq
  obtain ⟨k, hk, hk14, hit⟩ := localHit
  let mainTerm : Positions := ⟨0, 0, 2⟩
  have mainPos : place p q r mainTerm = C := by simp [mainTerm, place, C]
  have mainMem : mainTerm ∈ terms k := mem_terms.mpr (by simpa [mainTerm] using hk)
  have memNeighbor (i : Fin 2) : quadraticIndex i ∈ terms k := by
    fin_cases i <;> apply mem_terms.mpr <;> simp [quadraticIndex] <;> omega
  have inj : Function.Injective quadraticIndex := by decide
  have diff : ∀ i, quadraticIndex i ≠ mainTerm := by decide
  have centerBig : w ≤ actual rev k r (place p q r mainTerm) := by
    rw [mainPos]
    cases rev
    · dsimp [actual, C]; omega
    · have hmul := Nat.mul_le_mul_right r hk
      simp [actual, C]
      omega
  have b9 : b ≤ 9 := by omega
  refine ⟨k, hk14,
    oriented_window rev 1 b 4 1 p q r k w mainTerm quadraticIndex (by omega) (by omega)
      (by omega) (by omega) mainMem memNeighbor inj diff centerBig
      (full_budget (by decide) b9 (by decide) (by decide) hk14) ?_ ?_ ?_⟩
  · intro u hu
    rw [mainPos] at hu
    exact quadratic_position hp hq hr hu
  · intro i _
    rw [mainPos]
    exact gap i (mem_univ i)
  · dsimp only
    rw [mainPos]
    have mc : coeff 1 b 4 1 k mainTerm = quadraticCenter k := by
      simp [mainTerm, coeff, quadraticCenter, mul_comm]
    rw [mc]
    have nb (i : Fin 2) : coeff 1 b 4 1 k (quadraticIndex i) = k * quadraticDigit b i := by
      fin_cases i <;> simp [quadraticIndex, quadraticDigit, coeff, Nat.choose_one_right]
    simpa only [nb] using hit


private theorem actual_separated (rev : Bool) {k r x y w : ℕ}
    (hx : x ≤ k * r) (hy : y ≤ k * r) (far : x + w ≤ y ∨ y + w ≤ x) :
    actual rev k r x + w ≤ actual rev k r y ∨ actual rev k r y + w ≤ actual rev k r x := by
  cases rev <;> simp [actual] <;> omega

private theorem edge_position {p q r : ℕ} (hp : 1000 ≤ p) (hq : p + 1000 ≤ q)
    (hr : q + 1000 ≤ r) {u : Positions} (hu : u ≠ ⟨0, 0, 1⟩) :
    place p q r u = 0 ∨ p + 1000 ≤ place p q r u := by
  rcases u with ⟨i, j, l⟩
  unfold place
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      by_cases hl : l = 0
      · subst l
        simp
      · have hl1 : l ≠ 1 := fun h => hu (by rw [h])
        have hmul := Nat.mul_le_mul_right p (show 2 ≤ l by omega)
        dsimp
        omega
    · have hmul := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hj)
      dsimp
      omega
  · have hmul := Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero hi)
    dsimp
    omega

private theorem edge_oriented (rev : Bool) {a b c d p q r : ℕ}
    (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9) (hc : c ∈ Icc 1 9) (hd : d ∈ Icc 1 9)
    (hp : 1000 ≤ p) (hq : p + 1000 ≤ q) (hr : q + 1000 ≤ r) :
    (d = 1 ∧ (c = 2 ∨ c = 4)) ∨
      (∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (orientedBase rev a b c d p q r ^ k)) := by
  have hit_term {k : ℕ} {u : Positions} (hk : k ≤ 14) (hu : u ∈ terms k)
      (hit : 7 ∈ Nat.digits 10 (coeff a b c d k u))
      (far : ∀ t ∈ terms k, t ≠ u →
        place p q r t + 22 ≤ place p q r u ∨ place p q r u + 22 ≤ place p q r t) :
      ∃ s : ℕ, s ≤ 14 ∧ 7 ∈ Nat.digits 10 (orientedBase rev a b c d p q r ^ s) := by
    refine ⟨k, hk, ?_⟩
    rw [oriented_expansion rev a b c d p q r k (by omega) (by omega)]
    apply isolated (terms k) _ _ hu (w := 22)
      (full_budget (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 (mem_Icc.mp hc).2 (mem_Icc.mp hd).2 hk) _ hit
    intro t ht diff
    exact actual_separated rev (position_top (by omega) (by omega) ht)
      (position_top (by omega) (by omega) hu) (far t ht diff)
  let c' : Fin 9 := ⟨c - 1, by have := (mem_Icc.mp hc).2; omega⟩
  let d' : Fin 9 := ⟨d - 1, by have := (mem_Icc.mp hd).2; omega⟩
  have cv : c'.val + 1 = c := by have := (mem_Icc.mp hc).1; dsimp [c']; omega
  have dv : d'.val + 1 = d := by have := (mem_Icc.mp hd).1; dsimp [d']; omega
  rcases edge_cert d' c' with h | ⟨k, hit⟩
  · left
    omega
  · right
    let n := k.val + 1
    have hn : n ≤ 14 := by dsimp [n]; omega
    have hit' : 7 ∈ Nat.digits 10 (d ^ n) ∨ 7 ∈ Nat.digits 10 (n * c * d ^ (n - 1)) := by
      simpa only [cv, dv, n] using hit
    rcases hit' with h | h
    · apply hit_term (u := ⟨0, 0, 0⟩) hn (mem_terms.mpr (by simp))
      · simpa [coeff] using h
      · intro t _ hne
        right
        have degreePos : 0 < t.1 + t.2.1 + t.2.2 := by
          by_contra! hzero
          rcases t with ⟨i, j, l⟩
          simp only at hzero
          have hi : i = 0 := by omega
          have hj : j = 0 := by omega
          have hl : l = 0 := by omega
          exact hne (by simp [hi, hj, hl])
        have low := place_lower (by omega : p ≤ q) (by omega : p ≤ r) t
        have mul := Nat.le_mul_of_pos_left p degreePos
        simp [place] at low ⊢
        omega
    · have mem : (⟨0, 0, 1⟩ : Positions) ∈ terms n :=
        mem_terms.mpr (by change 0 + 0 + 1 ≤ n; dsimp [n]; omega)
      apply hit_term hn mem
      · simpa [coeff, Nat.choose_one_right, mul_assoc] using h
      · intro t _ ne
        have e := edge_position hp hq hr ne
        rw [show place p q r ⟨0, 0, 1⟩ = p by simp [place]]
        omega


private theorem both_exceptional {p q r : ℕ} (hp : 1000 ≤ p) (hq : p + 1000 ≤ q)
    (hr : q + 1000 ≤ r) (low : cubicExceptional false p q r)
    (high : cubicExceptional true (r - q) (r - p) r) :
    q = 3 * p + 1 ∧ r = 4 * p + 2 := by
  simp [cubicExceptional, shifted] at low high
  rcases low with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases high with j | ⟨j, j'⟩ | ⟨j, j'⟩ <;> omega

private def balanceCoeff (i : ℕ) : ℕ :=
  [1, 8, 24, 112, 896, 3360, 7840, 36800, 165600, 368000, 784000, 3360000,
    8960000, 11200000, 24000000, 80000000, 100000000].getD i 0

private theorem balance_power (X : ℕ) :
    (1 + 2 * X + 20 * X ^ 3 + 100 * X ^ 4) ^ 4 =
      ∑ i ∈ range 17, balanceCoeff i * X ^ i := by
  norm_num [sum_range_succ, balanceCoeff, List.getD]
  ring

private theorem balance_hit {p : ℕ} (hp : 1000 ≤ p) :
    7 ∈ Nat.digits 10 ((10 ^ (4 * p + 2) + 2 * 10 ^ (3 * p + 1) + 2 * 10 ^ p + 1) ^ 4) := by
  have eq : 10 ^ (4 * p + 2) + 2 * 10 ^ (3 * p + 1) + 2 * 10 ^ p + 1 =
      1 + 2 * 10 ^ p + 20 * (10 ^ p) ^ 3 + 100 * (10 ^ p) ^ 4 := by
    rw [pow_add, pow_add, Nat.mul_comm 4 p, Nat.mul_comm 3 p, pow_mul, pow_mul]
    ring
  rw [eq, balance_power]
  simp only [← pow_mul]
  apply isolated (range 17) balanceCoeff (fun i => p * i) (u := 6) (w := 9)
    (by decide) (by decide) _ (by decide)
  intro i _ ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have mul := Nat.mul_le_mul_left p (show i + 1 ≤ 6 by omega)
    rw [mul_add, mul_one] at mul
    omega
  · have mul := Nat.mul_le_mul_left p (show 6 + 1 ≤ i by omega)
    rw [mul_add, mul_one] at mul
    omega

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1_H2_R1.H1 := by
  intro a b c d p q r ha hb hc hd hp hq hr
  have reverseEq : orientedBase true d c b a (r - q) (r - p) r =
      a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d :=
    reverse_base a b c d p q r (by omega) (by omega)
  have r1 : 1000 ≤ r - q := by omega
  have r2 : r - q + 1000 ≤ r - p := by omega
  have r3 : r - p + 1000 ≤ r := by omega
  rcases edge_oriented false ha hb hc hd hp hq hr with ⟨rfl, csmall⟩ | hit
  · rcases edge_oriented true (by decide : 1 ∈ Icc 1 9) hc hb ha r1 r2 r3 with ⟨rfl, bsmall⟩ | hit
    · rcases csmall with rfl | rfl
      · rcases bsmall with rfl | rfl
        · by_cases low : cubicExceptional false p q r
          · by_cases high : cubicExceptional true (r - q) (r - p) r
            · have ⟨eqQ, eqR⟩ := both_exceptional hp hq hr low high
              rw [eqQ, eqR, one_mul]
              exact ⟨4, by decide, balance_hit hp⟩
            · have hit := cubic_oriented true r1 r2 r3 high
              rwa [reverseEq] at hit
          · simpa [orientedBase] using cubic_oriented false hp hq hr low
        · have hit := quadratic_oriented true (b := 2) (Or.inl rfl) r1 r2 r3
          rwa [reverseEq] at hit
      · simpa [orientedBase] using quadratic_oriented false bsmall hp hq hr
    · rwa [reverseEq] at hit
  · simpa [orientedBase] using hit

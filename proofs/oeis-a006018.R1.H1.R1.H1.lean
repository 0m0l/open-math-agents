import OMAReductions.R_oeis_a006018_R1_H1_R1

/-! The first seven rows enter a common 12-column cycle by column 24.
The used-value state at 36 agrees with that at 24 translated by 12.
The largest offending value in the prefix is 23, at row 6, column 19. -/
-- Credit: @romechenko for the mex, used-state, and finite certificate lemmas adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156432 (reductions/oeis-a006018.R1.lean)
-- Credit: @science-prince for the band-confinement reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/3b0b7e64c2f8cb19041c3a2137eaea5713a6135f

namespace SevenRows

private def boundary (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 2 then 0 else i

/-- The center-two tripod completion array has the specified boundary
row and column. Every interior entry is the mex of the entries
strictly to its left and strictly above it. -/
private def isCompletionArray (C : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, C 0 i = boundary i ∧ C i 0 = boundary i) ∧
    ∀ i j : ℕ, 0 < i → 0 < j →
      IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)

open Finset

private def usedAt (C : ℕ → ℕ → ℕ) (i j v : ℕ) : Prop := ∃ b < j, C i b = v

private def aboveAt (C : ℕ → ℕ → ℕ) (i j v : ℕ) : Prop := ∃ a < i, C a j = v

private theorem mex_rule {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    IsLeast {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} (C i j) := by
  convert hC.2 i j hi hj using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨fun a ha he => hu ⟨a, ha, he⟩, fun b hb he => hl ⟨b, hb, he⟩⟩
  · rintro ⟨hu, hl⟩
    exact ⟨fun ⟨b, hb, he⟩ => hl b hb he, fun ⟨a, ha, he⟩ => hu a ha he⟩

private theorem row_injective {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C) (i : ℕ) :
    Function.Injective (C i) := by
  intro a b hab
  by_cases hi : i = 0
  · subst i
    rw [(hC.1 a).1, (hC.1 b).1] at hab
    unfold boundary at hab
    split_ifs at hab <;> omega
  have hn : 0 < i := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (mex_rule hC hn (by omega : 0 < b)).1.1 ⟨a, hlt, hab⟩
  · exact (mex_rule hC hn (by omega : 0 < a)).1.1 ⟨b, hlt, hab.symm⟩

private theorem mex_bound {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : C i j ≤ i + j := by
  classical
  let blocked := ((range j).image (C i)) ∪ ((range i).image (fun a => C a j))
  have hsize : blocked.card ≤ i + j := by
    exact (card_union_le _ _).trans (by
      have hj' : ((range j).image (C i)).card ≤ j := card_image_le.trans_eq (card_range j)
      have hi' : ((range i).image (fun a => C a j)).card ≤ i := card_image_le.trans_eq (card_range i)
      omega)
  by_contra! big
  have hcover : range (i+j+1) ⊆ blocked := by
    intro v hv
    by_contra h
    have free : v ∈ {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} := by
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact h (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hb)))
      · rintro ⟨a, ha, rfl⟩
        exact h (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ha)))
    have le := (mex_rule hC hi hj).2 free
    have := mem_range.mp hv
    omega
  have := card_le_card hcover
  rw [card_range] at this
  omega

/-- A missing value can be bypassed only while it occurs in an earlier row. -/
private theorem used_below_band {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j v : ℕ} (hi : 0 < i) (hv : v + i + 1 < j) : usedAt C i j v := by
  classical
  by_contra hmissing
  let small := (range j).filter (fun b => C i b < v)
  let bypass := (range j).filter (fun b => 0 < b ∧ v < C i b)
  have small_le : small.card ≤ v := by
    have hsub : small.image (C i) ⊆ range v := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hb).2
    simpa only [card_image_of_injective _ (row_injective hC i), card_range] using card_le_card hsub
  have hex : ∀ b ∈ bypass, ∃ a < i, C a b = v := by
    intro b hb
    have hb' := mem_filter.mp hb
    have hbj := mem_range.mp hb'.1
    by_contra h
    have hlegal : v ∈ {v | ¬ usedAt C i b v ∧ ¬ aboveAt C i b v} := by
      exact ⟨fun ⟨k, hk, hk'⟩ => hmissing ⟨k, hk.trans hbj, hk'⟩, h⟩
    exact hb'.2.2.not_ge ((mex_rule hC hi hb'.2.1).2 hlegal)
  have bypass_le : bypass.card ≤ i := by
    choose f hf using hex
    let g : ℕ → ℕ := fun b => if h : b ∈ bypass then f b h else 0
    have hg (b : ℕ) (hb : b ∈ bypass) : g b = f b hb := dif_pos hb
    have hgi : Set.InjOn g bypass := by
      intro a ha b hb e
      have ha' : C (g a) a = v := by rw [hg a ha]; exact (hf a ha).2
      have hb' : C (g b) b = v := by rw [hg b hb]; exact (hf b hb).2
      rw [e] at ha'
      exact row_injective hC (g b) (ha'.trans hb'.symm)
    have hgs : bypass.image g ⊆ range i := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (by rw [hg b hb]; exact (hf b hb).1)
    simpa only [card_image_of_injOn hgi, card_range] using card_le_card hgs
  have cover : range j ⊆ ({0} : Finset ℕ) ∪ small ∪ bypass := by
    intro b hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    have hne : C i b ≠ v := fun h => hmissing ⟨b, mem_range.mp hb, h⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb, hlt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hb, Nat.pos_of_ne_zero hb0, hgt⟩)
  have c := card_le_card cover
  have c' := card_union_le (({0} : Finset ℕ) ∪ small) bypass
  have c'' := card_union_le ({0} : Finset ℕ) small
  simp only [card_range] at c
  simp only [card_singleton] at c''
  omega

private theorem used_not_above_band {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j v : ℕ} (hi : 0 < i) (hj : 3 ≤ j) (hv : j + i < v) : ¬ usedAt C i j v := by
  rintro ⟨b, hb, rfl⟩
  by_cases h : b = 0
  · subst b
    rw [(hC.1 i).2] at hv
    unfold boundary at hv
    split_ifs at hv <;> omega
  · have hb' := mex_bound hC hi (Nat.pos_of_ne_zero h)
    omega

private theorem used_succ_column (C : ℕ → ℕ → ℕ) (i j v : ℕ) :
    usedAt C i (j + 1) v ↔ usedAt C i j v ∨ C i j = v := by
  constructor
  · rintro ⟨b, hb, he⟩
    by_cases hh : b < j
    · exact Or.inl ⟨b, hh, he⟩
    · have hb' : b = j := by omega
      exact Or.inr (hb' ▸ he)
  · rintro (⟨b, hb, he⟩ | he)
    · exact ⟨b, by omega, he⟩
    · exact ⟨j, by omega, he⟩

private theorem mex_shift {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j p : ℕ} (hi : 0 < i) (hRange : i + 1 ≤ j)
    (hUsed : ∀ v, usedAt C i j v ↔ usedAt C i (j + p) (v + p))
    (hInput : ∀ a < i, C a (j + p) = C a j + p) : C i (j + p) = C i j + p := by
  have ha : ∀ v, aboveAt C i j v ↔ aboveAt C i (j + p) (v + p) := by
    intro v
    constructor
    · rintro ⟨a, ha, hv⟩
      exact ⟨a, ha, by rw [hInput a ha, hv]⟩
    · rintro ⟨a, ha, hv⟩
      rw [hInput a ha] at hv
      exact ⟨a, ha, Nat.add_right_cancel hv⟩
  have hj : 0 < j := by omega
  have m1 := mex_rule hC hi hj
  have m2 := mex_rule hC hi (show 0 < j + p by omega)
  have hLegal : C i j + p ∈ {v | ¬ usedAt C i (j+p) v ∧ ¬ aboveAt C i (j+p) v} :=
    ⟨fun hu => m1.1.1 ((hUsed _).mpr hu), fun hu => m1.1.2 ((ha _).mpr hu)⟩
  apply le_antisymm (m2.2 hLegal)
  have hm2 : p ≤ C i (j + p) := by
    by_contra! h
    exact m2.1.1 (used_below_band hC hi (by omega))
  let u := C i (j + p) - p
  have hu : u + p = C i (j + p) := by omega
  have hSmall : u ∈ {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} := by
    constructor
    · intro h
      have p' := (hUsed _).mp h
      rw [hu] at p'
      exact m2.1.1 p'
    · intro h
      have p' := (ha _).mp h
      rw [hu] at p'
      exact m2.1.2 p'
  have hq := m1.2 hSmall
  omega

/-- Equal translated prefix states and recurring input certify an entire tail. -/
private theorem tail_from_state {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j p : ℕ} (hi : 0 < i) (hRange : i + 1 ≤ j)
    (hUsed : ∀ v, usedAt C i j v ↔ usedAt C i (j + p) (v + p))
    (hInput : ∀ t ≥ j, ∀ a < i, C a (t + p) = C a t + p) :
    ∀ t ≥ j, C i (t + p) = C i t + p := by
  have state : ∀ n v, usedAt C i (j+n) v ↔ usedAt C i ((j+n)+p) (v + p) := by
    intro n
    induction n with
    | zero => simpa only [Nat.add_zero] using hUsed
    | succ n ih =>
      intro v
      have he := mex_shift hC hi (by omega : i + 1 ≤ j + n) ih (hInput (j + n) (by omega))
      rw [show j + (n+1) = (j+n)+1 by omega,
        show (j+n+1)+p = ((j+n)+p)+1 by omega, used_succ_column, used_succ_column, ih, he]
      exact or_congr Iff.rfl ⟨fun h => congrArg (fun z => z + p) h, Nat.add_right_cancel⟩
  intro t ht
  have hs := mex_shift hC hi (by omega : i + 1 ≤ j+(t-j)) (state (t-j))
    (hInput _ (by omega : j ≤ j+(t-j)))
  simpa only [Nat.add_sub_of_le ht] using hs

private theorem used_state_of_band {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j p : ℕ} (hi : 0 < i) (hj : i + 1 ≤ j) (hj3 : 3 ≤ j)
    (hband : ∀ r : Fin (2 * i + 2),
      usedAt C i j (j - (i + 1) + r.val) ↔
      usedAt C i (j + p) (j + p - (i + 1) + r.val)) :
    ∀ v, usedAt C i j v ↔ usedAt C i (j + p) (v + p) := by
  intro v
  by_cases hlo : v + i + 1 < j
  · exact iff_of_true (used_below_band hC hi hlo)
      (used_below_band hC hi (by omega))
  by_cases hhi : j + i < v
  · exact iff_of_false (used_not_above_band hC hi hj3 hhi)
      (used_not_above_band hC hi (by omega) (by omega))
  let r : Fin (2 * i + 2) := ⟨v - (j - (i + 1)), by omega⟩
  have hr₀ : j - (i + 1) + r.val = v := by dsimp [r]; omega
  have hr₁ : j + p - (i + 1) + r.val = v + p := by dsimp [r]; omega
  simpa only [hr₀, hr₁] using hband r

/- Bytes are indexed from the low end. An absent inverse entry is 36. -/
private def rowWord : ℕ → ℕ
  | 0 => 0x232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403000102
  | 1 => 0x2421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304020001
  | 2 => 0x25201f22211c1b1e1d18171a1914131615100f12110c0b0e0d08070a0904030605010200
  | 3 => 0x222320211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b08090607020100050403
  | 4 => 0x202524231d1b1f1a1e1c161514191817110f130e12100a09080d0c0b0502070001060304
  | 5 => 0x26241e1d1c21201f19171b161a181211101514130d0a0f08090e0b0c0401000702030605
  | 6 => 0x211f231e22201a19181d1c1b13121110171615140b09080a0f0c0e0d0300010207040506
  | _ => 0

private def inverseWord : ℕ → ℕ
  | 0 => 0x2424242424242424242424242424232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403000102
  | 1 => 0x24242424242424242424242424232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304020001
  | 2 => 0x242424242424242424242424232424201f22211c1b1e1d18171a1914131615100f12110c0b0e0d08070a0904030605010200
  | 3 => 0x2424242424242424242424242424222320211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b08090607020100050403
  | 4 => 0x2424242424242424242424242221202424231d1b1f1a1e1c161514191817110f130e12100a09080d0c0b0502070001060304
  | 5 => 0x242424242424242424242423242224241e1d1c21201f19171b161a181211101514130d0a0f08090e0b0c0401000702030605
  | 6 => 0x2424242424242424242424242424211f231e22201a19181d1c1b13121110171615140b09080a0f0c0e0d0300010207040506
  | _ => 0

private def byte (word i : ℕ) : ℕ := (word >>> (8 * i)) &&& 255

private def cell (i j : ℕ) : ℕ :=
  if i = 0 then boundary j else if j = 0 then boundary i else byte (rowWord i) j

private def position (i v : ℕ) : ℕ := byte (inverseWord i) v

/-- Only the bounded band of not-yet-used values needs a witness. The
inverse row table gives a short witness for each earlier occurrence. -/
private def cellChecked (i j : ℕ) : Prop :=
  position i (cell i j) = j ∧ cell i j < 50 ∧
  (i > 0 → j > 0 →
    cell i j ≤ i + j ∧
    (∀ a : Fin 7, a.val < i → cell a.val j ≠ cell i j) ∧
    ∀ r : Fin 14, let v := j - (i+1) + r.val
      v < cell i j → position i v < j ∨
        ∃ a : Fin 7, a.val < i ∧ cell a.val j = v)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem cell_checks (i : Fin 7) (j : Fin 36) : cellChecked i.val j.val := by
  revert j
  fin_cases i <;> unfold cellChecked <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem inverse_checks (i : Fin 7) (v : Fin 50) :
    position i.val v.val < 36 → cell i.val (position i.val v.val) = v.val := by
  revert v
  fin_cases i <;> decide +kernel

private theorem exact_prefix {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i j : ℕ) (hi : i < 7) (hj : j < 36) : C i j = cell i j := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = i+j := ⟨i+j, rfl⟩
  induction s using Nat.strong_induction_on generalizing i j with
  | h s ih =>
    by_cases h0 : i = 0
    · subst i
      simpa [cell] using (hC.1 j).1
    by_cases h1 : j = 0
    · subst j
      simpa [cell,h0] using (hC.1 i).2
    have hi₀ : 0 < i := by omega
    have hj₀ : 0 < j := by omega
    have hchecks := cell_checks ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨hpos, hval, hall⟩ := hchecks
    change position i (cell i j) = j at hpos
    change cell i j < 50 at hval
    obtain ⟨hbound, habove, hlow⟩ := hall hi₀ hj₀
    change cell i j ≤ i + j at hbound
    have hx := mex_rule hC hi₀ hj₀
    have horiz (b : ℕ) (hb : b < j) : C i b = cell i b :=
      ih (i+b) (by omega) i b hi (by omega) rfl
    have vert (a : ℕ) (ha : a < i) : C a j = cell a j :=
      ih (a+j) (by omega) a j (by omega) hj rfl
    have free : cell i j ∈ {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} := by
      constructor
      · rintro ⟨b, hb, he⟩
        rw [horiz b hb] at he
        have hp := (cell_checks ⟨i,hi⟩ ⟨b,by omega⟩).1
        change position i (cell i b) = b at hp
        rw [he, hpos] at hp
        omega
      · rintro ⟨a, ha, he⟩
        rw [vert a ha] at he
        exact habove ⟨a,by omega⟩ ha he
    apply le_antisymm (hx.2 free)
    by_contra! hsmall
    by_cases below : C i j + i + 1 < j
    · exact hx.1.1 (used_below_band hC hi₀ below)
    let r : Fin 14 := ⟨C i j - (j -(i+1)), by omega⟩
    have hr : j - (i+1) + r.val = C i j := by dsimp [r]; omega
    have hblocked := hlow r
    change j - (i+1) + r.val < cell i j → _ at hblocked
    rw [hr] at hblocked
    rcases hblocked hsmall with hrow | ⟨a, ha, he⟩
    · have hv : C i j < 50 := hsmall.trans hval
      change position i (C i j) < j at hrow
      have hin : position i (C i j) < 36 := hrow.trans hj
      have hseen := inverse_checks ⟨i, hi⟩ ⟨C i j, hv⟩ hin
      exact hx.1.1 ⟨position i (C i j), hrow, (horiz _ hrow).trans hseen⟩
    · exact hx.1.2 ⟨a.val, ha, (vert _ ha).trans he⟩

private theorem used_iff_position {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j v : ℕ} (hi : i < 7) (hj : j ≤ 36) (hv : v < 50) :
    usedAt C i j v ↔ position i v < j := by
  constructor
  · rintro ⟨b,hb,he⟩
    rw [exact_prefix hC i b hi (by omega)] at he
    have hpos := (cell_checks ⟨i, hi⟩ ⟨b, by omega⟩).1
    change position i (cell i b) = b at hpos
    rw [he] at hpos
    rwa [hpos]
  · intro h
    have hp := inverse_checks ⟨i, hi⟩ ⟨v, hv⟩ (show position i v < 36 by omega)
    exact ⟨position i v, h, (exact_prefix hC i _ hi (by omega)).trans hp⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem matching_band (i : Fin 7) (r : Fin 14) :
    position i.val (24 - (i.val+1) + r.val) < 24 ↔
    position i.val (36 - (i.val+1) + r.val) < 36 := by
  revert r
  fin_cases i <;> decide +kernel

private theorem common_tail {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i : ℕ) (hi : i < 7) : ∀ t ≥ 24, C i (t + 12) = C i t + 12 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · subst i
      intro t ht
      have hb (n : ℕ) (hn : 24 ≤ n) : boundary n = n := by
        simp [boundary, show n ≠ 0 by omega, show n ≠ 2 by omega]
      rw [(hC.1 (t+12)).1, (hC.1 t).1, hb t ht, hb (t+12) (by omega)]
    have hpositive : 0 < i := by omega
    have hhead : i + 1 ≤ 24 := by omega
    have heq := used_state_of_band hC hpositive hhead (by omega : 3 ≤ 24) (p := 12)
    apply tail_from_state hC hpositive hhead (heq ?_) ?_
    · intro r
      have hr : r.val < 14 := by have h := r.isLt; omega
      rw [used_iff_position hC hi (by omega) (by omega),
        used_iff_position hC hi (by omega) (by omega)]
      exact matching_band ⟨i, hi⟩ ⟨r.val, hr⟩
    · intro t ht a ha
      exact ih a ha (by omega) t ht


set_option maxRecDepth 12000 in
private theorem window (i : Fin 7) (j : Fin 36) :
    (24 ≤ cell i.val j.val → cell i.val j.val < j.val + 4) ∧
    (24 ≤ j.val → cell i.val j.val < j.val + 4) := by
  revert j
  fin_cases i <;> decide +kernel

private theorem bound {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i : ℕ) (hi : i < 7) (j : ℕ) :
    (24 ≤ C i j → C i j < j + 4) ∧ (24 ≤ j → C i j < j + 4) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 36
    · rw [exact_prefix hC i j hi hj]
      exact window ⟨i, hi⟩ ⟨j, hj⟩
    have step := common_tail hC i hi (j - 12) (by omega)
    rw [Nat.sub_add_cancel (by omega : 12 ≤ j)] at step
    have prev := (ih (j - 12) (by omega)).2 (by omega)
    omega

end SevenRows

theorem OMA.solution : OMA.R_oeis_a006018_R1_H1_R1.H1 := by
  intro C hC
  exact ⟨24, fun i hi j => (SevenRows.bound hC i hi j).1⟩

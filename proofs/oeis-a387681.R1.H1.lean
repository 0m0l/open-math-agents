import OMAReductions.R_oeis_a387681_R1

-- Step oeis-a387681.R1.H1
-- Credit: @HilbertsProgram42
--
-- Count assignments of bases to exponents, in descending exponent order.
-- The target is below 2^29, so only labels from 2 through 28 can occur.
-- Unused labels are matched to themselves for zero cost. The bit mask s
-- stores the remaining bases. At exponent y, with largest base m, the sum
-- still available after that exponent is at most m^y / (m-1).
-- The search only needs to give an upper bound: seven explicit witnesses
-- give the reverse inequality.
namespace SevenWays

private def remBound (m y : Nat) : Nat := m ^ y / (m - 1)

private def scan (f : Nat → Nat → Nat) (s y v cap : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | a+1, mask =>
    if mask == 0 then 0 else
    let x := mask.log2
    let c := x ^ y
    if c + cap < v then 0 else
    let bit := 2 ^ x
    (if c ≤ v then f (s ^^^ bit) (v - c) else 0) +
      scan f s y v cap a (mask % bit)

private def step (f : Nat → Nat → Nat) (y s v : Nat) : Nat :=
  let m := s.log2
  let cap := remBound m y
  if m ^ y + cap < v then 0 else
  (if s.testBit y && decide (v ≤ cap) then f (s ^^^ 2 ^ y) v else 0) +
    scan f s y v cap 30 s

private def run : Nat → Nat → Nat → Nat
  | 0, _, v => if v == 0 then 1 else 0
  | k+1, s, v => step (run k) (k+2) s v


open Finset

-- A choice is a base at each exponent, with zero meaning that the label
-- is skipped. A skipped label uses its own slot in the base permutation.
private def slot (d : ℕ → ℕ) (i : ℕ) := if d i = 0 then i else d i

private structure Valid (d : ℕ → ℕ) (k s v : ℕ) : Prop where
  avail : ∀ i ∈ Icc 2 (k+1), s.testBit (slot d i) = true
  lo : ∀ i ∈ Icc 2 (k+1), 2 ≤ slot d i
  inj : Set.InjOn (slot d) ↑(Icc 2 (k+1))
  total : ∑ i ∈ Icc 2 (k+1), d i ^ i = v

private lemma bit_le {s i : ℕ} (h : s.testBit i = true) : i ≤ s.log2 := by
  by_contra! hlt
  have he : s < 2 ^ i := lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) hlt)
  rw [Nat.testBit_lt_two_pow he] at h
  contradiction

private lemma smaller {s i : ℕ} (hs : s < 2^30) (hi : s.testBit i = true) :
    s ^^^ 2^i < 2^30 := by
  by_contra! hg
  let t := s ^^^ 2^i
  have ht : t ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2^30) hg)
  have he : 30 ≤ t.log2 := le_of_not_gt (fun h => (Nat.log2_lt ht |>.mp h).not_ge hg)
  have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) he))
  have hb : i ≠ t.log2 := by
    intro heq
    rw [heq, hf] at hi
    contradiction
  have hh : (s ^^^ 2^i).testBit t.log2 = true := Nat.testBit_log2 ht
  simp [Nat.testBit_xor, hb, hf] at hh

private lemma low_mem {k i : ℕ} (h : i ∈ Icc 2 (k+1)) : i ∈ Icc 2 (k+1+1) :=
  mem_Icc.mpr ⟨(mem_Icc.mp h).1, Nat.le_succ_of_le (mem_Icc.mp h).2⟩

private lemma last_mem (k : ℕ) : k+2 ∈ Icc 2 (k+1+1) := mem_Icc.mpr ⟨by omega, le_rfl⟩

private lemma slot_ge (d : ℕ → ℕ) (i : ℕ) : d i ≤ slot d i := by
  unfold slot
  split <;> omega

private lemma geom (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (d : ℕ → ℕ)
    (h : ∀ i ∈ Icc 2 (k+1), d i ≤ m) :
    (∑ i ∈ Icc 2 (k+1), d i^i) * (m-1) ≤ m^(k+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih fun i hi => h i (low_mem hi)
    have ht := Nat.mul_le_mul_right (m-1) (Nat.pow_le_pow_left (h _ (last_mem k)) (k+2))
    rw [sum_Icc_succ_top (by omega : 2 ≤ k+1+1), Nat.add_mul, pow_succ m (k+2)]
    change _ + d (k+2)^(k+2) * (m-1) ≤ _
    have he := Nat.mul_sub (m^(k+2)) m 1
    rw [Nat.mul_one] at he
    have hh := Nat.mul_le_mul_left (m^(k+2)) (show 1 ≤ m by omega)
    rw [Nat.mul_one] at hh
    omega

private lemma descend {d : ℕ → ℕ} {k s v : ℕ} (h : Valid d (k+1) s v) :
    d (k+2) ^ (k+2) ≤ v ∧ v ≤ d (k+2) ^ (k+2) + remBound s.log2 (k+2) ∧
    Valid d k (s ^^^ 2^(slot d (k+2))) (v - d (k+2) ^ (k+2)) := by
  have hs := h.total
  rw [sum_Icc_succ_top (by omega : 2 ≤ k+1+1)] at hs
  change _ + d (k+2)^(k+2) = v at hs
  have hm := (h.lo _ (last_mem k)).trans (bit_le (h.avail _ (last_mem k)))
  have hb : (∑ i ∈ Icc 2 (k+1), d i^i) ≤ remBound s.log2 (k+2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < s.log2-1)).mpr
    apply geom _ hm
    intro i hi
    exact (slot_ge d i).trans (bit_le (h.avail _ (low_mem hi)))
  refine ⟨by omega, by omega, ?_, fun i hi => h.lo i (low_mem hi),
    fun _ hi _ hj => h.inj (low_mem hi) (low_mem hj), by omega⟩
  intro i hi
  have hn : slot d (k+2) ≠ slot d i := by
    intro he
    have := h.inj (last_mem k) (low_mem hi) he
    have := (mem_Icc.mp hi).2
    omega
  simp [Nat.testBit_xor, hn, h.avail i (low_mem hi)]

variable {α : Type}

private lemma scan_card (f : ℕ → ℕ → ℕ) (s y v cap : ℕ) (g : α → ℕ)
    (a mask : ℕ) (U : Finset α) (hm : mask < 2^a)
    (ok : ∀ u ∈ U, mask.testBit (g u) = true ∧ g u ^ y ≤ v ∧ v ≤ g u ^ y + cap)
    (bound : ∀ (x : ℕ) (T : Finset α), T ⊆ U → (∀ u ∈ T, g u = x) →
      T.card ≤ f (s ^^^ 2^x) (v - x^y)) :
    U.card ≤ scan f s y v cap a mask := by
  induction a generalizing mask U with
  | zero =>
    have he : mask = 0 := by simpa using hm
    have hu : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have ht := (ok u hu).1
      simp [he] at ht
    simp [hu]
  | succ a ih =>
    by_cases h : U.Nonempty
    · obtain ⟨u, hu⟩ := h
      have hz : mask ≠ 0 := by
        intro he
        have ht := (ok u hu).1
        simp [he] at ht
      have hx := bit_le (ok u hu).1
      have hc := (ok u hu).2.2.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hx y) cap)
      rw [scan, if_neg (by simpa using hz : ¬(mask == 0) = true)]
      dsimp only
      rw [if_neg (Nat.not_lt.mpr hc)]
      let x := mask.log2
      let A := U.filter fun w => g w = x
      let B := U.filter fun w => ¬g w = x
      have hp : A.card + B.card = U.card := card_filter_add_card_filter_not _
      rw [← hp]
      apply Nat.add_le_add
      · by_cases ha : A.Nonempty
        · obtain ⟨w, hw⟩ := ha
          obtain ⟨hw', hwx⟩ := mem_filter.mp hw
          have hle := (ok w hw').2.1
          rw [hwx] at hle
          rw [if_pos hle]
          exact bound x A (filter_subset _ _) fun t ht => (mem_filter.mp ht).2
        · rw [not_nonempty_iff_eq_empty.mp ha]
          simp
      · have hx' : x ≤ a := Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr hm)
        refine ih _ B ((Nat.mod_lt _ (by positivity : 0 < 2^x)).trans_le
          (Nat.pow_le_pow_right (by decide) hx')) ?_ ?_
        · intro w hw
          obtain ⟨hw', hne⟩ := mem_filter.mp hw
          have hh := ok w hw'
          have he : g w < x := lt_of_le_of_ne (bit_le hh.1) hne
          exact ⟨by rw [Nat.testBit_mod_two_pow, decide_eq_true he, hh.1]; rfl, hh.2⟩
        · exact fun z T ht => bound z T (ht.trans (filter_subset _ _))
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

private def Separate (D : α → ℕ → ℕ) (k : ℕ) (U : Finset α) : Prop :=
  ∀ u ∈ U, ∀ w ∈ U, (∀ i ∈ Icc 2 (k+1), D u i = D w i) → u = w

private theorem count_bound (D : α → ℕ → ℕ) (k s v : ℕ) (U : Finset α)
    (hs : s < 2^30) (ok : ∀ u ∈ U, Valid (D u) k s v) (sep : Separate D k U) :
    U.card ≤ run k s v := by
  induction k generalizing s v U with
  | zero =>
    by_cases hu : U.Nonempty
    · obtain ⟨u, hu⟩ := hu
      have hv := (ok u hu).total
      simp at hv
      rw [← hv]
      exact card_le_one.mpr (fun x hx z hz => sep x hx z hz (by simp))
    · rw [not_nonempty_iff_eq_empty.mp hu]
      simp
  | succ k ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨u, hu⟩ := hu
      let y := k+2
      let g := fun w => D w y
      have part : ∀ (x : ℕ) (T : Finset α), T ⊆ U → (∀ w ∈ T, g w = x) →
          T.card ≤ run k (s ^^^ 2^(if x = 0 then y else x)) (v - x^y) := by
        intro x T hsub hx
        by_cases ht : T.Nonempty
        · obtain ⟨w, hw⟩ := ht
          have hslot : ∀ z ∈ T, slot (D z) y = if x = 0 then y else x := by
            intro z hz
            unfold slot
            rw [show D z y = x from hx z hz]
          apply ih
          · rw [← hslot w hw]
            exact smaller hs ((ok w (hsub hw)).avail _ (last_mem k))
          · intro z hz
            have hh := (descend (ok z (hsub hz))).2.2
            rw [hslot z hz, show D z y = x from hx z hz] at hh
            exact hh
          · intro z hz z' hz' he
            apply sep z (hsub hz) z' (hsub hz')
            intro i hi
            by_cases hiy : i = y
            · subst i
              exact (hx z hz).trans (hx z' hz').symm
            · apply he
              have hi' := mem_Icc.mp hi
              exact mem_Icc.mpr ⟨hi'.1, by unfold y at hiy; omega⟩
        · rw [not_nonempty_iff_eq_empty.mp ht]
          simp
      have hc := (descend (ok u hu)).2.1.trans (Nat.add_le_add_right
        (Nat.pow_le_pow_left ((slot_ge _ _).trans (bit_le ((ok u hu).avail _ (last_mem k)))) y) _)
      rw [run, step]
      rw [if_neg (Nat.not_lt.mpr hc)]
      let A := U.filter fun w => g w = 0
      let B := U.filter fun w => ¬g w = 0
      have hp : A.card + B.card = U.card := card_filter_add_card_filter_not _
      rw [← hp]
      apply Nat.add_le_add
      · by_cases ha : A.Nonempty
        · obtain ⟨w, hw⟩ := ha
          obtain ⟨hw', he⟩ := mem_filter.mp hw
          have he' : D w (k+2) = 0 := he
          have hh := (ok w hw').avail _ (last_mem k)
          have hcap := (descend (ok w hw')).2.1
          simp [slot, he'] at hh
          simp [he'] at hcap
          rw [if_pos (by simp [hh, hcap])]
          simpa [y] using part 0 A (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2)
        · rw [not_nonempty_iff_eq_empty.mp ha]
          simp
      · refine scan_card _ _ _ _ _ g _ _ B hs ?_ ?_
        · intro w hw
          obtain ⟨hw', he⟩ := mem_filter.mp hw
          have hne : D w (k+2) ≠ 0 := he
          have hh := (ok w hw').avail _ (last_mem k)
          have hdesc := descend (ok w hw')
          exact ⟨by simpa [slot, hne] using hh, hdesc.1, hdesc.2.1⟩
        · intro x T ht hx
          by_cases hT : T.Nonempty
          · obtain ⟨w, hw⟩ := hT
            have hne : x ≠ 0 := (hx w hw) ▸ (mem_filter.mp (ht hw)).2
            simpa [hne] using part x T (ht.trans (filter_subset _ _)) hx
          · rw [not_nonempty_iff_eq_empty.mp hT]
            simp
    · rw [not_nonempty_iff_eq_empty.mp hu]
      simp

private abbrev W := Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)
private def reps : Set W :=
  {w | 0 < w.1 ∧ StrictMono w.2.1 ∧ (∀ i, 1 < w.2.1 i) ∧ Set.range w.2.1 = Set.range w.2.2 ∧
    ∑ i, w.2.1 i ^ w.2.2 i = 414448235}

-- Index the summands by exponent. Both sequences list their common
-- range without repetitions, since the base sequence is strictly increasing.
private noncomputable def code (w : W) (j : ℕ) : ℕ := by
  classical
  exact if h : j ∈ Set.range w.2.2 then w.2.1 h.choose else 0

private lemma exp_inj {w : W} (h : w ∈ reps) : Function.Injective w.2.2 := by
  have he : univ.image w.2.2 = univ.image w.2.1 := by
    ext x
    simpa [Set.mem_range] using Set.ext_iff.mp h.2.2.2.1.symm x
  have hc : (univ.image w.2.2).card = (univ : Finset (Fin w.1)).card := by
    rw [he, card_image_of_injective _ h.2.1.injective]
  exact fun _ _ heq => (card_image_iff.mp hc) (mem_univ _) (mem_univ _) heq

private lemma exp_bounds {w : W} (h : w ∈ reps) (i : Fin w.1) : w.2.2 i ∈ Icc 2 28 := by
  have hr : w.2.2 i ∈ Set.range w.2.1 := h.2.2.2.1.symm ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := hr
  refine mem_Icc.mpr ⟨hj ▸ h.2.2.1 j, ?_⟩
  by_contra! hgt
  have hb : 2^29 ≤ 414448235 :=
    calc
      2^29 ≤ 2 ^ w.2.2 i := Nat.pow_le_pow_right (by decide) hgt
      _ ≤ w.2.1 i ^ w.2.2 i := Nat.pow_le_pow_left (h.2.2.1 i) _
      _ ≤ ∑ j, w.2.1 j ^ w.2.2 j := by
        rw [← add_sum_erase _ _ (mem_univ i)]
        exact Nat.le_add_right _ _
      _ = 414448235 := h.2.2.2.2
  exact (by decide : ¬2^29 ≤ 414448235) hb

private lemma at_exp {w : W} (h : w ∈ reps) (i : Fin w.1) :
    code w (w.2.2 i) = w.2.1 i := by
  unfold code
  rw [dif_pos (Set.mem_range_self i)]
  exact congrArg w.2.1 (exp_inj h (Exists.choose_spec (Set.mem_range_self i)))

private lemma at_gap {w : W} {i : ℕ} (hi : i ∉ Set.range w.2.2) : code w i = 0 := by
  unfold code
  rw [dif_neg hi]

private lemma slot_exp {w : W} (h : w ∈ reps) (i : Fin w.1) :
    slot (code w) (w.2.2 i) = w.2.1 i := by
  have hz : w.2.1 i ≠ 0 := by have := h.2.2.1 i; omega
  simp [slot, at_exp h, hz]

private lemma slot_gap {w : W} {i : ℕ} (hi : i ∉ Set.range w.2.2) : slot (code w) i = i := by
  simp [slot, at_gap hi]

private lemma code_valid {w : W} (h : w ∈ reps) : Valid (code w) 27 536870908 414448235 := by
  have hr : ∀ i, w.2.1 i ∈ Set.range w.2.2 := fun i => h.2.2.2.1 ▸ Set.mem_range_self i
  have hm : ∀ i ∈ Icc 2 28, slot (code w) i ∈ Icc 2 28 := by
    intro i hi
    by_cases he : i ∈ Set.range w.2.2
    · obtain ⟨j, rfl⟩ := he
      rw [slot_exp h]
      obtain ⟨k, hk⟩ := hr j
      rw [← hk]
      exact exp_bounds h k
    · rw [slot_gap he]
      exact hi
  refine ⟨?_, fun i hi => (mem_Icc.mp (hm i hi)).1, ?_, ?_⟩
  · intro i hi
    have test : ∀ x : Fin 29, 2 ≤ x.val → (536870908 : ℕ).testBit x.val = true := by decide
    have hh := mem_Icc.mp (hm i hi)
    exact test ⟨_, Nat.lt_succ_of_le hh.2⟩ hh.1
  · intro i _ j _ he
    by_cases hi : i ∈ Set.range w.2.2
    · obtain ⟨a, rfl⟩ := hi
      rw [slot_exp h] at he
      by_cases hj : j ∈ Set.range w.2.2
      · obtain ⟨b, rfl⟩ := hj
        rw [slot_exp h] at he
        exact congrArg _ (h.2.1.injective he)
      · rw [slot_gap hj] at he
        exact (hj (he ▸ hr a)).elim
    · rw [slot_gap hi] at he
      by_cases hj : j ∈ Set.range w.2.2
      · obtain ⟨b, rfl⟩ := hj
        rw [slot_exp h] at he
        exact (hi (he.symm ▸ hr b)).elim
      · rw [slot_gap hj] at he
        exact he
  · have hsub : univ.image w.2.2 ⊆ Icc 2 28 := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact exp_bounds h j
    rw [← sum_subset hsub, sum_image (exp_inj h).injOn]
    · simp only [at_exp h]
      exact h.2.2.2.2
    · intro i hi hnot
      have hgap : i ∉ Set.range w.2.2 := by simpa [Set.mem_range] using hnot
      have hi' : i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
      rw [at_gap hgap, zero_pow hi']

private lemma common {u w : W} (hu : u ∈ reps)
    (he : ∀ i ∈ Icc 2 28, code u i = code w i) :
    Set.range u.2.2 ⊆ Set.range w.2.2 := by
  rintro _ ⟨i, rfl⟩
  by_contra hn
  have hh := he _ (exp_bounds hu i)
  rw [at_exp hu, at_gap hn] at hh
  have := hu.2.2.1 i
  omega

private lemma recover {u w : W} (hu : u ∈ reps) (hw : w ∈ reps)
    (he : ∀ i ∈ Icc 2 28, code u i = code w i) : u = w := by
  have hr := Set.Subset.antisymm (common hu he) (common hw (fun i hi => (he i hi).symm))
  have hs : Set.range u.2.1 = Set.range w.2.1 := hu.2.2.2.1.trans (hr.trans hw.2.2.2.1.symm)
  have heq : univ.image u.2.1 = univ.image w.2.1 := by
    ext x
    simpa [Set.mem_range] using Set.ext_iff.mp hs x
  have hc := congrArg Finset.card heq
  rw [card_image_of_injective _ hu.2.1.injective, card_image_of_injective _ hw.2.1.injective,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  rcases u with ⟨t, s, x⟩
  rcases w with ⟨t', s', x'⟩
  change t = t' at hc
  subst t'
  change univ.image s = univ.image s' at heq
  have hn : (univ.image s).card = t := by
    rw [card_image_of_injective _ hu.2.1.injective, card_univ, Fintype.card_fin]
  have hss : s = s' := by
    have h₁ := orderEmbOfFin_unique hn (f := s) (fun i => mem_image_of_mem s (mem_univ i)) hu.2.1
    have h₂ := orderEmbOfFin_unique hn (f := s')
      (fun i => heq.symm ▸ mem_image_of_mem s' (mem_univ i)) hw.2.1
    exact h₁.trans h₂.symm
  subst s'
  have hxx : x = x' := by
    funext i
    have hmem : x i ∈ Set.range x' := hr ▸ (Set.mem_range_self i : x i ∈ Set.range x)
    obtain ⟨j, hj⟩ := hmem
    have hh := he _ (exp_bounds hu i)
    rw [at_exp hu] at hh
    change s i = code _ (x i) at hh
    rw [← hj, at_exp hw] at hh
    have hij : i = j := hu.2.1.injective hh
    exact hij.symm ▸ hj.symm
  subst x'
  rfl

private theorem finite_bound (U : Finset W) (h : ↑U ⊆ reps) :
    U.card ≤ run 27 536870908 414448235 :=
  count_bound code 27 _ _ U (by decide) (fun _ hu => code_valid (h hu))
    (fun _ hu _ hw => recover (h hu) (h hw))

-- The seven concrete witnesses. Each row lists the bases in increasing order,
-- followed by the corresponding exponents.
private def row (t : ℕ) (s x : List ℕ) : W :=
  ⟨t, fun i => s.getD i.val 0, fun i => x.getD i.val 0⟩

private lemma same_range {t : ℕ} {s x : Fin t → ℕ}
    (h : ∀ i, ∃ j, s i = x j) (h' : ∀ i, ∃ j, x i = s j) : Set.range s = Set.range x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, hj.symm⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h' i
    exact ⟨j, hj.symm⟩

private def w0 : W := row 7 [2, 4, 5, 7, 9, 10, 12] [10, 12, 4, 2, 9, 7, 5]

private lemma w0_mem : w0 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w0.1, i < j → w0.2.1 i < w0.2.1 j by decide +kernel) i j
  · unfold w0 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl

private def w1 : W := row 10 [2, 3, 5, 6, 7, 8, 10, 11, 12, 13] [12, 13, 11, 3, 10, 8, 2, 6, 5, 7]

private lemma w1_mem : w1 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w1.1, i < j → w1.2.1 i < w1.2.1 j by decide +kernel) i j
  · unfold w1 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl

private def w2 : W := row 12 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 21] [21, 13, 11, 9, 4, 10, 8, 2, 5, 7, 3, 6]

private lemma w2_mem : w2 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w2.1, i < j → w2.2.1 i < w2.2.1 j by decide +kernel) i j
  · unfold w2 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl

private def w3 : W := row 10 [2, 3, 4, 5, 6, 7, 8, 9, 11, 22] [22, 5, 11, 7, 4, 2, 8, 9, 6, 3]

private lemma w3_mem : w3 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w3.1, i < j → w3.2.1 i < w3.2.1 j by decide +kernel) i j
  · unfold w3 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl

private def w4 : W := row 10 [2, 3, 4, 5, 6, 7, 8, 10, 18, 24] [24, 18, 10, 3, 5, 8, 7, 6, 2, 4]

private lemma w4_mem : w4 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w4.1, i < j → w4.2.1 i < w4.2.1 j by decide +kernel) i j
  · unfold w4 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl

private def w5 : W := row 9 [2, 3, 4, 5, 6, 8, 9, 18, 24] [24, 18, 8, 9, 3, 6, 4, 2, 5]

private lemma w5_mem : w5 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w5.1, i < j → w5.2.1 i < w5.2.1 j by decide +kernel) i j
  · unfold w5 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl

private def w6 : W := row 10 [2, 3, 4, 5, 6, 7, 9, 11, 12, 26] [26, 11, 12, 9, 5, 3, 2, 7, 4, 6]

private lemma w6_mem : w6 ∈ reps := by
  refine ⟨by decide, ?_, by decide +kernel, same_range (by decide +kernel) (by decide +kernel), ?_⟩
  · intro i j
    exact (show ∀ i j : Fin w6.1, i < j → w6.2.1 i < w6.2.1 j by decide +kernel) i j
  · unfold w6 row
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl


private def witness (i : Fin 7) : W :=
  [w0, w1, w2, w3, w4, w5, w6].getD i.val w0

private lemma witness_mem (i : Fin 7) : witness i ∈ reps := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    exact (by decide : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) i
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w0_mem
  · exact w1_mem
  · exact w2_mem
  · exact w3_mem
  · exact w4_mem
  · exact w5_mem
  · exact w6_mem

private def tag (w : W) : ℕ × ℕ := (w.1, if ht : 0 < w.1 then w.2.2 ⟨0, ht⟩ else 0)

private lemma witness_inj : Function.Injective witness := by
  have h : ∀ i j : Fin 7, tag (witness i) = tag (witness j) → i = j := by decide +kernel
  exact fun i j he => h i j (congrArg tag he)

private theorem exact_count (hc : run 27 536870908 414448235 = 7) : reps.ncard = 7 := by
  classical
  let S := univ.image witness
  have hs : S.card = 7 := by
    rw [show S = univ.image witness by rfl, card_image_of_injective _ witness_inj,
        card_univ, Fintype.card_fin]
  have sub : ↑S ⊆ reps := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact witness_mem i
  have he : reps = ↑S := by
    refine Set.Subset.antisymm ?_ sub
    intro w hw
    by_contra hn
    have hin : ↑(insert w S : Finset W) ⊆ reps := by
      rw [coe_insert]
      exact Set.insert_subset hw sub
    have hi := finite_bound _ hin
    rw [hc, card_insert_of_notMem hn, hs] at hi
    exact (by decide : ¬7 + 1 ≤ 7) hi
  rw [he, Set.ncard_coe_finset, hs]


-- Kernel computations are split at exponent 11. A cache miss would simply
-- recompute the subtree, so the indexing scheme does not have to be trusted.
private structure Table where
  read : Nat → Nat → Nat
  correct : read = run 10

private def entry (a b n : Nat) (h : run 10 a b = n) : Table where
  read s v := if s = a ∧ v = b then n else run 10 s v
  correct := by
    funext s v
    split
    · next he => rw [he.1, he.2, h]
    · rfl

private def branch (cut : Nat) (l r : Table) : Table where
  read s v := if s * 1000000000 + v < cut then l.read s v else r.read s v
  correct := by
    funext s v
    rw [l.correct, r.correct, ite_self]

private def upper (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, s, v => f s v
  | k+1, s, v => step (upper f k) (k+12) s v

private theorem upper_ok (k : Nat) : upper (run 10) k = run (10+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext s v
    change step (upper (run 10) k) (k+12) s v = step (run (10+k)) (10+k+2) s v
    rw [ih, show k+12 = 10+k+2 by omega]

set_option maxHeartbeats 6000000 in
private def b519 : Table := entry 134221816 280230507 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b545 : Table := entry 268439544 146012779 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b487 : Table := entry 67112952 347339371 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b417 : Table := entry 16781304 397671019 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b453 : Table := entry 33558520 380893803 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b380 : Table := entry 8392696 406059627 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b343 : Table := entry 4198392 410253931 1 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b306 : Table := entry 2101240 412351083 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b269 : Table := entry 1052664 413399659 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b489 : Table := entry 67117032 330562155 1 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b511 : Table := entry 67178480 304292650 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b505 : Table := entry 67145712 332990464 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b492 : Table := entry 67121136 345745048 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b490 : Table := entry 67117040 346807930 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b232 : Table := entry 528376 413923947 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b498 : Table := entry 67129328 342556402 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b522 : Table := entry 134225904 279699066 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b524 : Table := entry 134230000 278636184 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b529 : Table := entry 134238192 275447538 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b491 : Table := entry 67121128 280230507 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b521 : Table := entry 134225896 263453291 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b535 : Table := entry 134254576 265881600 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b523 : Table := entry 134229992 213121643 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b185 : Table := entry 266232 414186091 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b548 : Table := entry 268447720 78903915 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b547 : Table := entry 268443632 145481338 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b549 : Table := entry 268447728 144418456 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b129 : Table := entry 135160 414317163 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b457 : Table := entry 33566696 313784939 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b428 : Table := entry 16797680 392888050 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b483 : Table := entry 33689584 251753640 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b464 : Table := entry 33574896 376110834 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b471 : Table := entry 33591280 366544896 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b422 : Table := entry 16789488 396076696 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b546 : Table := entry 268443624 129235563 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b552 : Table := entry 268455920 141229810 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b418 : Table := entry 16785368 153530394 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b539 : Table := entry 134287344 237183786 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b542 : Table := entry 134352880 151090344 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b477 : Table := entry 33624048 337847082 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b516 : Table := entry 67244016 218199208 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b458 : Table := entry 33566704 379299480 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b456 : Table := entry 33562608 380362362 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b463 : Table := entry 33574888 112458347 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b454 : Table := entry 33562584 136753178 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b420 : Table := entry 16785392 397139578 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b435 : Table := entry 16814064 383322112 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b488 : Table := entry 67117016 103198746 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b455 : Table := entry 33562600 364116587 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b184 : Table := entry 266228 27027746 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b381 : Table := entry 8396760 161919002 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b383 : Table := entry 8396784 405528186 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b385 : Table := entry 8400880 404465304 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b391 : Table := entry 8409072 401276658 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b382 : Table := entry 8396776 389282411 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b398 : Table := entry 8425456 391710720 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b555 : Table := entry 268472304 131663872 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b390 : Table := entry 8409064 137624171 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b427 : Table := entry 16797672 129235563 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b348 : Table := entry 4206576 408659608 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b346 : Table := entry 4202480 409722490 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b345 : Table := entry 4202472 393476715 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b354 : Table := entry 4214768 405470962 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b558 : Table := entry 268505072 102966058 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b497 : Table := entry 67129320 78903915 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b361 : Table := entry 4231152 395905024 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b419 : Table := entry 16785384 380893803 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b441 : Table := entry 16846832 354624298 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b128 : Table := entry 135156 285308072 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b421 : Table := entry 16789480 330562155 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b309 : Table := entry 2105328 411819642 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b447 : Table := entry 16912368 268530856 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b317 : Table := entry 2117616 407568114 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b311 : Table := entry 2109424 410756760 1 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b367 : Table := entry 4263920 367207210 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b344 : Table := entry 4202456 166113306 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b353 : Table := entry 4214760 141818475 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b404 : Table := entry 8458224 363012906 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b324 : Table := entry 2134000 398002176 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b520 : Table := entry 134225880 36089882 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b280 : Table := entry 1069040 408616690 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b81 : Table := entry 69624 414382699 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b274 : Table := entry 1060848 411805336 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b308 : Table := entry 2105320 395573867 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b287 : Table := entry 1085424 399050752 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b561 : Table := entry 268570608 16872616 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b330 : Table := entry 2166768 369304362 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b250 : Table := entry 561136 399575040 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b243 : Table := entry 544752 409140978 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b272 : Table := entry 1056752 412868218 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b384 : Table := entry 8400872 338950763 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b237 : Table := entry 536560 412329624 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b528 : Table := entry 134238184 11795051 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b210 : Table := entry 298992 399837184 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b235 : Table := entry 532464 413392506 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b316 : Table := entry 2117608 143915627 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b201 : Table := entry 282608 409403122 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b271 : Table := entry 1056744 396622443 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b293 : Table := entry 1118192 370352938 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b80 : Table := entry 69620 371401514 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b410 : Table := entry 8523760 276919464 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b150 : Table := entry 151536 409534194 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b163 : Table := entry 167920 399968256 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b44 : Table := entry 36852 400099328 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b190 : Table := entry 270320 413654650 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b193 : Table := entry 274416 412591768 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b347 : Table := entry 4206568 343145067 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b188 : Table := entry 270312 397408875 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b234 : Table := entry 532456 397146731 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b307 : Table := entry 2105304 168210458 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b256 : Table := entry 593904 370877226 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b139 : Table := entry 143344 412722840 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b45 : Table := entry 36856 414415467 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b279 : Table := entry 1069032 144964203 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b133 : Table := entry 139240 397539947 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b135 : Table := entry 139248 413785722 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b310 : Table := entry 2109416 345242219 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b273 : Table := entry 1060840 346290795 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b496 : Table := entry 67125216 328967832 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b507 : Table := entry 67149792 316213248 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b501 : Table := entry 67133408 325779186 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b218 : Table := entry 331760 371139370 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b373 : Table := entry 4329456 281113768 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b513 : Table := entry 67182560 287515434 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b17 : Table := entry 20460 146012779 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b336 : Table := entry 2232304 283210920 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b469 : Table := entry 33583072 309001970 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b242 : Table := entry 544744 145488491 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b532 : Table := entry 134242272 258670322 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b18 : Table := entry 20468 409665266 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b474 : Table := entry 33599456 299436032 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b173 : Table := entry 200688 285242536 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b503 : Table := entry 67137504 275447538 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b537 : Table := entry 134258656 249104384 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b174 : Table := entry 200688 371270442 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b526 : Table := entry 134234080 212590202 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b270 : Table := entry 1056728 169259034 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b508 : Table := entry 67153888 265881600 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b117 : Table := entry 102384 400033792 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b299 : Table := entry 1183728 284259496 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b527 : Table := entry 134234080 261858968 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b262 : Table := entry 659440 284783784 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b534 : Table := entry 134246368 208338674 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b495 : Table := entry 67125216 279699066 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b461 : Table := entry 33570784 313253498 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b236 : Table := entry 536552 346815083 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b538 : Table := entry 134262752 198772736 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b103 : Table := entry 86000 409599730 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b378 : Table := entry 4460528 22833442 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b226 : Table := entry 397296 285045928 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b415 : Table := entry 8654832 18639138 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b479 : Table := entry 33628128 321069866 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b19 : Table := entry 20472 414431851 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b551 : Table := entry 268451808 127641240 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b199 : Table := entry 282600 145750635 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b473 : Table := entry 33595360 349767680 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b452 : Table := entry 17043440 10250530 2 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b85 : Table := entry 73704 397605483 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b424 : Table := entry 16793552 151936071 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b429 : Table := entry 16801744 148747425 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b191 : Table := entry 274408 347077227 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b467 : Table := entry 33578976 359333618 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b480 : Table := entry 33632224 270738218 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b553 : Table := entry 268460000 124452594 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b162 : Table := entry 167920 285275304 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b137 : Table := entry 143336 347208299 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b462 : Table := entry 33570784 362522264 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b341 : Table := entry 2363376 24930594 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b517 : Table := entry 67248096 201421992 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b540 : Table := entry 134291424 220406570 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b550 : Table := entry 268451808 78372474 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b485 : Table := entry 33693664 234976424 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b233 : Table := entry 532440 169783322 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b148 : Table := entry 151528 145881707 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b217 : Table := entry 331760 26962210 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b225 : Table := entry 397296 26896674 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b450 : Table := entry 16920544 201421992 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b514 : Table := entry 67186656 237183786 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b541 : Table := entry 134295520 170074922 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b304 : Table := entry 1314800 25979170 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b437 : Table := entry 16818144 366544896 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b91 : Table := entry 77808 412788376 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b87 : Table := entry 73712 413851258 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b399 : Table := entry 8429520 147570095 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b443 : Table := entry 16850912 337847082 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b149 : Table := entry 151536 285291688 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b186 : Table := entry 270296 170045466 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b134 : Table := entry 139248 285303976 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b518 : Table := entry 67252192 151090344 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b138 : Table := entry 143344 285299880 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b438 : Table := entry 16822240 316213248 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b431 : Table := entry 16801760 376110834 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b389 : Table := entry 8404960 387688088 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b130 : Table := entry 139220 41167447 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b486 : Table := entry 33697760 184644776 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b392 : Table := entry 8413136 157136033 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b556 : Table := entry 268476384 114886656 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b209 : Table := entry 298992 26994978 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b387 : Table := entry 8404944 160324679 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b2 : Table := entry 8172 397671019 1 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b267 : Table := entry 790512 26503458 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b460 : Table := entry 33570768 135158855 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b466 : Table := entry 33578976 111926906 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b67 : Table := entry 53232 409632498 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b66 : Table := entry 53232 400082944 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b88 : Table := entry 77796 304292650 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b554 : Table := entry 268464096 74120946 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b200 : Table := entry 282608 27011362 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b494 : Table := entry 67125200 101604423 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b192 : Table := entry 274416 27019554 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b426 : Table := entry 16793568 379299480 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b7 : Table := entry 12280 414440043 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b444 : Table := entry 16855008 287515434 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b352 : Table := entry 4210656 391882392 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b432 : Table := entry 16805856 127641240 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b400 : Table := entry 8429536 374933504 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b101 : Table := entry 85992 145947243 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b459 : Table := entry 33570760 69644314 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b423 : Table := entry 16793544 86421530 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b116 : Table := entry 102384 371368746 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b395 : Table := entry 8417248 136029848 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b543 : Table := entry 134356960 134313128 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b357 : Table := entry 4218848 388693746 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b436 : Table := entry 16818128 139181487 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b449 : Table := entry 16916448 251753640 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b559 : Table := entry 268509152 86188842 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b6 : Table := entry 12276 412853912 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b468 : Table := entry 33583072 110864024 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b102 : Table := entry 86000 371385130 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b65 : Table := entry 53224 145980011 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b465 : Table := entry 33578960 131970209 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b430 : Table := entry 16801760 128704122 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b506 : Table := entry 67149776 88849839 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b189 : Table := entry 270320 27023650 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b50 : Table := entry 40944 400095232 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b393 : Table := entry 8413152 137092730 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b54 : Table := entry 45040 400091136 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b425 : Table := entry 16793568 330030714 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b49 : Table := entry 40936 397638251 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b433 : Table := entry 16805856 325779186 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b394 : Table := entry 8413152 384499442 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b472 : Table := entry 33595344 122404271 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b544 : Table := entry 134361056 83981480 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b413 : Table := entry 8531936 209810600 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b131 : Table := entry 139224 170176538 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b147 : Table := entry 151524 16872616 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b320 : Table := entry 2121696 390790898 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b90 : Table := entry 77808 371393322 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b89 : Table := entry 77800 347273835 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b136 : Table := entry 143332 218199208 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b350 : Table := entry 4210640 164518983 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b405 : Table := entry 8462288 118872281 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b86 : Table := entry 73712 371397418 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b478 : Table := entry 33628112 93706457 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b499 : Table := entry 67133392 98415777 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b442 : Table := entry 16850896 110483673 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b406 : Table := entry 8462304 346235690 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b315 : Table := entry 2113504 393979544 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b500 : Table := entry 67133408 78372474 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b403 : Table := entry 8441824 123275264 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b407 : Table := entry 8466400 295904042 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b386 : Table := entry 8404936 94810138 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b132 : Table := entry 139236 268530856 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b355 : Table := entry 4218832 161330337 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b502 : Table := entry 67137504 77309592 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b356 : Table := entry 4218848 141287034 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b48 : Table := entry 40932 383322112 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b362 : Table := entry 4235216 151764399 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b358 : Table := entry 4222944 140224152 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b363 : Table := entry 4235232 379127808 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b4 : Table := entry 8184 414444139 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b55 : Table := entry 45040 412821144 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b100 : Table := entry 85988 102966058 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b401 : Table := entry 8433632 324601856 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b368 : Table := entry 4267984 123066585 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b557 : Table := entry 268480480 64555008 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b83 : Table := entry 73688 170242074 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b51 : Table := entry 40944 413884026 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b440 : Table := entry 16830432 114886656 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b283 : Table := entry 1073120 391839474 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b512 : Table := entry 67182544 60152025 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b349 : Table := entry 4210632 99004442 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b278 : Table := entry 1064928 395028120 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b369 : Table := entry 4268000 350429994 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b47 : Table := entry 40920 170274842 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b388 : Table := entry 8404960 338419322 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b3 : Table := entry 8180 413916794 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b366 : Table := entry 4247520 127469568 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b536 : Table := entry 134258640 21740975 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b25 : Table := entry 24552 397654635 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b396 : Table := entry 8417248 334167794 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b246 : Table := entry 548832 392363762 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b32 : Table := entry 28656 409657074 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b26 : Table := entry 24560 409661170 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b46 : Table := entry 40916 155958703 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b370 : Table := entry 4272096 300098346 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b326 : Table := entry 2138080 381224960 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b376 : Table := entry 4337632 214004904 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b332 : Table := entry 2170848 352527146 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b321 : Table := entry 2125792 142321304 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b312 : Table := entry 2113480 101101594 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b23 : Table := entry 24548 392888050 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b64 : Table := entry 53220 131663872 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b313 : Table := entry 2113488 166616135 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b84 : Table := entry 73700 354624298 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b482 : Table := entry 33640416 69411626 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b241 : Table := entry 540640 395552408 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b510 : Table := entry 67162080 64555008 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b24 : Table := entry 24552 146008683 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b318 : Table := entry 2121680 163427489 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b364 : Table := entry 4239328 328796160 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b319 : Table := entry 2121696 143384186 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b5 : Table := entry 12268 347339371 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b412 : Table := entry 8527840 260142248 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b446 : Table := entry 16863200 86188842 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b30 : Table := entry 28648 146004587 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b82 : Table := entry 73684 127260889 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b33 : Table := entry 28656 412837528 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b205 : Table := entry 286688 392625906 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b289 : Table := entry 1089504 382273536 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b187 : Table := entry 270308 10250530 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b530 : Table := entry 134242256 31306913 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b351 : Table := entry 4210656 342613626 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b27 : Table := entry 24560 413900410 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b8 : Table := entry 16332 103198746 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b359 : Table := entry 4222944 338362098 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b252 : Table := entry 565216 382797824 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b198 : Table := entry 278496 395814552 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b476 : Table := entry 33607648 98109440 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b333 : Table := entry 2174944 302195498 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b295 : Table := entry 1122272 353575722 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b331 : Table := entry 2170832 125163737 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b156 : Table := entry 155616 392756978 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b329 : Table := entry 2150368 129566720 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b275 : Table := entry 1064904 102150170 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b14 : Table := entry 16360 397662827 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b409 : Table := entry 8474592 94577450 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b213 : Table := entry 303072 383059968 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b53 : Table := entry 45032 347306603 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b325 : Table := entry 2138064 153861551 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b525 : Table := entry 134234064 34495559 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b0 : Table := entry 4092 414448235 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b28 : Table := entry 28644 144418456 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b372 : Table := entry 4280288 98771754 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b22 : Table := entry 24548 145481338 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b281 : Table := entry 1073104 164476065 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b296 : Table := entry 1126368 303244074 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b146 : Table := entry 147424 395945624 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b375 : Table := entry 4333536 264336552 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b339 : Table := entry 2240480 216102056 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b276 : Table := entry 1064912 167664711 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b167 : Table := entry 172000 383191040 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b327 : Table := entry 2142176 330893312 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b284 : Table := entry 1077216 143369880 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b322 : Table := entry 2125792 340459250 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b314 : Table := entry 2113504 344710778 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b277 : Table := entry 1064928 345759354 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b282 : Table := entry 1073120 144432762 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b493 : Table := entry 67125192 36089882 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b258 : Table := entry 597984 354100010 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b15 : Table := entry 16368 412849816 1 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b20 : Table := entry 24532 165524641 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b52 : Table := entry 45028 332990464 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b259 : Table := entry 602080 303768362 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b238 : Table := entry 540616 102674458 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b16 : Table := entry 16368 413908602 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b448 : Table := entry 16916432 24390231 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b290 : Table := entry 1093600 331941888 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b1 : Table := entry 8156 170307610 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b12 : Table := entry 16356 396076696 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b21 : Table := entry 24536 170291226 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b335 : Table := entry 2183136 100868906 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b240 : Table := entry 540640 346283642 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b221 : Table := entry 335840 354362154 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b285 : Table := entry 1077216 341507826 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b288 : Table := entry 1089488 154910127 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b222 : Table := entry 339936 304030506 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b292 : Table := entry 1101792 130615296 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b244 : Table := entry 548816 165000353 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b560 : Table := entry 268513248 35857194 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b294 : Table := entry 1122256 126212313 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b31 : Table := entry 28648 347322987 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b338 : Table := entry 2236384 266433704 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b253 : Table := entry 569312 332466176 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b302 : Table := entry 1191904 217150632 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b247 : Table := entry 552928 143894168 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b245 : Table := entry 548832 144957050 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b180 : Table := entry 208864 304161578 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b248 : Table := entry 552928 342032114 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b109 : Table := entry 90080 392822514 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b178 : Table := entry 204768 354493226 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b197 : Table := entry 278496 346545786 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b239 : Table := entry 540624 168188999 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b374 : Table := entry 4333520 36973143 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b411 : Table := entry 8527824 32778839 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b337 : Table := entry 2236368 39070295 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b298 : Table := entry 1134560 101917482 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b121 : Table := entry 106464 383256576 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b29 : Table := entry 28644 342556402 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b145 : Table := entry 147424 346676858 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b99 : Table := entry 81888 396011160 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b202 : Table := entry 286672 165262497 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b214 : Table := entry 307168 332728320 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b263 : Table := entry 663504 40643159 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b206 : Table := entry 290784 144156312 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b300 : Table := entry 1187792 40118871 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b204 : Table := entry 286688 145219194 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b194 : Table := entry 278472 102936602 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b251 : Table := entry 565200 155434415 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b301 : Table := entry 1187808 267482280 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b13 : Table := entry 16360 347335275 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b255 : Table := entry 577504 131139584 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b515 : Table := entry 67194848 35857194 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b261 : Table := entry 610272 102441770 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b265 : Table := entry 667616 217674920 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b195 : Table := entry 278480 168451143 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b122 : Table := entry 110560 304259882 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b257 : Table := entry 597968 126736601 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b531 : Table := entry 134242272 11263610 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b207 : Table := entry 290784 342294258 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b169 : Table := entry 176096 332859392 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b484 : Table := entry 33693648 7613015 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b112 : Table := entry 94176 304276266 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b227 : Table := entry 401360 40905303 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b230 : Table := entry 405472 217937064 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b73 : Table := entry 57312 392855282 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b152 : Table := entry 155600 165393569 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b216 : Table := entry 315360 131401728 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b160 : Table := entry 159712 342425330 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b264 : Table := entry 663520 268006568 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b11 : Table := entry 16356 346807930 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b154 : Table := entry 155616 145350266 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b158 : Table := entry 159712 144287384 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b140 : Table := entry 147400 103067674 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b142 : Table := entry 147408 168582215 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b211 : Table := entry 303056 155696559 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b179 : Table := entry 208864 218133672 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b63 : Table := entry 49120 396043928 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b9 : Table := entry 16340 168713287 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b177 : Table := entry 204768 268465320 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b96 : Table := entry 81888 304288554 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b168 : Table := entry 176096 218166440 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b97 : Table := entry 81888 346742394 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b172 : Table := entry 184288 131532800 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b229 : Table := entry 401376 268268712 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b10 : Table := entry 16344 170299418 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b165 : Table := entry 171984 155827631 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b533 : Table := entry 134246368 10200728 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b159 : Table := entry 159712 218182824 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b219 : Table := entry 335824 126998745 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b123 : Table := entry 110560 332924928 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b72 : Table := entry 57312 383305728 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b93 : Table := entry 81864 103133210 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b42 : Table := entry 32736 392879858 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b224 : Table := entry 348128 102703914 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b119 : Table := entry 106448 155893167 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b120 : Table := entry 106464 354591530 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b166 : Table := entry 172000 268498088 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b62 : Table := entry 49120 383313920 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b113 : Table := entry 94176 342490866 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b155 : Table := entry 155616 268514472 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b105 : Table := entry 90064 165459105 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b43 : Table := entry 32736 396060312 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b111 : Table := entry 94176 144352920 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b95 : Table := entry 81872 168647751 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b107 : Table := entry 90080 145415802 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b57 : Table := entry 49096 103165978 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b143 : Table := entry 147424 218195112 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b108 : Table := entry 90080 354607914 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b127 : Table := entry 118752 131598336 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b144 : Table := entry 147424 268522664 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b98 : Table := entry 81888 354616106 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b183 : Table := entry 217056 102834986 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b69 : Table := entry 57296 165491873 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b176 : Table := entry 204752 127129817 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b104 : Table := entry 90064 127244505 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b35 : Table := entry 32712 103182362 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b74 : Table := entry 61408 131655680 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b59 : Table := entry 49104 168680519 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b175 : Table := entry 204752 41101911 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b68 : Table := entry 57296 155942319 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b106 : Table := entry 90080 102961962 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b71 : Table := entry 57312 145448570 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b164 : Table := entry 171984 41134679 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b75 : Table := entry 61408 144385688 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b56 : Table := entry 49092 88849839 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b92 : Table := entry 81860 60152025 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b141 : Table := entry 147408 41159255 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b151 : Table := entry 155600 41151063 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b94 : Table := entry 81872 127252697 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b58 : Table := entry 49104 155950511 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b118 : Table := entry 106448 127228121 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b377 : Table := entry 4345824 12678312 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b70 : Table := entry 57312 131659776 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b126 : Table := entry 118752 102933290 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b110 : Table := entry 94176 102957866 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b61 : Table := entry 49120 346775162 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b77 : Table := entry 61408 342523634 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b37 : Table := entry 32720 168696903 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b36 : Table := entry 32720 165516449 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b60 : Table := entry 49120 332986368 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b434 : Table := entry 16809920 81638561 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b76 : Table := entry 61408 332974080 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b340 : Table := entry 2248672 14775464 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b39 : Table := entry 32736 145473146 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b38 : Table := entry 32736 144414360 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b157 : Table := entry 159712 16864424 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b182 : Table := entry 217056 16807080 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b171 : Table := entry 184288 16839848 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b402 : Table := entry 8437696 80461231 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b34 : Table := entry 32708 98415777 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b414 : Table := entry 8540128 8484008 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b397 : Table := entry 8421312 90027169 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b303 : Table := entry 1200096 15824040 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b153 : Table := entry 155616 16868520 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b41 : Table := entry 32736 346791546 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b470 : Table := entry 33587136 64861345 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b40 : Table := entry 32736 342552306 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b365 : Table := entry 4243392 84655535 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b266 : Table := entry 675808 16348328 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b360 : Table := entry 4227008 94221473 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b231 : Table := entry 413664 16610472 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b379 : Table := entry 4464608 6056226 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b439 : Table := entry 16826304 72072623 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b328 : Table := entry 2146240 86752687 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b323 : Table := entry 2129856 96318625 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b203 : Table := entry 286688 10234146 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b228 : Table := entry 401376 10119458 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b342 : Table := entry 2367456 8153378 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b196 : Table := entry 278496 10242338 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b220 : Table := entry 335840 10184994 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b291 : Table := entry 1097664 87801263 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b475 : Table := entry 33603520 55295407 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b212 : Table := entry 303072 10217762 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b286 : Table := entry 1081280 97367201 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b509 : Table := entry 67157952 21740975 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b305 : Table := entry 1318880 9201954 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b334 : Table := entry 2179008 58054873 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b297 : Table := entry 1130432 59103449 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b215 : Table := entry 311232 88587695 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b254 : Table := entry 573376 88325551 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b249 : Table := entry 556992 97891489 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b371 : Table := entry 4276160 55957721 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b408 : Table := entry 8470464 51763417 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b481 : Table := entry 33636288 26597593 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b268 : Table := entry 794592 9726242 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b208 : Table := entry 294848 98153633 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b260 : Table := entry 606144 59627737 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b504 : Table := entry 67141568 31306913 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b170 : Table := entry 180160 88718767 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b445 : Table := entry 16859072 43374809 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b125 : Table := entry 114624 88784303 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b223 : Table := entry 344000 59889881 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b161 : Table := entry 163776 98284705 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b416 : Table := entry 8658912 1861922 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b78 : Table := entry 65472 88833455 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b181 : Table := entry 212928 60020953 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b115 : Table := entry 98240 98350241 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b124 : Table := entry 114624 60119257 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b79 : Table := entry 65472 98383009 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b114 : Table := entry 98240 60135641 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b451 : Table := entry 16928736 95400 0 (by decide +kernel)
set_option maxHeartbeats 6000000 in
private def b562 : Table := entry 268574688 95400 0 (by decide +kernel)
private def t0_8 : Table := branch 8184414444139 (branch 8172397671019 (branch 8156170307610 b0 b1) (branch 8180413916794 b2 b3)) (branch 12276412853912 (branch 12268347339371 b4 b5) (branch 12280414440043 b6 b7))
private def t8_17 : Table := branch 16356396076696 (branch 16344170299418 (branch 16340168713287 b8 b9) (branch 16356346807930 b10 b11)) (branch 16360397662827 (branch 16360347335275 b12 b13) (branch 16368412849816 b14 (branch 16368413908602 b15 b16)))
private def t0_17 : Table := branch 16332103198746 t0_8 t8_17
private def t17_26 : Table := branch 24536170291226 (branch 20472414431851 (branch 20468409665266 b17 b18) (branch 24532165524641 b19 b20)) (branch 24548392888050 (branch 24548145481338 b21 b22) (branch 24552146008683 b23 (branch 24552397654635 b24 b25)))
private def t26_35 : Table := branch 28648146004587 (branch 28644144418456 (branch 24560413900410 b26 b27) (branch 28644342556402 b28 b29)) (branch 28656409657074 (branch 28648347322987 b30 b31) (branch 28656412837528 b32 (branch 32708098415777 b33 b34)))
private def t17_35 : Table := branch 24560409661170 t17_26 t26_35
private def t0_35 : Table := branch 20460146012779 t0_17 t17_35
private def t35_43 : Table := branch 32736145473146 (branch 32720168696903 (branch 32720165516449 b35 b36) (branch 32736144414360 b37 b38)) (branch 32736346791546 (branch 32736342552306 b39 b40) (branch 32736392879858 b41 b42))
private def t43_52 : Table := branch 40920170274842 (branch 36856414415467 (branch 36852400099328 b43 b44) (branch 40916155958703 b45 b46)) (branch 40936397638251 (branch 40932383322112 b47 b48) (branch 40944400095232 b49 (branch 40944413884026 b50 b51)))
private def t35_52 : Table := branch 32736396060312 t35_43 t43_52
private def t52_61 : Table := branch 49092088849839 (branch 45040400091136 (branch 45032347306603 b52 b53) (branch 45040412821144 b54 b55)) (branch 49104155950511 (branch 49096103165978 b56 b57) (branch 49104168680519 b58 (branch 49120332986368 b59 b60)))
private def t61_70 : Table := branch 53224145980011 (branch 49120396043928 (branch 49120383313920 b61 b62) (branch 53220131663872 b63 b64)) (branch 53232409632498 (branch 53232400082944 b65 b66) (branch 57296155942319 b67 (branch 57296165491873 b68 b69)))
private def t52_70 : Table := branch 49120346775162 t52_61 t61_70
private def t35_70 : Table := branch 45028332990464 t35_52 t52_70
private def t0_70 : Table := branch 32712103182362 t0_35 t35_70
private def t70_78 : Table := branch 61408131655680 (branch 57312383305728 (branch 57312145448570 b70 b71) (branch 57312392855282 b72 b73)) (branch 61408332974080 (branch 61408144385688 b74 b75) (branch 61408342523634 b76 b77))
private def t78_87 : Table := branch 73684127260889 (branch 69620371401514 (branch 65472098383009 b78 b79) (branch 69624414382699 b80 b81)) (branch 73700354624298 (branch 73688170242074 b82 b83) (branch 73704397605483 b84 (branch 73712371397418 b85 b86)))
private def t70_87 : Table := branch 65472088833455 t70_78 t78_87
private def t87_96 : Table := branch 77808412788376 (branch 77800347273835 (branch 77796304292650 b87 b88) (branch 77808371393322 b89 b90)) (branch 81864103133210 (branch 81860060152025 b91 b92) (branch 81872127252697 b93 (branch 81872168647751 b94 b95)))
private def t96_105 : Table := branch 85988102966058 (branch 81888354616106 (branch 81888346742394 b96 b97) (branch 81888396011160 b98 b99)) (branch 86000371385130 (branch 85992145947243 b100 b101) (branch 86000409599730 b102 (branch 90064127244505 b103 b104)))
private def t87_105 : Table := branch 81888304288554 t87_96 t96_105
private def t70_105 : Table := branch 73712413851258 t70_87 t87_105
private def t105_113 : Table := branch 90080392822514 (branch 90080145415802 (branch 90080102961962 b105 b106) (branch 90080354607914 b107 b108)) (branch 94176144352920 (branch 94176102957866 b109 b110) (branch 94176304276266 b111 b112))
private def t113_122 : Table := branch 102384400033792 (branch 98240098350241 (branch 98240060135641 b113 b114) (branch 102384371368746 b115 b116)) (branch 106448155893167 (branch 106448127228121 b117 b118) (branch 106464354591530 b119 (branch 106464383256576 b120 b121)))
private def t105_122 : Table := branch 94176342490866 t105_113 t113_122
private def t122_131 : Table := branch 118752102933290 (branch 114624060119257 (branch 110560332924928 b122 b123) (branch 114624088784303 b124 b125)) (branch 135156285308072 (branch 118752131598336 b126 b127) (branch 135160414317163 b128 (branch 139220041167447 b129 b130)))
private def t131_140 : Table := branch 139248413785722 (branch 139240397539947 (branch 139236268530856 b131 b132) (branch 139248285303976 b133 b134)) (branch 143336347208299 (branch 143332218199208 b135 b136) (branch 143344285299880 b137 (branch 143344412722840 b138 b139)))
private def t122_140 : Table := branch 139224170176538 t122_131 t131_140
private def t105_140 : Table := branch 110560304259882 t105_122 t122_140
private def t70_140 : Table := branch 90064165459105 t70_105 t105_140
private def t0_140 : Table := branch 57312131659776 t0_70 t70_140
private def t140_148 : Table := branch 147424268522664 (branch 147408168582215 (branch 147408041159255 b140 b141) (branch 147424218195112 b142 b143)) (branch 147424395945624 (branch 147424346676858 b144 b145) (branch 151524016872616 b146 b147))
private def t148_157 : Table := branch 155600165393569 (branch 151536409534194 (branch 151536285291688 b148 b149) (branch 155600041151063 b150 b151)) (branch 155616145350266 (branch 155616016868520 b152 b153) (branch 155616268514472 b154 (branch 155616392756978 b155 b156)))
private def t140_157 : Table := branch 151528145881707 t140_148 t148_157
private def t157_166 : Table := branch 163776098284705 (branch 159712218182824 (branch 159712144287384 b157 b158) (branch 159712342425330 b159 b160)) (branch 167920399968256 (branch 167920285275304 b161 b162) (branch 171984041134679 b163 (branch 171984155827631 b164 b165)))
private def t166_175 : Table := branch 180160088718767 (branch 176096218166440 (branch 172000383191040 b166 b167) (branch 176096332859392 b168 b169)) (branch 184288131532800 (branch 184288016839848 b170 b171) (branch 200688285242536 b172 (branch 200688371270442 b173 b174)))
private def t157_175 : Table := branch 172000268498088 t157_166 t166_175
private def t140_175 : Table := branch 159712016864424 t140_157 t157_175
private def t175_183 : Table := branch 208864218133672 (branch 204768268465320 (branch 204752127129817 b175 b176) (branch 204768354493226 b177 b178)) (branch 212928060020953 (branch 208864304161578 b179 b180) (branch 217056016807080 b181 b182))
private def t183_192 : Table := branch 270308010250530 (branch 266232414186091 (branch 266228027027746 b183 b184) (branch 270296170045466 b185 b186)) (branch 270320027023650 (branch 270312397408875 b187 b188) (branch 270320413654650 b189 (branch 274408347077227 b190 b191)))
private def t175_192 : Table := branch 217056102834986 t175_183 t183_192
private def t192_201 : Table := branch 278496010242338 (branch 278472102936602 (branch 274416412591768 b192 b193) (branch 278480168451143 b194 b195)) (branch 278496395814552 (branch 278496346545786 b196 b197) (branch 282600145750635 b198 (branch 282608027011362 b199 b200)))
private def t201_210 : Table := branch 286688392625906 (branch 286688010234146 (branch 286672165262497 b201 b202) (branch 286688145219194 b203 b204)) (branch 290784342294258 (branch 290784144156312 b205 b206) (branch 294848098153633 b207 (branch 298992026994978 b208 b209)))
private def t192_210 : Table := branch 282608409403122 t192_201 t201_210
private def t175_210 : Table := branch 274416027019554 t175_192 t192_210
private def t140_210 : Table := branch 204752041101911 t140_175 t175_210
private def t210_218 : Table := branch 307168332728320 (branch 303072010217762 (branch 303056155696559 b210 b211) (branch 303072383059968 b212 b213)) (branch 315360131401728 (branch 311232088587695 b214 b215) (branch 331760026962210 b216 b217))
private def t218_227 : Table := branch 339936304030506 (branch 335840010184994 (branch 335824126998745 b218 b219) (branch 335840354362154 b220 b221)) (branch 348128102703914 (branch 344000059889881 b222 b223) (branch 397296026896674 b224 (branch 397296285045928 b225 b226)))
private def t210_227 : Table := branch 331760371139370 t210_218 t218_227
private def t227_236 : Table := branch 413664016610472 (branch 401376268268712 (branch 401376010119458 b227 b228) (branch 405472217937064 b229 b230)) (branch 532440169783322 (branch 528376413923947 b231 b232) (branch 532456397146731 b233 (branch 532464413392506 b234 b235)))
private def t236_245 : Table := branch 540640346283642 (branch 540616102674458 (branch 536560412329624 b236 b237) (branch 540624168188999 b238 b239)) (branch 544744145488491 (branch 540640395552408 b240 b241) (branch 544752409140978 b242 (branch 548816165000353 b243 b244)))
private def t227_245 : Table := branch 536552346815083 t227_236 t236_245
private def t210_245 : Table := branch 401360040905303 t210_227 t227_245
private def t245_254 : Table := branch 556992097891489 (branch 552928143894168 (branch 548832392363762 b245 b246) (branch 552928342032114 b247 b248)) (branch 565200155434415 (branch 561136399575040 b249 b250) (branch 565216382797824 b251 (branch 569312332466176 b252 b253)))
private def t254_263 : Table := branch 597984354100010 (branch 593904370877226 (branch 577504131139584 b254 b255) (branch 597968126736601 b256 b257)) (branch 606144059627737 (branch 602080303768362 b258 b259) (branch 610272102441770 b260 (branch 659440284783784 b261 b262)))
private def t245_263 : Table := branch 573376088325551 t245_254 t254_263
private def t263_272 : Table := branch 790512026503458 (branch 667616217674920 (branch 663520268006568 b263 b264) (branch 675808016348328 b265 b266)) (branch 1052664413399659 (branch 794592009726242 b267 b268) (branch 1056728169259034 b269 (branch 1056744396622443 b270 b271)))
private def t272_281 : Table := branch 1064912167664711 (branch 1060848411805336 (branch 1060840346290795 b272 b273) (branch 1064904102150170 b274 b275)) (branch 1064928395028120 (branch 1064928345759354 b276 b277) (branch 1069032144964203 b278 (branch 1069040408616690 b279 b280)))
private def t263_281 : Table := branch 1056752412868218 t263_272 t272_281
private def t245_281 : Table := branch 663504040643159 t245_263 t263_281
private def t210_281 : Table := branch 548832144957050 t210_245 t245_281
private def t140_281 : Table := branch 298992399837184 t140_210 t210_281
private def t0_281 : Table := branch 147400103067674 t0_140 t140_281
private def t281_289 : Table := branch 1077216341507826 (branch 1073120391839474 (branch 1073120144432762 b281 b282) (branch 1077216143369880 b283 b284)) (branch 1085424399050752 (branch 1081280097367201 b285 b286) (branch 1089488154910127 b287 b288))
private def t289_298 : Table := branch 1118192370352938 (branch 1097664087801263 (branch 1093600331941888 b289 b290) (branch 1101792130615296 b291 b292)) (branch 1122272353575722 (branch 1122256126212313 b293 b294) (branch 1126368303244074 b295 (branch 1130432059103449 b296 b297)))
private def t281_298 : Table := branch 1089504382273536 t281_289 t289_298
private def t298_307 : Table := branch 1191904217150632 (branch 1187792040118871 (branch 1183728284259496 b298 b299) (branch 1187808267482280 b300 b301)) (branch 1314800025979170 (branch 1200096015824040 b302 b303) (branch 1318880009201954 b304 (branch 2101240412351083 b305 b306)))
private def t307_316 : Table := branch 2109424410756760 (branch 2105328411819642 (branch 2105320395573867 b307 b308) (branch 2109416345242219 b309 b310)) (branch 2113488166616135 (branch 2113480101101594 b311 b312) (branch 2113504344710778 b313 (branch 2113504393979544 b314 b315)))
private def t298_316 : Table := branch 2105304168210458 t298_307 t307_316
private def t281_316 : Table := branch 1134560101917482 t281_298 t298_316
private def t316_324 : Table := branch 2121696390790898 (branch 2121680163427489 (branch 2117616407568114 b316 b317) (branch 2121696143384186 b318 b319)) (branch 2125792340459250 (branch 2125792142321304 b320 b321) (branch 2129856096318625 b322 b323))
private def t324_333 : Table := branch 2146240086752687 (branch 2138080381224960 (branch 2138064153861551 b324 b325) (branch 2142176330893312 b326 b327)) (branch 2166768369304362 (branch 2150368129566720 b328 b329) (branch 2170832125163737 b330 (branch 2170848352527146 b331 b332)))
private def t316_333 : Table := branch 2134000398002176 t316_324 t324_333
private def t333_342 : Table := branch 2236368039070295 (branch 2183136100868906 (branch 2179008058054873 b333 b334) (branch 2232304283210920 b335 b336)) (branch 2240480216102056 (branch 2236384266433704 b337 b338) (branch 2248672014775464 b339 (branch 2363376024930594 b340 b341)))
private def t342_351 : Table := branch 4202480409722490 (branch 4202456166113306 (branch 4198392410253931 b342 b343) (branch 4202472393476715 b344 b345)) (branch 4206576408659608 (branch 4206568343145067 b346 b347) (branch 4210632099004442 b348 (branch 4210640164518983 b349 b350)))
private def t333_351 : Table := branch 2367456008153378 t333_342 t342_351
private def t316_351 : Table := branch 2174944302195498 t316_333 t333_351
private def t281_351 : Table := branch 2117608143915627 t281_316 t316_351
private def t351_359 : Table := branch 4218832161330337 (branch 4214760141818475 (branch 4210656391882392 b351 b352) (branch 4214768405470962 b353 b354)) (branch 4218848388693746 (branch 4218848141287034 b355 b356) (branch 4222944140224152 b357 b358))
private def t359_368 : Table := branch 4235232379127808 (branch 4231152395905024 (branch 4227008094221473 b359 b360) (branch 4235216151764399 b361 b362)) (branch 4243392084655535 (branch 4239328328796160 b363 b364) (branch 4247520127469568 b365 (branch 4263920367207210 b366 b367)))
private def t351_368 : Table := branch 4222944338362098 t351_359 t359_368
private def t368_377 : Table := branch 4280288098771754 (branch 4272096300098346 (branch 4268000350429994 b368 b369) (branch 4276160055957721 b370 b371)) (branch 4333520036973143 (branch 4329456281113768 b372 b373) (branch 4333536264336552 b374 (branch 4337632214004904 b375 b376)))
private def t377_386 : Table := branch 8396760161919002 (branch 4464608006056226 (branch 4460528022833442 b377 b378) (branch 8392696406059627 b379 b380)) (branch 8396784405528186 (branch 8396776389282411 b381 b382) (branch 8400872338950763 b383 (branch 8400880404465304 b384 b385)))
private def t368_386 : Table := branch 4345824012678312 t368_377 t377_386
private def t351_386 : Table := branch 4267984123066585 t351_368 t368_386
private def t386_395 : Table := branch 8409064137624171 (branch 8404960338419322 (branch 8404944160324679 b386 b387) (branch 8404960387688088 b388 b389)) (branch 8413136157136033 (branch 8409072401276658 b390 b391) (branch 8413152137092730 b392 (branch 8413152384499442 b393 b394)))
private def t395_404 : Table := branch 8429520147570095 (branch 8421312090027169 (branch 8417248334167794 b395 b396) (branch 8425456391710720 b397 b398)) (branch 8433632324601856 (branch 8429536374933504 b399 b400) (branch 8437696080461231 b401 (branch 8441824123275264 b402 b403)))
private def t386_404 : Table := branch 8417248136029848 t386_395 t395_404
private def t404_413 : Table := branch 8470464051763417 (branch 8462304346235690 (branch 8462288118872281 b404 b405) (branch 8466400295904042 b406 b407)) (branch 8523760276919464 (branch 8474592094577450 b408 b409) (branch 8527824032778839 b410 (branch 8527840260142248 b411 b412)))
private def t413_422 : Table := branch 16781304397671019 (branch 8654832018639138 (branch 8540128008484008 b413 b414) (branch 8658912001861922 b415 b416)) (branch 16785384380893803 (branch 16785368153530394 b417 b418) (branch 16785392397139578 b419 (branch 16789480330562155 b420 b421)))
private def t404_422 : Table := branch 8531936209810600 t404_413 t413_422
private def t386_422 : Table := branch 8458224363012906 t386_404 t404_422
private def t351_422 : Table := branch 8404936094810138 t351_386 t386_422
private def t281_422 : Table := branch 4210656342613626 t281_351 t351_422
private def t422_430 : Table := branch 16793568379299480 (branch 16793552151936071 (branch 16793544086421530 b422 b423) (branch 16793568330030714 b424 b425)) (branch 16797680392888050 (branch 16797672129235563 b426 b427) (branch 16801744148747425 b428 b429))
private def t430_439 : Table := branch 16809920081638561 (branch 16805856127641240 (branch 16801760376110834 b430 b431) (branch 16805856325779186 b432 b433)) (branch 16818128139181487 (branch 16814064383322112 b434 b435) (branch 16818144366544896 b436 (branch 16822240316213248 b437 b438)))
private def t422_439 : Table := branch 16801760128704122 t422_430 t430_439
private def t439_448 : Table := branch 16850912337847082 (branch 16846832354624298 (branch 16830432114886656 b439 b440) (branch 16850896110483673 b441 b442)) (branch 16859072043374809 (branch 16855008287515434 b443 b444) (branch 16863200086188842 b445 (branch 16912368268530856 b446 b447)))
private def t448_457 : Table := branch 17043440010250530 (branch 16920544201421992 (branch 16916448251753640 b448 b449) (branch 16928736000095400 b450 b451)) (branch 33562584136753178 (branch 33558520380893803 b452 b453) (branch 33562600364116587 b454 (branch 33562608380362362 b455 b456)))
private def t439_457 : Table := branch 16916432024390231 t439_448 t448_457
private def t422_457 : Table := branch 16826304072072623 t422_439 t439_457
private def t457_465 : Table := branch 33570784313253498 (branch 33570760069644314 (branch 33566704379299480 b457 b458) (branch 33570768135158855 b459 b460)) (branch 33574888112458347 (branch 33570784362522264 b461 b462) (branch 33574896376110834 b463 b464))
private def t465_474 : Table := branch 33583072309001970 (branch 33578976359333618 (branch 33578976111926906 b465 b466) (branch 33583072110864024 b467 b468)) (branch 33591280366544896 (branch 33587136064861345 b469 b470) (branch 33595344122404271 b471 (branch 33595360349767680 b472 b473)))
private def t457_474 : Table := branch 33578960131970209 t457_465 t465_474
private def t474_483 : Table := branch 33628112093706457 (branch 33607648098109440 (branch 33603520055295407 b474 b475) (branch 33624048337847082 b476 b477)) (branch 33632224270738218 (branch 33628128321069866 b478 b479) (branch 33636288026597593 b480 (branch 33640416069411626 b481 b482)))
private def t483_492 : Table := branch 67112952347339371 (branch 33693664234976424 (branch 33693648007613015 b483 b484) (branch 33697760184644776 b485 b486)) (branch 67117032330562155 (branch 67117016103198746 b487 b488) (branch 67117040346807930 b489 (branch 67121128280230507 b490 b491)))
private def t474_492 : Table := branch 33689584251753640 t474_483 t483_492
private def t457_492 : Table := branch 33599456299436032 t457_474 t474_492
private def t422_492 : Table := branch 33566696313784939 t422_457 t457_492
private def t492_500 : Table := branch 67125216328967832 (branch 67125200101604423 (branch 67125192036089882 b492 b493) (branch 67125216279699066 b494 b495)) (branch 67129328342556402 (branch 67129320078903915 b496 b497) (branch 67133392098415777 b498 b499))
private def t500_509 : Table := branch 67141568031306913 (branch 67137504077309592 (branch 67133408325779186 b500 b501) (branch 67137504275447538 b502 b503)) (branch 67149776088849839 (branch 67145712332990464 b504 b505) (branch 67149792316213248 b506 (branch 67153888265881600 b507 b508)))
private def t492_509 : Table := branch 67133408078372474 t492_500 t500_509
private def t509_518 : Table := branch 67182560287515434 (branch 67178480304292650 (branch 67162080064555008 b509 b510) (branch 67182544060152025 b511 b512)) (branch 67194848035857194 (branch 67186656237183786 b513 b514) (branch 67244016218199208 b515 (branch 67248096201421992 b516 b517)))
private def t518_527 : Table := branch 134225904279699066 (branch 134225880036089882 (branch 134221816280230507 b518 b519) (branch 134225896263453291 b520 b521)) (branch 134230000278636184 (branch 134229992213121643 b522 b523) (branch 134234064034495559 b524 (branch 134234080212590202 b525 b526)))
private def t509_527 : Table := branch 67252192151090344 t509_518 t518_527
private def t492_527 : Table := branch 67157952021740975 t492_509 t509_527
private def t527_536 : Table := branch 134242272011263610 (branch 134238192275447538 (branch 134238184011795051 b527 b528) (branch 134242256031306913 b529 b530)) (branch 134246368010200728 (branch 134242272258670322 b531 b532) (branch 134246368208338674 b533 (branch 134254576265881600 b534 b535)))
private def t536_545 : Table := branch 134291424220406570 (branch 134262752198772736 (branch 134258656249104384 b536 b537) (branch 134287344237183786 b538 b539)) (branch 134352880151090344 (branch 134295520170074922 b540 b541) (branch 134356960134313128 b542 (branch 134361056083981480 b543 b544)))
private def t527_545 : Table := branch 134258640021740975 t527_536 t536_545
private def t545_554 : Table := branch 268447728144418456 (branch 268443632145481338 (branch 268443624129235563 b545 b546) (branch 268447720078903915 b547 b548)) (branch 268451808127641240 (branch 268451808078372474 b549 b550) (branch 268455920141229810 b551 (branch 268460000124452594 b552 b553)))
private def t554_563 : Table := branch 268505072102966058 (branch 268476384114886656 (branch 268472304131663872 b554 b555) (branch 268480480064555008 b556 b557)) (branch 268513248035857194 (branch 268509152086188842 b558 b559) (branch 268570608016872616 b560 (branch 268574688000095400 b561 b562)))
private def t545_563 : Table := branch 268464096074120946 t545_554 t554_563
private def t527_563 : Table := branch 268439544146012779 t527_545 t545_563
private def t492_563 : Table := branch 134234080261858968 t492_527 t527_563
private def t422_563 : Table := branch 67121136345745048 t422_492 t492_563
private def t281_563 : Table := branch 16789488396076696 t281_422 t422_563
private def t0_563 : Table := branch 1073104164476065 t0_281 t281_563

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
private theorem computed : upper t0_563.read 17 536870908 414448235 = 7 := by
  decide +kernel

private theorem total : run 27 536870908 414448235 = 7 := by
  have h := computed
  rw [t0_563.correct, upper_ok] at h
  exact h

end SevenWays

theorem OMA.solution : OMA.R_oeis_a387681_R1.H1 := by
  exact ⟨414448235, by decide, SevenWays.exact_count SevenWays.total⟩

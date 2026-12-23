import OMAStatements.S_oeis_a237671

-- Reduction of OEIS A237671 by a bound for the middle of three successive terms.
-- Credit: @EugeneDraitsev

namespace OMA.R_oeis_a237671_R1

open OMA.S_oeis_a237671

variable {B : ℕ}

/- The digit lists start at the units position. Sorting only discards zeros.
   See also the padding argument in R2:
   https://github.com/lefttosolve2/open-math-agents/blob/cb0a0225d17a30339c1b381b00cb32126928d7fc/reductions/oeis-a237671.R2.lean
-/
private theorem sorted_digits (hB : 2 ≤ B) (x : ℕ) :
    (Nat.digits B (sortDigits B x)).Pairwise (fun a b => b ≤ a) ∧
    (Nat.digits B (sortDigits B x)).count (B-1) = (Nat.digits B x).count (B-1) ∧
    ((Nat.digits B (sortDigits B x)).filter (· != 0)).length =
      ((Nat.digits B x).filter (· != 0)).length := by
  let ds := (Nat.digits B x).insertionSort (fun a b : ℕ => b ≤ a)
  have hp : ds.Perm (Nat.digits B x) := List.perm_insertionSort _ _
  have hs : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hd : ∀ d ∈ ds, d < B := fun d h => Nat.digits_lt_base hB (hp.mem_iff.mp h)
  have he : Nat.digitsAppend B ds.length (sortDigits B x) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hd⟩
  have hc := hp.count_eq (B-1)
  have hf := (hp.filter (· != 0)).length_eq
  rw [← he, Nat.digitsAppend] at hs hc hf
  refine ⟨(List.pairwise_append.mp hs).1, ?_, ?_⟩
  · have hn : 0 ≠ B-1 := by omega
    simpa [List.count_append, List.count_replicate, hn] using hc
  · simpa [List.filter_replicate] using hf

private theorem all_pos (y : ℕ) (hs : (Nat.digits B y).Pairwise (fun a b => b ≤ a)) :
    ∀ a ∈ Nat.digits B y, 0 < a := by
  intro a ha
  have hy : y ≠ 0 := by rintro rfl; simp at ha
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero B hy)) (hs.rel_getLast ha)

private theorem term_sorted (hB : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B k)).Pairwise (fun a b => b ≤ a) := by
  match k with
  | 0 => simp [b]
  | 1 => simp [b, Nat.digits_of_lt B 1 (by decide) hB]
  | _+2 => exact (sorted_digits hB _).1

private theorem term_pos (hB : 2 ≤ B) (k : ℕ) : 0 < b B (k+1) := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    rw [b]
    let t := b B (k+1) + b B k
    have ht : t ≠ 0 := by unfold t; omega
    have hm := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := B) |>.mpr ht)
    have hne := Nat.getLast_digit_ne_zero B ht
    have hf : 0 < ((Nat.digits B t).filter (· != 0)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simpa using hne⟩)
    rw [← (sorted_digits hB t).2.2] at hf
    change 0 < sortDigits B t
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hf
    simp at hf

/-- The extra contribution to the higher columns after adding at most B^(k+1)
is at most B^k, including any carry from the units column. -/
private theorem high_part (hB : 2 ≤ B) (w x k : ℕ) (hx : x ≤ B^(k+1)) :
    ∃ u ≤ B^k, (w+x)/B = w/B + u := by
  have hlo : w/B ≤ (w+x)/B := Nat.div_le_div_right (by omega)
  rw [pow_succ'] at hx
  have hhi := Nat.div_le_div_right (c := B) (Nat.add_le_add_left hx w)
  rw [Nat.add_mul_div_left _ _ (by omega)] at hhi
  exact ⟨(w+x)/B - w/B, by omega, by omega⟩

/-- If the short summand has run out and no carry remains, no higher digit
can be maximal. A maximal units digit would have forced a carry. -/
private theorem no_carry (hB : 2 ≤ B) {w x : ℕ} (hx : 0 < x)
    (hs : ∀ a ∈ Nat.digits B (w/B), a ≤ w%B)
    (he : (w+x)/B = w/B) :
    (Nat.digits B (w/B)).count (B-1) = 0 := by
  have ha := Nat.div_add_mod (w+x) B
  rw [he] at ha
  have hb := Nat.div_add_mod w B
  have hc := Nat.mod_lt (w+x) (show 0 < B by omega)
  apply List.count_eq_zero.mpr
  intro hm
  have := hs _ hm
  omega

/-- Adding a positive number of at most k digits to a sorted number leaves
at most k maximal digits, regardless of the length of the sorted number.
The extra case x = B^k is needed for an incoming carry in the induction. -/
theorem maximal_digits (hB : 2 ≤ B) (w x k : ℕ)
    (hs : (Nat.digits B w).Pairwise (fun a b => b ≤ a)) (hx : 0 < x) (hk : x ≤ B^k) :
    (Nat.digits B (w+x)).count (B-1) ≤ k + (if x = B^k then 1 else 0) := by
  induction w using Nat.strong_induction_on generalizing x k with
  | h w ih =>
    by_cases hw : w = 0
    · rw [hw, zero_add]
      refine List.count_le_length.trans ((Nat.digits_length_le_iff hB x).mpr ?_)
      split
      · exact lt_of_le_of_lt hk (pow_lt_pow_right₀ hB (by omega))
      · simpa using (show x < B^k by omega)
    rw [Nat.digits_def' hB (by omega : 0 < w), List.pairwise_cons] at hs
    rw [Nat.digits_def' hB (by omega : 0 < w+x), List.count_cons]
    by_cases he : (w+x)/B = w/B
    · rw [he, no_carry hB hx hs.1 he]
      by_cases hz : k = 0
      · subst k
        rw [pow_zero] at hk ⊢
        simp [show x = 1 by omega]
        split <;> omega
      · split_ifs <;> omega
    have hl := Nat.div_lt_self (by omega : 0 < w) hB
    cases k with
    | zero =>
      rw [pow_zero] at hk
      obtain ⟨u, hu, heq⟩ := high_part hB w x 0 (by simpa using (show x ≤ B by omega))
      rw [pow_zero] at hu
      have hu1 : u = 1 := by omega
      subst u
      have ha := Nat.div_add_mod (w+x) B
      rw [heq, Nat.mul_add, Nat.mul_one] at ha
      have hb := Nat.div_add_mod w B
      have hc := Nat.mod_lt w (show 0 < B by omega)
      have hr : (w+x)%B = 0 := by omega
      have hn : 0 ≠ B-1 := by omega
      rw [heq, hr]
      simpa [hn, show x = 1 by omega] using ih (w/B) hl 1 0 hs.2 (by decide) (by simp)
    | succ k =>
      obtain ⟨u, hu, heq⟩ := high_part hB w x k hk
      have hi := ih (w/B) hl u k hs.2 (by omega) hu
      rw [heq]
      by_cases hu' : u = B^k
      · subst u
        -- A full extra block in the quotient and a maximal units digit
        -- together require x to be the entire allowed block.
        have ha := Nat.div_add_mod (w+x) B
        rw [heq, Nat.mul_add] at ha
        have hb := Nat.div_add_mod w B
        have hc := Nat.mod_lt w (show 0 < B by omega)
        rw [pow_succ'] at hk ⊢
        simp only [if_true] at hi
        simp only [beq_iff_eq]
        split_ifs <;> omega
      · rw [if_neg hu'] at hi
        split_ifs <;> omega

/-- If the summand and all maximal digits fit in the low k positions,
a carry cannot erase a nonzero digit above those positions. -/
theorem surviving_digits (hB : 2 ≤ B) (y x k : ℕ)
    (hs : (Nat.digits B y).Pairwise (fun a b => b ≤ a)) (hk : x ≤ B^k)
    (hm : (Nat.digits B y).count (B-1) ≤ k) :
    (Nat.digits B y).length ≤ k + ((Nat.digits B (y+x)).filter (· != 0)).length := by
  induction k generalizing y x with
  | zero =>
    by_cases hy : y = 0
    · simp [hy]
    have hn := all_pos y hs
    rw [pow_zero] at hk
    rw [Nat.digits_def' hB (by omega : 0 < y)] at hn hm ⊢
    have hu := hn _ List.mem_cons_self
    have hnmax : y%B ≠ B-1 := by
      intro he
      simp [he] at hm
    have hlt : y%B+x < B := by have := Nat.mod_lt y (show 0 < B by omega); omega
    have ha := Nat.div_add_mod y B
    have he : y+x = y%B+x + B*(y/B) := by omega
    have hmod : (y+x)%B = y%B+x := by
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (y+x)/B = y/B := by
      rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
    have hf : (Nat.digits B (y/B)).filter (· != 0) = Nat.digits B (y/B) := by
      apply List.filter_eq_self.mpr
      intro a ha'
      exact bne_iff_ne.mpr (Nat.ne_of_gt (hn a (List.mem_cons_of_mem _ ha')))
    rw [Nat.digits_def' hB (by omega : 0 < y+x), hmod, hdiv]
    simp [hf, Nat.ne_of_gt hu]
  | succ k ih =>
    by_cases hy : y = 0
    · simp [hy]
    rw [Nat.digits_def' hB (by omega : 0 < y), List.pairwise_cons] at hs
    rw [Nat.digits_def' hB (by omega : 0 < y), List.count_cons] at hm
    have ht : (Nat.digits B (y/B)).count (B-1) ≤ k := by
      by_cases h : B-1 ∈ Nat.digits B (y/B)
      · have hle := hs.1 _ h
        have hlt := Nat.mod_lt y (show 0 < B by omega)
        have he : y%B = B-1 := by omega
        simpa [he] using hm
      · simp [List.count_eq_zero.mpr h]
    obtain ⟨u, hu, he⟩ := high_part hB y x k hk
    have hi := ih (y/B) u hs.2 hu ht
    rw [Nat.digits_def' hB (by omega : 0 < y), Nat.digits_def' hB (by omega : 0 < y+x),
      he, List.filter_cons]
    split <;> simp only [List.length_cons] <;> omega

/-- Two terms two places apart control the term between them.
No bound on any earlier term of the orbit is required. -/
theorem middle_length (hB : 2 ≤ B) (i : ℕ) :
    (Nat.digits B (b B (i+2))).length ≤
      (Nat.digits B (b B (i+1))).length + (Nat.digits B (b B (i+3))).length := by
  let x := b B (i+1)
  let y := b B (i+2)
  let k := (Nat.digits B x).length
  have hx : x < B^k := Nat.lt_base_pow_length_digits hB
  have hm : (Nat.digits B y).count (B-1) ≤ k := by
    have he : y = sortDigits B (b B i + x) := by rw [Nat.add_comm]; rfl
    rw [he, (sorted_digits hB _).2.1]
    simpa [hx.ne] using maximal_digits hB _ x k (term_sorted hB i) (term_pos hB i) hx.le
  have hi := surviving_digits hB y x k (term_sorted hB (i+2)) hx.le hm
  rw [← (sorted_digits hB (y+x)).2.2] at hi
  exact hi.trans (Nat.add_le_add_left (List.length_filter_le _ _) _)

/-- A repeated state fixes the whole tail by determinism of the two-term recursion. -/
private theorem cycle_of_eq (B i j : ℕ) (hij : i < j)
    (he : (b B i, b B (i+1)) = (b B j, b B (j+1))) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k+p) = b B k := by
  have ht (t : ℕ) :
      (b B (i+t), b B (i+t+1)) = (b B (j+t), b B (j+t+1)) := by
    induction t with
    | zero => exact he
    | succ t ih =>
      obtain ⟨h, h'⟩ := Prod.mk.inj ih
      rw [← Nat.add_assoc, ← Nat.add_assoc j, b, b, h', h]
  refine ⟨j-i, by omega, i, ?_⟩
  intro k hk
  have h := (Prod.mk.inj (ht (k-i))).1
  rw [show i+(k-i) = k by omega, show j+(k-i) = k+(j-i) by omega] at h
  exact h.symm

/-- It suffices to revisit a fixed digit bound at two positions two apart.
The visits can be arbitrarily sparse and the bound need not hold elsewhere. -/
theorem periodic_of_short_endpoints (hB : 2 ≤ B) (K : ℕ)
    (h : ∀ N : ℕ, ∃ i ≥ N, (Nat.digits B (b B (i+1))).length ≤ K ∧
      (Nat.digits B (b B (i+3))).length ≤ K) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k+p) = b B k := by
  let f (i : ℕ) := (b B i, b B (i+1))
  have hrep : ¬ Function.Injective f := by
    intro hi
    have hs := (Set.finite_Iio (B^K)).prod (Set.finite_Iio (B^(K+K)))
    obtain ⟨M, hM⟩ := (hs.preimage hi.injOn).bddAbove
    obtain ⟨i, hi', hx, hz⟩ := h M
    have hy := middle_length hB i
    have hm : i+1 ≤ M := hM (show f (i+1) ∈ Set.Iio (B^K) ×ˢ Set.Iio (B^(K+K)) from
      ⟨(Nat.digits_length_le_iff hB _).mp hx, (Nat.digits_length_le_iff hB _).mp
        (show (Nat.digits B (b B (i+2))).length ≤ K+K by omega)⟩)
    omega
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hrep
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact cycle_of_eq B i j hlt he
  · exact cycle_of_eq B j i hgt he.symm

private theorem state_at (B k : ℕ) :
    (b B k, b B (k+1)) =
      (fun p : ℕ × ℕ => (p.2, sortDigits B (p.2+p.1)))^[k] (0,1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- Each pair of indices gives equal consecutive states, checked by kernel reduction.
The differences are periods, without any minimality assertion. -/
theorem small_bases (B : ℕ) (hB : 2 ≤ B) (h : B ≤ 35) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k+p) = b B k := by
  let v : ℕ × ℕ := [
    (1,2), (1,4), (1,17), (1,7), (1,21), (1,25),
    (1,17), (20,56), (76,196), (19,319), (1,21), (225,513),
    (116,144), (87,279), (334,534), (136,688), (355,535), (565,757),
    (802,982), (1781,3161), (1074,1298), (1084,1144), (3287,5015), (1476,2388),
    (336,4136), (13226,13982), (1278,1854), (981,2757), (1019,5121), (3286,18766),
    (4202,7742), (1836,3180), (6692,17492), (119,14447)][B-2]!
  suffices v.1 < v.2 ∧ (b B v.1, b B (v.1+1)) = (b B v.2, b B (v.2+1)) from
    cycle_of_eq B v.1 v.2 this.1 this.2
  rw [state_at, state_at]
  unfold v
  interval_cases B <;> decide +kernel

/-- Arbitrarily late visits to a bounded digit length, with no bound on return times. -/
def H1 : Prop := ∀ B : ℕ, 36 ≤ B → ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N,
    (Nat.digits B (b B (i+3))).length ≤ K

/-- At sufficiently late visits to any fixed length bound, at least one of the
two same-parity neighbors has bounded length. The bound can depend on B and K. -/
def H2 : Prop := ∀ B : ℕ, 36 ≤ B → ∀ K : ℕ, ∃ L N : ℕ, ∀ i ≥ N,
    (Nat.digits B (b B (i+3))).length ≤ K →
    (Nat.digits B (b B (i+1))).length ≤ L ∨ (Nat.digits B (b B (i+5))).length ≤ L

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237671.main := by
  intro h₁ h₂ B hB
  by_cases hb : B ≤ 35
  · exact small_bases B hB hb
  have hlarge : 36 ≤ B := by omega
  obtain ⟨K, hK⟩ := h₁ B hlarge
  obtain ⟨L, N, hL⟩ := h₂ B hlarge K
  apply periodic_of_short_endpoints hB (max K L)
  intro M
  obtain ⟨i, hi, hx⟩ := hK (max M N)
  rcases hL i (by omega) hx with hp | hn
  · exact ⟨i, by omega, hp.trans (le_max_right _ _), hx.trans (le_max_left _ _)⟩
  · exact ⟨i+2, by omega, hx.trans (le_max_left _ _), hn.trans (le_max_right _ _)⟩

end OMA.R_oeis_a237671_R1

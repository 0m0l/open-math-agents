import OMAStatements.S_mo_328145

-- ===== MO328145/Combinatorics.lean =====

namespace MO328145

/-- A column-length partition of `n`: a weakly decreasing sequence `val : ℕ → ℕ`
supported on `0..n-1` with total sum `n`. -/
structure ColPart (n : ℕ) where
  val : ℕ → ℕ
  antitone : Antitone val
  zero_of_ge : ∀ i, n ≤ i → val i = 0
  sum_eq : ∑ i ∈ Finset.range n, val i = n

namespace ColPart

private lemma ext_aux {n : ℕ} {c d : ColPart n} (h : c.val = d.val) : c = d := by
  cases c; cases d; simp only [mk.injEq]; exact h

lemma ext {n : ℕ} {c d : ColPart n} (h : ∀ i, c.val i = d.val i) : c = d :=
  ext_aux (funext h)

lemma pos_val_zero {n : ℕ} (c : ColPart (n + 1)) : 0 < c.val 0 := by
  by_contra h
  have h0 : c.val 0 = 0 := Nat.eq_zero_of_not_pos h
  have hall : ∀ i, c.val i = 0 := fun i => Nat.eq_zero_of_le_zero (h0 ▸ c.antitone (Nat.zero_le i))
  have hsum : ∑ i ∈ Finset.range (n + 1), c.val i = 0 := by
    simp [hall]
  have htot := c.sum_eq
  omega

lemma sum_le_total {n : ℕ} (c : ColPart n) (m : ℕ) :
    ∑ i ∈ Finset.range m, c.val i ≤ n := by
  by_cases hm : m ≤ n
  · calc ∑ i ∈ Finset.range m, c.val i
        ≤ ∑ i ∈ Finset.range n, c.val i := Finset.sum_le_sum_of_subset (Finset.range_mono hm)
      _ = n := c.sum_eq
  · have hnm : n ≤ m := Nat.le_of_not_ge hm
    have heq : ∑ i ∈ Finset.range m, c.val i = ∑ i ∈ Finset.range n, c.val i := by
      symm
      apply Finset.sum_subset (Finset.range_mono hnm)
      intro i _ hi
      exact c.zero_of_ge i (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi))
    rw [heq, c.sum_eq]

lemma sum_eq_of_zero {n : ℕ} (c : ColPart n) {m : ℕ} (hm : c.val m = 0) :
    ∑ i ∈ Finset.range m, c.val i = n := by
  have hall : ∀ i, m ≤ i → c.val i = 0 := fun i hi =>
    Nat.eq_zero_of_le_zero (hm ▸ c.antitone hi)
  by_cases hmn : m ≤ n
  · calc ∑ i ∈ Finset.range m, c.val i
        = ∑ i ∈ Finset.range n, c.val i := by
          apply Finset.sum_subset (Finset.range_mono hmn)
          intro i _ hi
          exact hall i (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi))
      _ = n := c.sum_eq
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    calc ∑ i ∈ Finset.range m, c.val i
        = ∑ i ∈ Finset.range n, c.val i := by
          symm
          apply Finset.sum_subset (Finset.range_mono hnm)
          intro i _ hi
          exact c.zero_of_ge i (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi))
      _ = n := c.sum_eq

/-- Unique column index `i` such that `c (i + 1) ≤ r < c i`. -/
def colIdx {n : ℕ} (c : ColPart n) (r : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => r < c.val i)).card - 1

lemma filter_eq_range {n : ℕ} (c : ColPart n) (r : ℕ) :
    (Finset.range n).filter (fun i => r < c.val i) =
      Finset.range ((Finset.range n).filter (fun i => r < c.val i)).card := by
  set S := (Finset.range n).filter (fun i => r < c.val i)
  have hdown : ∀ a b, b ∈ S → a < b → a ∈ S := by
    intro a b hb hab
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.1, lt_of_lt_of_le hb.2 (c.antitone (Nat.le_of_lt hab))⟩
  ext x
  simp only [Finset.mem_range]
  constructor
  · intro hx
    have hsub : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
      · exact hdown y x hx hlt
      · exact hx
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · intro hx
    by_contra hxS
    have hsub : S ⊆ Finset.range x := by
      intro y hy
      rw [Finset.mem_range]
      by_contra hyx
      have hxy : x ≤ y := Nat.le_of_not_lt hyx
      rcases Nat.lt_or_eq_of_le hxy with hlt | rfl
      · exact hxS (hdown x y hy hlt)
      · exact hxS hy
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

lemma colIdx_spec {n : ℕ} (c : ColPart (n + 1)) {r : ℕ} (hr : r < c.val 0) :
    c.colIdx r < n + 1 ∧ r < c.val (c.colIdx r) ∧ c.val (c.colIdx r + 1) ≤ r := by
  set S := (Finset.range (n + 1)).filter (fun i => r < c.val i)
  have h0 : 0 ∈ S := by simp [S, hr]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hcard_le : S.card ≤ n + 1 := by
    calc S.card ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
      _ = n + 1 := Finset.card_range (n + 1)
  have hi_eq : c.colIdx r = S.card - 1 := rfl
  have hS : S = Finset.range S.card := filter_eq_range c r
  have hi_mem : c.colIdx r ∈ S := by
    rw [hS, Finset.mem_range]
    omega
  have hi_not : c.colIdx r + 1 ∉ S := by
    rw [hS, Finset.mem_range]
    omega
  simp only [S, Finset.mem_filter, Finset.mem_range] at hi_mem hi_not
  refine ⟨hi_mem.1, hi_mem.2, ?_⟩
  by_cases hlt : c.colIdx r + 1 < n + 1
  · exact Nat.le_of_not_lt fun h => hi_not ⟨hlt, h⟩
  · rw [c.zero_of_ge _ (Nat.le_of_not_lt hlt)]
    exact Nat.zero_le r

lemma colIdx_unique {n : ℕ} (c : ColPart (n + 1)) {r i : ℕ}
    (h1 : r < c.val i) (h2 : c.val (i + 1) ≤ r) : c.colIdx r = i := by
  have hr0 : r < c.val 0 := lt_of_lt_of_le h1 (c.antitone (Nat.zero_le i))
  obtain ⟨_, ha, hb⟩ := c.colIdx_spec hr0
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : c.colIdx r + 1 ≤ i := hlt
    have := c.antitone hle
    omega
  · have hle : i + 1 ≤ c.colIdx r := hgt
    have := c.antitone hle
    omega

lemma colIdx_lt_iff {n : ℕ} (c : ColPart (n + 1)) {r k : ℕ} (hr : r < c.val 0) :
    c.colIdx r < k ↔ c.val k ≤ r := by
  obtain ⟨_, ha, hb⟩ := c.colIdx_spec hr
  constructor
  · intro hlt
    exact le_trans (c.antitone hlt) hb
  · intro hle
    by_contra hge
    have hki : k ≤ c.colIdx r := Nat.le_of_not_lt hge
    have := c.antitone hki
    omega

lemma le_colIdx_iff {n : ℕ} (c : ColPart (n + 1)) {r k : ℕ} (hr : r < c.val 0) :
    k ≤ c.colIdx r ↔ r < c.val k := by
  rw [← not_lt, colIdx_lt_iff c hr, not_le]

private lemma dec_antitone {n : ℕ} (c : ColPart (n + 1)) {r : ℕ} (hr : r < c.val 0) :
    Antitone (fun t => if t = c.colIdx r then c.val t - 1 else c.val t) := by
  intro a b hab
  obtain ⟨_, ha, hb⟩ := c.colIdx_spec hr
  dsimp only
  by_cases h1 : a = c.colIdx r
  · by_cases h2 : b = c.colIdx r
    · rw [if_pos h1, if_pos h2]
      exact Nat.sub_le_sub_right (c.antitone hab) 1
    · rw [if_pos h1, if_neg h2]
      have hlt : c.colIdx r + 1 ≤ b := by omega
      have hle : c.val b ≤ c.val (c.colIdx r + 1) := c.antitone hlt
      rw [h1]
      omega
  · by_cases h2 : b = c.colIdx r
    · rw [if_neg h1, if_pos h2]
      exact le_trans (Nat.sub_le _ 1) (c.antitone hab)
    · rw [if_neg h1, if_neg h2]
      exact c.antitone hab

/-- Decrement column `colIdx c r` by `1`. -/
def dec {n : ℕ} (c : ColPart (n + 1)) (r : ℕ) (hr : r < c.val 0) : ColPart n where
  val := fun t => if t = c.colIdx r then c.val t - 1 else c.val t
  antitone := dec_antitone c hr
  zero_of_ge := by
    intro j hj
    have hsum1 : ∑ i ∈ Finset.range (n + 1),
        (if i = c.colIdx r then c.val i - 1 else c.val i) = n := by
      obtain ⟨hi_lt, ha, _⟩ := c.colIdx_spec hr
      have hmem : c.colIdx r ∈ Finset.range (n + 1) := Finset.mem_range.mpr hi_lt
      have hsplit : ∑ i ∈ Finset.range (n + 1),
          (if i = c.colIdx r then c.val i - 1 else c.val i) + 1 =
          ∑ i ∈ Finset.range (n + 1), c.val i := by
        rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
        have heq : ∑ i ∈ (Finset.range (n + 1)).erase (c.colIdx r),
            (if i = c.colIdx r then c.val i - 1 else c.val i) =
            ∑ i ∈ (Finset.range (n + 1)).erase (c.colIdx r), c.val i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_neg (Finset.ne_of_mem_erase hi)]
        rw [heq, if_pos rfl]
        omega
      have htot := c.sum_eq
      omega
    have hanti := dec_antitone c hr
    by_contra hne
    have hpos : 1 ≤ (if j = c.colIdx r then c.val j - 1 else c.val j) := Nat.pos_of_ne_zero hne
    have hn_ge : 1 ≤ (if n = c.colIdx r then c.val n - 1 else c.val n) :=
      le_trans hpos (hanti hj)
    have hge_all : ∀ i ∈ Finset.range (n + 1),
        1 ≤ (if i = c.colIdx r then c.val i - 1 else c.val i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact le_trans hn_ge (hanti (Nat.le_of_lt_succ hi))
    have hlb : n + 1 ≤ ∑ i ∈ Finset.range (n + 1),
        (if i = c.colIdx r then c.val i - 1 else c.val i) := by
      calc n + 1 = ∑ _i ∈ Finset.range (n + 1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hge_all
    omega
  sum_eq := by
    obtain ⟨hi_lt, ha, _⟩ := c.colIdx_spec hr
    have hmem : c.colIdx r ∈ Finset.range (n + 1) := Finset.mem_range.mpr hi_lt
    have hsplit : ∑ i ∈ Finset.range (n + 1),
        (if i = c.colIdx r then c.val i - 1 else c.val i) + 1 =
        ∑ i ∈ Finset.range (n + 1), c.val i := by
      rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
      have heq : ∑ i ∈ (Finset.range (n + 1)).erase (c.colIdx r),
          (if i = c.colIdx r then c.val i - 1 else c.val i) =
          ∑ i ∈ (Finset.range (n + 1)).erase (c.colIdx r), c.val i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg (Finset.ne_of_mem_erase hi)]
      rw [heq, if_pos rfl]
      omega
    have hsum1 : ∑ i ∈ Finset.range (n + 1),
        (if i = c.colIdx r then c.val i - 1 else c.val i) = n := by
      have htot := c.sum_eq
      omega
    have hanti := dec_antitone c hr
    have hlast : (if n = c.colIdx r then c.val n - 1 else c.val n) = 0 := by
      by_contra hne
      have hn_ge : 1 ≤ (if n = c.colIdx r then c.val n - 1 else c.val n) := Nat.pos_of_ne_zero hne
      have hlb : n + 1 ≤ ∑ i ∈ Finset.range (n + 1),
          (if i = c.colIdx r then c.val i - 1 else c.val i) := by
        calc n + 1 = ∑ _i ∈ Finset.range (n + 1), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i hi =>
              le_trans hn_ge (hanti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      omega
    rw [Finset.sum_range_succ, hlast, add_zero] at hsum1
    exact hsum1

lemma dec_val {n : ℕ} (c : ColPart (n + 1)) (r : ℕ) (hr : r < c.val 0) (t : ℕ) :
    (c.dec r hr).val t = if t = c.colIdx r then c.val t - 1 else c.val t := rfl

end ColPart

/-- Shimomura recursion for the Poincaré polynomial coefficients of the Springer fiber
corresponding to column-length partition `c`. -/
def poincare : ∀ {n : ℕ}, ColPart n → ℕ → ℕ
  | 0, _, j => if j = 0 then 1 else 0
  | _ + 1, c, j =>
    ∑ r : Fin (c.val 0), if r.1 ≤ j then poincare (c.dec r.1 r.2) (j - r.1) else 0

lemma poincare_succ_eq_sum_range {n : ℕ} (c : ColPart (n + 1)) (j : ℕ) :
    poincare c j = ∑ r ∈ Finset.range (c.val 0),
      if h : r < c.val 0 then if r ≤ j then poincare (c.dec r h) (j - r) else 0 else 0 := by
  conv_lhs => unfold poincare
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  rw [dif_pos r.2]

lemma poincare_zero : ∀ {n : ℕ} (c : ColPart n), poincare c 0 = 1
  | 0, _ => rfl
  | n + 1, c => by
    unfold poincare
    have h0 : 0 < c.val 0 := c.pos_val_zero
    rw [Finset.sum_eq_single ⟨0, h0⟩]
    · simp [poincare_zero]
    · intro r _ hrne
      have hpos : 0 < r.1 := Nat.pos_of_ne_zero fun h => hrne (Fin.ext h)
      simp [Nat.not_le.mpr hpos]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact threshold degree where two column-length partitions with first difference
at index `k` first differ in their Poincaré polynomials. -/
def threshold (c : ℕ → ℕ) (k : ℕ) : ℕ :=
  (∑ t ∈ Finset.range k, (c t - 1)) + c k

lemma threshold_zero (c : ℕ → ℕ) : threshold c 0 = c 0 := by
  simp [threshold]

lemma threshold_succ (c : ℕ → ℕ) (k : ℕ) :
    threshold c (k + 1) = (∑ t ∈ Finset.range k, (c t - 1)) + (c k - 1) + c (k + 1) := by
  simp [threshold, Finset.sum_range_succ, add_assoc]

lemma threshold_mono_of_pos {c : ℕ → ℕ} {k p : ℕ} (hkp : k < p) (hp : 0 < c p) :
    threshold c k ≤ threshold c p := by
  have hsplit : ∑ t ∈ Finset.range p, (c t - 1) =
      (∑ t ∈ Finset.range k, (c t - 1)) + (c k - 1) +
        ∑ t ∈ Finset.Ico (k + 1) p, (c t - 1) := by
    have h1 : Finset.range p = Finset.range (k + 1) ∪ Finset.Ico (k + 1) p := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [h1, Finset.sum_union]
    · rw [Finset.sum_range_succ]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
  dsimp [threshold]
  rw [hsplit]
  omega

/-- Main lexicographic comparison theorem for the Shimomura Poincaré polynomial:
if `c, d : ColPart n` agree on `0..k-1` and `c k < d k`, then their Poincaré polynomials
agree strictly below `threshold c k` and satisfy `poincare c < poincare d` at `threshold c k`. -/
theorem poincare_lex_cmp :
    ∀ {n : ℕ} (c d : ColPart n) (k : ℕ),
      (∀ t < k, c.val t = d.val t) → c.val k < d.val k →
      (∀ j < threshold c.val k, poincare c j = poincare d j) ∧
      poincare c (threshold c.val k) < poincare d (threshold c.val k) := by
  intro n
  induction n with
  | zero =>
    intro c d k _ hlt
    have h0 : d.val k = 0 := d.zero_of_ge k (Nat.zero_le k)
    omega
  | succ n ih =>
    have hagree_of_prefix : ∀ (a b : ColPart n) (k : ℕ),
        (∀ t < k, a.val t = b.val t) →
        ∀ j, j < threshold a.val k → j < threshold b.val k →
          poincare a j = poincare b j := by
      intro a b k hpre j hja hjb
      by_cases hab : a = b
      · rw [hab]
      · have hex : ∃ p, a.val p ≠ b.val p := by
          by_contra hall
          push Not at hall
          exact hab (ColPart.ext hall)
        let p := Nat.find hex
        have hp_ne : a.val p ≠ b.val p := Nat.find_spec hex
        have hp_min : ∀ t < p, a.val t = b.val t := by
          intro t ht
          by_contra hne
          exact Nat.find_min hex ht hne
        have hkp : k ≤ p := by
          by_contra hlt
          exact hp_ne (hpre p (Nat.lt_of_not_ge hlt))
        rcases Nat.lt_or_gt_of_ne hp_ne with hlt | hgt
        · have hj_lt : j < threshold a.val p := by
            rcases Nat.eq_or_lt_of_le hkp with rfl | hstrict
            · exact hja
            · have hap_pos : 0 < a.val p := by
                by_contra h0
                have ha0 : a.val p = 0 := Nat.eq_zero_of_not_pos h0
                have hsum_a : ∑ t ∈ Finset.range p, a.val t = n := a.sum_eq_of_zero ha0
                have hsum_b : ∑ t ∈ Finset.range p, b.val t = n :=
                  (Finset.sum_congr rfl fun t ht => (hp_min t (Finset.mem_range.mp ht)).symm).trans hsum_a
                have hle_b := b.sum_le_total (p + 1)
                rw [Finset.sum_range_succ, hsum_b] at hle_b
                omega
              exact lt_of_lt_of_le hja (threshold_mono_of_pos hstrict hap_pos)
          exact (ih a b p hp_min hlt).1 j hj_lt
        · have hj_lt : j < threshold b.val p := by
            rcases Nat.eq_or_lt_of_le hkp with rfl | hstrict
            · exact hjb
            · have hbp_pos : 0 < b.val p := by
                by_contra h0
                have hb0 : b.val p = 0 := Nat.eq_zero_of_not_pos h0
                have hsum_b : ∑ t ∈ Finset.range p, b.val t = n := b.sum_eq_of_zero hb0
                have hsum_a : ∑ t ∈ Finset.range p, a.val t = n :=
                  (Finset.sum_congr rfl fun t ht => hp_min t (Finset.mem_range.mp ht)).trans hsum_b
                have hle_a := a.sum_le_total (p + 1)
                rw [Finset.sum_range_succ, hsum_a] at hle_a
                omega
              exact lt_of_lt_of_le hjb (threshold_mono_of_pos hstrict hbp_pos)
          exact ((ih b a p (fun t ht => (hp_min t ht).symm) hgt).1 j hj_lt).symm
    have hle_of_prefix : ∀ (a b : ColPart n) (k : ℕ),
        (∀ t < k, a.val t = b.val t) → a.val k < b.val k →
        ∀ j ≤ threshold a.val k, poincare a j ≤ poincare b j := by
      intro a b k hpre hlt j hj
      rcases Nat.lt_or_eq_of_le hj with hltj | rfl
      · exact le_of_eq ((ih a b k hpre hlt).1 j hltj)
      · exact le_of_lt (ih a b k hpre hlt).2
    intro c d k hpre hlt
    cases k with
    | zero =>
      rw [threshold_zero] at *
      have hc1_pos : 0 < c.val 1 := by
        by_contra h0
        have hc1 : c.val 1 = 0 := Nat.eq_zero_of_not_pos h0
        have hsum_c : ∑ t ∈ Finset.range 1, c.val t = n + 1 := c.sum_eq_of_zero hc1
        simp only [Finset.sum_range_one] at hsum_c
        have hd0_le : d.val 0 ≤ n + 1 := by
          have := d.sum_le_total 1
          simpa using this
        omega
      have hterm_eq : ∀ (r : ℕ) (hrc : r < c.val 0) (j : ℕ), j < c.val 0 →
          (if r ≤ j then poincare (c.dec r hrc) (j - r) else 0) =
            if r ≤ j then poincare (d.dec r (lt_trans hrc hlt)) (j - r) else 0 := by
        intro r hrc j hj
        split_ifs with hrj
        · set c' := c.dec r hrc
          set d' := d.dec r (lt_trans hrc hlt)
          have hd'0 : c.val 0 ≤ d'.val 0 := by
            simp only [d', ColPart.dec_val]
            split_ifs <;> omega
          by_cases hr0 : r = 0
          · subst hr0
            have hidx_ne : c.colIdx 0 ≠ 0 := by
              have := (c.le_colIdx_iff hrc (k := 1)).mpr hc1_pos
              omega
            have hc'0 : c'.val 0 = c.val 0 := by
              simp [c', ColPart.dec_val, hidx_ne.symm]
            exact hagree_of_prefix c' d' 0 (fun _ h => by omega) (j - 0)
              (by rw [threshold_zero, hc'0]; omega)
              (by rw [threshold_zero]; omega)
          · have hc'0 : c.val 0 - 1 ≤ c'.val 0 := by
              simp only [c', ColPart.dec_val]
              split_ifs <;> omega
            exact hagree_of_prefix c' d' 0 (fun _ h => by omega) (j - r)
              (by rw [threshold_zero]; omega)
              (by rw [threshold_zero]; omega)
        · rfl
      have hterm_le : ∀ (r : ℕ) (hrc : r < c.val 0),
          poincare (c.dec r hrc) (c.val 0 - r) ≤
            poincare (d.dec r (lt_trans hrc hlt)) (c.val 0 - r) := by
        intro r hrc
        set c' := c.dec r hrc
        set d' := d.dec r (lt_trans hrc hlt)
        have hd'0 : c.val 0 ≤ d'.val 0 := by
          simp only [d', ColPart.dec_val]
          split_ifs <;> omega
        by_cases hr0 : r = 0
        · subst hr0
          have hidx_ne : c.colIdx 0 ≠ 0 := by
            have := (c.le_colIdx_iff hrc (k := 1)).mpr hc1_pos
            omega
          have hc'0 : c'.val 0 = c.val 0 := by
            simp [c', ColPart.dec_val, hidx_ne.symm]
          rcases Nat.eq_or_lt_of_le hd'0 with heq | hgt
          · have hd_idx : d.colIdx 0 = 0 := by
              by_contra hne
              have : d'.val 0 = d.val 0 := by simp [d', ColPart.dec_val, Ne.symm hne]
              omega
            have hd1 : d.val 1 = 0 := by
              have hle := (d.colIdx_spec (lt_trans hrc hlt)).2.2
              rw [hd_idx] at hle
              exact Nat.eq_zero_of_le_zero hle
            have hd0_eq : d.val 0 = n + 1 := by
              have := d.sum_eq_of_zero hd1
              simpa using this
            have hc0_eq : c.val 0 = n := by
              have : d'.val 0 = d.val 0 - 1 := by simp [d', ColPart.dec_val, hd_idx]
              omega
            have hc'd' : c' = d' := by
              apply ColPart.ext
              intro t
              cases t with
              | zero => omega
              | succ t =>
                have hc't : c'.val (t + 1) = 0 := by
                  have hsum_c' := c'.sum_eq
                  have hle1 := c'.sum_le_total (t + 2)
                  have hc'0' : c'.val 0 = n := by omega
                  have h0_le : c'.val 0 + c'.val (t + 1) ≤ n := by
                    by_cases ht : t + 1 < n
                    · have hsub : ({0, t + 1} : Finset ℕ) ⊆ Finset.range n := by
                        intro x hx
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        rcases hx with rfl | rfl <;> simp [Finset.mem_range] <;> omega
                      have hs := Finset.sum_le_sum_of_subset (f := c'.val) hsub
                      rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ t + 1), hsum_c'] at hs
                      exact hs
                    · rw [c'.zero_of_ge (t + 1) (Nat.le_of_not_lt ht)]; omega
                  omega
                have hd't : d'.val (t + 1) = 0 := by
                  have hsum_d' := d'.sum_eq
                  have hd'0' : d'.val 0 = n := by omega
                  have h0_le : d'.val 0 + d'.val (t + 1) ≤ n := by
                    by_cases ht : t + 1 < n
                    · have hsub : ({0, t + 1} : Finset ℕ) ⊆ Finset.range n := by
                        intro x hx
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        rcases hx with rfl | rfl <;> simp [Finset.mem_range] <;> omega
                      have hs := Finset.sum_le_sum_of_subset (f := d'.val) hsub
                      rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ t + 1), hsum_d'] at hs
                      exact hs
                    · rw [d'.zero_of_ge (t + 1) (Nat.le_of_not_lt ht)]; omega
                  omega
                omega
            rw [hc'd']
          · exact hle_of_prefix c' d' 0 (fun _ h => by omega) (by omega) (c.val 0 - 0)
              (by rw [threshold_zero, hc'0]; omega)
        · by_cases hr1 : r = 1
          · subst hr1
            have hc'0 : c.val 0 - 1 ≤ c'.val 0 := by
              simp only [c', ColPart.dec_val]; split_ifs <;> omega
            rcases Nat.eq_or_lt_of_le hc'0 with heq | hgt
            · exact hle_of_prefix c' d' 0 (fun _ h => by omega) (by omega) (c.val 0 - 1)
                (by rw [threshold_zero]; omega)
            · exact le_of_eq (hagree_of_prefix c' d' 0 (fun _ h => by omega) (c.val 0 - 1)
                (by rw [threshold_zero]; omega) (by rw [threshold_zero]; omega))
          · have hc'0 : c.val 0 - 1 ≤ c'.val 0 := by
              simp only [c', ColPart.dec_val]; split_ifs <;> omega
            exact le_of_eq (hagree_of_prefix c' d' 0 (fun _ h => by omega) (c.val 0 - r)
              (by rw [threshold_zero]; omega) (by rw [threshold_zero]; omega))
      constructor
      · intro j hj
        rw [poincare_succ_eq_sum_range c j, poincare_succ_eq_sum_range d j]
        have hsplit : ∑ r ∈ Finset.range (d.val 0),
            (if h : r < d.val 0 then if r ≤ j then poincare (d.dec r h) (j - r) else 0 else 0) =
            ∑ r ∈ Finset.range (c.val 0),
              (if h : r < d.val 0 then if r ≤ j then poincare (d.dec r h) (j - r) else 0 else 0) := by
          symm
          apply Finset.sum_subset (Finset.range_mono (le_of_lt hlt))
          intro r hr1 hr2
          rw [Finset.mem_range] at hr1 hr2
          rw [dif_pos hr1, if_neg (by omega)]
        rw [hsplit]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        rw [dif_pos hr, dif_pos (lt_trans hr hlt)]
        exact hterm_eq r hr j hj
      · have hsum_c : poincare c (c.val 0) =
            ∑ r ∈ Finset.range (c.val 0),
              if h : r < c.val 0 then poincare (c.dec r h) (c.val 0 - r) else 0 := by
          rw [poincare_succ_eq_sum_range]
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          rw [dif_pos hr, dif_pos hr, if_pos (le_of_lt hr)]
        have hsum_d : poincare d (c.val 0) =
            (∑ r ∈ Finset.range (c.val 0),
              if h : r < d.val 0 then poincare (d.dec r h) (c.val 0 - r) else 0) + 1 := by
          rw [poincare_succ_eq_sum_range]
          have hsub : Finset.range (c.val 0 + 1) ⊆ Finset.range (d.val 0) :=
            Finset.range_mono hlt
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_range_succ, dif_pos hlt, if_pos le_rfl, Nat.sub_self, poincare_zero]
            congr 1
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mem_range] at hr
            rw [dif_pos (lt_trans hr hlt), dif_pos (lt_trans hr hlt), if_pos (le_of_lt hr)]
          · intro r hr1 hr2
            rw [Finset.mem_range] at hr1 hr2
            rw [dif_pos hr1, if_neg (by omega)]
        rw [hsum_c, hsum_d]
        have hle_sum : (∑ r ∈ Finset.range (c.val 0),
            if h : r < c.val 0 then poincare (c.dec r h) (c.val 0 - r) else 0) ≤
            ∑ r ∈ Finset.range (c.val 0),
              if h : r < d.val 0 then poincare (d.dec r h) (c.val 0 - r) else 0 := by
          apply Finset.sum_le_sum
          intro r hr
          rw [Finset.mem_range] at hr
          rw [dif_pos hr, dif_pos (lt_trans hr hlt)]
          exact hterm_le r hr
        omega
    | succ k' =>
      have hc0_eq : c.val 0 = d.val 0 := hpre 0 (Nat.zero_lt_succ k')
      set m := threshold c.val (k' + 1)
      have hterm : ∀ (r : ℕ) (hrc : r < c.val 0) (hrd : r < d.val 0),
          (∀ j < m, (if r ≤ j then poincare (c.dec r hrc) (j - r) else 0) =
            if r ≤ j then poincare (d.dec r hrd) (j - r) else 0) ∧
          (if r ≤ m then poincare (c.dec r hrc) (m - r) else 0) ≤
            (if r ≤ m then poincare (d.dec r hrd) (m - r) else 0) ∧
          (r = c.val (k' + 1) →
            (if r ≤ m then poincare (c.dec r hrc) (m - r) else 0) <
              (if r ≤ m then poincare (d.dec r hrd) (m - r) else 0)) := by
        intro r hrc hrd
        set c' := c.dec r hrc
        set d' := d.dec r hrd
        by_cases h1 : d.val (k' + 1) ≤ r
        · have hidx_c_lt : c.colIdx r < k' + 1 := (c.colIdx_lt_iff hrc).mpr (le_trans (le_of_lt hlt) h1)
          have hidx_d_lt : d.colIdx r < k' + 1 := (d.colIdx_lt_iff hrd).mpr h1
          have hidx_eq : c.colIdx r = d.colIdx r := by
            obtain ⟨_, ha, hb⟩ := c.colIdx_spec hrc
            have h1' : r < d.val (c.colIdx r) := by rw [← hpre _ hidx_c_lt]; exact ha
            have h2' : d.val (c.colIdx r + 1) ≤ r := by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx_c_lt) with hlt' | heq'
              · rw [← hpre _ (Nat.succ_lt_succ hlt')]; exact hb
              · rw [heq']; exact h1
            exact (d.colIdx_unique h1' h2').symm
          have hpre' : ∀ t < k' + 1, c'.val t = d'.val t := by
            intro t ht
            simp only [c', d', ColPart.dec_val, hidx_eq]
            rw [hpre t ht]
          have hlt' : c'.val (k' + 1) < d'.val (k' + 1) := by
            have hne_c : k' + 1 ≠ c.colIdx r := by omega
            have hne_d : k' + 1 ≠ d.colIdx r := by omega
            simp only [c', d', ColPart.dec_val, if_neg hne_c, if_neg hne_d]
            exact hlt
          have hthr' : threshold c'.val (k' + 1) = m - 1 := by
            have hne_c : k' + 1 ≠ c.colIdx r := by omega
            have hmem : c.colIdx r ∈ Finset.range (k' + 1) := Finset.mem_range.mpr hidx_c_lt
            have hval_ge2 : 2 ≤ c.val (c.colIdx r) := by
              have ha := (c.colIdx_spec hrc).2.1
              have hd_pos : 1 ≤ d.val (k' + 1) := by omega
              omega
            have hsum_eq : ∑ t ∈ Finset.range (k' + 1), (c'.val t - 1) + 1 =
                ∑ t ∈ Finset.range (k' + 1), (c.val t - 1) := by
              rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
              have hcong : ∑ t ∈ (Finset.range (k' + 1)).erase (c.colIdx r), (c'.val t - 1) =
                  ∑ t ∈ (Finset.range (k' + 1)).erase (c.colIdx r), (c.val t - 1) := by
                apply Finset.sum_congr rfl
                intro t ht
                simp [c', ColPart.dec_val, Finset.ne_of_mem_erase ht]
              rw [hcong]
              have hc'at : c'.val (c.colIdx r) = c.val (c.colIdx r) - 1 := by
                simp [c', ColPart.dec_val]
              rw [hc'at]
              omega
            have hck : c'.val (k' + 1) = c.val (k' + 1) := by
              simp [c', ColPart.dec_val, hne_c]
            dsimp only [m, threshold]
            rw [hck]
            omega
          have hr_pos : 1 ≤ r := by omega
          refine ⟨fun j hj => ?_, ?_, fun heq => by omega⟩
          · split_ifs with hrj
            · exact (ih c' d' (k' + 1) hpre' hlt').1 (j - r) (by omega)
            · rfl
          · split_ifs with hrm
            · exact hle_of_prefix c' d' (k' + 1) hpre' hlt' (m - r) (by omega)
            · exact le_rfl
        · push Not at h1
          by_cases h2 : c.val (k' + 1) ≤ r
          · have hck'_gt : r < c.val k' := lt_of_lt_of_le h1 (by rw [hpre k' (Nat.lt_succ_self k')]; exact d.antitone (Nat.le_succ k'))
            have hidx_c : c.colIdx r = k' := c.colIdx_unique hck'_gt h2
            have hidx_d : k' + 1 ≤ d.colIdx r := (d.le_colIdx_iff hrd).mpr h1
            have hpre' : ∀ t < k', c'.val t = d'.val t := by
              intro t ht
              have h1' : t ≠ c.colIdx r := by omega
              have h2' : t ≠ d.colIdx r := by omega
              simp only [c', d', ColPart.dec_val, if_neg h1', if_neg h2']
              exact hpre t (lt_trans ht (Nat.lt_succ_self k'))
            have hlt' : c'.val k' < d'.val k' := by
              have h2' : k' ≠ d.colIdx r := by omega
              simp only [c', d', ColPart.dec_val, if_pos hidx_c.symm, if_neg h2']
              have hck_eq : c.val k' = d.val k' := hpre k' (Nat.lt_succ_self k')
              omega
            have hthr' : threshold c'.val k' = m - c.val (k' + 1) := by
              have hsum_eq : ∑ t ∈ Finset.range k', (c'.val t - 1) =
                  ∑ t ∈ Finset.range k', (c.val t - 1) := by
                apply Finset.sum_congr rfl
                intro t ht
                rw [Finset.mem_range] at ht
                have hne : t ≠ c.colIdx r := by omega
                simp [c', ColPart.dec_val, hne]
              have hck' : c'.val k' = c.val k' - 1 := by
                simp [c', ColPart.dec_val, hidx_c]
              dsimp only [m]
              rw [threshold_succ, threshold, hsum_eq, hck']
              omega
            have hm_ge : c.val (k' + 1) ≤ m := by dsimp [m, threshold]; omega
            refine ⟨fun j hj => ?_, ?_, fun heq => ?_⟩
            · split_ifs with hrj
              · exact (ih c' d' k' hpre' hlt').1 (j - r) (by omega)
              · rfl
            · split_ifs with hrm
              · exact hle_of_prefix c' d' k' hpre' hlt' (m - r) (by omega)
              · exact le_rfl
            · subst heq
              rw [if_pos hm_ge, if_pos hm_ge, ← hthr']
              exact (ih c' d' k' hpre' hlt').2
          · push Not at h2
            have hidx_c : k' + 1 ≤ c.colIdx r := (c.le_colIdx_iff hrc).mpr h2
            have hidx_d : k' + 1 ≤ d.colIdx r := (d.le_colIdx_iff hrd).mpr (lt_trans h2 hlt)
            have hpre' : ∀ t < k' + 1, c'.val t = d'.val t := by
              intro t ht
              have h1' : t ≠ c.colIdx r := by omega
              have h2' : t ≠ d.colIdx r := by omega
              simp only [c', d', ColPart.dec_val, if_neg h1', if_neg h2']
              exact hpre t ht
            have hsum_eq : ∑ t ∈ Finset.range (k' + 1), (c'.val t - 1) =
                ∑ t ∈ Finset.range (k' + 1), (c.val t - 1) := by
              apply Finset.sum_congr rfl
              intro t ht
              rw [Finset.mem_range] at ht
              have hne : t ≠ c.colIdx r := by omega
              simp [c', ColPart.dec_val, hne]
            have hc'_le_d' : c'.val (k' + 1) ≤ d'.val (k' + 1) := by
              simp only [c', d', ColPart.dec_val]; split_ifs <;> omega
            rcases Nat.lt_or_eq_of_le hc'_le_d' with hlt' | heq'
            · have hthr'_ge : m - 1 ≤ threshold c'.val (k' + 1) := by
                dsimp only [m, threshold]
                rw [hsum_eq]
                simp only [c', ColPart.dec_val]; split_ifs <;> omega
              refine ⟨fun j hj => ?_, ?_, fun heq => by omega⟩
              · split_ifs with hrj
                · by_cases hr0 : r = 0
                  · subst hr0
                    have hc2_pos : 0 < c.val (k' + 2) := by
                      by_contra h0
                      have hc2 : c.val (k' + 2) = 0 := Nat.eq_zero_of_not_pos h0
                      have hsc := c.sum_eq_of_zero hc2
                      have hsd := d.sum_le_total (k' + 2)
                      rw [Finset.sum_range_succ] at hsc hsd
                      have hpre_sum : ∑ t ∈ Finset.range (k' + 1), c.val t =
                          ∑ t ∈ Finset.range (k' + 1), d.val t :=
                        Finset.sum_congr rfl fun t ht => hpre t (Finset.mem_range.mp ht)
                      omega
                    have hidx_c2 : k' + 2 ≤ c.colIdx 0 := (c.le_colIdx_iff hrc).mpr hc2_pos
                    have hthr'_eq : threshold c'.val (k' + 1) = m := by
                      dsimp only [m, threshold]
                      rw [hsum_eq]
                      have hne : k' + 1 ≠ c.colIdx 0 := by omega
                      simp [c', ColPart.dec_val, hne]
                    exact (ih c' d' (k' + 1) hpre' hlt').1 (j - 0) (by omega)
                  · exact (ih c' d' (k' + 1) hpre' hlt').1 (j - r) (by omega)
                · rfl
              · split_ifs with hrm
                · by_cases hr0 : r = 0
                  · subst hr0
                    have hc2_pos : 0 < c.val (k' + 2) := by
                      by_contra h0
                      have hc2 : c.val (k' + 2) = 0 := Nat.eq_zero_of_not_pos h0
                      have hsc := c.sum_eq_of_zero hc2
                      have hsd := d.sum_le_total (k' + 2)
                      rw [Finset.sum_range_succ] at hsc hsd
                      have hpre_sum : ∑ t ∈ Finset.range (k' + 1), c.val t =
                          ∑ t ∈ Finset.range (k' + 1), d.val t :=
                        Finset.sum_congr rfl fun t ht => hpre t (Finset.mem_range.mp ht)
                      omega
                    have hidx_c2 : k' + 2 ≤ c.colIdx 0 := (c.le_colIdx_iff hrc).mpr hc2_pos
                    have hthr'_eq : threshold c'.val (k' + 1) = m := by
                      dsimp only [m, threshold]
                      rw [hsum_eq]
                      have hne : k' + 1 ≠ c.colIdx 0 := by omega
                      simp [c', ColPart.dec_val, hne]
                    exact hle_of_prefix c' d' (k' + 1) hpre' hlt' (m - 0) (by omega)
                  · exact hle_of_prefix c' d' (k' + 1) hpre' hlt' (m - r) (by omega)
                · exact le_rfl
            · have hc'_eq_c : c'.val (k' + 1) = c.val (k' + 1) := by
                simp only [c', d', ColPart.dec_val] at heq' ⊢
                split_ifs at heq' ⊢ <;> omega
              have hthr_c' : threshold c'.val (k' + 1) = m := by
                dsimp only [m, threshold]; rw [hsum_eq, hc'_eq_c]
              have hthr_d' : threshold d'.val (k' + 1) = m := by
                have hsum_d' : ∑ t ∈ Finset.range (k' + 1), (d'.val t - 1) =
                    ∑ t ∈ Finset.range (k' + 1), (c'.val t - 1) :=
                  Finset.sum_congr rfl fun t ht => by rw [hpre' t (Finset.mem_range.mp ht)]
                dsimp only [m, threshold]
                rw [hsum_d', hsum_eq, ← heq', hc'_eq_c]
              have hcase0 : r = 0 → c' = d' := by
                intro hr0
                subst hr0
                have hidx_d_eq : d.colIdx 0 = k' + 1 := by
                  by_contra hne
                  have hd'_eq : d'.val (k' + 1) = d.val (k' + 1) := by
                    simp [d', ColPart.dec_val, Ne.symm hne]
                  omega
                have hd2_zero : d.val (k' + 2) = 0 := by
                  have hle := (d.colIdx_spec hrd).2.2
                  rw [hidx_d_eq] at hle
                  exact Nat.eq_zero_of_le_zero hle
                have hsd := d.sum_eq_of_zero hd2_zero
                have hd_k1_eq : d.val (k' + 1) = c.val (k' + 1) + 1 := by
                  have : d'.val (k' + 1) = d.val (k' + 1) - 1 := by
                    simp [d', ColPart.dec_val, hidx_d_eq]
                  omega
                have hpre_sum : ∑ t ∈ Finset.range (k' + 1), c.val t =
                    ∑ t ∈ Finset.range (k' + 1), d.val t :=
                  Finset.sum_congr rfl fun t ht => hpre t (Finset.mem_range.mp ht)
                have hsc_le := c.sum_le_total (k' + 3)
                rw [Finset.sum_range_succ] at hsd
                rw [Finset.sum_range_succ, Finset.sum_range_succ, hpre_sum] at hsc_le
                have hc2_le1 : c.val (k' + 2) ≤ 1 := by omega
                have hc2_pos : 0 < c.val (k' + 2) := by
                  have hne_c : k' + 1 ≠ c.colIdx 0 := by
                    intro h; have : c'.val (k' + 1) = c.val (k' + 1) - 1 := by
                      simp [c', ColPart.dec_val, h]
                    omega
                  exact (c.le_colIdx_iff hrc (k := k' + 2)).mp (by omega)
                have hc2_eq1 : c.val (k' + 2) = 1 := by omega
                have hsc_full : ∑ t ∈ Finset.range (k' + 3), c.val t = n + 1 := by
                  rw [Finset.sum_range_succ, Finset.sum_range_succ, hpre_sum, hc2_eq1]
                  omega
                have hc3_zero : c.val (k' + 3) = 0 := by
                  have hle := c.sum_le_total (k' + 4)
                  rw [Finset.sum_range_succ, hsc_full] at hle
                  omega
                have hidx_c_eq : c.colIdx 0 = k' + 2 :=
                  c.colIdx_unique (by omega : 0 < c.val (k' + 2)) (by omega : c.val (k' + 3) ≤ 0)
                apply ColPart.ext
                intro t
                by_cases ht1 : t < k' + 1
                · exact hpre' t ht1
                · by_cases ht2 : t = k' + 1
                  · rw [ht2, heq']
                  · by_cases ht3 : t = k' + 2
                    · subst ht3
                      simp [c', d', ColPart.dec_val, hidx_c_eq, hc2_eq1, hd2_zero,
                        show k' + 2 ≠ d.colIdx 0 by omega]
                    · have hge3 : k' + 3 ≤ t := by omega
                      have hct : c.val t = 0 := Nat.eq_zero_of_le_zero (hc3_zero ▸ c.antitone hge3)
                      have hdt : d.val t = 0 := Nat.eq_zero_of_le_zero (hd2_zero ▸ d.antitone (by omega))
                      simp [c', d', ColPart.dec_val, hct, hdt]
              refine ⟨fun j hj => ?_, ?_, fun heq => by omega⟩
              · split_ifs with hrj
                · by_cases hr0 : r = 0
                  · rw [hcase0 hr0]
                  · exact hagree_of_prefix c' d' (k' + 1) hpre' (j - r) (by omega) (by omega)
                · rfl
              · split_ifs with hrm
                · by_cases hr0 : r = 0
                  · rw [hcase0 hr0]
                  · exact le_of_eq (hagree_of_prefix c' d' (k' + 1) hpre' (m - r)
                      (by omega) (by omega))
                · exact le_rfl
      have hrange : Finset.range (d.val 0) = Finset.range (c.val 0) :=
        congrArg Finset.range hc0_eq.symm
      constructor
      · intro j hj
        rw [poincare_succ_eq_sum_range c j, poincare_succ_eq_sum_range d j, hrange]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        have hrd : r < d.val 0 := hc0_eq ▸ hr
        rw [dif_pos hr, dif_pos hrd]
        exact (hterm r hr hrd).1 j hj
      · rw [poincare_succ_eq_sum_range c m, poincare_succ_eq_sum_range d m, hrange]
        apply Finset.sum_lt_sum
        · intro r hr
          rw [Finset.mem_range] at hr
          have hrd : r < d.val 0 := hc0_eq ▸ hr
          rw [dif_pos hr, dif_pos hrd]
          exact (hterm r hr hrd).2.1
        · have hr_lt : c.val (k' + 1) < c.val 0 :=
            lt_of_lt_of_le hlt (hc0_eq ▸ d.antitone (Nat.zero_le (k' + 1)))
          refine ⟨c.val (k' + 1), Finset.mem_range.mpr hr_lt, ?_⟩
          have hrd : c.val (k' + 1) < d.val 0 := hc0_eq ▸ hr_lt
          rw [dif_pos hr_lt, dif_pos hrd]
          exact (hterm (c.val (k' + 1)) hr_lt hrd).2.2 rfl

/-- Injectivity of the Shimomura Poincaré polynomial on column-length partitions of `n`. -/
theorem poincare_injective {n : ℕ} {c d : ColPart n}
    (h : ∀ j, poincare c j = poincare d j) : c = d := by
  by_contra hne
  have hex : ∃ k, c.val k ≠ d.val k := by
    by_contra hall
    push Not at hall
    exact hne (ColPart.ext hall)
  let k := Nat.find hex
  have hk_ne : c.val k ≠ d.val k := Nat.find_spec hex
  have hk_min : ∀ t < k, c.val t = d.val t := fun t ht => by
    by_contra hne'
    exact Nat.find_min hex ht hne'
  rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hstrict := (poincare_lex_cmp c d k hk_min hlt).2
    rw [h] at hstrict
    exact lt_irrefl _ hstrict
  · have hstrict := (poincare_lex_cmp d c k (fun t ht => (hk_min t ht).symm) hgt).2
    rw [h] at hstrict
    exact lt_irrefl _ hstrict

end MO328145

-- ===== MO328145/ASComplex.lean =====

namespace MO328145

open Topology Filter

/-- Alexander-Spanier `p`-cochains on `X` with rational coefficients. -/
abbrev Cochain (X : Type) (p : ℕ) : Type := (Fin (p + 1) → X) → ℚ

/-- Alexander-Spanier coboundary operator `d : C^p(X) → C^{p+1}(X)`. -/
def coboundary (X : Type) (p : ℕ) : Cochain X p →ₗ[ℚ] Cochain X (p + 1) where
  toFun φ x := ∑ i : Fin (p + 2), (-1 : ℚ) ^ (i : ℕ) * φ (x ∘ i.succAbove)
  map_add' φ ψ := by
    ext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c φ := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

lemma coboundary_apply {X : Type} {p : ℕ} (φ : Cochain X p) (x : Fin (p + 2) → X) :
    coboundary X p φ x = ∑ i : Fin (p + 2), (-1 : ℚ) ^ (i : ℕ) * φ (x ∘ i.succAbove) := rfl

lemma coboundary_comp (X : Type) (p : ℕ) (φ : Cochain X p) :
    coboundary X (p + 1) (coboundary X p φ) = 0 := by
  ext x
  simp only [coboundary_apply, Pi.zero_apply, Finset.mul_sum]
  let F : Fin (p + 3) × Fin (p + 2) → ℚ := fun ab =>
    (-1 : ℚ) ^ (ab.1 : ℕ) * ((-1 : ℚ) ^ (ab.2 : ℕ) * φ ((x ∘ ab.1.succAbove) ∘ ab.2.succAbove))
  change ∑ a : Fin (p + 3), ∑ b : Fin (p + 2), F (a, b) = 0
  rw [← Fintype.sum_prod_type']
  let S₁ : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter fun ab => (ab.1 : ℕ) ≤ (ab.2 : ℕ)
  let S₂ : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter fun ab => (ab.2 : ℕ) < (ab.1 : ℕ)
  have hpart : (∑ ab : Fin (p + 3) × Fin (p + 2), F ab) =
      (∑ ab ∈ S₁, F ab) + (∑ ab ∈ S₂, F ab) := by
    rw [← Finset.sum_union]
    · congr 1
      ext ab
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => le_or_gt (ab.1 : ℕ) (ab.2 : ℕ), fun _ => trivial⟩
    · rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  rw [hpart]
  have hneg : ∑ ab ∈ S₂, F ab = - ∑ ab ∈ S₁, F ab := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun ab => (ab.2.castSucc, ⟨ab.1.1 - 1, by have := ab.1.2; omega⟩))
      (fun ab => if h : ab.1.1 < p + 2 then (ab.2.succ, ⟨ab.1.1, h⟩) else (0, 0)) ?_ ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have := ab.1.2; have := ab.2.2; change ab.2.1 ≤ ab.1.1 - 1; omega
    · intro ab hab
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      have hlt : ab.1.1 < p + 2 := by have := ab.2.2; omega
      rw [dif_pos hlt]
      change ab.1.1 < ab.2.1 + 1; omega
    · intro ab hab
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have hlt : ab.2.1 < p + 2 := ab.2.2
      rw [dif_pos (by simp [hlt])]
      apply Prod.ext
      · apply Fin.ext; simp; omega
      · apply Fin.ext; simp
    · intro ab hab
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have hlt : ab.1.1 < p + 2 := by have := ab.2.2; omega
      rw [dif_pos hlt]
      ext <;> simp
    · intro ab hab
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      dsimp only [F]
      have hcomp : ab.1.succAbove ∘ ab.2.succAbove =
          ab.2.castSucc.succAbove ∘ (⟨ab.1.1 - 1, by have := ab.1.2; omega⟩ : Fin (p + 2)).succAbove := by
        funext k
        apply Fin.ext
        simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
      have harg : (x ∘ ab.1.succAbove) ∘ ab.2.succAbove =
          (x ∘ ab.2.castSucc.succAbove) ∘ (⟨ab.1.1 - 1, by have := ab.1.2; omega⟩ : Fin (p + 2)).succAbove := by
        rw [Function.comp_assoc, Function.comp_assoc, hcomp]
      rw [harg]
      have hsign : (-1 : ℚ) ^ (ab.1 : ℕ) * (-1 : ℚ) ^ (ab.2 : ℕ) =
          - ((-1 : ℚ) ^ (ab.2.castSucc : ℕ) * (-1 : ℚ) ^ (ab.1.1 - 1)) := by
        simp only [Fin.val_castSucc]
        have heq : (ab.1 : ℕ) = (ab.1.1 - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      linear_combination (φ ((x ∘ ab.2.castSucc.succAbove) ∘
        (⟨ab.1.1 - 1, by have := ab.1.2; omega⟩ : Fin (p + 2)).succAbove)) * hsign
  linarith

/-- Pullback of cochains along any map `f : X → Y`. -/
def pullback {X Y : Type} (f : X → Y) (p : ℕ) : Cochain Y p →ₗ[ℚ] Cochain X p where
  toFun φ x := φ (f ∘ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pullback_coboundary {X Y : Type} (f : X → Y) (p : ℕ) (φ : Cochain Y p) :
    pullback f (p + 1) (coboundary Y p φ) = coboundary X p (pullback f p φ) := rfl

/-- Prism tuple inserting `f₀` up to index `j` and `f₁` after `j`. -/
def prismTuple {X Y : Type} (f₀ f₁ : X → Y) {p : ℕ}
    (x : Fin (p + 1) → X) (j : Fin (p + 1)) : Fin (p + 2) → Y :=
  fun k => if h : k.1 ≤ j.1 then f₀ (x ⟨k.1, by omega⟩) else f₁ (x ⟨k.1 - 1, by omega⟩)

/-- Algebraic prism homotopy operator between two maps `f₀, f₁ : X → Y`. -/
def prism {X Y : Type} (f₀ f₁ : X → Y) (p : ℕ) : Cochain Y (p + 1) →ₗ[ℚ] Cochain X p where
  toFun φ x := ∑ j : Fin (p + 1), (-1 : ℚ) ^ (j : ℕ) * φ (prismTuple f₀ f₁ x j)
  map_add' φ ψ := by
    ext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c φ := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

lemma prism_zero {X Y : Type} (f₀ f₁ : X → Y) (φ : Cochain Y 0) :
    prism f₀ f₁ 0 (coboundary Y 0 φ) = pullback f₁ 0 φ - pullback f₀ 0 φ := by
  ext x
  simp only [prism, coboundary, pullback, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h0 : prismTuple f₀ f₁ x 0 ∘ (0 : Fin 2).succAbove = f₁ ∘ x := by
    funext k
    fin_cases k
    simp [prismTuple]
  have h1 : prismTuple f₀ f₁ x 0 ∘ (1 : Fin 2).succAbove = f₀ ∘ x := by
    funext k
    fin_cases k
    simp [prismTuple, Fin.succAbove]
  change (-1 : ℚ) ^ (0 : ℕ) * ((-1 : ℚ) ^ (0 : ℕ) * φ (prismTuple f₀ f₁ x 0 ∘ (0 : Fin 2).succAbove) +
      (-1 : ℚ) ^ (1 : ℕ) * φ (prismTuple f₀ f₁ x 0 ∘ (1 : Fin 2).succAbove)) =
    φ (f₁ ∘ x) - φ (f₀ ∘ x)
  rw [h0, h1]
  ring

lemma prism_succ {X Y : Type} (f₀ f₁ : X → Y) (p : ℕ) (φ : Cochain Y (p + 1)) :
    coboundary X p (prism f₀ f₁ p φ) + prism f₀ f₁ (p + 1) (coboundary Y (p + 1) φ) =
      pullback f₁ (p + 1) φ - pullback f₀ (p + 1) φ := by
  ext x
  simp only [Pi.add_apply, Pi.sub_apply, coboundary_apply, prism, pullback,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  let A : Fin (p + 2) × Fin (p + 1) → ℚ := fun ij =>
    (-1 : ℚ) ^ (ij.1 : ℕ) * ((-1 : ℚ) ^ (ij.2 : ℕ) *
      φ (prismTuple f₀ f₁ (x ∘ ij.1.succAbove) ij.2))
  let B : Fin (p + 2) × Fin (p + 3) → ℚ := fun ji =>
    (-1 : ℚ) ^ (ji.1 : ℕ) * ((-1 : ℚ) ^ (ji.2 : ℕ) *
      φ (prismTuple f₀ f₁ x ji.1 ∘ ji.2.succAbove))
  change (∑ i : Fin (p + 2), ∑ j : Fin (p + 1), A (i, j)) +
      (∑ j : Fin (p + 2), ∑ i : Fin (p + 3), B (j, i)) =
    φ (f₁ ∘ x) - φ (f₀ ∘ x)
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let B_lt : Finset (Fin (p + 2) × Fin (p + 3)) :=
    Finset.univ.filter fun ji => ji.2.1 < ji.1.1
  let B_eq : Finset (Fin (p + 2) × Fin (p + 3)) :=
    Finset.univ.filter fun ji => ji.2.1 = ji.1.1
  let B_eq1 : Finset (Fin (p + 2) × Fin (p + 3)) :=
    Finset.univ.filter fun ji => ji.2.1 = ji.1.1 + 1
  let B_gt : Finset (Fin (p + 2) × Fin (p + 3)) :=
    Finset.univ.filter fun ji => ji.1.1 + 1 < ji.2.1
  have hBsplit : (∑ ji : Fin (p + 2) × Fin (p + 3), B ji) =
      (∑ ji ∈ B_lt, B ji) + (∑ ji ∈ B_gt, B ji) +
        ((∑ ji ∈ B_eq, B ji) + (∑ ji ∈ B_eq1, B ji)) := by
    have h1 : B_lt ∪ B_gt ∪ (B_eq ∪ B_eq1) = Finset.univ := by
      ext ji
      simp only [B_lt, B_gt, B_eq, B_eq1, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      omega
    rw [← h1, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · rw [Finset.disjoint_left]; intro ji h1 h2
      simp only [B_eq, B_eq1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro ji h1 h2
      simp only [B_lt, B_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro ji h1 h2
      simp only [B_lt, B_gt, B_eq, B_eq1, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2; omega
  let A_le : Finset (Fin (p + 2) × Fin (p + 1)) :=
    Finset.univ.filter fun ij => ij.1.1 ≤ ij.2.1
  let A_gt : Finset (Fin (p + 2) × Fin (p + 1)) :=
    Finset.univ.filter fun ij => ij.2.1 < ij.1.1
  have hAsplit : (∑ ij : Fin (p + 2) × Fin (p + 1), A ij) =
      (∑ ij ∈ A_le, A ij) + (∑ ij ∈ A_gt, A ij) := by
    have h1 : A_le ∪ A_gt = Finset.univ := by
      ext ij
      simp only [A_le, A_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← h1, Finset.sum_union]
    rw [Finset.disjoint_left]; intro ij h1 h2
    simp only [A_le, A_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcancel1 : ∑ ji ∈ B_lt, B ji = - ∑ ij ∈ A_le, A ij := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun ji => if h : ji.2.1 < p + 2 then (⟨ji.2.1, h⟩, ⟨ji.1.1 - 1, by have := ji.1.2; omega⟩) else (0, 0))
      (fun ij => (⟨ij.2.1 + 1, by have := ij.2.2; omega⟩, ⟨ij.1.1, by have := ij.1.2; omega⟩)) ?_ ?_ ?_ ?_ ?_
    · intro ji hji
      simp only [B_lt, A_le, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
      have hlt : ji.2.1 < p + 2 := by have := ji.1.2; omega
      rw [dif_pos hlt]
      change ji.2.1 ≤ ji.1.1 - 1; omega
    · intro ij hij
      simp only [B_lt, A_le, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      omega
    · intro ji hji
      simp only [B_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have hlt : ji.2.1 < p + 2 := by have := ji.1.2; omega
      rw [dif_pos hlt]
      ext
      · simp; omega
      · simp
    · intro ij hij
      have hlt : ij.1.1 < p + 2 := ij.1.2
      rw [dif_pos hlt]
      ext <;> simp
    · intro ji hji
      simp only [B_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have hlt : ji.2.1 < p + 2 := by have := ji.1.2; omega
      rw [dif_pos hlt]
      dsimp only [A, B]
      have htup : prismTuple f₀ f₁ x ji.1 ∘ ji.2.succAbove =
          prismTuple f₀ f₁ (x ∘ (⟨ji.2.1, hlt⟩ : Fin (p + 2)).succAbove)
            ⟨ji.1.1 - 1, by have := ji.1.2; omega⟩ := by
        funext k
        simp only [Function.comp_apply, prismTuple]
        by_cases hk1 : k.castSucc < ji.2
        · rw [Fin.succAbove_of_castSucc_lt _ _ hk1]
          have hklt : k.1 < ji.2.1 := hk1
          simp only [Fin.val_castSucc]
          by_cases hk2 : k.1 ≤ ji.1.1 - 1
          · rw [dif_pos (by omega), dif_pos hk2]
            congr 1; apply congrArg x
            rw [Fin.succAbove_of_castSucc_lt _ _ (by show k.1 < ji.2.1; omega)]
            apply Fin.ext; simp
          · rw [dif_neg (by omega), dif_neg hk2]
            congr 1; apply congrArg x
            rw [Fin.succAbove_of_castSucc_lt _ _ (by show k.1 - 1 < ji.2.1; omega)]
            apply Fin.ext; simp
        · have hkge : ji.2 ≤ k.castSucc := le_of_not_gt hk1
          rw [Fin.succAbove_of_le_castSucc _ _ hkge]
          have hkle : ji.2.1 ≤ k.1 := hkge
          simp only [Fin.val_succ]
          by_cases hk2 : k.1 ≤ ji.1.1 - 1
          · rw [dif_pos (by omega), dif_pos hk2]
            congr 1; apply congrArg x
            rw [Fin.succAbove_of_le_castSucc _ _ (by show ji.2.1 ≤ k.1; omega)]
            apply Fin.ext; simp
          · rw [dif_neg (by omega), dif_neg hk2]
            congr 1; apply congrArg x
            rw [Fin.succAbove_of_le_castSucc _ _ (by show ji.2.1 ≤ k.1 - 1; omega)]
            apply Fin.ext; simp; omega
      rw [htup]
      have hsign : (-1 : ℚ) ^ (ji.1 : ℕ) * (-1 : ℚ) ^ (ji.2 : ℕ) =
          - ((-1 : ℚ) ^ ji.2.1 * (-1 : ℚ) ^ (ji.1.1 - 1)) := by
        have heq : (ji.1 : ℕ) = (ji.1.1 - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      linear_combination (φ (prismTuple f₀ f₁ (x ∘ (⟨ji.2.1, hlt⟩ : Fin (p + 2)).succAbove)
        ⟨ji.1.1 - 1, by have := ji.1.2; omega⟩)) * hsign
  have hcancel2 : ∑ ji ∈ B_gt, B ji = - ∑ ij ∈ A_gt, A ij := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun ji => if h : ji.1.1 < p + 1 then (⟨ji.2.1 - 1, by have := ji.2.2; omega⟩, ⟨ji.1.1, h⟩) else (0, 0))
      (fun ij => (⟨ij.2.1, by have := ij.2.2; omega⟩, ⟨ij.1.1 + 1, by have := ij.1.2; omega⟩)) ?_ ?_ ?_ ?_ ?_
    · intro ji hji
      simp only [B_gt, A_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
      have hlt : ji.1.1 < p + 1 := by have := ji.2.2; omega
      rw [dif_pos hlt]
      change ji.1.1 < ji.2.1 - 1; omega
    · intro ij hij
      simp only [B_gt, A_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      omega
    · intro ji hji
      simp only [B_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have hlt : ji.1.1 < p + 1 := by have := ji.2.2; omega
      rw [dif_pos hlt]
      ext
      · simp
      · simp; omega
    · intro ij hij
      have hlt : ij.2.1 < p + 1 := ij.2.2
      rw [dif_pos hlt]
      ext <;> simp
    · intro ji hji
      simp only [B_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have hlt : ji.1.1 < p + 1 := by have := ji.2.2; omega
      rw [dif_pos hlt]
      dsimp only [A, B]
      have htup : prismTuple f₀ f₁ x ji.1 ∘ ji.2.succAbove =
          prismTuple f₀ f₁ (x ∘ (⟨ji.2.1 - 1, by have := ji.2.2; omega⟩ : Fin (p + 2)).succAbove)
            ⟨ji.1.1, hlt⟩ := by
        funext k
        simp only [Function.comp_apply, prismTuple]
        by_cases hk1 : k.castSucc < ji.2
        · rw [Fin.succAbove_of_castSucc_lt _ _ hk1]
          have hklt : k.1 < ji.2.1 := hk1
          simp only [Fin.val_castSucc]
          by_cases hk2 : k.1 ≤ ji.1.1
          · rw [dif_pos hk2, dif_pos hk2]
            congr 1; apply congrArg x
            rw [Fin.succAbove_of_castSucc_lt _ _ (by show k.1 < ji.2.1 - 1; omega)]
            apply Fin.ext; simp
          · rw [dif_neg hk2, dif_neg hk2]
            congr 1; apply congrArg x
            rw [Fin.succAbove_of_castSucc_lt _ _ (by show k.1 - 1 < ji.2.1 - 1; omega)]
            apply Fin.ext; simp
        · have hkge : ji.2 ≤ k.castSucc := le_of_not_gt hk1
          rw [Fin.succAbove_of_le_castSucc _ _ hkge]
          have hkle : ji.2.1 ≤ k.1 := hkge
          simp only [Fin.val_succ]
          rw [dif_neg (by omega), dif_neg (by omega)]
          congr 1; apply congrArg x
          rw [Fin.succAbove_of_le_castSucc _ _ (by show ji.2.1 - 1 ≤ k.1 - 1; omega)]
          apply Fin.ext; simp; omega
      rw [htup]
      have hsign : (-1 : ℚ) ^ (ji.1 : ℕ) * (-1 : ℚ) ^ (ji.2 : ℕ) =
          - ((-1 : ℚ) ^ (ji.2.1 - 1) * (-1 : ℚ) ^ ji.1.1) := by
        have heq : (ji.2 : ℕ) = (ji.2.1 - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      linear_combination (φ (prismTuple f₀ f₁ (x ∘ (⟨ji.2.1 - 1, by have := ji.2.2; omega⟩ : Fin (p + 2)).succAbove)
        ⟨ji.1.1, hlt⟩)) * hsign
  let g : ℕ → ℚ := fun m =>
    φ (fun k : Fin (p + 2) => if k.1 < m then f₀ (x k) else f₁ (x k))
  have hBeq : ∑ ji ∈ B_eq, B ji = ∑ j ∈ Finset.range (p + 2), g j := by
    refine Finset.sum_nbij'
      (fun ji => ji.1.1)
      (fun m => if h : m < p + 2 then (⟨m, h⟩, ⟨m, by omega⟩) else (0, 0)) ?_ ?_ ?_ ?_ ?_
    · intro ji _; exact Finset.mem_range.mpr ji.1.2
    · intro m hm
      rw [Finset.mem_range] at hm
      simp [B_eq, dif_pos hm]
    · intro ji hji
      simp only [B_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      rw [dif_pos ji.1.2]
      ext <;> simp [hji]
    · intro m hm
      rw [Finset.mem_range] at hm
      simp [dif_pos hm]
    · intro ji hji
      simp only [B_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      dsimp only [B, g]
      have hsign : (-1 : ℚ) ^ (ji.1 : ℕ) * (-1 : ℚ) ^ (ji.2 : ℕ) = 1 := by
        rw [hji, ← pow_add, ← two_mul, pow_mul]; norm_num
      have htup : prismTuple f₀ f₁ x ji.1 ∘ ji.2.succAbove =
          fun k : Fin (p + 2) => if k.1 < ji.1.1 then f₀ (x k) else f₁ (x k) := by
        funext k
        simp only [Function.comp_apply, prismTuple]
        by_cases hk1 : k.castSucc < ji.2
        · rw [Fin.succAbove_of_castSucc_lt _ _ hk1]
          have hklt : k.1 < ji.2.1 := hk1
          simp only [Fin.val_castSucc]
          rw [dif_pos (by omega), if_pos (by omega)]
        · have hkge : ji.2 ≤ k.castSucc := le_of_not_gt hk1
          rw [Fin.succAbove_of_le_castSucc _ _ hkge]
          have hkle : ji.2.1 ≤ k.1 := hkge
          simp only [Fin.val_succ]
          rw [dif_neg (by omega), if_neg (by omega)]
          exact congrArg (fun t => f₁ (x t)) (Fin.ext (by simp))
      rw [htup, ← mul_assoc, hsign, one_mul]
  have hBeq1 : ∑ ji ∈ B_eq1, B ji = - ∑ j ∈ Finset.range (p + 2), g (j + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun ji => ji.1.1)
      (fun m => if h : m < p + 2 then (⟨m, h⟩, ⟨m + 1, by omega⟩) else (0, 0)) ?_ ?_ ?_ ?_ ?_
    · intro ji _; exact Finset.mem_range.mpr ji.1.2
    · intro m hm
      rw [Finset.mem_range] at hm
      simp [B_eq1, dif_pos hm]
    · intro ji hji
      simp only [B_eq1, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      rw [dif_pos ji.1.2]
      ext <;> simp [hji]
    · intro m hm
      rw [Finset.mem_range] at hm
      simp [dif_pos hm]
    · intro ji hji
      simp only [B_eq1, Finset.mem_filter, Finset.mem_univ, true_and] at hji
      dsimp only [B, g]
      have hsign : (-1 : ℚ) ^ (ji.1 : ℕ) * (-1 : ℚ) ^ (ji.2 : ℕ) = -1 := by
        rw [hji, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      have htup : prismTuple f₀ f₁ x ji.1 ∘ ji.2.succAbove =
          fun k : Fin (p + 2) => if k.1 < ji.1.1 + 1 then f₀ (x k) else f₁ (x k) := by
        funext k
        simp only [Function.comp_apply, prismTuple]
        by_cases hk1 : k.castSucc < ji.2
        · rw [Fin.succAbove_of_castSucc_lt _ _ hk1]
          have hklt : k.1 < ji.2.1 := hk1
          simp only [Fin.val_castSucc]
          rw [dif_pos (by omega), if_pos (by omega)]
        · have hkge : ji.2 ≤ k.castSucc := le_of_not_gt hk1
          rw [Fin.succAbove_of_le_castSucc _ _ hkge]
          have hkle : ji.2.1 ≤ k.1 := hkge
          simp only [Fin.val_succ]
          rw [dif_neg (by omega), if_neg (by omega)]
          exact congrArg (fun t => f₁ (x t)) (Fin.ext (by simp))
      rw [htup, ← mul_assoc, hsign, neg_one_mul]
  have htele : (∑ j ∈ Finset.range (p + 2), g j) + (- ∑ j ∈ Finset.range (p + 2), g (j + 1)) =
      g 0 - g (p + 2) := by
    have hsub := Finset.sum_range_sub' g (p + 2)
    rw [Finset.sum_sub_distrib] at hsub
    linarith
  have hg0 : g 0 = φ (f₁ ∘ x) :=
    congrArg φ (funext fun k => by simp)
  have hgN : g (p + 2) = φ (f₀ ∘ x) :=
    congrArg φ (funext fun k => by simp [k.2])
  rw [hAsplit, hBsplit, hcancel1, hcancel2, hBeq, hBeq1, htele, hg0, hgN]
  ring

lemma prism_eq_zero_of_eq_zero_on {X Y : Type} {f₀ f₁ : X → Y} {p : ℕ}
    {φ : Cochain Y (p + 1)} {U : Set Y}
    (hφ : ∀ y : Fin (p + 2) → Y, (∀ a, y a ∈ U) → φ y = 0)
    {x : Fin (p + 1) → X} (hx : ∀ a, f₀ (x a) ∈ U ∧ f₁ (x a) ∈ U) :
    prism f₀ f₁ p φ x = 0 := by
  simp only [prism, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro j _
  have hmem : ∀ a : Fin (p + 2), prismTuple f₀ f₁ x j a ∈ U := by
    intro a
    dsimp only [prismTuple]
    split_ifs
    · exact (hx _).1
    · exact (hx _).2
  rw [hφ _ hmem, mul_zero]

/-- A cochain `φ` on `X` is locally zero on a subset `S ⊆ X` if every point of `S` has
an open neighborhood `U` in `X` such that `φ` vanishes on all tuples in `U ∩ S`. -/
def IsLocZeroOn {X : Type} [TopologicalSpace X] (S : Set X) {p : ℕ} (φ : Cochain X p) : Prop :=
  ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ f : Fin (p + 1) → X, (∀ i, f i ∈ U ∩ S) → φ f = 0

lemma isLocZeroOn_empty {X : Type} [TopologicalSpace X] {p : ℕ} (φ : Cochain X p) :
    IsLocZeroOn (∅ : Set X) φ := by
  intro x hx; exact False.elim hx

lemma isLocZeroOn_zero {X : Type} [TopologicalSpace X] (S : Set X) (p : ℕ) :
    IsLocZeroOn S (0 : Cochain X p) := by
  intro x _; exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩

lemma isLocZeroOn_add {X : Type} [TopologicalSpace X] {S : Set X} {p : ℕ}
    {φ ψ : Cochain X p} (hφ : IsLocZeroOn S φ) (hψ : IsLocZeroOn S ψ) :
    IsLocZeroOn S (φ + ψ) := by
  intro x hx
  obtain ⟨U₁, hU₁o, hxU₁, h1⟩ := hφ x hx
  obtain ⟨U₂, hU₂o, hxU₂, h2⟩ := hψ x hx
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hxU₁, hxU₂⟩, fun f hf => ?_⟩
  simp only [Pi.add_apply]
  rw [h1 f (fun i => ⟨(hf i).1.1, (hf i).2⟩), h2 f (fun i => ⟨(hf i).1.2, (hf i).2⟩), add_zero]

lemma isLocZeroOn_smul {X : Type} [TopologicalSpace X] {S : Set X} {p : ℕ}
    (c : ℚ) {φ : Cochain X p} (hφ : IsLocZeroOn S φ) :
    IsLocZeroOn S (c • φ) := by
  intro x hx
  obtain ⟨U, hUo, hxU, h⟩ := hφ x hx
  exact ⟨U, hUo, hxU, fun f hf => by simp [h f hf]⟩

lemma isLocZeroOn_neg {X : Type} [TopologicalSpace X] {S : Set X} {p : ℕ}
    {φ : Cochain X p} (hφ : IsLocZeroOn S φ) :
    IsLocZeroOn S (-φ) := by
  simpa using isLocZeroOn_smul (-1 : ℚ) hφ

lemma isLocZeroOn_sub {X : Type} [TopologicalSpace X] {S : Set X} {p : ℕ}
    {φ ψ : Cochain X p} (hφ : IsLocZeroOn S φ) (hψ : IsLocZeroOn S ψ) :
    IsLocZeroOn S (φ - ψ) := by
  rw [sub_eq_add_neg]; exact isLocZeroOn_add hφ (isLocZeroOn_neg hψ)

lemma isLocZeroOn_mono {X : Type} [TopologicalSpace X] {S₁ S₂ : Set X} {p : ℕ}
    (hS : S₁ ⊆ S₂) {φ : Cochain X p} (hφ : IsLocZeroOn S₂ φ) :
    IsLocZeroOn S₁ φ := by
  intro x hx
  obtain ⟨U, hUo, hxU, h⟩ := hφ x (hS hx)
  exact ⟨U, hUo, hxU, fun f hf => h f (fun i => ⟨(hf i).1, hS (hf i).2⟩)⟩

lemma isLocZeroOn_coboundary {X : Type} [TopologicalSpace X] {S : Set X} {p : ℕ}
    {φ : Cochain X p} (hφ : IsLocZeroOn S φ) :
    IsLocZeroOn S (coboundary X p φ) := by
  intro x hx
  obtain ⟨U, hUo, hxU, h⟩ := hφ x hx
  refine ⟨U, hUo, hxU, fun f hf => ?_⟩
  simp only [coboundary_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [h (f ∘ i.succAbove) (fun j => hf (i.succAbove j)), mul_zero]

lemma isLocZeroOn_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {S : Set X} {T : Set Y} (hST : Set.MapsTo f S T)
    {p : ℕ} {φ : Cochain Y p} (hφ : IsLocZeroOn T φ) :
    IsLocZeroOn S (pullback f p φ) := by
  intro x hx
  obtain ⟨V, hVo, hfxV, h⟩ := hφ (f x) (hST hx)
  refine ⟨f ⁻¹' V, hVo.preimage hf, hfxV, fun g hg => ?_⟩
  exact h (f ∘ g) (fun i => ⟨(hg i).1, hST (hg i).2⟩)

lemma isLocZeroOn_open_iff {X : Type} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    {p : ℕ} {φ : Cochain X p} :
    IsLocZeroOn W φ ↔ ∀ x ∈ W, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ∀ f : Fin (p + 1) → X, (∀ i, f i ∈ U) → φ f = 0 := by
  constructor
  · intro h x hx
    obtain ⟨U, hUo, hxU, h0⟩ := h x hx
    exact ⟨U ∩ W, hUo.inter hW, ⟨hxU, hx⟩, Set.inter_subset_right,
      fun f hf => h0 f (fun i => ⟨(hf i).1, (hf i).2⟩)⟩
  · intro h x hx
    obtain ⟨U, hUo, hxU, _, h0⟩ := h x hx
    exact ⟨U, hUo, hxU, fun f hf => h0 f (fun i => (hf i).1)⟩

/-- Relative Alexander-Spanier `p`-cocycles on `(X, Z)`. -/
def RelCocycle (X : Type) [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    Submodule ℚ (Cochain X p) where
  carrier := {φ | IsLocZeroOn Set.univ (coboundary X p φ) ∧ IsLocZeroOn Z φ}
  zero_mem' := ⟨by simp [isLocZeroOn_zero], isLocZeroOn_zero Z p⟩
  add_mem' ha hb := ⟨by rw [map_add]; exact isLocZeroOn_add ha.1 hb.1,
    isLocZeroOn_add ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨by rw [map_smul]; exact isLocZeroOn_smul c ha.1,
    isLocZeroOn_smul c ha.2⟩

/-- Relative Alexander-Spanier `p`-coboundaries (including locally zero cocycles). -/
def RelCoboundary (X : Type) [TopologicalSpace X] (Z : Set X) :
    ∀ p : ℕ, Submodule ℚ (RelCocycle X Z p)
  | 0 =>
    { carrier := {φ | IsLocZeroOn Set.univ φ.1}
      zero_mem' := isLocZeroOn_zero Set.univ 0
      add_mem' := fun ha hb => isLocZeroOn_add ha hb
      smul_mem' := fun c _ ha => isLocZeroOn_smul c ha }
  | p + 1 =>
    { carrier := {φ | ∃ η : Cochain X p, IsLocZeroOn Z η ∧
        IsLocZeroOn Set.univ (φ.1 - coboundary X p η)}
      zero_mem' := ⟨0, isLocZeroOn_zero Z p, by simp [isLocZeroOn_zero]⟩
      add_mem' := by
        rintro a b ⟨η₁, h1Z, h1⟩ ⟨η₂, h2Z, h2⟩
        refine ⟨η₁ + η₂, isLocZeroOn_add h1Z h2Z, ?_⟩
        have heq : (a.1 + b.1) - coboundary X p (η₁ + η₂) =
            (a.1 - coboundary X p η₁) + (b.1 - coboundary X p η₂) := by
          rw [map_add]; abel
        rw [show (a + b).1 = a.1 + b.1 from rfl, heq]
        exact isLocZeroOn_add h1 h2
      smul_mem' := by
        rintro c a ⟨η, hZ, h⟩
        refine ⟨c • η, isLocZeroOn_smul c hZ, ?_⟩
        have heq : c • a.1 - coboundary X p (c • η) = c • (a.1 - coboundary X p η) := by
          rw [map_smul, smul_sub]
        rw [show (c • a).1 = c • a.1 from rfl, heq]
        exact isLocZeroOn_smul c h }

/-- Relative Alexander-Spanier cohomology `H^p(X, Z; ℚ)`. -/
abbrev RelH (X : Type) [TopologicalSpace X] (Z : Set X) (p : ℕ) : Type :=
  RelCocycle X Z p ⧸ RelCoboundary X Z p

/-- Absolute Alexander-Spanier cohomology `H^p(X; ℚ)`. -/
abbrev AbsH (X : Type) [TopologicalSpace X] (p : ℕ) : Type :=
  RelH X ∅ p

lemma relH_eq_zero_iff_zero {X : Type} [TopologicalSpace X] {Z : Set X}
    (φ : RelCocycle X Z 0) :
    Submodule.Quotient.mk (p := RelCoboundary X Z 0) φ = 0 ↔ IsLocZeroOn Set.univ φ.1 :=
  Submodule.Quotient.mk_eq_zero _

lemma relH_eq_zero_iff_succ {X : Type} [TopologicalSpace X] {Z : Set X} {p : ℕ}
    (φ : RelCocycle X Z (p + 1)) :
    Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1)) φ = 0 ↔
      ∃ η : Cochain X p, IsLocZeroOn Z η ∧ IsLocZeroOn Set.univ (φ.1 - coboundary X p η) :=
  Submodule.Quotient.mk_eq_zero _

/-- Induced linear map on relative cohomology `f^* : H^p(Y, Z₂) → H^p(X, Z₁)`. -/
def mapH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Z₁ : Set X) (Z₂ : Set Y) (f : X → Y) (hf : Continuous f) (hZ : Set.MapsTo f Z₁ Z₂)
    (p : ℕ) : RelH Y Z₂ p →ₗ[ℚ] RelH X Z₁ p :=
  Submodule.mapQ (RelCoboundary Y Z₂ p) (RelCoboundary X Z₁ p)
    { toFun := fun φ => ⟨pullback f p φ.1,
        by rw [← pullback_coboundary]; exact isLocZeroOn_pullback hf (Set.mapsTo_univ f Set.univ) φ.2.1,
        isLocZeroOn_pullback hf hZ φ.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      cases p with
      | zero =>
        intro φ hφ
        exact isLocZeroOn_pullback hf (Set.mapsTo_univ f Set.univ) hφ
      | succ p =>
        rintro φ ⟨η, hηZ, hη⟩
        refine ⟨pullback f p η, isLocZeroOn_pullback hf hZ hηZ, ?_⟩
        have heq : pullback f (p + 1) φ.1 - coboundary X p (pullback f p η) =
            pullback f (p + 1) (φ.1 - coboundary Y p η) := by
          rw [map_sub, pullback_coboundary]
        show IsLocZeroOn Set.univ (pullback f (p + 1) φ.1 - coboundary X p (pullback f p η))
        rw [heq]
        exact isLocZeroOn_pullback hf (Set.mapsTo_univ f Set.univ) hη)

/-- Induced linear map on absolute cohomology `f^* : H^p(Y) → H^p(X)`. -/
abbrev mapAbsH {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (p : ℕ) : AbsH Y p →ₗ[ℚ] AbsH X p :=
  mapH ∅ ∅ f hf (Set.mapsTo_empty f ∅) p

lemma mapAbsH_comp {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {f : X → Y} {g : Y → W} (hf : Continuous f) (hg : Continuous g) (p : ℕ) :
    (mapAbsH f hf p).comp (mapAbsH g hg p) = mapAbsH (g ∘ f) (hg.comp hf) p := by
  apply LinearMap.ext; intro a
  induction a using Submodule.Quotient.induction_on with | _ φ => rfl

lemma mapH_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Z₁ : Set X) (Z₂ : Set Y) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h1 : Set.MapsTo f Z₁ Z₂) (h2 : Set.MapsTo g Z₁ Z₂) (hfg : ∀ x, f x = g x) (p : ℕ) :
    mapH Z₁ Z₂ f hf h1 p = mapH Z₁ Z₂ g hg h2 p := by
  apply LinearMap.ext; intro a
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  change Submodule.Quotient.mk (p := RelCoboundary X Z₁ p) _ =
    Submodule.Quotient.mk (p := RelCoboundary X Z₁ p) _
  congr 1; apply Subtype.ext; ext v
  simp [pullback, Function.comp_def, hfg]

lemma mapH_id {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    mapH Z Z (id : X → X) continuous_id (fun _ h => h) p = LinearMap.id := by
  apply LinearMap.ext
  intro a
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  rfl

lemma mapH_comp {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    (Z₁ : Set X) (Z₂ : Set Y) (Z₃ : Set W)
    {f : X → Y} {g : Y → W} (hf : Continuous f) (hg : Continuous g)
    (h1 : Set.MapsTo f Z₁ Z₂) (h2 : Set.MapsTo g Z₂ Z₃) (p : ℕ) :
    (mapH Z₁ Z₂ f hf h1 p).comp (mapH Z₂ Z₃ g hg h2 p) =
      mapH Z₁ Z₃ (g ∘ f) (hg.comp hf) (h2.comp h1) p := by
  apply LinearMap.ext
  intro a
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  rfl

/-- Homeomorphisms induce linear isomorphisms on absolute cohomology. -/
def absH_equiv_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : ℕ) : AbsH Y p ≃ₗ[ℚ] AbsH X p :=
  LinearEquiv.ofLinearMap
    (mapAbsH e e.continuous p)
    (mapAbsH e.symm e.symm.continuous p)
    (by
      rw [mapAbsH_comp]
      exact (mapH_congr ∅ ∅ _ continuous_id _ (fun _ h => h) e.symm_apply_apply p).trans
        (mapH_id ∅ p))
    (by
      rw [mapAbsH_comp]
      exact (mapH_congr ∅ ∅ _ continuous_id _ (fun _ h => h) e.apply_symm_apply p).trans
        (mapH_id ∅ p))

/-- Extension by zero of a cochain on `Z` to `X`. -/
noncomputable def extZero {X : Type} (Z : Set X) {p : ℕ} (ψ : Cochain Z p) : Cochain X p :=
  open scoped Classical in
  fun f => if h : ∀ i, f i ∈ Z then ψ (fun i => ⟨f i, h i⟩) else 0

lemma pullback_extZero {X : Type} (Z : Set X) {p : ℕ} (ψ : Cochain Z p) :
    pullback (Subtype.val : Z → X) p (extZero Z ψ) = ψ := by
  ext f
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, extZero]
  have h : ∀ i, (Subtype.val ∘ f) i ∈ Z := fun i => (f i).2
  rw [dif_pos h]
  rfl

lemma isLocZeroOn_subtype_iff {X : Type} [TopologicalSpace X] (Z : Set X) {p : ℕ}
    (φ : Cochain X p) :
    IsLocZeroOn (Set.univ : Set Z) (pullback (Subtype.val : Z → X) p φ) ↔ IsLocZeroOn Z φ := by
  constructor
  · intro h x hx
    obtain ⟨V, hVo, hxV, h0⟩ := h ⟨x, hx⟩ trivial
    rw [isOpen_induced_iff] at hVo
    obtain ⟨U, hUo, rfl⟩ := hVo
    refine ⟨U, hUo, hxV, fun f hf => ?_⟩
    have hfZ : ∀ i, f i ∈ Z := fun i => (hf i).2
    let g : Fin (p + 1) → Z := fun i => ⟨f i, hfZ i⟩
    have hg : ∀ i, g i ∈ (Subtype.val ⁻¹' U) ∩ Set.univ := fun i => ⟨(hf i).1, trivial⟩
    exact h0 g hg
  · intro h x _
    obtain ⟨U, hUo, hxU, h0⟩ := h x.1 x.2
    refine ⟨Subtype.val ⁻¹' U, hUo.preimage continuous_subtype_val, hxU, fun g hg => ?_⟩
    exact h0 (Subtype.val ∘ g) (fun i => ⟨(hg i).1, (g i).2⟩)

/-- Inclusion map `j^* : H^p(X, Z) → H^p(X)` in the pair long exact sequence. -/
def inclH {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    RelH X Z p →ₗ[ℚ] AbsH X p :=
  mapH ∅ Z id continuous_id (fun _ h => False.elim h) p

/-- Restriction map `i^* : H^p(X) → H^p(Z)` in the pair long exact sequence. -/
def restrH {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    AbsH X p →ₗ[ℚ] AbsH Z p :=
  mapAbsH (Subtype.val : Z → X) continuous_subtype_val p

/-- Connecting homomorphism `δ : H^p(Z) → H^{p+1}(X, Z)` in the pair long exact sequence. -/
noncomputable def deltaH {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    AbsH Z p →ₗ[ℚ] RelH X Z (p + 1) :=
  Submodule.liftQ (RelCoboundary Z ∅ p)
    { toFun := fun ψ =>
        Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1))
          ⟨coboundary X p (extZero Z ψ.1),
            by rw [coboundary_comp]; exact isLocZeroOn_zero Set.univ (p + 2),
            by
              rw [← isLocZeroOn_subtype_iff Z, pullback_coboundary, pullback_extZero]
              exact ψ.2.1⟩
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        refine ⟨extZero Z (a.1 + b.1) - extZero Z a.1 - extZero Z b.1, ?_, ?_⟩
        · rw [← isLocZeroOn_subtype_iff Z]
          have h0 : pullback (Subtype.val : Z → X) p
              (extZero Z (a.1 + b.1) - extZero Z a.1 - extZero Z b.1) = 0 := by
            simp [map_sub, pullback_extZero]
          rw [h0]
          exact isLocZeroOn_zero Set.univ p
        · have h0 : coboundary X p (extZero Z (a.1 + b.1)) -
              (coboundary X p (extZero Z a.1) + coboundary X p (extZero Z b.1)) -
              coboundary X p (extZero Z (a.1 + b.1) - extZero Z a.1 - extZero Z b.1) = 0 := by
            simp [map_sub]; abel
          show IsLocZeroOn Set.univ
            (coboundary X p (extZero Z (a.1 + b.1)) -
              (coboundary X p (extZero Z a.1) + coboundary X p (extZero Z b.1)) -
              coboundary X p (extZero Z (a.1 + b.1) - extZero Z a.1 - extZero Z b.1))
          rw [h0]
          exact isLocZeroOn_zero Set.univ (p + 1)
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        refine ⟨extZero Z (c • a.1) - c • extZero Z a.1, ?_, ?_⟩
        · rw [← isLocZeroOn_subtype_iff Z]
          have h0 : pullback (Subtype.val : Z → X) p (extZero Z (c • a.1) - c • extZero Z a.1) = 0 := by
            simp [map_sub, map_smul, pullback_extZero]
          rw [h0]
          exact isLocZeroOn_zero Set.univ p
        · have h0 : coboundary X p (extZero Z (c • a.1)) - c • coboundary X p (extZero Z a.1) -
              coboundary X p (extZero Z (c • a.1) - c • extZero Z a.1) = 0 := by
            simp [map_sub, map_smul]
          show IsLocZeroOn Set.univ
            (coboundary X p (extZero Z (c • a.1)) - c • coboundary X p (extZero Z a.1) -
              coboundary X p (extZero Z (c • a.1) - c • extZero Z a.1))
          rw [h0]
          exact isLocZeroOn_zero Set.univ (p + 1) }
    (by
      intro ψ hψ
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1)) _ = 0
      rw [relH_eq_zero_iff_succ]
      cases p with
      | zero =>
        refine ⟨extZero Z ψ.1, ?_, by rw [sub_self]; exact isLocZeroOn_zero Set.univ 1⟩
        rw [← isLocZeroOn_subtype_iff Z, pullback_extZero]
        exact hψ
      | succ p =>
        obtain ⟨η, _, hη⟩ := hψ
        refine ⟨extZero Z ψ.1 - coboundary X p (extZero Z η), ?_, ?_⟩
        · rw [← isLocZeroOn_subtype_iff Z]
          rw [map_sub, pullback_coboundary, pullback_extZero, pullback_extZero]
          exact hη
        · have h0 : coboundary X (p + 1) (extZero Z ψ.1) -
              coboundary X (p + 1) (extZero Z ψ.1 - coboundary X p (extZero Z η)) = 0 := by
            rw [map_sub, coboundary_comp, sub_zero, sub_self]
          show IsLocZeroOn Set.univ
            (coboundary X (p + 1) (extZero Z ψ.1) -
              coboundary X (p + 1) (extZero Z ψ.1 - coboundary X p (extZero Z η)))
          rw [h0]
          exact isLocZeroOn_zero Set.univ (p + 2))

lemma exact_incl_restr {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    LinearMap.range (inclH Z p) = LinearMap.ker (restrH Z p) := by
  ext a
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  constructor
  · rintro ⟨b, hb⟩
    induction b using Submodule.Quotient.induction_on with | _ ψ =>
    rw [LinearMap.mem_ker, ← hb]
    change restrH Z p (inclH Z p _) = 0
    have hcomp : restrH Z p (inclH Z p (Submodule.Quotient.mk ψ)) =
        Submodule.Quotient.mk (p := RelCoboundary Z ∅ p)
          ⟨pullback (Subtype.val : Z → X) p ψ.1,
            by rw [← pullback_coboundary]; exact isLocZeroOn_pullback continuous_subtype_val (Set.mapsTo_univ _ _) ψ.2.1,
            isLocZeroOn_empty _⟩ := rfl
    rw [hcomp]
    have h0 : IsLocZeroOn (Set.univ : Set Z) (pullback (Subtype.val : Z → X) p ψ.1) :=
      (isLocZeroOn_subtype_iff Z ψ.1).mpr ψ.2.2
    cases p with
    | zero => exact (relH_eq_zero_iff_zero _).mpr h0
    | succ p =>
      exact (relH_eq_zero_iff_succ _).mpr ⟨0, isLocZeroOn_empty _, by simpa using h0⟩
  · intro hker
    rw [LinearMap.mem_ker] at hker
    cases p with
    | zero =>
      have h0 : IsLocZeroOn Z φ.1 :=
        (isLocZeroOn_subtype_iff Z φ.1).mp ((relH_eq_zero_iff_zero _).mp hker)
      exact ⟨Submodule.Quotient.mk ⟨φ.1, φ.2.1, h0⟩, rfl⟩
    | succ p =>
      obtain ⟨η, _, hη⟩ := (relH_eq_zero_iff_succ _).mp hker
      let φ' : Cochain X (p + 1) := φ.1 - coboundary X p (extZero Z η)
      have hφ'd : IsLocZeroOn Set.univ (coboundary X (p + 1) φ') := by
        dsimp [φ']; rw [map_sub, coboundary_comp, sub_zero]; exact φ.2.1
      have hφ'Z : IsLocZeroOn Z φ' := by
        rw [← isLocZeroOn_subtype_iff Z]
        dsimp [φ']; rw [map_sub, pullback_coboundary, pullback_extZero]
        exact hη
      refine ⟨Submodule.Quotient.mk ⟨φ', hφ'd, hφ'Z⟩, ?_⟩
      change Submodule.Quotient.mk (p := RelCoboundary X ∅ (p + 1)) ⟨φ', hφ'd, isLocZeroOn_empty _⟩ =
        Submodule.Quotient.mk φ
      rw [Submodule.Quotient.eq]
      refine ⟨-extZero Z η, isLocZeroOn_empty _, ?_⟩
      have h0 : φ' - φ.1 - coboundary X p (-extZero Z η) = 0 := by
        dsimp [φ']; rw [map_neg]; abel
      show IsLocZeroOn Set.univ (φ' - φ.1 - coboundary X p (-extZero Z η))
      rw [h0]
      exact isLocZeroOn_zero Set.univ (p + 1)

lemma exact_restr_delta {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    LinearMap.range (restrH Z p) = LinearMap.ker (deltaH Z p) := by
  ext a
  induction a using Submodule.Quotient.induction_on with | _ ψ =>
  constructor
  · rintro ⟨b, hb⟩
    induction b using Submodule.Quotient.induction_on with | _ φ =>
    rw [LinearMap.mem_ker, ← hb]
    have h0 : deltaH Z p (restrH Z p (Submodule.Quotient.mk φ)) =
        Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1))
          ⟨coboundary X p (extZero Z (pullback (Subtype.val : Z → X) p φ.1)),
            by rw [coboundary_comp]; exact isLocZeroOn_zero Set.univ (p + 2),
            by
              rw [← isLocZeroOn_subtype_iff Z, pullback_coboundary, pullback_extZero,
                ← pullback_coboundary]
              exact isLocZeroOn_pullback continuous_subtype_val (Set.mapsTo_univ _ _) φ.2.1⟩ := rfl
    rw [h0, relH_eq_zero_iff_succ]
    refine ⟨extZero Z (pullback (Subtype.val : Z → X) p φ.1) - φ.1, ?_, ?_⟩
    · rw [← isLocZeroOn_subtype_iff Z, map_sub, pullback_extZero, sub_self]
      exact isLocZeroOn_zero Set.univ p
    · rw [map_sub, sub_sub_cancel]
      exact φ.2.1
  · intro hker
    rw [LinearMap.mem_ker] at hker
    obtain ⟨η, hηZ, hη⟩ := (relH_eq_zero_iff_succ _).mp hker
    let φ : Cochain X p := extZero Z ψ.1 - η
    have hφd : IsLocZeroOn Set.univ (coboundary X p φ) := by
      dsimp [φ]; rw [map_sub]; exact hη
    refine ⟨Submodule.Quotient.mk ⟨φ, hφd, isLocZeroOn_empty _⟩, ?_⟩
    change Submodule.Quotient.mk (p := RelCoboundary Z ∅ p) _ = Submodule.Quotient.mk ψ
    rw [Submodule.Quotient.eq]
    have hdiff : pullback (Subtype.val : Z → X) p φ - ψ.1 =
        -pullback (Subtype.val : Z → X) p η := by
      dsimp [φ]; rw [map_sub, pullback_extZero]; abel
    have hloc : IsLocZeroOn (Set.univ : Set Z) (pullback (Subtype.val : Z → X) p φ - ψ.1) := by
      rw [hdiff]
      exact isLocZeroOn_neg ((isLocZeroOn_subtype_iff Z η).mpr hηZ)
    cases p with
    | zero => exact hloc
    | succ p =>
      refine ⟨0, isLocZeroOn_empty _, ?_⟩
      show IsLocZeroOn Set.univ (pullback (Subtype.val : Z → X) (p + 1) φ - ψ.1 - coboundary Z p 0)
      rw [map_zero, sub_zero]
      exact hloc

lemma exact_delta_incl {X : Type} [TopologicalSpace X] (Z : Set X) (p : ℕ) :
    LinearMap.range (deltaH Z p) = LinearMap.ker (inclH Z (p + 1)) := by
  ext a
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  constructor
  · rintro ⟨b, hb⟩
    induction b using Submodule.Quotient.induction_on with | _ ψ =>
    rw [LinearMap.mem_ker, ← hb]
    refine (relH_eq_zero_iff_succ _).mpr ⟨extZero Z ψ.1, isLocZeroOn_empty _, ?_⟩
    show IsLocZeroOn Set.univ (coboundary X p (extZero Z ψ.1) - coboundary X p (extZero Z ψ.1))
    rw [sub_self]
    exact isLocZeroOn_zero Set.univ (p + 1)
  · intro hker
    rw [LinearMap.mem_ker] at hker
    obtain ⟨η, _, hη⟩ := (relH_eq_zero_iff_succ _).mp hker
    let ψ : Cochain Z p := pullback (Subtype.val : Z → X) p η
    have hψd : IsLocZeroOn (Set.univ : Set Z) (coboundary Z p ψ) := by
      have heq : coboundary Z p ψ =
          pullback (Subtype.val : Z → X) (p + 1) φ.1 -
            pullback (Subtype.val : Z → X) (p + 1) (φ.1 - coboundary X p η) := by
        dsimp [ψ]; rw [map_sub, pullback_coboundary]; abel
      rw [heq]
      exact isLocZeroOn_sub ((isLocZeroOn_subtype_iff Z φ.1).mpr φ.2.2)
        (isLocZeroOn_pullback continuous_subtype_val (Set.mapsTo_univ _ _) hη)
    refine ⟨Submodule.Quotient.mk ⟨ψ, hψd, isLocZeroOn_empty _⟩, ?_⟩
    change Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1)) _ = Submodule.Quotient.mk φ
    rw [Submodule.Quotient.eq]
    refine ⟨extZero Z ψ - η, ?_, ?_⟩
    · rw [← isLocZeroOn_subtype_iff Z, map_sub, pullback_extZero, sub_self]
      exact isLocZeroOn_zero Set.univ p
    · have heq : coboundary X p (extZero Z ψ) - φ.1 - coboundary X p (extZero Z ψ - η) =
          -(φ.1 - coboundary X p η) := by
        rw [map_sub]; abel
      show IsLocZeroOn Set.univ (coboundary X p (extZero Z ψ) - φ.1 - coboundary X p (extZero Z ψ - η))
      rw [heq]
      exact isLocZeroOn_neg hη

/-- Compact homotopy invariance: homotopic continuous maps from a compact space induce the
same map on absolute Alexander-Spanier cohomology. -/
theorem homotopy_absH_eq {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (H : unitInterval × X → Y) (hH : Continuous H) (p : ℕ) :
    mapAbsH (fun x => H (0, x)) (hH.comp (continuous_const.prodMk continuous_id)) p =
    mapAbsH (fun x => H (1, x)) (hH.comp (continuous_const.prodMk continuous_id)) p := by
  apply LinearMap.ext
  intro a
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  symm
  change Submodule.Quotient.mk (p := RelCoboundary X ∅ p) _ =
    Submodule.Quotient.mk (p := RelCoboundary X ∅ p) _
  rw [Submodule.Quotient.eq]
  let ψ : Cochain (unitInterval × X) p := pullback H p φ.1
  have hψd : IsLocZeroOn Set.univ (coboundary (unitInterval × X) p ψ) := by
    rw [← pullback_coboundary]
    exact isLocZeroOn_pullback hH (Set.mapsTo_univ _ _) φ.2.1
  have hbox : ∀ x : X, ∃ (V : Set X) (N : ℕ), IsOpen V ∧ x ∈ V ∧ 0 < N ∧
      ∀ k < N, ∀ f : Fin (p + 2) → unitInterval × X,
        (∀ i, ((k : ℝ) / N ≤ (f i).1.1 ∧ (f i).1.1 ≤ ((k + 1 : ℕ) : ℝ) / N) ∧ (f i).2 ∈ V) →
        coboundary (unitInterval × X) p ψ f = 0 := by
    intro x
    have hcov : ∀ t : unitInterval, ∃ (ε : ℝ) (V : Set X), 0 < ε ∧ IsOpen V ∧ x ∈ V ∧
        ∀ f : Fin (p + 2) → unitInterval × X,
          (∀ i, |(f i).1.1 - t.1| < ε ∧ (f i).2 ∈ V) →
          coboundary (unitInterval × X) p ψ f = 0 := by
      intro t
      obtain ⟨U, hUo, htU, hU0⟩ := hψd (t, x) trivial
      rw [isOpen_prod_iff] at hUo
      obtain ⟨U₁, U₂, hU₁o, hU₂o, htU₁, hxU₂, hsub⟩ := hUo t x htU
      rw [isOpen_induced_iff] at hU₁o
      obtain ⟨W₁, hW₁o, rfl⟩ := hU₁o
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW₁o t.1 htU₁
      refine ⟨ε, U₂, hε, hU₂o, hxU₂, fun f hf => ?_⟩
      apply hU0 f
      intro i
      refine ⟨hsub ⟨?_, (hf i).2⟩, trivial⟩
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      exact (hf i).1
    choose ε V hε hVo hxV h0 using hcov
    let cover : unitInterval → Set unitInterval := fun t => {s : unitInterval | |s.1 - t.1| < ε t / 2}
    have hcover_open : ∀ t, IsOpen (cover t) := fun t =>
      isOpen_lt (((continuous_subtype_val.sub continuous_const).abs)) continuous_const
    have hcover_sub : (Set.univ : Set unitInterval) ⊆ ⋃ t, cover t := fun t _ =>
      Set.mem_iUnion.mpr ⟨t, by show |t.1 - t.1| < ε t / 2; simp [hε t]⟩
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover cover hcover_open hcover_sub
    have hTne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0mem : (0 : unitInterval) ∈ ⋃ t ∈ T, cover t := hT trivial
      simp [hempty] at h0mem
    let V_x : Set X := ⋂ t ∈ T, V t
    have hVx_open : IsOpen V_x := isOpen_biInter_finset fun t _ => hVo t
    have hxVx : x ∈ V_x := by simp only [V_x, Set.mem_iInter]; intro t _; exact hxV t
    let δ : ℝ := T.inf' hTne (fun t => ε t / 2)
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro t _; exact half_pos (hε t)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
      rw [hN0] at hN; simp at hN; linarith [div_pos (by norm_num : (0 : ℝ) < 1) hδ]
    have hinv_lt : (1 : ℝ) / N < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      have h1 : 1 < δ * N := by
        have := (div_lt_iff₀ hδ).mp hN
        linarith
      linarith
    refine ⟨V_x, N, hVx_open, hxVx, hNpos, fun k hk f hf => ?_⟩
    have hk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity : (0 : ℝ) < N)]
        exact_mod_cast le_of_lt hk
    let s₀ : unitInterval := ⟨(k : ℝ) / N, hk_mem⟩
    have hs₀ : s₀ ∈ ⋃ t ∈ T, cover t := hT trivial
    simp only [Set.mem_iUnion, exists_prop] at hs₀
    obtain ⟨t, htT, htcov⟩ := hs₀
    have hδ_le : δ ≤ ε t / 2 := Finset.inf'_le (fun t => ε t / 2) htT
    apply h0 t f
    intro i
    refine ⟨?_, ?_⟩
    · have h1 : |(f i).1.1 - s₀.1| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        have hlo := (hf i).1.1
        have hhi := (hf i).1.2
        have hstep : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
          push_cast; ring
        constructor <;> linarith
      have h2 : |(f i).1.1 - t.1| ≤ |(f i).1.1 - s₀.1| + |s₀.1 - t.1| := by
        have heq : (f i).1.1 - t.1 = ((f i).1.1 - s₀.1) + (s₀.1 - t.1) := by ring
        rw [heq]; exact abs_add_le _ _
      have h3 : |s₀.1 - t.1| < ε t / 2 := htcov
      linarith
    · have hmem := (hf i).2
      simp only [V_x, Set.mem_iInter] at hmem
      exact hmem t htT
  choose V Nx hVo hxV hNx_pos hN0 using hbox
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hVo (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  let N : ℕ := max 1 (S.prod Nx)
  have hNpos : 0 < N := le_max_left 1 _
  have hstep_div : ∀ x ∈ S, Nx x ∣ N := by
    intro x hxS
    have hpos_prod : 0 < S.prod Nx := Finset.prod_pos fun y _ => hNx_pos y
    have hmax : N = S.prod Nx := max_eq_right hpos_prod
    rw [hmax]
    exact Finset.dvd_prod_of_mem Nx hxS
  have hstep_zero : ∀ x ∈ S, ∀ k < N, ∀ f : Fin (p + 2) → unitInterval × X,
      (∀ i, ((k : ℝ) / N ≤ (f i).1.1 ∧ (f i).1.1 ≤ ((k + 1 : ℕ) : ℝ) / N) ∧ (f i).2 ∈ V x) →
      coboundary (unitInterval × X) p ψ f = 0 := by
    intro x hxS k hk f hf
    obtain ⟨m, hm⟩ := hstep_div x hxS
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      rw [hm0, mul_zero] at hm; omega
    let k' : ℕ := k / m
    have hk'_lt : k' < Nx x := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    apply hN0 x k' hk'_lt f
    intro i
    refine ⟨⟨?_, ?_⟩, (hf i).2⟩
    · have hle : k' * m ≤ k := Nat.div_mul_le_self k m
      have hNx_pos' := hNx_pos x
      have h1 : (k' : ℝ) / (Nx x : ℝ) = ((k' * m : ℕ) : ℝ) / (N : ℝ) := by
        rw [hm]; push_cast
        have h1' : (Nx x : ℝ) ≠ 0 := by positivity
        have h2' : (m : ℝ) ≠ 0 := by positivity
        field_simp [h1', h2']
      rw [h1]
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)) (hf i).1.1
    · have hge : k + 1 ≤ (k' + 1) * m := by
        have hlt := Nat.lt_mul_div_succ k hm_pos
        rw [mul_comm] at hlt
        exact hlt
      have hNx_pos' := hNx_pos x
      have h1 : ((k' + 1 : ℕ) : ℝ) / (Nx x : ℝ) = (((k' + 1) * m : ℕ) : ℝ) / (N : ℝ) := by
        rw [hm]; push_cast
        have h1' : (Nx x : ℝ) ≠ 0 := by positivity
        have h2' : (m : ℝ) ≠ 0 := by positivity
        field_simp [h1', h2']
      rw [h1]
      exact le_trans (hf i).1.2 (div_le_div_of_nonneg_right (by exact_mod_cast hge) (by positivity))
  let pt : ℕ → unitInterval := fun k =>
    if h : k ≤ N then ⟨(k : ℝ) / N, by
      constructor
      · positivity
      · rw [div_le_one (by positivity : (0 : ℝ) < N)]; exact_mod_cast h⟩
    else 1
  let slice : ℕ → X → unitInterval × X := fun k x => (pt k, x)
  have hpt0 : pt 0 = 0 := by apply Subtype.ext; simp [pt]
  have hptN : pt N = 1 := by
    apply Subtype.ext
    simp only [pt, le_rfl, ↓reduceDIte, Set.Icc.coe_one]
    exact div_self (by positivity : (N : ℝ) ≠ 0)
  have hpt_val : ∀ k, k ≤ N → (pt k).1 = (k : ℝ) / N := by
    intro k hk; dsimp [pt]; rw [dif_pos hk]
  have hpull0 : pullback (slice 0) p ψ = pullback (fun x => H (0, x)) p φ.1 := by
    ext f; simp [ψ, pullback, slice, hpt0, Function.comp_def]
  have hpullN : pullback (slice N) p ψ = pullback (fun x => H (1, x)) p φ.1 := by
    ext f; simp [ψ, pullback, slice, hptN, Function.comp_def]
  cases p with
  | zero =>
    change IsLocZeroOn Set.univ
      (pullback (fun x => H (1, x)) 0 φ.1 - pullback (fun x => H (0, x)) 0 φ.1)
    rw [← hpull0, ← hpullN]
    have htele : pullback (slice N) 0 ψ - pullback (slice 0) 0 ψ =
        ∑ k ∈ Finset.range N, (pullback (slice (k + 1)) 0 ψ - pullback (slice k) 0 ψ) :=
      (Finset.sum_range_sub (fun k => pullback (slice k) 0 ψ) N).symm
    rw [htele]
    intro x _
    have hxS : x ∈ ⋃ y ∈ S, V y := hS trivial
    simp only [Set.mem_iUnion, exists_prop] at hxS
    obtain ⟨y, hyS, hxy⟩ := hxS
    refine ⟨V y, hVo y, hxy, fun f hf => ?_⟩
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← prism_zero (slice k) (slice (k + 1)) ψ]
    apply prism_eq_zero_of_eq_zero_on (U := {p | ((k : ℝ) / N ≤ p.1.1 ∧ p.1.1 ≤ ((k + 1 : ℕ) : ℝ) / N) ∧ p.2 ∈ V y})
    · exact fun g hg => hstep_zero y hyS k hk g hg
    · intro a
      have hle1 : k ≤ N := le_of_lt hk
      have hle2 : k + 1 ≤ N := hk
      have hstep : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
      exact ⟨⟨⟨by dsimp [slice]; rw [hpt_val k hle1], by dsimp [slice]; rw [hpt_val k hle1]; exact hstep⟩, (hf a).1⟩,
        ⟨⟨by dsimp [slice]; rw [hpt_val (k + 1) hle2]; exact hstep, by dsimp [slice]; rw [hpt_val (k + 1) hle2]⟩, (hf a).1⟩⟩
  | succ p =>
    refine ⟨∑ k ∈ Finset.range N, prism (slice k) (slice (k + 1)) p ψ, isLocZeroOn_empty _, ?_⟩
    change IsLocZeroOn Set.univ
      ((pullback (fun x => H (1, x)) (p + 1) φ.1 - pullback (fun x => H (0, x)) (p + 1) φ.1) -
        coboundary X p (∑ k ∈ Finset.range N, prism (slice k) (slice (k + 1)) p ψ))
    rw [← hpull0, ← hpullN, map_sum]
    have htele : pullback (slice N) (p + 1) ψ - pullback (slice 0) (p + 1) ψ =
        ∑ k ∈ Finset.range N, (pullback (slice (k + 1)) (p + 1) ψ - pullback (slice k) (p + 1) ψ) :=
      (Finset.sum_range_sub (fun k => pullback (slice k) (p + 1) ψ) N).symm
    rw [htele, ← Finset.sum_sub_distrib]
    have hrew : ∀ k ∈ Finset.range N,
        (pullback (slice (k + 1)) (p + 1) ψ - pullback (slice k) (p + 1) ψ) -
          coboundary X p (prism (slice k) (slice (k + 1)) p ψ) =
        prism (slice k) (slice (k + 1)) (p + 1) (coboundary (unitInterval × X) (p + 1) ψ) := by
      intro k _
      have h1 := prism_succ (slice k) (slice (k + 1)) p ψ
      abel_nf at h1 ⊢
      rw [← h1]
      abel
    rw [Finset.sum_congr rfl hrew]
    intro x _
    have hxS : x ∈ ⋃ y ∈ S, V y := hS trivial
    simp only [Set.mem_iUnion, exists_prop] at hxS
    obtain ⟨y, hyS, hxy⟩ := hxS
    refine ⟨V y, hVo y, hxy, fun f hf => ?_⟩
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    apply prism_eq_zero_of_eq_zero_on
      (U := {q | ((k : ℝ) / N ≤ q.1.1 ∧ q.1.1 ≤ ((k + 1 : ℕ) : ℝ) / N) ∧ q.2 ∈ V y})
    · exact fun g hg => hstep_zero y hyS k hk g hg
    · intro a
      have hle1 : k ≤ N := le_of_lt hk
      have hle2 : k + 1 ≤ N := hk
      have hstep : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
      exact ⟨⟨⟨by dsimp [slice]; rw [hpt_val k hle1], by dsimp [slice]; rw [hpt_val k hle1]; exact hstep⟩, (hf a).1⟩,
        ⟨⟨by dsimp [slice]; rw [hpt_val (k + 1) hle2]; exact hstep, by dsimp [slice]; rw [hpt_val (k + 1) hle2]⟩, (hf a).1⟩⟩

/-- Absolute cohomology of a point (`PUnit`). -/
noncomputable def absH_punit_zero : AbsH PUnit 0 ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (RelCoboundary PUnit ∅ 0)
      { toFun := fun φ => φ.1 (fun _ => PUnit.unit)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        intro φ hφ
        rw [LinearMap.mem_ker]
        obtain ⟨U, _, hU, h0⟩ := hφ PUnit.unit trivial
        exact h0 (fun _ => PUnit.unit) (fun _ => ⟨hU, trivial⟩)))
    ⟨by
      intro a b hab
      induction a using Submodule.Quotient.induction_on with | _ φ =>
      induction b using Submodule.Quotient.induction_on with | _ ψ =>
      rw [Submodule.Quotient.eq]
      intro x _
      refine ⟨Set.univ, isOpen_univ, trivial, fun f _ => ?_⟩
      have hf : f = fun _ => PUnit.unit := funext fun _ => Subsingleton.elim _ _
      rw [hf]
      exact sub_eq_zero.mpr hab,
     by
      intro q
      let φ : Cochain PUnit 0 := fun _ => q
      have hφd : IsLocZeroOn Set.univ (coboundary PUnit 0 φ) := by
        intro x _
        refine ⟨Set.univ, isOpen_univ, trivial, fun f _ => ?_⟩
        simp [coboundary_apply, Fin.sum_univ_two, φ]
      exact ⟨Submodule.Quotient.mk ⟨φ, hφd, isLocZeroOn_empty _⟩, rfl⟩⟩

lemma sum_neg_one_pow_odd (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℚ) ^ i = 1 := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : ℚ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hev : (-1 : ℚ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) from by ring, pow_mul]; norm_num
    linarith

lemma absH_punit_succ (p : ℕ) : Subsingleton (AbsH PUnit (p + 1)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  induction b using Submodule.Quotient.induction_on with | _ ψ =>
  rw [Submodule.Quotient.eq]
  have hconst : ∀ (θ : Cochain PUnit (p + 1)),
      IsLocZeroOn Set.univ (coboundary PUnit (p + 1) θ) →
      ∃ η : Cochain PUnit p, IsLocZeroOn Set.univ (θ - coboundary PUnit p η) := by
    intro θ hθd
    let c : ℚ := θ (fun _ => PUnit.unit)
    have hθ_eq : ∀ f, θ f = c := fun f => congrArg θ (funext fun _ => Subsingleton.elim _ _)
    by_cases heven : Even (p + 2)
    · obtain ⟨U, _, hU, hU0⟩ := hθd PUnit.unit trivial
      have hd0 : coboundary PUnit (p + 1) θ (fun _ => PUnit.unit) = 0 :=
        hU0 (fun _ => PUnit.unit) (fun _ => ⟨hU, trivial⟩)
      have hsum : coboundary PUnit (p + 1) θ (fun _ => PUnit.unit) =
          (∑ i : Fin (p + 3), (-1 : ℚ) ^ (i : ℕ)) * c := by
        simp only [coboundary_apply, hθ_eq, Finset.sum_mul]
      have h1 : ∑ i : Fin (p + 3), (-1 : ℚ) ^ (i : ℕ) = 1 := by
        obtain ⟨k, hk⟩ := heven
        have h3 : p + 3 = 2 * k + 1 := by omega
        rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℚ) ^ i), h3]
        exact sum_neg_one_pow_odd k
      rw [h1, one_mul] at hsum
      have hc0 : c = 0 := by linarith
      refine ⟨0, ?_⟩
      intro x _
      exact ⟨Set.univ, isOpen_univ, trivial, fun f _ => by simp [hθ_eq, hc0]⟩
    · refine ⟨fun _ => c, ?_⟩
      have h1 : ∑ i : Fin (p + 2), (-1 : ℚ) ^ (i : ℕ) = 1 := by
        rw [Nat.not_even_iff_odd] at heven
        obtain ⟨k, hk⟩ := heven
        rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℚ) ^ i), hk]
        exact sum_neg_one_pow_odd k
      intro x _
      refine ⟨Set.univ, isOpen_univ, trivial, fun f _ => ?_⟩
      simp only [Pi.sub_apply, hθ_eq, coboundary_apply, ← Finset.sum_mul, h1, one_mul, sub_self]
  obtain ⟨η, hη⟩ := hconst (φ.1 - ψ.1) (by rw [map_sub]; exact isLocZeroOn_sub φ.2.1 ψ.2.1)
  exact ⟨η, isLocZeroOn_empty _, hη⟩

/-- A compact space that contracts to a point `x₀` has the cohomology of a point. -/
noncomputable def contractible_absH_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    (x₀ : X) (H : unitInterval × X → X) (hH : Continuous H)
    (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) = x₀) :
    AbsH X 0 ≃ₗ[ℚ] ℚ := by
  let c : X → PUnit := fun _ => PUnit.unit
  let i : PUnit → X := fun _ => x₀
  have hhom := homotopy_absH_eq H hH 0
  have hci : (mapAbsH c continuous_const 0).comp (mapAbsH i continuous_const 0) = LinearMap.id := by
    rw [mapAbsH_comp]
    have h1 : mapAbsH (i ∘ c) (continuous_const.comp continuous_const) 0 =
        mapAbsH (fun x => H (1, x)) (hH.comp (continuous_const.prodMk continuous_id)) 0 :=
      mapH_congr ∅ ∅ _ _ _ _ (fun x => (hH1 x).symm) 0
    have h2 : mapAbsH (fun x => H (0, x)) (hH.comp (continuous_const.prodMk continuous_id)) 0 =
        LinearMap.id :=
      (mapH_congr ∅ ∅ _ continuous_id _ (fun _ h => h) hH0 0).trans (mapH_id ∅ 0)
    exact h1.trans (hhom.symm.trans h2)
  have hic : (mapAbsH i continuous_const 0).comp (mapAbsH c continuous_const 0) = LinearMap.id := by
    rw [mapAbsH_comp]
    exact (mapH_congr ∅ ∅ _ continuous_id _ (fun _ h => h) (fun _ => rfl) 0).trans (mapH_id ∅ 0)
  let e : AbsH X 0 ≃ₗ[ℚ] AbsH PUnit 0 :=
    LinearEquiv.ofLinearMap (mapAbsH i continuous_const 0)
      (mapAbsH c continuous_const 0) hic hci
  exact e.trans absH_punit_zero

lemma contractible_absH_succ {X : Type} [TopologicalSpace X] [CompactSpace X]
    (x₀ : X) (H : unitInterval × X → X) (hH : Continuous H)
    (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) = x₀) (p : ℕ) :
    Subsingleton (AbsH X (p + 1)) := by
  let c : X → PUnit := fun _ => PUnit.unit
  let i : PUnit → X := fun _ => x₀
  have hhom := homotopy_absH_eq H hH (p + 1)
  have h1 : mapAbsH (i ∘ c) (continuous_const.comp continuous_const) (p + 1) =
      mapAbsH (fun x => H (1, x)) (hH.comp (continuous_const.prodMk continuous_id)) (p + 1) :=
    mapH_congr ∅ ∅ _ _ _ _ (fun x => (hH1 x).symm) (p + 1)
  have h2 : mapAbsH (fun x => H (0, x)) (hH.comp (continuous_const.prodMk continuous_id)) (p + 1) =
      LinearMap.id :=
    (mapH_congr ∅ ∅ _ continuous_id _ (fun _ h => h) hH0 (p + 1)).trans (mapH_id ∅ (p + 1))
  have hci : (mapAbsH c continuous_const (p + 1)).comp (mapAbsH i continuous_const (p + 1)) =
      LinearMap.id := by
    rw [mapAbsH_comp]
    exact h1.trans (hhom.symm.trans h2)
  have := absH_punit_succ p
  refine ⟨fun a b => ?_⟩
  have ha : a = mapAbsH c continuous_const (p + 1) (mapAbsH i continuous_const (p + 1) a) := by
    have := LinearMap.congr_fun hci a; simpa using this.symm
  have hb : b = mapAbsH c continuous_const (p + 1) (mapAbsH i continuous_const (p + 1) b) := by
    have := LinearMap.congr_fun hci b; simpa using this.symm
  rw [ha, hb, Subsingleton.elim
    (mapAbsH i continuous_const (p + 1) a) (mapAbsH i continuous_const (p + 1) b)]

/-- Finite-cover tautness retraction lemma for a closed subset `A` of a compact Hausdorff space `Y`.
Given an open family `V` covering `A`, produces an open neighborhood `W ⊇ A` and a retraction
`r : Y → Y` into `A` such that every point `y ∈ W` has an open neighborhood `U ⊆ W` with both
`U ⊆ V i` and `r '' U ⊆ V i` for some `i`. -/
lemma exists_cover_retraction {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {A : Set Y} (hA : IsClosed A) {ι : Type} (V : ι → Set Y)
    (hVo : ∀ i, IsOpen (V i)) (hcov : A ⊆ ⋃ i, V i) :
    ∃ (W : Set Y) (r : Y → Y), IsOpen W ∧ A ⊆ W ∧
      (∀ y ∈ W, r y ∈ A) ∧ (∀ a ∈ A, r a = a) ∧
      (∀ y ∈ W, ∃ U : Set Y, ∃ i : ι, IsOpen U ∧ y ∈ U ∧ U ⊆ W ∧
        (∀ z ∈ U, z ∈ V i ∧ r z ∈ V i)) := by
  have hshrink : ∀ a : A, ∃ (i : ι) (U : Set Y), IsOpen U ∧ a.1 ∈ U ∧ closure U ⊆ V i := by
    intro a
    have hmem := hcov a.2
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i, hai⟩ := hmem
    obtain ⟨U, hUo, haU, hclU⟩ :=
      normal_exists_closure_subset isClosed_singleton (hVo i) (Set.singleton_subset_iff.mpr hai)
    exact ⟨i, U, hUo, haU rfl, hclU⟩
  choose idx U hUo haU hclU using hshrink
  classical
  have hA_comp : IsCompact A := hA.isCompact
  have hUcov : A ⊆ ⋃ a : A, U a := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, haU ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hA_comp.elim_finite_subcover U hUo hUcov
  let bad : Finset (Finset A) :=
    F.powerset.filter fun J => J.Nonempty ∧ Disjoint A (⋂ a ∈ J, closure (U a))
  let B : Set Y := ⋃ J ∈ bad, ⋂ a ∈ J, closure (U a)
  have hB_closed : IsClosed B :=
    isClosed_biUnion_finset fun J _ => isClosed_biInter fun a _ => isClosed_closure
  have hAB : Disjoint A B := by
    rw [Set.disjoint_iUnion_right]; intro J
    rw [Set.disjoint_iUnion_right]; intro hJ
    simp only [bad, Finset.mem_filter] at hJ
    exact hJ.2.2
  let W : Set Y := (⋃ a ∈ F, U a) ∩ Bᶜ
  have hWo : IsOpen W :=
    (isOpen_biUnion fun a _ => hUo a).inter hB_closed.isOpen_compl
  have hAW : A ⊆ W := fun a ha => ⟨hF ha, Set.disjoint_left.mp hAB ha⟩
  have hchoose : ∀ y : Y, y ∈ W → ∃ z ∈ A, ∀ a ∈ F, y ∈ U a → z ∈ closure (U a) := by
    intro y hyW
    let J : Finset A := F.filter fun a => y ∈ U a
    have hJne : J.Nonempty := by
      have hyU := hyW.1
      simp only [Set.mem_iUnion, exists_prop] at hyU
      obtain ⟨a, haF, hya⟩ := hyU
      exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya⟩⟩
    have hnotbad : J ∉ bad := by
      intro hJbad
      apply hyW.2
      simp only [B, Set.mem_iUnion, exists_prop]
      refine ⟨J, hJbad, ?_⟩
      simp only [Set.mem_iInter]
      intro a haJ
      exact subset_closure (Finset.mem_filter.mp haJ).2
    have hnotdisj : ¬ Disjoint A (⋂ a ∈ J, closure (U a)) := by
      intro hdisj
      exact hnotbad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hJne, hdisj⟩)
    rw [Set.not_disjoint_iff] at hnotdisj
    obtain ⟨z, hzA, hzI⟩ := hnotdisj
    refine ⟨z, hzA, fun a haF hya => ?_⟩
    have haJ : a ∈ J := Finset.mem_filter.mpr ⟨haF, hya⟩
    simp only [Set.mem_iInter] at hzI
    exact hzI a haJ
  classical
  let r : Y → Y := fun y =>
    if y ∈ A then y else if hy : y ∈ W then Classical.choose (hchoose y hy) else y
  refine ⟨W, r, hWo, hAW, ?_, ?_, ?_⟩
  · intro y hyW
    dsimp only [r]
    split_ifs with hA'
    · exact hA'
    · exact (Classical.choose_spec (hchoose y hyW)).1
  · intro a ha
    dsimp only [r]
    rw [if_pos ha]
  · intro y hyW
    have hyU := hyW.1
    simp only [Set.mem_iUnion, exists_prop] at hyU
    obtain ⟨a, haF, hya⟩ := hyU
    refine ⟨W ∩ U a, idx a, hWo.inter (hUo a), ⟨hyW, hya⟩, Set.inter_subset_left, ?_⟩
    intro z hz
    refine ⟨hclU a (subset_closure hz.2), ?_⟩
    dsimp only [r]
    split_ifs with hzA hzW
    · exact hclU a (subset_closure hz.2)
    · exact hclU a ((Classical.choose_spec (hchoose z hzW)).2 a haF hz.2)
    · exact False.elim (hzW hz.1)

/-- Tautness extension lemma: if `φ ∈ C^p(Y)` is locally zero on closed `A` and `d φ` is locally
zero on an open neighborhood `W₀ ⊇ A` in compact Hausdorff `Y`, then up to a coboundary `d η`
(with `η` locally zero on `A`, or `η = 0` when `p = 0`), `φ` becomes locally zero on an open
neighborhood `W ⊆ W₀` of `A`. -/
lemma exists_locZero_nhd_zero {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {A W₀ : Set Y} (hA : IsClosed A) (hW₀ : IsOpen W₀) (hAW₀ : A ⊆ W₀)
    {φ : Cochain Y 0} (hφA : IsLocZeroOn A φ) (hφd : IsLocZeroOn W₀ (coboundary Y 0 φ)) :
    ∃ W : Set Y, IsOpen W ∧ A ⊆ W ∧ W ⊆ W₀ ∧ IsLocZeroOn W φ := by
  have hcov_pt : ∀ a : A, ∃ V : Set Y, IsOpen V ∧ a.1 ∈ V ∧ V ⊆ W₀ ∧
      (∀ f : Fin 1 → Y, (∀ i, f i ∈ V ∩ A) → φ f = 0) ∧
      (∀ f : Fin 2 → Y, (∀ i, f i ∈ V) → coboundary Y 0 φ f = 0) := by
    intro a
    obtain ⟨U₁, hU₁o, haU₁, h1⟩ := hφA a.1 a.2
    obtain ⟨U₂, hU₂o, haU₂, hU₂W₀, h2⟩ := (isLocZeroOn_open_iff hW₀).mp hφd a.1 (hAW₀ a.2)
    refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨haU₁, haU₂⟩,
      Set.inter_subset_right.trans hU₂W₀,
      fun f hf => h1 f (fun i => ⟨(hf i).1.1, (hf i).2⟩),
      fun f hf => h2 f (fun i => (hf i).2)⟩
  choose V hVo haV hVW₀ hV1 hV2 using hcov_pt
  obtain ⟨W, r, hWo, hAW, hrA, _, hret⟩ :=
    exists_cover_retraction hA V hVo (fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, haV ⟨a, ha⟩⟩)
  refine ⟨W ∩ W₀, hWo.inter hW₀, fun a ha => ⟨hAW ha, hAW₀ ha⟩, Set.inter_subset_right, ?_⟩
  rw [isLocZeroOn_open_iff (hWo.inter hW₀)]
  intro y hy
  obtain ⟨U, a, hUo, hyU, hUW, hUmem⟩ := hret y hy.1
  refine ⟨U ∩ W₀, hUo.inter hW₀, ⟨hyU, hy.2⟩, Set.inter_subset_inter_left W₀ hUW, fun f hf => ?_⟩
  have hpr := congrFun (prism_zero (id : Y → Y) r φ) f
  simp only [Pi.sub_apply, pullback, LinearMap.coe_mk, AddHom.coe_mk] at hpr
  have hpr0 : prism (id : Y → Y) r 0 (coboundary Y 0 φ) f = 0 := by
    apply prism_eq_zero_of_eq_zero_on (U := V a)
    · exact hV2 a
    · intro k; exact hUmem (f k) (hf k).1
  have hr0 : φ (r ∘ f) = 0 :=
    hV1 a (r ∘ f) fun k => ⟨(hUmem (f k) (hf k).1).2, hrA (f k) (hUW (hf k).1)⟩
  change prism (id : Y → Y) r 0 (coboundary Y 0 φ) f = φ (r ∘ f) - φ f at hpr
  rw [hpr0, hr0, zero_sub, eq_comm, neg_eq_zero] at hpr
  exact hpr

lemma exists_locZero_nhd_succ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {A W₀ : Set Y} (hA : IsClosed A) (hW₀ : IsOpen W₀) (hAW₀ : A ⊆ W₀) {p : ℕ}
    {φ : Cochain Y (p + 1)} (hφA : IsLocZeroOn A φ) (hφd : IsLocZeroOn W₀ (coboundary Y (p + 1) φ)) :
    ∃ (W : Set Y) (η : Cochain Y p), IsOpen W ∧ A ⊆ W ∧ W ⊆ W₀ ∧
      IsLocZeroOn A η ∧ IsLocZeroOn W (φ + coboundary Y p η) := by
  have hcov_pt : ∀ a : A, ∃ V : Set Y, IsOpen V ∧ a.1 ∈ V ∧ V ⊆ W₀ ∧
      (∀ f : Fin (p + 2) → Y, (∀ i, f i ∈ V ∩ A) → φ f = 0) ∧
      (∀ f : Fin (p + 3) → Y, (∀ i, f i ∈ V) → coboundary Y (p + 1) φ f = 0) := by
    intro a
    obtain ⟨U₁, hU₁o, haU₁, h1⟩ := hφA a.1 a.2
    obtain ⟨U₂, hU₂o, haU₂, hU₂W₀, h2⟩ := (isLocZeroOn_open_iff hW₀).mp hφd a.1 (hAW₀ a.2)
    refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨haU₁, haU₂⟩,
      Set.inter_subset_right.trans hU₂W₀,
      fun f hf => h1 f (fun i => ⟨(hf i).1.1, (hf i).2⟩),
      fun f hf => h2 f (fun i => (hf i).2)⟩
  choose V hVo haV hVW₀ hV1 hV2 using hcov_pt
  obtain ⟨W, r, hWo, hAW, hrA, hra, hret⟩ :=
    exists_cover_retraction hA V hVo (fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, haV ⟨a, ha⟩⟩)
  let η : Cochain Y p := prism (id : Y → Y) r p φ
  refine ⟨W ∩ W₀, η, hWo.inter hW₀, fun a ha => ⟨hAW ha, hAW₀ ha⟩, Set.inter_subset_right, ?_, ?_⟩
  · intro a ha
    obtain ⟨U, a₀, hUo, haU, _, hUmem⟩ := hret a (hAW ha)
    refine ⟨U, hUo, haU, fun f hf => ?_⟩
    apply prism_eq_zero_of_eq_zero_on (U := V a₀ ∩ A)
    · exact hV1 a₀
    · intro k
      have hk := hUmem (f k) (hf k).1
      exact ⟨⟨hk.1, (hf k).2⟩, ⟨hk.2, by rw [hra (f k) (hf k).2]; exact (hf k).2⟩⟩
  · rw [isLocZeroOn_open_iff (hWo.inter hW₀)]
    intro y hy
    obtain ⟨U, a, hUo, hyU, hUW, hUmem⟩ := hret y hy.1
    refine ⟨U ∩ W₀, hUo.inter hW₀, ⟨hyU, hy.2⟩, Set.inter_subset_inter_left W₀ hUW, fun f hf => ?_⟩
    have hpr := congrFun (prism_succ (id : Y → Y) r p φ) f
    simp only [Pi.add_apply, Pi.sub_apply, pullback, LinearMap.coe_mk, AddHom.coe_mk] at hpr
    have hpr0 : prism (id : Y → Y) r (p + 1) (coboundary Y (p + 1) φ) f = 0 := by
      apply prism_eq_zero_of_eq_zero_on (U := V a)
      · exact hV2 a
      · intro k; exact hUmem (f k) (hf k).1
    have hr0 : φ (r ∘ f) = 0 :=
      hV1 a (r ∘ f) fun k => ⟨(hUmem (f k) (hf k).1).2, hrA (f k) (hUW (hf k).1)⟩
    change coboundary Y p (prism (id : Y → Y) r p φ) f +
        prism (id : Y → Y) r (p + 1) (coboundary Y (p + 1) φ) f = φ (r ∘ f) - φ f at hpr
    change φ f + coboundary Y p (prism (id : Y → Y) r p φ) f = 0
    linarith

/-- Compact-neighborhood cutoff pushing a cochain locally zero on an open neighborhood `W ⊇ Z`
across a closed collapsing map `q : X → Y` with `q⁻¹({y₀}) = Z` and `BijOn q Zᶜ {y₀}ᶜ`. -/
lemma exists_pushforward_cochain {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z : Set X} (hZ : IsClosed Z) {y₀ : Y} {q : X → Y} (hq : Continuous q)
    (hq_pre : ∀ x, q x = y₀ ↔ x ∈ Z) (hq_bij : Set.BijOn q Zᶜ {y₀}ᶜ)
    {W : Set X} (hWo : IsOpen W) (hZW : Z ⊆ W) {p : ℕ}
    {φ : Cochain X p} (hφW : IsLocZeroOn W φ) :
    ∃ (ψ : Cochain Y p) (U : Set Y), IsOpen U ∧ y₀ ∈ U ∧
      IsLocZeroOn U ψ ∧ IsLocZeroOn Set.univ (pullback q p ψ - φ) := by
  -- Find an open neighborhood W₁ of Z with closure W₁ ⊆ W (by normality of compact Hausdorff X)
  obtain ⟨W₁, hW₁o, hZW₁, hclW₁⟩ :=
    normal_exists_closure_subset hZ hWo hZW
  let K : Set X := closure W₁
  have hK_closed : IsClosed K := isClosed_closure
  have hKW : K ⊆ W := hclW₁
  let L : Set Y := insert y₀ (q '' K)
  have hL_closed : IsClosed L := isClosed_singleton.union (hq.isClosedMap K hK_closed)
  let U₀ : Set Y := (q '' W₁ᶜ)ᶜ
  have hU₀o : IsOpen U₀ := (hq.isClosedMap W₁ᶜ hW₁o.isClosed_compl).isOpen_compl
  have hy₀U₀ : y₀ ∈ U₀ := by
    intro hmem
    obtain ⟨x, hx, hqx⟩ := hmem
    exact hx (hZW₁ ((hq_pre x).mp hqx))
  have hU₀L : U₀ ⊆ L := by
    intro y hyU₀
    by_cases hy0 : y = y₀
    · exact Or.inl hy0
    · obtain ⟨x, _, hqx⟩ := hq_bij.2.2 hy0
      have hxW₁ : x ∈ W₁ := by
        by_contra hxW₁c
        exact hyU₀ ⟨x, hxW₁c, hqx⟩
      exact Or.inr ⟨x, subset_closure hxW₁, hqx⟩
  classical
  let qInv : ∀ y : Y, y ≠ y₀ → X := fun y hy => Classical.choose (hq_bij.2.2 hy)
  have hqInv_mem : ∀ {y : Y} (hy : y ≠ y₀), qInv y hy ∈ Zᶜ ∧ q (qInv y hy) = y :=
    fun hy => Classical.choose_spec (hq_bij.2.2 hy)
  have hqInv_q : ∀ {x : X} (hxZ : x ∉ Z),
      qInv (q x) (fun h => hxZ ((hq_pre x).mp h)) = x := by
    intro x hxZ
    have hqx : q x ≠ y₀ := fun h => hxZ ((hq_pre x).mp h)
    have hspec := hqInv_mem hqx
    exact hq_bij.2.1 hspec.1 hxZ hspec.2
  let ψ : Cochain Y p := fun g =>
    if h : ∀ i, g i ∉ L then φ (fun i => qInv (g i) (fun h0 => h i (Or.inl h0))) else 0
  refine ⟨ψ, U₀, hU₀o, hy₀U₀, ?_, ?_⟩
  · rw [isLocZeroOn_open_iff hU₀o]
    intro y hyU₀
    refine ⟨U₀, hU₀o, hyU₀, Set.Subset.rfl, fun g hg => ?_⟩
    dsimp only [ψ]
    rw [dif_neg]
    intro hall
    exact hall 0 (hU₀L (hg 0))
  · intro x _
    by_cases hxK : x ∈ K
    · obtain ⟨V, hVo, hxV, _, hV0⟩ := (isLocZeroOn_open_iff hWo).mp hφW x (hKW hxK)
      refine ⟨V, hVo, hxV, fun f hf => ?_⟩
      simp only [Pi.sub_apply, pullback, LinearMap.coe_mk, AddHom.coe_mk, ψ]
      have hφ0 : φ f = 0 := hV0 f (fun i => (hf i).1)
      rw [hφ0, sub_zero]
      split_ifs with hnotL
      · have heq : (fun i => qInv ((q ∘ f) i) (fun h0 => hnotL i (Or.inl h0))) = f := by
          funext i
          have hnotZ : f i ∉ Z := fun hZ' => hnotL i (Or.inl ((hq_pre (f i)).mpr hZ'))
          exact hqInv_q hnotZ
        rw [heq]
        exact hφ0
      · rfl
    · refine ⟨Kᶜ, hK_closed.isOpen_compl, hxK, fun f hf => ?_⟩
      simp only [Pi.sub_apply, pullback, LinearMap.coe_mk, AddHom.coe_mk, ψ]
      have hnotL : ∀ i, (q ∘ f) i ∉ L := by
        intro i hmem
        rcases hmem with h0 | ⟨x', hx'K, hqx'⟩
        · exact (hf i).1 (subset_closure (hZW₁ ((hq_pre (f i)).mp h0)))
        · have hnotZ : f i ∉ Z := fun hZ' => (hf i).1 (subset_closure (hZW₁ hZ'))
          have hnotZ' : x' ∉ Z := fun hZ' =>
            hnotZ ((hq_pre (f i)).mp (hqx'.symm.trans ((hq_pre x').mpr hZ')))
          have heq : x' = f i := hq_bij.2.1 hnotZ' hnotZ hqx'
          exact (hf i).1 (heq ▸ hx'K)
      rw [dif_pos hnotL]
      have heq : (fun i => qInv ((q ∘ f) i) (fun h0 => hnotL i (Or.inl h0))) = f := by
        funext i
        have hnotZ : f i ∉ Z := fun hZ' => hnotL i (Or.inl ((hq_pre (f i)).mpr hZ'))
        exact hqInv_q hnotZ
      rw [heq, sub_self]

/-- Reflecting local vanishing across a collapsing map `q : X → Y` when `ψ` already vanishes
on an open neighborhood `U` of `y₀`. -/
lemma isLocZeroOn_of_pullback_collapsing {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z : Set X} {y₀ : Y} {q : X → Y} (hq : Continuous q)
    (hq_pre : ∀ x, q x = y₀ ↔ x ∈ Z) (hq_bij : Set.BijOn q Zᶜ {y₀}ᶜ)
    {U : Set Y} (hUo : IsOpen U) (hy₀U : y₀ ∈ U) {p : ℕ}
    {ψ : Cochain Y p} (hψU : IsLocZeroOn U ψ)
    (hqψ : IsLocZeroOn Set.univ (pullback q p ψ)) :
    IsLocZeroOn Set.univ ψ := by
  intro y _
  by_cases hy0 : y = y₀
  · subst hy0
    obtain ⟨U', hU'o, hyU', _, hU'0⟩ := (isLocZeroOn_open_iff hUo).mp hψU y hy₀U
    exact ⟨U', hU'o, hyU', fun g hg => hU'0 g (fun i => (hg i).1)⟩
  · obtain ⟨x, hxZc, hqx⟩ := hq_bij.2.2 hy0
    obtain ⟨V, hVo, hxV, hV0⟩ := hqψ x trivial
    have hZclosed : IsClosed Z := by
      have heq : Z = q ⁻¹' {y₀} := Set.ext fun z => (hq_pre z).symm
      rw [heq]
      exact isClosed_singleton.preimage hq
    let V' : Set X := V ∩ Zᶜ
    have hV'o : IsOpen V' := hVo.inter hZclosed.isOpen_compl
    have hxV' : x ∈ V' := ⟨hxV, hxZc⟩
    let W : Set Y := (q '' V'ᶜ)ᶜ ∩ {y₀}ᶜ
    have hWo : IsOpen W :=
      (hq.isClosedMap V'ᶜ hV'o.isClosed_compl).isOpen_compl.inter isClosed_singleton.isOpen_compl
    have hyW : y ∈ W := by
      refine ⟨?_, hy0⟩
      intro hmem
      obtain ⟨x', hx'c, hqx'⟩ := hmem
      have hx'Zc : x' ∉ Z := fun hZ' => hy0 (hqx'.symm.trans ((hq_pre x').mpr hZ'))
      have heq : x' = x := hq_bij.2.1 hx'Zc hxZc (hqx'.trans hqx.symm)
      exact hx'c (heq ▸ hxV')
    refine ⟨W, hWo, hyW, fun g hg => ?_⟩
    have hex : ∀ i, ∃ x' ∈ V', q x' = g i := by
      intro i
      obtain ⟨x', hx'Zc, hqx'⟩ := hq_bij.2.2 (hg i).1.2
      have hx'V' : x' ∈ V' := by
        by_contra hx'c
        exact (hg i).1.1 ⟨x', hx'c, hqx'⟩
      exact ⟨x', hx'V', hqx'⟩
    choose f hfV' hqf using hex
    have hgf : g = q ∘ f := funext fun i => (hqf i).symm
    rw [hgf]
    exact hV0 f (fun i => ⟨(hfV' i).1, trivial⟩)

/-- Relative excision isomorphism for collapsing a closed subset `Z` of compact Hausdorff `X`
to a point `y₀` of compact Hausdorff `Y` via a map `q : X → Y` bijective on `Zᶜ → {y₀}ᶜ`. -/
noncomputable def excisionH {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z : Set X} (hZ : IsClosed Z) {y₀ : Y} {q : X → Y} (hq : Continuous q)
    (hq_pre : ∀ x, q x = y₀ ↔ x ∈ Z) (hq_bij : Set.BijOn q Zᶜ {y₀}ᶜ) (p : ℕ) :
    RelH Y {y₀} p ≃ₗ[ℚ] RelH X Z p :=
  LinearEquiv.ofBijective
    (mapH Z {y₀} q hq (fun x hx => (hq_pre x).mpr hx) p)
    ⟨by
      -- Injectivity
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker] at ha
      induction a using Submodule.Quotient.induction_on with | _ ψ =>
      cases p with
      | zero =>
        obtain ⟨U, hUo, hy₀U, _, hψU⟩ :=
          exists_locZero_nhd_zero isClosed_singleton isOpen_univ (Set.subset_univ _) ψ.2.2 ψ.2.1
        have hqψ : IsLocZeroOn Set.univ (pullback q 0 ψ.1) :=
          (relH_eq_zero_iff_zero _).mp ha
        exact (relH_eq_zero_iff_zero _).mpr
          (isLocZeroOn_of_pullback_collapsing hq hq_pre hq_bij hUo (hy₀U rfl) hψU hqψ)
      | succ p =>
        obtain ⟨U, η_Y, hUo, hy₀U, _, hηY_0, hψ'U⟩ :=
          exists_locZero_nhd_succ isClosed_singleton isOpen_univ (Set.subset_univ _) ψ.2.2 ψ.2.1
        let ψ' : Cochain Y (p + 1) := ψ.1 + coboundary Y p η_Y
        have hqψ'_eq : Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1))
            ⟨pullback q (p + 1) ψ',
              by
                dsimp [ψ']
                rw [← pullback_coboundary, map_add, coboundary_comp, add_zero]
                exact isLocZeroOn_pullback hq (Set.mapsTo_univ _ _) ψ.2.1,
              by
                dsimp [ψ']; rw [map_add, pullback_coboundary]
                exact isLocZeroOn_add (isLocZeroOn_pullback hq (fun x hx => (hq_pre x).mpr hx) ψ.2.2)
                  (isLocZeroOn_coboundary (isLocZeroOn_pullback hq (fun x hx => (hq_pre x).mpr hx) hηY_0))⟩ = 0 := by
          have h1 : Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1))
              ⟨pullback q (p + 1) ψ',
                by
                  dsimp [ψ']
                  rw [← pullback_coboundary, map_add, coboundary_comp, add_zero]
                  exact isLocZeroOn_pullback hq (Set.mapsTo_univ _ _) ψ.2.1,
                by
                  dsimp [ψ']; rw [map_add, pullback_coboundary]
                  exact isLocZeroOn_add (isLocZeroOn_pullback hq (fun x hx => (hq_pre x).mpr hx) ψ.2.2)
                    (isLocZeroOn_coboundary (isLocZeroOn_pullback hq (fun x hx => (hq_pre x).mpr hx) hηY_0))⟩ =
              mapH Z {y₀} q hq (fun x hx => (hq_pre x).mpr hx) (p + 1) (Submodule.Quotient.mk ψ) := by
            change Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1)) _ =
              Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1)) _
            rw [Submodule.Quotient.eq]
            refine ⟨pullback q p η_Y,
              isLocZeroOn_pullback hq (fun x hx => (hq_pre x).mpr hx) hηY_0, ?_⟩
            have heq : pullback q (p + 1) ψ' - pullback q (p + 1) ψ.1 -
                coboundary X p (pullback q p η_Y) = 0 := by
              dsimp [ψ']; rw [map_add, pullback_coboundary]; abel
            show IsLocZeroOn Set.univ
              (pullback q (p + 1) ψ' - pullback q (p + 1) ψ.1 -
                coboundary X p (pullback q p η_Y))
            rw [heq]
            exact isLocZeroOn_zero Set.univ (p + 1)
          rw [h1]
          exact ha
        obtain ⟨α, hαZ, hα⟩ := (relH_eq_zero_iff_succ _).mp hqψ'_eq
        let W₀ : Set X := q ⁻¹' U
        have hW₀o : IsOpen W₀ := hUo.preimage hq
        have hZW₀ : Z ⊆ W₀ := fun x hx => by show q x ∈ U; rw [(hq_pre x).mpr hx]; exact hy₀U rfl
        have hdα_W₀ : IsLocZeroOn W₀ (coboundary X p α) := by
          have heq : coboundary X p α =
              pullback q (p + 1) ψ' - (pullback q (p + 1) ψ' - coboundary X p α) := by abel
          rw [heq]
          exact isLocZeroOn_sub
            (isLocZeroOn_pullback hq (fun x hx => hx) hψ'U)
            (isLocZeroOn_mono (Set.subset_univ _) hα)
        have hex_α' : ∃ (W : Set X) (α' : Cochain X p), IsOpen W ∧ Z ⊆ W ∧
            IsLocZeroOn W α' ∧ coboundary X p α' = coboundary X p α := by
          cases p with
          | zero =>
            obtain ⟨W, hWo, hZW, _, hαW⟩ := exists_locZero_nhd_zero hZ hW₀o hZW₀ hαZ hdα_W₀
            exact ⟨W, α, hWo, hZW, hαW, rfl⟩
          | succ p' =>
            obtain ⟨W, β, hWo, hZW, _, _, hα'W⟩ := exists_locZero_nhd_succ hZ hW₀o hZW₀ hαZ hdα_W₀
            exact ⟨W, α + coboundary X p' β, hWo, hZW, hα'W,
              by rw [map_add, coboundary_comp, add_zero]⟩
        obtain ⟨W, α', hWo, hZW, hα'W, hdα'_eq⟩ := hex_α'
        obtain ⟨γ, U₁, hU₁o, hy₀U₁, hγU₁, hqγ⟩ :=
          exists_pushforward_cochain hZ hq hq_pre hq_bij hWo hZW hα'W
        rw [relH_eq_zero_iff_succ]
        refine ⟨γ - η_Y, isLocZeroOn_sub (isLocZeroOn_mono (Set.singleton_subset_iff.mpr hy₀U₁) hγU₁) hηY_0, ?_⟩
        have hdiff_eq : ψ.1 - coboundary Y p (γ - η_Y) = ψ' - coboundary Y p γ := by
          dsimp [ψ']; rw [map_sub]; abel
        rw [hdiff_eq]
        apply isLocZeroOn_of_pullback_collapsing hq hq_pre hq_bij (hUo.inter hU₁o) ⟨hy₀U rfl, hy₀U₁⟩
        · exact isLocZeroOn_sub
            (isLocZeroOn_mono Set.inter_subset_left hψ'U)
            (isLocZeroOn_coboundary (isLocZeroOn_mono Set.inter_subset_right hγU₁))
        · have heq : pullback q (p + 1) (ψ' - coboundary Y p γ) =
              (pullback q (p + 1) ψ' - coboundary X p α) -
                coboundary X p (pullback q p γ - α') := by
            rw [map_sub, map_sub, pullback_coboundary, hdα'_eq]; abel
          rw [heq]
          exact isLocZeroOn_sub hα (isLocZeroOn_coboundary hqγ),
     by
      -- Surjectivity
      intro b
      induction b using Submodule.Quotient.induction_on with | _ φ =>
      cases p with
      | zero =>
        obtain ⟨W, hWo, hZW, _, hφW⟩ :=
          exists_locZero_nhd_zero hZ isOpen_univ (Set.subset_univ _) φ.2.2 φ.2.1
        obtain ⟨ψ, U, hUo, hy₀U, hψU, hqψ⟩ :=
          exists_pushforward_cochain hZ hq hq_pre hq_bij hWo hZW hφW
        have hψd : IsLocZeroOn Set.univ (coboundary Y 0 ψ) := by
          apply isLocZeroOn_of_pullback_collapsing hq hq_pre hq_bij hUo hy₀U
            (isLocZeroOn_coboundary hψU)
          rw [pullback_coboundary]
          have heq : coboundary X 0 (pullback q 0 ψ) =
              coboundary X 0 (pullback q 0 ψ - φ.1) + coboundary X 0 φ.1 := by
            rw [map_sub]; abel
          rw [heq]
          exact isLocZeroOn_add (isLocZeroOn_coboundary hqψ) φ.2.1
        refine ⟨Submodule.Quotient.mk ⟨ψ, hψd,
          isLocZeroOn_mono (Set.singleton_subset_iff.mpr hy₀U) hψU⟩, ?_⟩
        change Submodule.Quotient.mk (p := RelCoboundary X Z 0) _ = Submodule.Quotient.mk φ
        rw [Submodule.Quotient.eq]
        exact hqψ
      | succ p =>
        obtain ⟨W, η, hWo, hZW, _, hηZ, hφ'W⟩ :=
          exists_locZero_nhd_succ hZ isOpen_univ (Set.subset_univ _) φ.2.2 φ.2.1
        let φ' : Cochain X (p + 1) := φ.1 + coboundary X p η
        obtain ⟨ψ, U, hUo, hy₀U, hψU, hqψ⟩ :=
          exists_pushforward_cochain hZ hq hq_pre hq_bij hWo hZW hφ'W
        have hψd : IsLocZeroOn Set.univ (coboundary Y (p + 1) ψ) := by
          apply isLocZeroOn_of_pullback_collapsing hq hq_pre hq_bij hUo hy₀U
            (isLocZeroOn_coboundary hψU)
          rw [pullback_coboundary]
          have heq : coboundary X (p + 1) (pullback q (p + 1) ψ) =
              coboundary X (p + 1) (pullback q (p + 1) ψ - φ') + coboundary X (p + 1) φ.1 := by
            dsimp [φ']; rw [map_sub, map_add, coboundary_comp, add_zero]; abel
          rw [heq]
          exact isLocZeroOn_add (isLocZeroOn_coboundary hqψ) φ.2.1
        refine ⟨Submodule.Quotient.mk ⟨ψ, hψd,
          isLocZeroOn_mono (Set.singleton_subset_iff.mpr hy₀U) hψU⟩, ?_⟩
        change Submodule.Quotient.mk (p := RelCoboundary X Z (p + 1)) _ = Submodule.Quotient.mk φ
        rw [Submodule.Quotient.eq]
        refine ⟨η, hηZ, ?_⟩
        have heq : pullback q (p + 1) ψ - φ.1 - coboundary X p η =
            pullback q (p + 1) ψ - φ' := by
          dsimp [φ']; abel
        show IsLocZeroOn Set.univ (pullback q (p + 1) ψ - φ.1 - coboundary X p η)
        rw [heq]
        exact hqψ⟩

end MO328145


-- ===== MO328145/Spheres.lean =====

namespace MO328145

open Topology Filter

/-- Unit `m`-sphere in `ℝ^{m+1}` via Euclidean sum of squares. -/
abbrev Sphere (m : ℕ) : Type :=
  {x : Fin (m + 1) → ℝ // ∑ i : Fin (m + 1), (x i) ^ 2 = 1}

lemma isClosed_sphere (m : ℕ) :
    IsClosed {x : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), (x i) ^ 2 = 1} := by
  have hc : Continuous (fun x : Fin (m + 1) → ℝ => ∑ i : Fin (m + 1), (x i) ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  exact isClosed_singleton.preimage hc

instance (m : ℕ) : CompactSpace (Sphere m) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hsub : {x : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), (x i) ^ 2 = 1} ⊆
      Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    have hsq : (x i) ^ 2 ≤ 1 := by
      have hle : (x i) ^ 2 ≤ ∑ j : Fin (m + 1), (x j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith [show ∑ j : Fin (m + 1), (x j) ^ 2 = 1 from hx]
    have habs : |x i| ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    exact abs_le.mp habs
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_sphere m) hsub

/-- North pole `(1, 0, ..., 0)` of `Sphere m`. -/
def northPole (m : ℕ) : Sphere m :=
  ⟨fun i => if i = 0 then 1 else 0, by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))⟩

/-- South pole `(-1)` of `Sphere 0`. -/
def southPole0 : Sphere 0 :=
  ⟨fun _ => -1, by simp⟩

lemma southPole0_ne_northPole0 : southPole0 ≠ northPole 0 := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  simp [southPole0, northPole] at h0
  norm_num at h0

lemma sphere0_eq_or (x : Sphere 0) : x = northPole 0 ∨ x = southPole0 := by
  have hx : (x.1 0) ^ 2 = 1 := by simpa using x.2
  rcases sq_eq_one_iff.mp hx with h1 | h2
  · left; apply Subtype.ext; funext i; fin_cases i; simp [northPole, h1]
  · right; apply Subtype.ext; funext i; fin_cases i; simp [southPole0, h2]

/-- Closed unit `m`-ball in `ℝ^m`. -/
abbrev Ball (m : ℕ) : Type :=
  {x : Fin m → ℝ // ∑ i : Fin m, (x i) ^ 2 ≤ 1}

lemma isClosed_ball (m : ℕ) :
    IsClosed {x : Fin m → ℝ | ∑ i : Fin m, (x i) ^ 2 ≤ 1} := by
  have hc : Continuous (fun x : Fin m → ℝ => ∑ i : Fin m, (x i) ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  exact isClosed_le hc continuous_const

instance (m : ℕ) : CompactSpace (Ball m) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hsub : {x : Fin m → ℝ | ∑ i : Fin m, (x i) ^ 2 ≤ 1} ⊆
      Set.pi Set.univ (fun _ : Fin m => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    have hsq : (x i) ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)) hx
    have habs : |x i| ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    exact abs_le.mp habs
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_ball m) hsub

/-- Boundary sphere of `Ball m`. -/
def BallBdry (m : ℕ) : Set (Ball m) :=
  {x | ∑ i : Fin m, (x.1 i) ^ 2 = 1}

lemma isClosed_ballBdry (m : ℕ) : IsClosed (BallBdry m) := by
  have hc : Continuous (fun x : Ball m => ∑ i : Fin m, (x.1 i) ^ 2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2
  exact isClosed_singleton.preimage hc

/-- Origin in `Ball m`. -/
def ballZero (m : ℕ) : Ball m :=
  ⟨0, by simp⟩

/-- Straight-line contraction of `Ball m` to the origin. -/
def ballContract (m : ℕ) (p : unitInterval × Ball m) : Ball m :=
  ⟨fun i => (1 - p.1.1) * p.2.1 i, by
    have ht1 : 0 ≤ 1 - p.1.1 := by linarith [p.1.2.2]
    have ht2 : 1 - p.1.1 ≤ 1 := by linarith [p.1.2.1]
    have hsq : (1 - p.1.1) ^ 2 ≤ 1 := by nlinarith
    have hsum : ∑ i : Fin m, ((1 - p.1.1) * p.2.1 i) ^ 2 =
        (1 - p.1.1) ^ 2 * ∑ i : Fin m, (p.2.1 i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hsum]
    have hnn : 0 ≤ ∑ i : Fin m, (p.2.1 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [p.2.2]⟩

lemma continuous_ballContract (m : ℕ) : Continuous (ballContract m) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- Homeomorphism between `BallBdry (m + 1)` and `Sphere m`. -/
def ballBdryEquivSphere (m : ℕ) : BallBdry (m + 1) ≃ₜ Sphere m where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, le_of_eq y.2⟩, y.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Collapsing map `Ball (m + 1) → Sphere (m + 1)` sending `BallBdry (m + 1)` to `northPole (m + 1)`
and bijecting the open ball onto `Sphere (m + 1) \ {northPole (m + 1)}`. -/
noncomputable def ballToSphere (m : ℕ) (x : Ball (m + 1)) : Sphere (m + 1) :=
  ⟨Fin.cons (2 * (∑ i : Fin (m + 1), (x.1 i) ^ 2) - 1)
    (fun i => 2 * Real.sqrt (1 - ∑ j : Fin (m + 1), (x.1 j) ^ 2) * x.1 i), by
    set r2 : ℝ := ∑ i : Fin (m + 1), (x.1 i) ^ 2
    have hr2_le : r2 ≤ 1 := x.2
    have h1 : 0 ≤ 1 - r2 := by linarith
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : ∑ i : Fin (m + 1), (2 * Real.sqrt (1 - r2) * x.1 i) ^ 2 =
        4 * (1 - r2) * r2 := by
      have hterm : ∀ i : Fin (m + 1),
          (2 * Real.sqrt (1 - r2) * x.1 i) ^ 2 = 4 * (1 - r2) * (x.1 i) ^ 2 := by
        intro i
        calc (2 * Real.sqrt (1 - r2) * x.1 i) ^ 2
            = 4 * (Real.sqrt (1 - r2)) ^ 2 * (x.1 i) ^ 2 := by ring
          _ = 4 * (1 - r2) * (x.1 i) ^ 2 := by rw [Real.sq_sqrt h1]
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
    rw [htail]
    ring⟩

lemma continuous_ballToSphere (m : ℕ) : Continuous (ballToSphere m) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  refine Fin.cases ?_ ?_ k
  · simp only [Fin.cons_zero]
    have hr : Continuous (fun x : Ball (m + 1) => ∑ i : Fin (m + 1), (x.1 i) ^ 2) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2
    exact (continuous_const.mul hr).sub continuous_const
  · intro i
    simp only [Fin.cons_succ]
    have hr : Continuous (fun x : Ball (m + 1) => ∑ j : Fin (m + 1), (x.1 j) ^ 2) :=
      continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).pow 2
    exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub hr))).mul
      ((continuous_apply i).comp continuous_subtype_val)

lemma ballToSphere_eq_northPole_iff (m : ℕ) (x : Ball (m + 1)) :
    ballToSphere m x = northPole (m + 1) ↔ x ∈ BallBdry (m + 1) := by
  constructor
  · intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp only [ballToSphere, northPole, Fin.cons_zero, ↓reduceIte] at h0
    change ∑ i : Fin (m + 1), (x.1 i) ^ 2 = 1
    linarith
  · intro hx
    have hr : ∑ i : Fin (m + 1), (x.1 i) ^ 2 = 1 := hx
    apply Subtype.ext
    funext k
    refine Fin.cases ?_ ?_ k
    · simp only [ballToSphere, northPole, Fin.cons_zero, ↓reduceIte, hr]; norm_num
    · intro i
      simp only [ballToSphere, northPole, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte, hr,
        sub_self, Real.sqrt_zero, mul_zero, zero_mul]

lemma ballToSphere_bijOn (m : ℕ) :
    Set.BijOn (ballToSphere m) (BallBdry (m + 1))ᶜ {northPole (m + 1)}ᶜ := by
  refine ⟨fun x hx h0 => hx ((ballToSphere_eq_northPole_iff m x).mp h0), ?_, ?_⟩
  · intro x hx y hy hxy
    have hxlt : ∑ i : Fin (m + 1), (x.1 i) ^ 2 < 1 := lt_of_le_of_ne x.2 hx
    have h0 := congrFun (congrArg Subtype.val hxy) 0
    simp only [ballToSphere, Fin.cons_zero] at h0
    have hreq : ∑ i : Fin (m + 1), (x.1 i) ^ 2 = ∑ i : Fin (m + 1), (y.1 i) ^ 2 := by linarith
    have hpos : 0 < 2 * Real.sqrt (1 - ∑ i : Fin (m + 1), (x.1 i) ^ 2) := by
      have : 0 < 1 - ∑ i : Fin (m + 1), (x.1 i) ^ 2 := by linarith
      positivity
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val hxy) i.succ
    simp only [ballToSphere, Fin.cons_succ, hreq] at hi
    exact mul_left_cancel₀ (ne_of_gt (by rwa [← hreq])) hi
  · intro y hy
    have hy0_lt : y.1 0 < 1 := by
      have hsq : (y.1 0) ^ 2 ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun i : Fin (m + 2) => (y.1 i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
        linarith [y.2]
      have hle1 : y.1 0 ≤ 1 := by nlinarith
      refine lt_of_le_of_ne hle1 ?_
      intro heq
      apply hy
      apply Subtype.ext
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [northPole, heq]
      · intro i
        have hsum := y.2
        rw [Fin.sum_univ_succ, heq, one_pow] at hsum
        have htail0 : ∑ j : Fin (m + 1), (y.1 j.succ) ^ 2 = 0 := by linarith
        have hj0 : (y.1 i.succ) ^ 2 = 0 := by
          have hle := Finset.single_le_sum (f := fun j : Fin (m + 1) => (y.1 j.succ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          nlinarith [sq_nonneg (y.1 i.succ)]
        have hyi : y.1 i.succ = 0 := sq_eq_zero_iff.mp hj0
        simp [northPole, Fin.succ_ne_zero, hyi]
    have h1m : 0 < 1 - y.1 0 := by linarith
    set c : ℝ := Real.sqrt (2 * (1 - y.1 0))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = 2 * (1 - y.1 0) := Real.sq_sqrt (by positivity)
    have htail_y : ∑ i : Fin (m + 1), (y.1 i.succ) ^ 2 = 1 - (y.1 0) ^ 2 := by
      have hsum := y.2
      rw [Fin.sum_univ_succ] at hsum
      linarith
    have hsum_x : ∑ i : Fin (m + 1), (y.1 i.succ / c) ^ 2 = (1 + y.1 0) / 2 := by
      have h1 : ∑ i : Fin (m + 1), (y.1 i.succ / c) ^ 2 =
          (∑ i : Fin (m + 1), (y.1 i.succ) ^ 2) / c ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [h1, htail_y, hc_sq]
      have hne : 1 - y.1 0 ≠ 0 := ne_of_gt h1m
      field_simp [hne]
      ring
    have hx_lt : (1 + y.1 0) / 2 < 1 := by linarith
    let x : Ball (m + 1) := ⟨fun i => y.1 i.succ / c, le_of_lt (by rwa [hsum_x])⟩
    refine ⟨x, ?_, ?_⟩
    · intro hbdry
      change ∑ i : Fin (m + 1), (y.1 i.succ / c) ^ 2 = 1 at hbdry
      linarith
    · apply Subtype.ext
      funext k
      refine Fin.cases ?_ ?_ k
      · simp only [ballToSphere, Fin.cons_zero, x, hsum_x]; ring
      · intro i
        simp only [ballToSphere, Fin.cons_succ, x, hsum_x]
        have hsqrt : 2 * Real.sqrt (1 - (1 + y.1 0) / 2) = c := by
          have h1 : 1 - (1 + y.1 0) / 2 = (1 - y.1 0) / 2 := by ring
          rw [h1]
          have hsq : (2 * Real.sqrt ((1 - y.1 0) / 2)) ^ 2 = c ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), hc_sq]; ring
          have hnn1 : 0 ≤ 2 * Real.sqrt ((1 - y.1 0) / 2) := by positivity
          have hnn2 : 0 ≤ c := le_of_lt hc_pos
          nlinarith
        rw [hsqrt, mul_div_cancel₀ _ (ne_of_gt hc_pos)]

/-- Exact linear-algebra rank helper: if `0 → A → B → C → 0` is exact with `A, C` finite-dimensional
over `ℚ`, then `B` is finite-dimensional and `finrank B = finrank A + finrank C`. -/
lemma ses_finrank {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ C] :
    FiniteDimensional ℚ B ∧
      Module.finrank ℚ B = Module.finrank ℚ A + Module.finrank ℚ C := by
  have hker_eq : (LinearMap.ker g) ≃ₗ[ℚ] A :=
    (LinearEquiv.ofEq _ _ hex.symm).trans (LinearEquiv.ofInjective f hf).symm
  have : FiniteDimensional ℚ (LinearMap.ker g) := hker_eq.symm.finiteDimensional
  have hquot_eq : (B ⧸ LinearMap.ker g) ≃ₗ[ℚ] C :=
    (g.quotKerEquivRange).trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg))
  have : FiniteDimensional ℚ (B ⧸ LinearMap.ker g) := hquot_eq.symm.finiteDimensional
  have : FiniteDimensional ℚ B :=
    Module.Finite.of_submodule_quotient (LinearMap.ker g)
  refine ⟨inferInstance, ?_⟩
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
  rw [hquot_eq.finrank_eq, hker_eq.finrank_eq, add_comm] at hrn
  exact hrn.symm

lemma inclH_zero_injective {X : Type} [TopologicalSpace X] (Z : Set X) :
    Function.Injective (inclH Z 0) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  rw [LinearMap.mem_ker] at ha
  induction a using Submodule.Quotient.induction_on with | _ φ =>
  have ha' : (Submodule.Quotient.mk ⟨φ.1, φ.2.1, isLocZeroOn_empty _⟩ : AbsH X 0) = 0 := ha
  exact (relH_eq_zero_iff_zero φ).mpr ((relH_eq_zero_iff_zero ⟨φ.1, φ.2.1, isLocZeroOn_empty _⟩).mp ha')

/-- Reduced cohomology of `Sphere m`: `ℚ` in degree `m` and `0` in all other degrees. -/
theorem relH_sphere (m : ℕ) :
    Nonempty (RelH (Sphere m) {northPole m} m ≃ₗ[ℚ] ℚ) ∧
      ∀ p : ℕ, p ≠ m → Subsingleton (RelH (Sphere m) {northPole m} p) := by
  induction m with
  | zero =>
    let q : PUnit → Sphere 0 := fun _ => southPole0
    have hq_pre : ∀ x : PUnit, q x = northPole 0 ↔ x ∈ (∅ : Set PUnit) := fun _ =>
      ⟨fun h => False.elim (southPole0_ne_northPole0 h), fun h => False.elim h⟩
    have hq_bij : Set.BijOn q (∅ : Set PUnit)ᶜ {northPole 0}ᶜ := by
      refine ⟨fun _ _ h => southPole0_ne_northPole0 h, fun _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
      intro y hy
      rcases sphere0_eq_or y with rfl | rfl
      · exact False.elim (hy rfl)
      · exact ⟨(PUnit.unit : PUnit.{1}), Set.notMem_empty (PUnit.unit : PUnit.{1}), rfl⟩
    refine ⟨⟨(excisionH isClosed_empty continuous_const hq_pre hq_bij 0).trans absH_punit_zero⟩, ?_⟩
    intro p hp
    cases p with
    | zero => exact False.elim (hp rfl)
    | succ k =>
      have e := excisionH isClosed_empty continuous_const hq_pre hq_bij (k + 1)
      have := absH_punit_succ k
      exact e.toEquiv.subsingleton
  | succ m ih =>
    have hexc : ∀ p, RelH (Sphere (m + 1)) {northPole (m + 1)} p ≃ₗ[ℚ]
        RelH (Ball (m + 1)) (BallBdry (m + 1)) p := fun p =>
      excisionH (isClosed_ballBdry (m + 1)) (continuous_ballToSphere m)
        (ballToSphere_eq_northPole_iff m) (ballToSphere_bijOn m) p
    let hB0 : AbsH (Ball (m + 1)) 0 ≃ₗ[ℚ] ℚ :=
      contractible_absH_zero (ballZero (m + 1)) (ballContract (m + 1))
        (continuous_ballContract (m + 1))
        (fun x => by apply Subtype.ext; funext i; simp [ballContract])
        (fun x => by apply Subtype.ext; funext i; simp [ballContract, ballZero])
    have hBsucc : ∀ k, Subsingleton (AbsH (Ball (m + 1)) (k + 1)) := fun k =>
      contractible_absH_succ (ballZero (m + 1)) (ballContract (m + 1))
        (continuous_ballContract (m + 1))
        (fun x => by apply Subtype.ext; funext i; simp [ballContract])
        (fun x => by apply Subtype.ext; funext i; simp [ballContract, ballZero]) k
    let hbdry_equiv : ∀ p, AbsH (BallBdry (m + 1)) p ≃ₗ[ℚ] AbsH (Sphere m) p := fun p =>
      (absH_equiv_of_homeomorph (ballBdryEquivSphere m) p).symm
    have hnp_sub : ∀ k, Subsingleton (AbsH ({northPole m} : Set (Sphere m)) (k + 1)) := by
      intro k
      let e : ({northPole m} : Set (Sphere m)) ≃ₜ PUnit :=
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => ⟨northPole m, rfl⟩
          left_inv := fun x => Subtype.ext x.2.symm
          right_inv := fun _ => rfl
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const }
      have := absH_punit_succ k
      exact (absH_equiv_of_homeomorph e (k + 1)).symm.toEquiv.subsingleton
    -- Evaluation at the north pole of Sphere m (viewed in BallBdry (m + 1))
    let ptB : BallBdry (m + 1) := (ballBdryEquivSphere m).symm (northPole m)
    have hrestr_inj : Function.Injective (restrH (BallBdry (m + 1)) 0) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker] at ha
      let evB : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] AbsH PUnit 0 :=
        mapAbsH (fun _ : PUnit => ptB.1) continuous_const 0
      let evS : AbsH (BallBdry (m + 1)) 0 →ₗ[ℚ] AbsH PUnit 0 :=
        mapAbsH (fun _ : PUnit => ptB) continuous_const 0
      have hcomp : evS.comp (restrH (BallBdry (m + 1)) 0) = evB := by
        dsimp [evS, evB, restrH]
        rw [mapH_comp]
        exact mapH_congr ∅ ∅ _ _ _ _ (fun _ => rfl) 0
      have hev0 : evB a = 0 := by
        rw [← hcomp, LinearMap.comp_apply, ha, map_zero]
      -- evB is injective since Ball (m+1) is contractible to ptB.1 (or to ballZero, so all constant maps agree)
      have hev_eq : evB = mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0 := by
        let Hpt : unitInterval × PUnit → Ball (m + 1) := fun p => ballContract (m + 1) (p.1, ptB.1)
        have hHpt : Continuous Hpt :=
          (continuous_ballContract (m + 1)).comp (continuous_fst.prodMk continuous_const)
        have hhom := homotopy_absH_eq Hpt hHpt 0
        have h0 : mapAbsH (fun x : PUnit => Hpt (0, x)) (hHpt.comp (continuous_const.prodMk continuous_id)) 0 = evB :=
          mapH_congr ∅ ∅ _ _ _ _ (fun _ => by apply Subtype.ext; funext i; simp [Hpt, ballContract]) 0
        have h1 : mapAbsH (fun x : PUnit => Hpt (1, x)) (hHpt.comp (continuous_const.prodMk continuous_id)) 0 =
            mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0 :=
          mapH_congr ∅ ∅ _ _ _ _ (fun _ => by apply Subtype.ext; funext i; simp [Hpt, ballContract, ballZero]) 0
        exact h0.symm.trans (hhom.trans h1)
      -- Wait: mapAbsH (fun _ => ballZero) 0 is literally the forward map of hB0 (up to absH_punit_zero)!
      have hB0_eq : (hB0 : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] ℚ) =
          (absH_punit_zero : AbsH PUnit 0 →ₗ[ℚ] ℚ).comp
            (mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0) := rfl
      have hqa : hB0 a = 0 := by
        change (hB0 : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] ℚ) a = 0
        rw [hB0_eq, LinearMap.comp_apply, ← hev_eq, hev0, map_zero]
      exact hB0.injective (by rw [hqa, map_zero])
    have hdeg0_sub : Subsingleton (RelH (Ball (m + 1)) (BallBdry (m + 1)) 0) := by
      refine ⟨fun x y => ?_⟩
      apply inclH_zero_injective (BallBdry (m + 1))
      have hx : inclH (BallBdry (m + 1)) 0 x ∈ LinearMap.ker (restrH (BallBdry (m + 1)) 0) := by
        rw [← exact_incl_restr]; exact ⟨x, rfl⟩
      have hy : inclH (BallBdry (m + 1)) 0 y ∈ LinearMap.ker (restrH (BallBdry (m + 1)) 0) := by
        rw [← exact_incl_restr]; exact ⟨y, rfl⟩
      rw [LinearMap.mem_ker] at hx hy
      exact hrestr_inj (hx.trans hy.symm)
    -- Step isomorphism: RelH (Sphere m) {northPole m} k ≃ₗ[ℚ] RelH (Ball (m + 1)) (BallBdry (m + 1)) (k + 1)
    have hstep_iso : ∀ k : ℕ,
        Nonempty (RelH (Sphere m) {northPole m} k ≃ₗ[ℚ] RelH (Ball (m + 1)) (BallBdry (m + 1)) (k + 1)) := by
      intro k
      cases k with
      | zero =>
        -- Composite: RelH (Sphere m) {np} 0 --inclH--> AbsH (Sphere m) 0 --≃--> AbsH (BallBdry) 0 --deltaH--> RelH (Ball, BallBdry) 1
        let f : RelH (Sphere m) {northPole m} 0 →ₗ[ℚ] RelH (Ball (m + 1)) (BallBdry (m + 1)) 1 :=
          (deltaH (BallBdry (m + 1)) 0).comp
            (((hbdry_equiv 0).symm : AbsH (Sphere m) 0 →ₗ[ℚ] AbsH (BallBdry (m + 1)) 0).comp
              (inclH {northPole m} 0))
        refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
        · -- Injective
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro a ha
          rw [LinearMap.mem_ker] at ha
          have hmem : (hbdry_equiv 0).symm (inclH {northPole m} 0 a) ∈
              LinearMap.ker (deltaH (BallBdry (m + 1)) 0) := ha
          rw [← exact_restr_delta] at hmem
          obtain ⟨b, hb⟩ := hmem
          -- Evaluate at northPole m (ptB): inclH a vanishes at northPole m, hence b = 0!
          let evS : AbsH (Sphere m) 0 →ₗ[ℚ] AbsH ({northPole m} : Set (Sphere m)) 0 :=
            restrH {northPole m} 0
          have hev_a : evS (inclH {northPole m} 0 a) = 0 := by
            have : inclH {northPole m} 0 a ∈ LinearMap.ker (restrH {northPole m} 0) := by
              rw [← exact_incl_restr]; exact ⟨a, rfl⟩
            exact this
          -- On the other hand, inclH a = hbdry_equiv 0 (restrH (BallBdry) 0 b)
          have hba : inclH {northPole m} 0 a = hbdry_equiv 0 (restrH (BallBdry (m + 1)) 0 b) := by
            rw [hb, LinearEquiv.apply_symm_apply]
          -- Evaluate at PUnit via northPole m -> ptB -> ptB.1
          let evB : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] AbsH PUnit 0 :=
            mapAbsH (fun _ : PUnit => ptB.1) continuous_const 0
          let evNP : AbsH ({northPole m} : Set (Sphere m)) 0 →ₗ[ℚ] AbsH PUnit 0 :=
            mapAbsH (fun _ : PUnit => (⟨northPole m, rfl⟩ : ({northPole m} : Set (Sphere m)))) continuous_const 0
          have hcomm : evNP.comp (evS.comp ((hbdry_equiv 0 : AbsH (BallBdry (m + 1)) 0 →ₗ[ℚ] AbsH (Sphere m) 0).comp
              (restrH (BallBdry (m + 1)) 0))) = evB := by
            change (mapAbsH _ continuous_const 0).comp
              ((mapAbsH _ continuous_subtype_val 0).comp
                ((mapAbsH _ (ballBdryEquivSphere m).symm.continuous 0).comp
                  (mapAbsH _ continuous_subtype_val 0))) = evB
            rw [mapAbsH_comp, mapAbsH_comp, mapAbsH_comp]
            exact mapH_congr ∅ ∅ _ _ _ _ (fun _ => rfl) 0
          have hevB0 : evB b = 0 := by
            have h1 := LinearMap.congr_fun hcomm b
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
            rw [← h1, ← hba, hev_a, map_zero]
          -- By contractibility of Ball (m+1), evB is injective (same proof as hrestr_inj):
          have hb0 : b = 0 := by
            have hev_eq : evB = mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0 := by
              let Hpt : unitInterval × PUnit → Ball (m + 1) := fun p => ballContract (m + 1) (p.1, ptB.1)
              have hHpt : Continuous Hpt :=
                (continuous_ballContract (m + 1)).comp (continuous_fst.prodMk continuous_const)
              have hhom := homotopy_absH_eq Hpt hHpt 0
              have h0 : mapAbsH (fun x : PUnit => Hpt (0, x)) (hHpt.comp (continuous_const.prodMk continuous_id)) 0 = evB :=
                mapH_congr ∅ ∅ _ _ _ _ (fun _ => by apply Subtype.ext; funext i; simp [Hpt, ballContract]) 0
              have h1 : mapAbsH (fun x : PUnit => Hpt (1, x)) (hHpt.comp (continuous_const.prodMk continuous_id)) 0 =
                  mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0 :=
                mapH_congr ∅ ∅ _ _ _ _ (fun _ => by apply Subtype.ext; funext i; simp [Hpt, ballContract, ballZero]) 0
              exact h0.symm.trans (hhom.trans h1)
            have hB0_eq : (hB0 : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] ℚ) =
                (absH_punit_zero : AbsH PUnit 0 →ₗ[ℚ] ℚ).comp
                  (mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0) := rfl
            have hqa : hB0 b = 0 := by
              change (hB0 : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] ℚ) b = 0
              rw [hB0_eq, LinearMap.comp_apply, ← hev_eq, hevB0, map_zero]
            exact hB0.injective (by rw [hqa, map_zero])
          rw [hb0, map_zero, map_zero] at hba
          exact inclH_zero_injective {northPole m} (by rw [hba, map_zero])
        · -- Surjective
          intro z
          have := hBsucc 0
          have hz_ker : z ∈ LinearMap.ker (inclH (BallBdry (m + 1)) 1) := by
            rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
          rw [← exact_delta_incl] at hz_ker
          obtain ⟨u, hu⟩ := hz_ker
          -- Subtract a constant class from Ball (m+1) so the restriction to {northPole m} vanishes!
          let evNP : AbsH ({northPole m} : Set (Sphere m)) 0 →ₗ[ℚ] ℚ :=
            (absH_punit_zero : AbsH PUnit 0 →ₗ[ℚ] ℚ).comp
              (mapAbsH (fun _ : PUnit => (⟨northPole m, rfl⟩ : ({northPole m} : Set (Sphere m)))) continuous_const 0)
          let c_val : ℚ := evNP (restrH {northPole m} 0 (hbdry_equiv 0 u))
          let b : AbsH (Ball (m + 1)) 0 := hB0.symm c_val
          let u' : AbsH (BallBdry (m + 1)) 0 := u - restrH (BallBdry (m + 1)) 0 b
          have hdu' : deltaH (BallBdry (m + 1)) 0 u' = z := by
            dsimp [u']
            rw [map_sub, hu]
            have hrb : restrH (BallBdry (m + 1)) 0 b ∈ LinearMap.ker (deltaH (BallBdry (m + 1)) 0) := by
              rw [← exact_restr_delta]; exact ⟨b, rfl⟩
            rw [LinearMap.mem_ker.mp hrb, sub_zero]
          have hker_u' : hbdry_equiv 0 u' ∈ LinearMap.ker (restrH {northPole m} 0) := by
            rw [LinearMap.mem_ker]
            -- evNP is injective since {northPole m} ≃ₜ PUnit
            let eNP : ({northPole m} : Set (Sphere m)) ≃ₜ PUnit :=
              { toFun := fun _ => PUnit.unit
                invFun := fun _ => ⟨northPole m, rfl⟩
                left_inv := fun x => Subtype.ext x.2.symm
                right_inv := fun _ => rfl
                continuous_toFun := continuous_const
                continuous_invFun := continuous_const }
            have hevNP_inj : Function.Injective evNP :=
              absH_punit_zero.injective.comp (absH_equiv_of_homeomorph eNP 0).symm.injective
            apply hevNP_inj
            rw [map_zero]
            dsimp [u']
            rw [map_sub, map_sub, map_sub]
            -- Compute evNP (restrH {np} (hbdry_equiv 0 (restrH BallBdry b))) = c_val
            have hb_val : evNP (restrH {northPole m} 0 (hbdry_equiv 0 (restrH (BallBdry (m + 1)) 0 b))) =
                c_val := by
              let evB : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] AbsH PUnit 0 :=
                mapAbsH (fun _ : PUnit => ptB.1) continuous_const 0
              have hcomm : (mapAbsH (fun _ : PUnit => (⟨northPole m, rfl⟩ : ({northPole m} : Set (Sphere m)))) continuous_const 0).comp
                  ((restrH {northPole m} 0).comp ((hbdry_equiv 0 : AbsH (BallBdry (m + 1)) 0 →ₗ[ℚ] AbsH (Sphere m) 0).comp
                    (restrH (BallBdry (m + 1)) 0))) = evB := by
                change (mapAbsH _ continuous_const 0).comp
                  ((mapAbsH _ continuous_subtype_val 0).comp
                    ((mapAbsH _ (ballBdryEquivSphere m).symm.continuous 0).comp
                      (mapAbsH _ continuous_subtype_val 0))) = evB
                rw [mapAbsH_comp, mapAbsH_comp, mapAbsH_comp]
                exact mapH_congr ∅ ∅ _ _ _ _ (fun _ => rfl) 0
              have hev_eq : evB = mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0 := by
                let Hpt : unitInterval × PUnit → Ball (m + 1) := fun p => ballContract (m + 1) (p.1, ptB.1)
                have hHpt : Continuous Hpt :=
                  (continuous_ballContract (m + 1)).comp (continuous_fst.prodMk continuous_const)
                have hhom := homotopy_absH_eq Hpt hHpt 0
                have h0 : mapAbsH (fun x : PUnit => Hpt (0, x)) (hHpt.comp (continuous_const.prodMk continuous_id)) 0 = evB :=
                  mapH_congr ∅ ∅ _ _ _ _ (fun _ => by apply Subtype.ext; funext i; simp [Hpt, ballContract]) 0
                have h1 : mapAbsH (fun x : PUnit => Hpt (1, x)) (hHpt.comp (continuous_const.prodMk continuous_id)) 0 =
                    mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0 :=
                  mapH_congr ∅ ∅ _ _ _ _ (fun _ => by apply Subtype.ext; funext i; simp [Hpt, ballContract, ballZero]) 0
                exact h0.symm.trans (hhom.trans h1)
              have hB0_eq : (hB0 : AbsH (Ball (m + 1)) 0 →ₗ[ℚ] ℚ) =
                  (absH_punit_zero : AbsH PUnit 0 →ₗ[ℚ] ℚ).comp
                    (mapAbsH (fun _ : PUnit => ballZero (m + 1)) continuous_const 0) := rfl
              calc evNP (restrH {northPole m} 0 (hbdry_equiv 0 (restrH (BallBdry (m + 1)) 0 b)))
                  = absH_punit_zero (evB b) := by
                    dsimp [evNP]; rw [← hcomm]; rfl
                _ = hB0 b := by
                    rw [hev_eq]; exact (LinearMap.congr_fun hB0_eq b).symm
                _ = c_val := hB0.apply_symm_apply c_val
            rw [hb_val, sub_self]
          rw [← exact_incl_restr] at hker_u'
          obtain ⟨a, ha⟩ := hker_u'
          refine ⟨a, ?_⟩
          dsimp [f]
          rw [ha, LinearEquiv.symm_apply_apply, hdu']
      | succ k =>
        have := hBsucc k
        have := hBsucc (k + 1)
        have := hnp_sub k
        have := hnp_sub (k + 1)
        -- inclH : RelH (Sphere m) {np} (k+1) ≃ AbsH (Sphere m) (k+1)
        have hincl_bij : Function.Bijective (inclH ({northPole m} : Set (Sphere m)) (k + 1)) := by
          constructor
          · rw [← LinearMap.ker_eq_bot, ← exact_delta_incl, Submodule.eq_bot_iff]
            rintro _ ⟨y, rfl⟩
            cases k with
            | zero =>
              -- Constant map `Sphere m → {northPole m}` splits `restrH {northPole m} 0`,
              -- so `restrH {northPole m} 0` is surjective, hence `deltaH {northPole m} 0 = 0`.
              let ret : Sphere m → ({northPole m} : Set (Sphere m)) := fun _ => ⟨northPole m, rfl⟩
              have hsplit : (restrH ({northPole m} : Set (Sphere m)) 0).comp
                  (mapAbsH ret continuous_const 0) = LinearMap.id := by
                dsimp only [restrH, mapAbsH]
                rw [mapH_comp]
                exact (mapH_congr ∅ ∅ _ continuous_id _ (fun _ h => h)
                  (fun z => Subtype.ext z.2.symm) 0).trans (mapH_id ∅ 0)
              have hmem : y ∈ LinearMap.range (restrH ({northPole m} : Set (Sphere m)) 0) :=
                ⟨mapAbsH ret continuous_const 0 y, by
                  have := LinearMap.congr_fun hsplit y; simpa using this⟩
              rw [exact_restr_delta] at hmem
              exact hmem
            | succ k' =>
              have := hnp_sub k'
              rw [Subsingleton.elim y 0, map_zero]
          · intro y
            have hy : y ∈ LinearMap.ker (restrH ({northPole m} : Set (Sphere m)) (k + 1)) := by
              rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
            rw [← exact_incl_restr] at hy
            exact hy
        -- deltaH : AbsH (BallBdry (m+1)) (k+1) ≃ RelH (Ball (m+1), BallBdry (m+1)) (k+2)
        have hdelta_bij : Function.Bijective (deltaH (BallBdry (m + 1)) (k + 1)) := by
          constructor
          · rw [← LinearMap.ker_eq_bot, ← exact_restr_delta, Submodule.eq_bot_iff]
            rintro _ ⟨y, rfl⟩
            rw [Subsingleton.elim y 0, map_zero]
          · intro z
            have hz : z ∈ LinearMap.ker (inclH (BallBdry (m + 1)) (k + 2)) := by
              rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
            rw [← exact_delta_incl] at hz
            exact hz
        exact ⟨(LinearEquiv.ofBijective _ hincl_bij).trans
          ((hbdry_equiv (k + 1)).symm.trans (LinearEquiv.ofBijective _ hdelta_bij))⟩
    obtain ⟨e_ih⟩ := ih.1
    obtain ⟨e_step⟩ := hstep_iso m
    refine ⟨⟨(hexc (m + 1)).trans (e_step.symm.trans e_ih)⟩, ?_⟩
    intro p hp
    cases p with
    | zero => exact (hexc 0).toEquiv.subsingleton
    | succ k =>
      obtain ⟨e_k⟩ := hstep_iso k
      have := ih.2 k (by omega)
      exact ((hexc (k + 1)).trans e_k.symm).toEquiv.subsingleton

/-- Inverse stereographic projection `ℝ^m → Sphere m \ {northPole m}`. -/
noncomputable def stereoMap (m : ℕ) (v : Fin m → ℝ) : Sphere m :=
  ⟨Fin.cons (((∑ i : Fin m, (v i) ^ 2) - 1) / ((∑ i : Fin m, (v i) ^ 2) + 1))
    (fun i => (2 * v i) / ((∑ j : Fin m, (v j) ^ 2) + 1)), by
    set s : ℝ := ∑ i : Fin m, (v i) ^ 2
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    have hpos : 0 < s + 1 := by linarith
    have hne : s + 1 ≠ 0 := ne_of_gt hpos
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : ∑ i : Fin m, (2 * v i / (s + 1)) ^ 2 = 4 * s / (s + 1) ^ 2 := by
      have hterm : ∀ i : Fin m, (2 * v i / (s + 1)) ^ 2 = (4 / (s + 1) ^ 2) * (v i) ^ 2 := by
        intro i; field_simp [hne]; ring
      calc ∑ i : Fin m, (2 * v i / (s + 1)) ^ 2
          = ∑ i : Fin m, (4 / (s + 1) ^ 2) * (v i) ^ 2 := Finset.sum_congr rfl fun i _ => hterm i
        _ = (4 / (s + 1) ^ 2) * ∑ i : Fin m, (v i) ^ 2 := by rw [← Finset.mul_sum]
        _ = 4 * s / (s + 1) ^ 2 := by dsimp [s]; field_simp [hne]
    rw [htail]
    field_simp [hne]
    ring⟩

lemma continuous_stereoMap (m : ℕ) : Continuous (stereoMap m) := by
  have hs : Continuous (fun v : Fin m → ℝ => ∑ i : Fin m, (v i) ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hden_ne : ∀ v : Fin m → ℝ, (∑ i : Fin m, (v i) ^ 2) + 1 ≠ 0 := fun v => by
    have : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    linarith
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  refine Fin.cases ?_ ?_ k
  · simp only [Fin.cons_zero]
    exact (hs.sub continuous_const).div (hs.add continuous_const) hden_ne
  · intro i
    simp only [Fin.cons_succ]
    exact (continuous_const.mul (continuous_apply i)).div (hs.add continuous_const) hden_ne

lemma stereoMap_bijOn (m : ℕ) :
    Set.BijOn (stereoMap m) Set.univ {northPole m}ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · intro v _ h0
    have hval := congrFun (congrArg Subtype.val h0) 0
    simp only [stereoMap, northPole, Fin.cons_zero, ↓reduceIte] at hval
    have hs : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    have hne : (∑ i : Fin m, (v i) ^ 2) + 1 ≠ 0 := by linarith
    have h1 := (div_eq_iff hne).mp hval
    linarith
  · intro u _ v _ huv
    set su : ℝ := ∑ i : Fin m, (u i) ^ 2
    set sv : ℝ := ∑ i : Fin m, (v i) ^ 2
    have hsu : 0 ≤ su := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
    have hsv : 0 ≤ sv := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    have h0 := congrFun (congrArg Subtype.val huv) 0
    simp only [stereoMap, Fin.cons_zero] at h0
    have hsu_eq : su = sv := by
      have h1 : (su - 1) * (sv + 1) = (sv - 1) * (su + 1) := by
        have hne1 : su + 1 ≠ 0 := by linarith
        have hne2 : sv + 1 ≠ 0 := by linarith
        have := (div_eq_div_iff hne1 hne2).mp h0
        linarith
      linarith
    funext i
    have hi := congrFun (congrArg Subtype.val huv) i.succ
    simp only [stereoMap, Fin.cons_succ] at hi
    change 2 * u i / (su + 1) = 2 * v i / (sv + 1) at hi
    rw [hsu_eq] at hi
    have hne : sv + 1 ≠ 0 := by linarith
    have h2 := (div_left_inj' hne).mp hi
    linarith
  · intro y hy
    have hy0_lt : y.1 0 < 1 := by
      have hsq : (y.1 0) ^ 2 ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun i : Fin (m + 1) => (y.1 i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
        linarith [y.2]
      have hle1 : y.1 0 ≤ 1 := by nlinarith
      refine lt_of_le_of_ne hle1 ?_
      intro heq
      apply hy
      apply Subtype.ext
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [northPole, heq]
      · intro i
        have hsum := y.2
        rw [Fin.sum_univ_succ, heq, one_pow] at hsum
        have hj0 : (y.1 i.succ) ^ 2 = 0 := by
          have hle := Finset.single_le_sum (f := fun j : Fin m => (y.1 j.succ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          nlinarith [sq_nonneg (y.1 i.succ)]
        simp [northPole, Fin.succ_ne_zero, sq_eq_zero_iff.mp hj0]
    have h1m : 0 < 1 - y.1 0 := by linarith
    have hne : 1 - y.1 0 ≠ 0 := ne_of_gt h1m
    let v : Fin m → ℝ := fun i => y.1 i.succ / (1 - y.1 0)
    have htail : ∑ i : Fin m, (y.1 i.succ) ^ 2 = 1 - (y.1 0) ^ 2 := by
      have hsum := y.2; rw [Fin.sum_univ_succ] at hsum; linarith
    have hsv : ∑ i : Fin m, (v i) ^ 2 = (1 + y.1 0) / (1 - y.1 0) := by
      have h1 : ∑ i : Fin m, (v i) ^ 2 = (∑ i : Fin m, (y.1 i.succ) ^ 2) / (1 - y.1 0) ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [v]; field_simp [hne]
      rw [h1, htail]; field_simp [hne]; ring
    refine ⟨v, trivial, ?_⟩
    apply Subtype.ext
    funext k
    refine Fin.cases ?_ ?_ k
    · simp only [stereoMap, Fin.cons_zero, hsv]; field_simp [hne]; ring
    · intro i
      simp only [stereoMap, Fin.cons_succ, hsv]
      dsimp only [v]
      field_simp [hne]
      ring

/-- Relative cohomology of attaching an open `m`-cell `Zᶜ ≃ₜ (Fin m → ℝ)` to closed `Z ⊆ X`
in a compact Hausdorff space `X`. -/
theorem relH_of_open_cell {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Z : Set X} (hZ : IsClosed Z) (m : ℕ) (e : (Zᶜ : Set X) ≃ₜ (Fin m → ℝ)) :
    Nonempty (RelH X Z m ≃ₗ[ℚ] ℚ) ∧ ∀ p : ℕ, p ≠ m → Subsingleton (RelH X Z p) := by
  classical
  let q : X → Sphere m := fun x =>
    if hx : x ∈ Z then northPole m else stereoMap m (e ⟨x, hx⟩)
  have hq_pre : ∀ x, q x = northPole m ↔ x ∈ Z := by
    intro x
    dsimp only [q]
    split_ifs with hx
    · exact ⟨fun _ => hx, fun _ => rfl⟩
    · exact ⟨fun h => False.elim ((stereoMap_bijOn m).1 trivial h), fun h => False.elim (hx h)⟩
  have hq_bij : Set.BijOn q Zᶜ {northPole m}ᶜ := by
    refine ⟨fun x hx h0 => hx ((hq_pre x).mp h0), ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [q, dif_neg hx, dif_neg hy] at hxy
      have hev := (stereoMap_bijOn m).2.1 trivial trivial hxy
      have hsub := e.injective hev
      exact congrArg Subtype.val hsub
    · intro y hy
      obtain ⟨v, _, hv⟩ := (stereoMap_bijOn m).2.2 hy
      let x := e.symm v
      refine ⟨x.1, x.2, ?_⟩
      simp only [q, dif_neg x.2, x, Subtype.coe_eta, e.apply_symm_apply, hv]
  have hq_cont : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxZ : x ∈ Z
    · -- Continuity at x ∈ Z: preimage of any open nhd U of northPole m contains a complement of a compact set
      rw [ContinuousAt]
      intro U hU
      have hqZ : q x = northPole m := by simp [q, dif_pos hxZ]
      rw [hqZ] at hU
      rw [mem_nhds_iff] at hU
      obtain ⟨V, hVU, hVo, hnpV⟩ := hU
      rw [isOpen_induced_iff] at hVo
      obtain ⟨W, hWo, rfl⟩ := hVo
      -- W is open in Fin (m+1) → ℝ containing (northPole m).1; get ε-ball in sup norm
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo (northPole m).1 hnpV
      -- For ‖v‖² > R = 4/ε² + 2/ε, stereoMap m v ∈ W!
      let R : ℝ := 4 / ε ^ 2 + 2 / ε + 1
      have hRpos : 0 < R := by positivity
      let K_R : Set (Fin m → ℝ) := {v | ∑ i : Fin m, (v i) ^ 2 ≤ R}
      have hKR_comp : IsCompact K_R := by
        have hcl : IsClosed K_R :=
          isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
        have hsub : K_R ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-Real.sqrt R) (Real.sqrt R)) := by
          intro v hv i _
          have hsq : (v i) ^ 2 ≤ R :=
            le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)) hv
          have habs : |v i| ≤ Real.sqrt R := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
          exact abs_le.mp habs
        exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
      let K_X : Set X := Subtype.val '' (e.symm '' K_R)
      have hKX_closed : IsClosed K_X :=
        ((hKR_comp.image e.symm.continuous).image continuous_subtype_val).isClosed
      have hxKX : x ∉ K_X := by
        rintro ⟨_, ⟨v, _, rfl⟩, hxv⟩
        exact (e.symm v).2 (hxv.symm ▸ hxZ)
      rw [Filter.mem_map, mem_nhds_iff]
      refine ⟨K_Xᶜ, ?_, hKX_closed.isOpen_compl, hxKX⟩
      intro z hz
      apply hVU
      by_cases hzZ : z ∈ Z
      · simp only [Set.mem_preimage, q, dif_pos hzZ]; exact hnpV
      · simp only [Set.mem_preimage, q, dif_neg hzZ]
        set v : Fin m → ℝ := e ⟨z, hzZ⟩
        have hv_gt : R < ∑ i : Fin m, (v i) ^ 2 := by
          by_contra hle
          push Not at hle
          apply hz
          exact ⟨⟨z, hzZ⟩, ⟨v, hle, e.symm_apply_apply _⟩, rfl⟩
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro k
        set s : ℝ := ∑ i : Fin m, (v i) ^ 2
        have hs_pos : 0 < s := lt_trans hRpos hv_gt
        refine Fin.cases ?_ ?_ k
        · simp only [stereoMap, northPole, Fin.cons_zero, ↓reduceIte, Real.dist_eq]
          have heq : (s - 1) / (s + 1) - 1 = -2 / (s + 1) := by
            have hne : s + 1 ≠ 0 := by linarith
            field_simp [hne]; ring
          rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by linarith : 0 < s + 1), div_lt_iff₀ (by linarith : 0 < s + 1)]
          have h1 : 2 / ε < s := by dsimp [R] at hv_gt; nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hε)]
          have h2 : 2 < s * ε := (div_lt_iff₀ hε).mp h1
          linarith
        · intro i
          simp only [stereoMap, northPole, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte, sub_zero,
            Real.dist_eq]
          have hvi_sq : (v i) ^ 2 ≤ s :=
            Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
          have hsq : |2 * v i / (s + 1)| ^ 2 < ε ^ 2 := by
            rw [sq_abs, div_pow, mul_pow]
            have hden : 0 < (s + 1) ^ 2 := by positivity
            rw [div_lt_iff₀ hden]
            have h1 : 4 / ε ^ 2 < s := by
              dsimp [R] at hv_gt; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
            have h2 : 4 < s * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
            have h3 : 4 * (v i) ^ 2 ≤ 4 * s := by linarith
            have h4 : ε ^ 2 * s ^ 2 < ε ^ 2 * (s + 1) ^ 2 := by nlinarith [sq_pos_of_pos hε]
            nlinarith
          nlinarith [abs_nonneg (2 * v i / (s + 1))]
    · -- Continuity at x ∉ Z: Zᶜ is an open neighborhood where q agrees with stereoMap ∘ e
      have hcont_on : ContinuousOn q Zᶜ := by
        have hcomp : Continuous (fun z : (Zᶜ : Set X) => stereoMap m (e z)) :=
          (continuous_stereoMap m).comp e.continuous
        rw [continuousOn_iff_continuous_domRestrict]
        convert hcomp using 1
        funext z
        simp [q, dif_neg z.2]
      exact hcont_on.continuousAt (hZ.isOpen_compl.mem_nhds hxZ)
  have hexc := excisionH hZ hq_cont hq_pre hq_bij
  obtain ⟨⟨e_m⟩, h_ne⟩ := relH_sphere m
  exact ⟨⟨(hexc m).symm.trans e_m⟩, fun p hp => by
    have := h_ne p hp
    exact (hexc p).symm.toEquiv.subsingleton⟩

/-- Standard homeomorphism `(Fin d → ℂ) ≃ₜ (Fin (2 * d) → ℝ)`. -/
def complexFinEquivReal (d : ℕ) : (Fin d → ℂ) ≃ₜ (Fin (2 * d) → ℝ) where
  toFun z k :=
    if k.1 % 2 = 0 then (z ⟨k.1 / 2, by have := k.2; omega⟩).re
    else (z ⟨k.1 / 2, by have := k.2; omega⟩).im
  invFun x i :=
    ⟨x ⟨2 * i.1, by have := i.2; omega⟩, x ⟨2 * i.1 + 1, by have := i.2; omega⟩⟩
  left_inv z := by
    funext i
    apply Complex.ext
    · simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    · have h2 : (2 * i.1 + 1) / 2 = i.1 := by omega
      simp [h2]
  right_inv x := by
    funext k
    by_cases h : k.1 % 2 = 0
    · simp only [if_pos h]
      congr 1; apply Fin.ext; simp; omega
    · simp only [if_neg h]
      congr 1; apply Fin.ext; simp; omega
  continuous_toFun := by
    apply continuous_pi; intro k
    split_ifs
    · exact Complex.continuous_re.comp (continuous_apply _)
    · exact Complex.continuous_im.comp (continuous_apply _)
  continuous_invFun := by
    apply continuous_pi; intro i
    have hmk : (fun x : Fin (2 * d) → ℝ =>
        (⟨x ⟨2 * i.1, by have := i.2; omega⟩, x ⟨2 * i.1 + 1, by have := i.2; omega⟩⟩ : ℂ)) =
        fun x => (x ⟨2 * i.1, by have := i.2; omega⟩ : ℂ) +
          (x ⟨2 * i.1 + 1, by have := i.2; omega⟩ : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [hmk]
    exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
      ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

/-- Attaching an even-dimensional cell `ℂ^d` adds `1` to `b_{2d}` and preserves odd vanishing. -/
lemma betti_add_even_cell {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Z : Set X} (hZ : IsClosed Z) (d : ℕ) (e : (Zᶜ : Set X) ≃ₜ (Fin d → ℂ))
    (hZ_odd : ∀ k, Subsingleton (AbsH Z (2 * k + 1)))
    (hZ_fd : ∀ k, FiniteDimensional ℚ (AbsH Z (2 * k))) :
    (∀ k, Subsingleton (AbsH X (2 * k + 1))) ∧
    (∀ k, FiniteDimensional ℚ (AbsH X (2 * k)) ∧
      Module.finrank ℚ (AbsH X (2 * k)) =
        Module.finrank ℚ (AbsH Z (2 * k)) + (if k = d then 1 else 0)) := by
  have hcell := relH_of_open_cell hZ (2 * d) (e.trans (complexFinEquivReal d))
  have hodd : ∀ k, Subsingleton (AbsH X (2 * k + 1)) := by
    intro k
    have hrel_sub : Subsingleton (RelH X Z (2 * k + 1)) := hcell.2 (2 * k + 1) (by omega)
    have hZ_sub : Subsingleton (AbsH Z (2 * k + 1)) := hZ_odd k
    refine ⟨fun a b => ?_⟩
    have hker : a - b ∈ LinearMap.ker (restrH Z (2 * k + 1)) := by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
    rw [← exact_incl_restr] at hker
    obtain ⟨c, hc⟩ := hker
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm
  refine ⟨hodd, fun k => ?_⟩
  have hrel_fd_rk : FiniteDimensional ℚ (RelH X Z (2 * k)) ∧
      Module.finrank ℚ (RelH X Z (2 * k)) = (if k = d then 1 else 0) := by
    by_cases hkd : k = d
    · subst hkd
      obtain ⟨e_q⟩ := hcell.1
      have : FiniteDimensional ℚ (RelH X Z (2 * k)) := e_q.symm.finiteDimensional
      exact ⟨inferInstance, by rw [e_q.finrank_eq, Module.finrank_self, if_pos rfl]⟩
    · have : Subsingleton (RelH X Z (2 * k)) := hcell.2 (2 * k) (by omega)
      exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton, if_neg hkd]⟩
  have : FiniteDimensional ℚ (RelH X Z (2 * k)) := hrel_fd_rk.1
  have : FiniteDimensional ℚ (AbsH Z (2 * k)) := hZ_fd k
  have hinj : Function.Injective (inclH Z (2 * k)) := by
    cases k with
    | zero => exact inclH_zero_injective Z
    | succ k' =>
      have h2 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [h2, ← LinearMap.ker_eq_bot, ← exact_delta_incl, Submodule.eq_bot_iff]
      rintro _ ⟨y, rfl⟩
      have := hZ_odd k'
      rw [Subsingleton.elim y 0, map_zero]
  have hsurj : Function.Surjective (restrH Z (2 * k)) := by
    intro y
    have hy : y ∈ LinearMap.ker (deltaH Z (2 * k)) := by
      rw [LinearMap.mem_ker]
      have := hcell.2 (2 * k + 1) (by omega)
      exact Subsingleton.elim _ _
    rw [← exact_restr_delta] at hy
    exact hy
  obtain ⟨hfd, hrk⟩ := ses_finrank (inclH Z (2 * k)) (restrH Z (2 * k))
    hinj hsurj (exact_incl_restr Z (2 * k))
  refine ⟨hfd, ?_⟩
  rw [hrk, hrel_fd_rk.2, add_comm]

/-- Inductive certificate that a space `X` has a finite filtration by closed subspaces whose
successive open strata are complex affine spaces `ℂ^d`, with `f d` strata of dimension `d`. -/
inductive HasEvenPaving : ∀ (X : Type) [TopologicalSpace X], (ℕ → ℕ) → Prop
  | empty (X : Type) [TopologicalSpace X] [IsEmpty X] :
      HasEvenPaving X (fun _ => 0)
  | attach {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {Z : Set X} (hZ : IsClosed Z) (d : ℕ) (f : ℕ → ℕ)
      (hZ_pav : HasEvenPaving Z f)
      (he : Nonempty ((Zᶜ : Set X) ≃ₜ (Fin d → ℂ))) :
      HasEvenPaving X (fun k => f k + if k = d then 1 else 0)

lemma HasEvenPaving.congr {X : Type} [TopologicalSpace X] {f g : ℕ → ℕ}
    (h : HasEvenPaving X f) (hfg : ∀ k, f k = g k) : HasEvenPaving X g := by
  have heq : f = g := funext hfg
  rwa [← heq]

lemma HasEvenPaving.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℕ → ℕ} (h : HasEvenPaving X f) (e : Y ≃ₜ X) : HasEvenPaving Y f := by
  induction h generalizing Y with
  | @empty X _ hE =>
    have : IsEmpty Y := e.toEquiv.isEmpty
    exact HasEvenPaving.empty Y
  | @attach X _ hC hT Z hZ d f hZ_pav he ih =>
    have : CompactSpace Y := e.symm.compactSpace
    have : T2Space Y := e.isEmbedding.t2Space
    let Z' : Set Y := e ⁻¹' Z
    have hZ' : IsClosed Z' := hZ.preimage e.continuous
    let eZ : Z' ≃ₜ Z :=
      { toFun := fun y => ⟨e y.1, y.2⟩
        invFun := fun x => ⟨e.symm x.1, by simp [Z', x.2]⟩
        left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun x => by simp [Z', x.2] }
    let eZc : (Z'ᶜ : Set Y) ≃ₜ (Zᶜ : Set X) :=
      { toFun := fun y => ⟨e y.1, y.2⟩
        invFun := fun x => ⟨e.symm x.1, by
          show e (e.symm x.1) ∉ Z
          rw [e.apply_symm_apply]
          exact x.2⟩
        left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun x => by
          show e (e.symm x.1) ∉ Z
          rw [e.apply_symm_apply]
          exact x.2 }
    obtain ⟨he'⟩ := he
    exact HasEvenPaving.attach hZ' d f (ih eZ) ⟨eZc.trans he'⟩

/-- Betti numbers of any space with an even affine paving equal its cell counts. -/
theorem HasEvenPaving.betti {X : Type} [TopologicalSpace X] {f : ℕ → ℕ}
    (h : HasEvenPaving X f) :
    (∀ k, Subsingleton (AbsH X (2 * k + 1))) ∧
    (∀ k, FiniteDimensional ℚ (AbsH X (2 * k)) ∧
      Module.finrank ℚ (AbsH X (2 * k)) = f k) := by
  induction h with
  | @empty X _ hE =>
    have hsub : ∀ p, Subsingleton (AbsH X p) := by
      intro p
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | _ φ =>
      induction b using Submodule.Quotient.induction_on with | _ ψ =>
      rw [Submodule.Quotient.eq]
      cases p with
      | zero => exact fun x _ => IsEmpty.elim hE x
      | succ p' => exact ⟨0, isLocZeroOn_empty _, fun x _ => IsEmpty.elim hE x⟩
    refine ⟨fun k => hsub (2 * k + 1), fun k => ?_⟩
    have := hsub (2 * k)
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | @attach X _ hC hT Z hZ d f hZ_pav he ih =>
    obtain ⟨he'⟩ := he
    obtain ⟨hodd, heven⟩ := betti_add_even_cell hZ d he' ih.1 (fun k => (ih.2 k).1)
    refine ⟨hodd, fun k => ⟨(heven k).1, ?_⟩⟩
    rw [(heven k).2, (ih.2 k).2]

/-- Attaching an open stratum homeomorphic to `ℂ^j × F` where `F` has an even paving `f`
shifts the paving polynomial of `F` by `j` and adds it to `g`. -/
lemma HasEvenPaving.attach_prod_complex
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z : Set Y} (hZ : IsClosed Z) (j : ℕ) {g : ℕ → ℕ} (hZ_pav : HasEvenPaving Z g)
    {F : Type} [TopologicalSpace F] {f : ℕ → ℕ} (hF_pav : HasEvenPaving F f)
    (he : Nonempty ((Zᶜ : Set Y) ≃ₜ (Fin j → ℂ) × F)) :
    HasEvenPaving Y (fun k => g k + if j ≤ k then f (k - j) else 0) := by
  induction hF_pav generalizing Y Z g with
  | @empty F _ hE =>
    obtain ⟨e⟩ := he
    have hZuniv : Z = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      by_contra hyZ
      exact IsEmpty.elim hE (e ⟨y, hyZ⟩).2
    let eYZ : Y ≃ₜ Z :=
      { toFun := fun y => ⟨y, by rw [hZuniv]; trivial⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by apply Continuous.subtype_mk; exact continuous_id
        continuous_invFun := continuous_subtype_val }
    exact (hZ_pav.of_homeomorph eYZ).congr (fun k => by simp)
  | @attach F _ hFC hFT A hA d f hA_pav heA ih =>
    obtain ⟨e⟩ := he
    obtain ⟨eA⟩ := heA
    -- Intermediate closed set `Z₁ := Z ∪ {y ∈ Zᶜ | (e y).2 ∈ A}`
    let U₁ : Set Y := Subtype.val '' (e.symm '' (Set.univ ×ˢ Aᶜ))
    have hU₁_open : IsOpen U₁ := by
      have hopen_sub : IsOpen (e.symm '' (Set.univ ×ˢ Aᶜ)) :=
        e.symm.isOpenMap _ (isOpen_univ.prod hA.isOpen_compl)
      exact hZ.isOpen_compl.isOpenMap_subtype_val _ hopen_sub
    let Z₁ : Set Y := U₁ᶜ
    have hZ₁_closed : IsClosed Z₁ := hU₁_open.isClosed_compl
    have hZZ₁ : Z ⊆ Z₁ := by
      intro z hz hmem
      obtain ⟨y, _, rfl⟩ := hmem
      exact y.2 hz
    have hmem_U₁ : ∀ y : Y, y ∈ U₁ ↔ ∃ hy : y ∉ Z, (e ⟨y, hy⟩).2 ∉ A := by
      intro y
      constructor
      · rintro ⟨w, ⟨p, ⟨_, hpA⟩, rfl⟩, rfl⟩
        refine ⟨(e.symm p).2, ?_⟩
        simpa [e.apply_symm_apply] using hpA
      · rintro ⟨hy, heA'⟩
        exact ⟨⟨y, hy⟩, ⟨e ⟨y, hy⟩, ⟨trivial, heA'⟩, e.symm_apply_apply _⟩, rfl⟩
    -- 1. Open complement Z₁ᶜ = U₁ ≃ₜ (Fin (j + d) → ℂ)
    let e_cell : (Z₁ᶜ : Set Y) ≃ₜ (Fin (j + d) → ℂ) := by
      let e1 : (Z₁ᶜ : Set Y) ≃ₜ (Fin j → ℂ) × (Aᶜ : Set F) :=
        { toFun := fun y =>
            have hyU : y.1 ∈ U₁ := by simpa [Z₁] using y.2
            have h := (hmem_U₁ y.1).mp hyU
            ((e ⟨y.1, h.1⟩).1, ⟨(e ⟨y.1, h.1⟩).2, h.2⟩)
          invFun := fun p =>
            ⟨(e.symm (p.1, p.2.1)).1, by
              change ¬ (e.symm (p.1, p.2.1)).1 ∈ U₁ᶜ
              rw [Set.mem_compl_iff, not_not, hmem_U₁]
              refine ⟨(e.symm (p.1, p.2.1)).2, ?_⟩
              have h2 : (e (e.symm (p.1, p.2.1))).2 = p.2.1 := by rw [e.apply_symm_apply]
              rw [h2]; exact p.2.2⟩
          left_inv := fun y => by
            apply Subtype.ext
            have hyU : y.1 ∈ U₁ := by simpa [Z₁] using y.2
            have h := (hmem_U₁ y.1).mp hyU
            simp [e.symm_apply_apply]
          right_inv := fun p => by
            apply Prod.ext
            · simp [e.apply_symm_apply]
            · apply Subtype.ext; simp [e.apply_symm_apply]
          continuous_toFun := by
            -- U₁ ⊆ Zᶜ, so y ↦ ⟨y.1, ...⟩ : Z₁ᶜ → Zᶜ is continuous
            have hinc : Continuous (fun y : (Z₁ᶜ : Set Y) =>
                (⟨y.1, ((hmem_U₁ y.1).mp (by simpa [Z₁] using y.2)).1⟩ : (Zᶜ : Set Y))) :=
              continuous_subtype_val.subtype_mk _
            exact (continuous_fst.comp (e.continuous.comp hinc)).prodMk
              ((continuous_snd.comp (e.continuous.comp hinc)).subtype_mk _)
          continuous_invFun := by
            apply Continuous.subtype_mk
            exact continuous_subtype_val.comp (e.symm.continuous.comp
              (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) }
      let e2 : (Fin j → ℂ) × (Fin d → ℂ) ≃ₜ (Fin (j + d) → ℂ) :=
        { toFun := fun p k =>
            if h : k.1 < j then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - j, by have := k.2; omega⟩
          invFun := fun v =>
            (fun i => v ⟨i.1, by have := i.2; omega⟩, fun i => v ⟨j + i.1, by have := i.2; omega⟩)
          left_inv := fun p => by
            apply Prod.ext <;> funext i
            · simp [i.2]
            · have hnot : ¬ j + i.1 < j := by omega
              simp [hnot]
          right_inv := fun v => by
            funext k
            dsimp only
            split_ifs with h
            · rfl
            · congr 1; apply Fin.ext; simp; omega
          continuous_toFun := by
            apply continuous_pi; intro k
            split_ifs
            · exact (continuous_apply _).comp continuous_fst
            · exact (continuous_apply _).comp continuous_snd
          continuous_invFun :=
            (continuous_pi fun _ => continuous_apply _).prodMk
              (continuous_pi fun _ => continuous_apply _) }
      exact e1.trans ((Homeomorph.prodCongr (Homeomorph.refl _) eA).trans e2)
    -- 2. Z₁ has closed subset Z' = {y : Z₁ | y.1 ∈ Z} with Z' ≃ₜ Z and (Z'ᶜ : Set Z₁) ≃ₜ (Fin j → ℂ) × A
    have : CompactSpace Z₁ := isCompact_iff_compactSpace.mp hZ₁_closed.isCompact
    have : T2Space Z₁ := inferInstance
    let Z' : Set Z₁ := Subtype.val ⁻¹' Z
    have hZ'_closed : IsClosed Z' := hZ.preimage continuous_subtype_val
    let eZ' : Z' ≃ₜ Z :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hZZ₁ z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hZ'_pav : HasEvenPaving Z' g := hZ_pav.of_homeomorph eZ'
    let eZ'c : (Z'ᶜ : Set Z₁) ≃ₜ (Fin j → ℂ) × A :=
      { toFun := fun z =>
          have hzZ : z.1.1 ∉ Z := z.2
          have hzA : (e ⟨z.1.1, hzZ⟩).2 ∈ A := by
            by_contra hnotA
            exact z.1.2 ((hmem_U₁ z.1.1).mpr ⟨hzZ, hnotA⟩)
          ((e ⟨z.1.1, hzZ⟩).1, ⟨(e ⟨z.1.1, hzZ⟩).2, hzA⟩)
        invFun := fun p =>
          ⟨⟨(e.symm (p.1, p.2.1)).1, by
            intro hmem
            obtain ⟨hy, heA'⟩ := (hmem_U₁ _).mp hmem
            apply heA'
            simp [e.apply_symm_apply, p.2.2]⟩,
            (e.symm (p.1, p.2.1)).2⟩
        left_inv := fun z => by
          apply Subtype.ext; apply Subtype.ext
          simp [e.symm_apply_apply]
        right_inv := fun p => by
          apply Prod.ext
          · simp [e.apply_symm_apply]
          · apply Subtype.ext; simp [e.apply_symm_apply]
        continuous_toFun := by
          have hinc : Continuous (fun z : (Z'ᶜ : Set Z₁) => (⟨z.1.1, z.2⟩ : (Zᶜ : Set Y))) :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          exact (continuous_fst.comp (e.continuous.comp hinc)).prodMk
            ((continuous_snd.comp (e.continuous.comp hinc)).subtype_mk _)
        continuous_invFun := by
          apply Continuous.subtype_mk
          apply Continuous.subtype_mk
          exact continuous_subtype_val.comp (e.symm.continuous.comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) }
    have hZ₁_pav := ih hZ'_closed hZ'_pav ⟨eZ'c⟩
    have hY_pav := HasEvenPaving.attach hZ₁_closed (j + d) _ hZ₁_pav ⟨e_cell⟩
    exact hY_pav.congr fun k => by
      by_cases hjk : j ≤ k
      · by_cases hkd : k = j + d
        · subst hkd; simp [hjk]; omega
        · have hne : k - j ≠ d := by omega
          simp [hjk, hkd, hne]
      · have hne : k ≠ j + d := by omega
        simp [hjk, hne]

end MO328145

-- ===== MO328145/Jordan.lean =====

namespace MO328145

open Matrix

/-- Column-length function `dim ker(N^{i+1}) - dim ker(N^i)` of a linear endomorphism `N`. -/
noncomputable def colLenFun {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N : Module.End ℂ V) (i : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (N ^ (i + 1))) - Module.finrank ℂ (LinearMap.ker (N ^ i))

lemma ker_pow_le_succ {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Module.End ℂ V) (i : ℕ) :
    LinearMap.ker (N ^ i) ≤ LinearMap.ker (N ^ (i + 1)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [pow_succ', Module.End.mul_apply, hv, map_zero]

lemma ker_pow_mono {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Module.End ℂ V) :
    Monotone (fun i => LinearMap.ker (N ^ i)) :=
  monotone_nat_of_le_succ (ker_pow_le_succ N)

lemma colLenFun_antitone {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (N : Module.End ℂ V) : Antitone (colLenFun N) := by
  apply antitone_nat_of_succ_le
  intro i
  -- Map `ker (N^(i+2)) → ker (N^(i+1)) ⧸ ker (N^i)` via `v ↦ [N v]` has kernel `ker (N^(i+1))`.
  let K0 := LinearMap.ker (N ^ i)
  let K1 := LinearMap.ker (N ^ (i + 1))
  let K2 := LinearMap.ker (N ^ (i + 2))
  let K0_in_K1 : Submodule ℂ K1 := K0.comap K1.subtype
  let K1_in_K2 : Submodule ℂ K2 := K1.comap K2.subtype
  let f : K2 →ₗ[ℂ] (K1 ⧸ K0_in_K1) :=
    (Submodule.mkQ K0_in_K1).comp
      ({ toFun := fun v => ⟨N v.1, by
          rw [LinearMap.mem_ker]
          have hv := LinearMap.mem_ker.mp v.2
          rwa [pow_succ, Module.End.mul_apply] at hv⟩
         map_add' := fun _ _ => Subtype.ext (map_add N _ _)
         map_smul' := fun c v => Subtype.ext (map_smul N c v.1) } : K2 →ₗ[ℂ] K1)
  have hker_f : LinearMap.ker f = K1_in_K2 := by
    ext ⟨v, hv2⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, K0_in_K1, K1_in_K2, Submodule.mem_comap,
      Submodule.coe_subtype, K0, K1]
    change (N ^ i) (N v) = 0 ↔ (N ^ (i + 1)) v = 0
    rw [pow_succ, Module.End.mul_apply]
  have hq2 : Module.finrank ℂ (K2 ⧸ K1_in_K2) + Module.finrank ℂ K1 = Module.finrank ℂ K2 := by
    have h1 := Submodule.finrank_quotient_add_finrank K1_in_K2
    have h2 : Module.finrank ℂ K1_in_K2 = Module.finrank ℂ K1 :=
      (Submodule.comapSubtypeEquivOfLe (ker_pow_le_succ N (i + 1))).finrank_eq
    omega
  have hq1 : Module.finrank ℂ (K1 ⧸ K0_in_K1) + Module.finrank ℂ K0 = Module.finrank ℂ K1 := by
    have h1 := Submodule.finrank_quotient_add_finrank K0_in_K1
    have h2 : Module.finrank ℂ K0_in_K1 = Module.finrank ℂ K0 :=
      (Submodule.comapSubtypeEquivOfLe (ker_pow_le_succ N i)).finrank_eq
    omega
  have hinj : Function.Injective (Submodule.liftQ K1_in_K2 f (by rw [hker_f])) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_f, Submodule.mkQ_map_self]
  have hle : Module.finrank ℂ (K2 ⧸ K1_in_K2) ≤ Module.finrank ℂ (K1 ⧸ K0_in_K1) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  dsimp only [colLenFun]
  change Module.finrank ℂ K2 - Module.finrank ℂ K1 ≤ Module.finrank ℂ K1 - Module.finrank ℂ K0
  omega

lemma ker_pow_eq_top_of_ge {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N : Module.End ℂ V} (hN : IsNilpotent N) {i : ℕ} (hi : Module.finrank ℂ V ≤ i) :
    LinearMap.ker (N ^ i) = ⊤ := by
  obtain ⟨m, hm⟩ := hN
  have hstab : ∀ k, LinearMap.ker (N ^ k) = LinearMap.ker (N ^ (k + 1)) →
      ∀ j, k ≤ j → LinearMap.ker (N ^ k) = LinearMap.ker (N ^ j) := by
    intro k hk j hkj
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ r hkr ih =>
      apply le_antisymm (ker_pow_mono N (Nat.le_succ_of_le hkr))
      intro v hv
      change v ∈ LinearMap.ker (N ^ k)
      rw [ih]
      have hNv : N v ∈ LinearMap.ker (N ^ r) := by
        rw [LinearMap.mem_ker] at hv ⊢
        rwa [pow_succ, Module.End.mul_apply] at hv
      rw [← ih, hk] at hNv
      have hNv' : N v ∈ LinearMap.ker (N ^ (k + 1)) := hNv
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ] at hNv'
      have hle' : k + 1 ≤ r + 1 := Nat.add_le_add_right hkr 1
      have hv_k2 : v ∈ LinearMap.ker (N ^ (k + 2)) := hNv'
      have hNv_k : N v ∈ LinearMap.ker (N ^ k) := by rw [hk]; exact hNv
      have hv_k1 : v ∈ LinearMap.ker (N ^ (k + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
        exact LinearMap.mem_ker.mp hNv_k
      rw [← hk] at hv_k1
      exact ker_pow_mono N hkr hv_k1
  -- Show there exists k ≤ finrank ℂ V with ker (N^k) = ker (N^(k+1))
  have hex : ∃ k ≤ Module.finrank ℂ V, LinearMap.ker (N ^ k) = LinearMap.ker (N ^ (k + 1)) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ Module.finrank ℂ V + 1, k ≤ Module.finrank ℂ (LinearMap.ker (N ^ k)) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        have hlt : LinearMap.ker (N ^ r) < LinearMap.ker (N ^ (r + 1)) :=
          lt_of_le_of_ne (ker_pow_le_succ N r) (hno r (by omega))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have hbad := hstrict (Module.finrank ℂ V + 1) le_rfl
    have hle := Submodule.finrank_le (LinearMap.ker (N ^ (Module.finrank ℂ V + 1)))
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hex
  have hkm : LinearMap.ker (N ^ k) = ⊤ := by
    by_cases hkm' : k ≤ m
    · rw [hstab k hk_eq m hkm', hm, LinearMap.ker_zero]
    · apply eq_top_iff.mpr
      have hm_top : LinearMap.ker (N ^ m) = ⊤ := by rw [hm, LinearMap.ker_zero]
      rw [← hm_top]
      exact ker_pow_mono N (Nat.le_of_not_ge hkm')
  rw [← hstab k hk_eq i (le_trans hk_le hi), hkm]

/-- Column-length partition of a nilpotent endomorphism `N` on an `n`-dimensional space `V`. -/
noncomputable def colPartOfNilp {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (N : Module.End ℂ V) (hN : IsNilpotent N) (hn : Module.finrank ℂ V = n) :
    ColPart n where
  val := colLenFun N
  antitone := colLenFun_antitone N
  zero_of_ge := fun i hi => by
    dsimp [colLenFun]
    rw [ker_pow_eq_top_of_ge hN (by omega), ker_pow_eq_top_of_ge hN (by omega), Nat.sub_self]
  sum_eq := by
    have htele : ∀ m, ∑ i ∈ Finset.range m, colLenFun N i =
        Module.finrank ℂ (LinearMap.ker (N ^ m)) := by
      intro m
      induction m with
      | zero =>
        rw [Finset.sum_range_zero, pow_zero, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [colLenFun]
        have hle := Submodule.finrank_mono (ker_pow_le_succ N k)
        omega
    rw [htele n, ker_pow_eq_top_of_ge hN (by omega), finrank_top, hn]

lemma colPartOfNilp_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {n : ℕ}
    {N₁ : Module.End ℂ V} {N₂ : Module.End ℂ W}
    (h1 : IsNilpotent N₁) (h2 : IsNilpotent N₂)
    (hn1 : Module.finrank ℂ V = n) (hn2 : Module.finrank ℂ W = n)
    (e : V ≃ₗ[ℂ] W) (he : ∀ v, e (N₁ v) = N₂ (e v)) :
    colPartOfNilp N₁ h1 hn1 = colPartOfNilp N₂ h2 hn2 := by
  apply ColPart.ext
  intro i
  have hpow : ∀ k v, e ((N₁ ^ k) v) = (N₂ ^ k) (e v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he, ih]
  have hker_eq : ∀ k, Module.finrank ℂ (LinearMap.ker (N₁ ^ k)) =
      Module.finrank ℂ (LinearMap.ker (N₂ ^ k)) := by
    intro k
    let ek : LinearMap.ker (N₁ ^ k) ≃ₗ[ℂ] LinearMap.ker (N₂ ^ k) :=
      { toFun := fun v => ⟨e v.1, by
          rw [LinearMap.mem_ker, ← hpow k v.1, LinearMap.mem_ker.mp v.2, map_zero]⟩
        invFun := fun w => ⟨e.symm w.1, by
          rw [LinearMap.mem_ker]
          apply e.injective
          rw [hpow k, e.apply_symm_apply, LinearMap.mem_ker.mp w.2, map_zero]⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul e _ _) }
    exact ek.finrank_eq
  dsimp [colPartOfNilp, colLenFun]
  rw [hker_eq (i + 1), hker_eq i]

/-- Ferrers-diagram boxes for column-length partition `c : ColPart n`:
`(r, k)` with `r < c k` (row `r`, column `k`). -/
abbrev Box (n : ℕ) (c : ColPart n) : Type :=
  {p : Fin n × Fin n // p.1.1 < c.val p.2.1}

lemma card_box {n : ℕ} (c : ColPart n) : Fintype.card (Box n c) = n := by
  let e : Box n c ≃ Σ k : Fin n, Fin (c.val k.1) :=
    { toFun := fun b => ⟨b.1.2, ⟨b.1.1.1, b.2⟩⟩
      invFun := fun p => ⟨(⟨p.2.1, by
        have hle : c.val p.1.1 ≤ n := by
          have := c.sum_le_total (p.1.1 + 1)
          rw [Finset.sum_range_succ] at this
          omega
        omega⟩, p.1), p.2.2⟩
      left_inv := fun b => by apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range c.val n, c.sum_eq]

/-- Standard nilpotent left-shift operator on `Box n c → ℂ`: shifts `(r, k+1) ↦ (r, k)`. -/
def stdShift {n : ℕ} (c : ColPart n) : Module.End ℂ (Box n c → ℂ) where
  toFun v b :=
    if h : b.1.2.1 + 1 < n ∧ b.1.1.1 < c.val (b.1.2.1 + 1) then
      v ⟨(b.1.1, ⟨b.1.2.1 + 1, h.1⟩), h.2⟩
    else 0
  map_add' u v := by
    ext b; dsimp; split_ifs <;> simp
  map_smul' a v := by
    ext b; dsimp; split_ifs <;> simp

lemma stdShift_pow_apply {n : ℕ} (c : ColPart n) (m : ℕ) (v : Box n c → ℂ) (b : Box n c) :
    ((stdShift c) ^ m) v b =
      if h : b.1.2.1 + m < n ∧ b.1.1.1 < c.val (b.1.2.1 + m) then
        v ⟨(b.1.1, ⟨b.1.2.1 + m, h.1⟩), h.2⟩
      else 0 := by
  induction m generalizing b with
  | zero =>
    simp [b.1.2.2, b.2]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    set T := (stdShift c) ^ m
    dsimp [stdShift]
    split_ifs with h1 h2 h2
    · change ((stdShift c) ^ m) v _ = _
      rw [ih]
      have hcond : (b.1.2.1 + 1 + m < n ∧ b.1.1.1 < c.val (b.1.2.1 + 1 + m)) := by
        have heq : b.1.2.1 + 1 + m = b.1.2.1 + (m + 1) := by omega
        rw [heq]; exact h2
      rw [dif_pos hcond]
      congr 1; apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Fin.ext; dsimp; omega
    · change ((stdShift c) ^ m) v _ = _
      rw [ih]
      have hcond : ¬ (b.1.2.1 + 1 + m < n ∧ b.1.1.1 < c.val (b.1.2.1 + 1 + m)) := by
        have heq : b.1.2.1 + 1 + m = b.1.2.1 + (m + 1) := by omega
        rw [heq]; exact h2
      rw [dif_neg hcond]
    · exfalso; apply h1
      refine ⟨by omega, lt_of_lt_of_le h2.2 (c.antitone (by omega))⟩
    · rfl

lemma stdShift_isNilpotent {n : ℕ} (c : ColPart n) : IsNilpotent (stdShift c) := by
  refine ⟨n, ?_⟩
  apply LinearMap.ext; intro v; funext b
  rw [stdShift_pow_apply]
  have hnot : ¬ (b.1.2.1 + n < n ∧ b.1.1.1 < c.val (b.1.2.1 + n)) := fun h => by omega
  rw [dif_neg hnot]
  rfl

lemma colPartOfNilp_stdShift {n : ℕ} (c : ColPart n) :
    colPartOfNilp (stdShift c) (stdShift_isNilpotent c)
      (by rw [Module.finrank_fintype_fun_eq_card, card_box]) = c := by
  apply ColPart.ext
  have hker_dim : ∀ m, Module.finrank ℂ (LinearMap.ker ((stdShift c) ^ m)) =
      ∑ k ∈ Finset.range m, c.val k := by
    intro m
    let S : Set (Box n c) := {b | b.1.2.1 < m}
    have hker_eq : LinearMap.ker ((stdShift c) ^ m) =
        Submodule.pi Set.univ (fun b : Box n c => if b.1.2.1 < m then ⊤ else ⊥) := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hv b
        split_ifs with hlt
        · trivial
        · rw [Submodule.mem_bot]
          have hge : m ≤ b.1.2.1 := Nat.le_of_not_lt hlt
          let b' : Box n c :=
            ⟨(b.1.1, ⟨b.1.2.1 - m, by have := b.1.2.2; omega⟩),
              lt_of_lt_of_le b.2 (c.antitone (Nat.sub_le b.1.2.1 m))⟩
          have hv' := congrFun hv b'
          rw [stdShift_pow_apply] at hv'
          have hcond : b'.1.2.1 + m < n ∧ b'.1.1.1 < c.val (b'.1.2.1 + m) := by
            have heq : b'.1.2.1 + m = b.1.2.1 := by dsimp [b']; omega
            rw [heq]; exact ⟨b.1.2.2, b.2⟩
          rw [dif_pos hcond, Pi.zero_apply] at hv'
          convert hv' using 2
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Fin.ext; dsimp [b']; omega
      · intro hv
        ext b
        rw [stdShift_pow_apply]
        split_ifs with hcond
        · have hb' := hv ⟨(b.1.1, ⟨b.1.2.1 + m, hcond.1⟩), hcond.2⟩
          have hnot : ¬ b.1.2.1 + m < m := by omega
          rw [if_neg hnot, Submodule.mem_bot] at hb'
          exact hb'
        · rfl
    rw [hker_eq]
    -- Linear equiv between the pi submodule and `(S → ℂ)`
    let eS : (Submodule.pi Set.univ (fun b : Box n c => if b.1.2.1 < m then (⊤ : Submodule ℂ ℂ) else ⊥))
        ≃ₗ[ℂ] ({b : Box n c // b.1.2.1 < m} → ℂ) :=
      { toFun := fun v b => v.1 b.1
        invFun := fun f => ⟨fun b => if h : b.1.2.1 < m then f ⟨b, h⟩ else 0, by
          intro b _
          dsimp only
          split_ifs with h
          · trivial
          · exact SetLike.mem_coe.mpr ((Submodule.mem_bot ℂ).mpr rfl)⟩
        left_inv := fun v => by
          apply Subtype.ext; ext b; dsimp
          split_ifs with h
          · rfl
          · have hv := v.2 b trivial
            dsimp only at hv
            rw [if_neg h, SetLike.mem_coe, Submodule.mem_bot] at hv
            exact hv.symm
        right_inv := fun f => by ext b; simp [b.2]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eS.finrank_eq, Module.finrank_fintype_fun_eq_card]
    let eCount : {b : Box n c // b.1.2.1 < m} ≃ Σ k : Fin (min m n), Fin (c.val k.1) :=
      { toFun := fun b => ⟨⟨b.1.1.2.1, lt_min b.2 b.1.1.2.2⟩, ⟨b.1.1.1.1, b.1.2⟩⟩
        invFun := fun p =>
          ⟨⟨(⟨p.2.1, by
            have hle : c.val p.1.1 ≤ n := by
              have := c.sum_le_total (p.1.1 + 1); rw [Finset.sum_range_succ] at this; omega
            omega⟩, ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_right m n)⟩), p.2.2⟩,
            lt_of_lt_of_le p.1.2 (min_le_left m n)⟩
        left_inv := fun b => by apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
        right_inv := fun p => by cases p; rfl }
    rw [Fintype.card_congr eCount, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range c.val (min m n)]
    by_cases hmn : m ≤ n
    · rw [min_eq_left hmn]
    · rw [min_eq_right (Nat.le_of_not_ge hmn)]
      apply Finset.sum_subset (Finset.range_mono (Nat.le_of_not_ge hmn))
      intro k _ hk
      exact c.zero_of_ge k (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk))
  intro i
  dsimp [colPartOfNilp, colLenFun]
  rw [hker_dim (i + 1), hker_dim i, Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- Existence of a Jordan chain basis for any nilpotent endomorphism on a finite-dimensional
complex vector space. -/
lemma exists_jordan_chains.{u} {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (N : Module.End ℂ V) (hN : IsNilpotent N) :
    ∃ (r : ℕ) (ℓ : Fin r → ℕ) (u : Fin r → V),
      (∀ j, 1 ≤ ℓ j) ∧
      (∀ j, (N ^ (ℓ j)) (u j) = 0) ∧
      LinearIndependent ℂ (fun p : Σ j : Fin r, Fin (ℓ j) => (N ^ p.2.1) (u p.1)) ∧
      Submodule.span ℂ (Set.range (fun p : Σ j : Fin r, Fin (ℓ j) => (N ^ p.2.1) (u p.1))) = ⊤ := by
  classical
  -- Strong induction on `n = Module.finrank ℂ V`
  suffices hmain : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (N : Module.End ℂ V), IsNilpotent N →
      ∃ (r : ℕ) (ℓ : Fin r → ℕ) (u : Fin r → V),
        (∀ j, 1 ≤ ℓ j) ∧
        (∀ j, (N ^ (ℓ j)) (u j) = 0) ∧
        LinearIndependent ℂ (fun p : Σ j : Fin r, Fin (ℓ j) => (N ^ p.2.1) (u p.1)) ∧
        Submodule.span ℂ (Set.range (fun p : Σ j : Fin r, Fin (ℓ j) => (N ^ p.2.1) (u p.1))) = ⊤ by
    exact hmain (Module.finrank ℂ V) V rfl N hN
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn N hN
    by_cases hN0 : N = 0
    · subst hN0
      let b := Module.finBasis ℂ V
      refine ⟨Module.finrank ℂ V, fun _ => 1, b, fun _ => le_rfl, fun _ => by simp, ?_, ?_⟩
      · let e : (Σ _ : Fin (Module.finrank ℂ V), Fin 1) ≃ Fin (Module.finrank ℂ V) :=
          { toFun := fun p => p.1
            invFun := fun j => ⟨j, 0⟩
            left_inv := fun ⟨j, a⟩ => by fin_cases a; rfl
            right_inv := fun _ => rfl }
        have hfun : (fun p : Σ _ : Fin (Module.finrank ℂ V), Fin 1 => ((0 : Module.End ℂ V) ^ p.2.1) (b p.1)) =
            b ∘ e := by
          funext ⟨j, a⟩; fin_cases a; simp [e]
        rw [hfun]
        exact b.linearIndependent.comp e e.injective
      · rw [eq_top_iff]
        rw [← b.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨⟨j, 0⟩, by simp⟩
    · -- `N ≠ 0`, so `W := range N` has strictly smaller finrank than `V`.
      let W : Submodule ℂ V := LinearMap.range N
      have hker_ne : LinearMap.ker N ≠ ⊥ := by
        obtain ⟨m, hm⟩ := hN
        have hex : ∃ k, N ^ k = 0 := ⟨m, hm⟩
        let k := Nat.find hex
        have hk0 : N ^ k = 0 := Nat.find_spec hex
        have hk_pos : 0 < k := by
          by_contra h0; push Not at h0
          have hk' : k = 0 := Nat.eq_zero_of_le_zero h0
          rw [hk', pow_zero] at hk0
          have h1 : N = 0 := by rw [← one_mul N, hk0, zero_mul]
          exact hN0 h1
        have hprev : N ^ (k - 1) ≠ 0 := Nat.find_min hex (by omega)
        have hexv : ∃ v : V, (N ^ (k - 1)) v ≠ 0 := by
          by_contra hall; push Not at hall; apply hprev; ext v; exact hall v
        obtain ⟨v, hv⟩ := hexv
        intro hbot
        apply hv
        have hmem : (N ^ (k - 1)) v ∈ LinearMap.ker N := by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', show (k - 1) + 1 = k by omega, hk0]
          rfl
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker N) := by
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
      have hW_lt : Module.finrank ℂ W < n := by
        have hrn : Module.finrank ℂ W + Module.finrank ℂ (LinearMap.ker N) = Module.finrank ℂ V :=
          LinearMap.finrank_range_add_finrank_ker N
        omega
      let NW : Module.End ℂ W := N.restrict fun x _ => LinearMap.mem_range_self N x
      have hNW_pow : ∀ k (w : W), ((NW ^ k) w).1 = (N ^ k) w.1 := by
        intro k
        induction k with
        | zero => intro w; rfl
        | succ k ih =>
          intro w
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg N (ih w)
      have hNW_nilp : IsNilpotent NW := by
        obtain ⟨m, hm⟩ := hN
        refine ⟨m, ?_⟩
        ext w
        rw [hNW_pow, hm]; rfl
      obtain ⟨s, ℓ', w, hℓ'_pos, hℓ'_zero, hW_indep, hW_span⟩ :=
        ih (Module.finrank ℂ W) hW_lt W rfl NW hNW_nilp
      -- Choose preimages `u' j : V` with `N (u' j) = (w j).1`
      have hpre : ∀ j : Fin s, ∃ u : V, N u = (w j).1 := fun j => (w j).2
      choose u' hu' using hpre
      -- Bottoms `bot j := (N ^ (ℓ' j)) (u' j) ∈ ker N`
      let bot : Fin s → LinearMap.ker N := fun j =>
        ⟨(N ^ (ℓ' j)) (u' j), by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ',
            show ℓ' j + 1 = ℓ' j + 1 from rfl, pow_succ, Module.End.mul_apply, hu' j,
            ← hNW_pow (ℓ' j) (w j), hℓ'_zero j]
          rfl⟩
      have hbot_indep : LinearIndependent ℂ bot := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        let gW : (Σ j : Fin s, Fin (ℓ' j)) → ℂ := fun p =>
          if p.2.1 = ℓ' p.1 - 1 then g p.1 else 0
        have hsumW : ∑ p : Σ j : Fin s, Fin (ℓ' j), gW p • (NW ^ p.2.1) (w p.1) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          have h1 : ∀ j : Fin s, ∑ a : Fin (ℓ' j),
              (gW ⟨j, a⟩ • (NW ^ a.1) (w j)).1 = g j • (bot j).1 := by
            intro j
            rw [Finset.sum_eq_single ⟨ℓ' j - 1, by have := hℓ'_pos j; omega⟩]
            · simp only [gW, ↓reduceIte, SetLike.val_smul, hNW_pow]
              congr 1
              dsimp [bot]
              have heq : ℓ' j = (ℓ' j - 1) + 1 := by have := hℓ'_pos j; omega
              conv_rhs => rw [heq, pow_succ, Module.End.mul_apply, hu' j]
            · intro a _ hne
              have hne' : a.1 ≠ ℓ' j - 1 := fun h => hne (Fin.ext h)
              simp [gW, hne']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [Fintype.sum_sigma]
          simp_rw [h1]
          have hgval := congrArg Subtype.val hg
          simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hgval
        have h0 := Fintype.linearIndependent_iff.mp hW_indep gW hsumW ⟨j, ⟨ℓ' j - 1, by have := hℓ'_pos j; omega⟩⟩
        simpa [gW] using h0
      -- Extend `bot` to a basis of `ker N` via a complement `K'`
      let K_bot : Submodule ℂ (LinearMap.ker N) := Submodule.span ℂ (Set.range bot)
      obtain ⟨K', hK'⟩ := Submodule.exists_isCompl K_bot
      let bK' := Module.finBasis ℂ K'
      let q : ℕ := Module.finrank ℂ K'
      -- Assemble combined chains: `s + q` chains!
      let ℓ : Fin (s + q) → ℕ := fun j =>
        if h : j.1 < s then ℓ' ⟨j.1, h⟩ + 1 else 1
      let u : Fin (s + q) → V := fun j =>
        if h : j.1 < s then u' ⟨j.1, h⟩ else (bK' ⟨j.1 - s, by have := j.2; omega⟩).1.1
      have hℓ_lt : ∀ (j : Fin s), ℓ ⟨j.1, by have := j.2; omega⟩ = ℓ' j + 1 := fun j => by
        dsimp only [ℓ]; rw [dif_pos j.2]
      have hℓ_cast : ∀ (j : Fin s), ℓ (Fin.castAdd q j) = ℓ' j + 1 := fun j => by
        dsimp only [ℓ]; rw [dif_pos (show (Fin.castAdd q j).1 < s from j.2)]; rfl
      have hℓ_nat : ∀ (t : Fin q), ℓ (Fin.natAdd s t) = 1 := fun t => by
        dsimp only [ℓ]; rw [dif_neg (show ¬ (Fin.natAdd s t).1 < s by simp)]
      have hu_lt : ∀ (j : Fin s), u ⟨j.1, by have := j.2; omega⟩ = u' j := fun j => by
        dsimp only [u]; rw [dif_pos j.2]
      have hu_cast : ∀ (j : Fin s), u (Fin.castAdd q j) = u' j := fun j => by
        dsimp only [u]; rw [dif_pos (show (Fin.castAdd q j).1 < s from j.2)]; rfl
      have hu_nat : ∀ (t : Fin q), u (Fin.natAdd s t) = (bK' t).1.1 := fun t => by
        dsimp only [u]
        rw [dif_neg (show ¬ (Fin.natAdd s t).1 < s by simp)]
        congr 3; apply Fin.ext; simp
      refine ⟨s + q, ℓ, u, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [ℓ]; split_ifs with h
        · omega
        · exact le_rfl
      · intro j; dsimp only [ℓ, u]; split_ifs with h
        · rw [pow_succ, Module.End.mul_apply, hu' ⟨j.1, h⟩, ← hNW_pow, hℓ'_zero]; rfl
        · rw [pow_one]
          exact LinearMap.mem_ker.mp (bK' ⟨j.1 - s, by have := j.2; omega⟩).1.2
      · -- Linear independence!
        rw [Fintype.linearIndependent_iff]
        intro g hg
        -- Step 1: apply `N` to get a linear relation in `W` showing `g ⟨j, a⟩ = 0` for `j < s, a < ℓ' j`.
        have htop_zero : ∀ (j : Fin s) (a : Fin (ℓ' j)),
            g ⟨Fin.castAdd q j, ⟨a.1, by rw [hℓ_cast j]; have := a.2; omega⟩⟩ = 0 := by
          let gW : (Σ j : Fin s, Fin (ℓ' j)) → ℂ := fun p =>
            g ⟨Fin.castAdd q p.1, ⟨p.2.1, by rw [hℓ_cast p.1]; have := p.2.2; omega⟩⟩
          have hsumW : ∑ p : Σ j : Fin s, Fin (ℓ' j), gW p • (NW ^ p.2.1) (w p.1) = 0 := by
            apply Subtype.ext
            rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
            have hNg := congrArg N hg
            rw [map_sum, map_zero, Fintype.sum_sigma] at hNg
            rw [← hNg, Fintype.sum_sigma]
            -- Match sums over Fin s (dropping the `j ≥ s` and `a = ℓ' j` terms, which N kills!)
            symm
            rw [Fin.sum_univ_add]
            have hright0 : ∑ t : Fin q, ∑ a : Fin (ℓ (Fin.natAdd s t)),
                N (g ⟨Fin.natAdd s t, a⟩ • (N ^ a.1) (u (Fin.natAdd s t))) = 0 := by
              apply Finset.sum_eq_zero; intro t _
              apply Finset.sum_eq_zero; intro a _
              have ha0 : a.1 = 0 := by
                have ha2 : a.1 < 1 := lt_of_lt_of_eq a.2 (hℓ_nat t)
                omega
              rw [map_smul, ha0, pow_zero, Module.End.one_apply, hu_nat t,
                LinearMap.mem_ker.mp (bK' t).1.2, smul_zero]
            rw [hright0, add_zero]
            apply Finset.sum_congr rfl
            intro j _
            let eA : Fin (ℓ (Fin.castAdd q j)) ≃ Fin (ℓ' j + 1) := finCongr (hℓ_cast j)
            rw [← Equiv.sum_comp eA.symm, Fin.sum_univ_castSucc]
            have hlast : N (g ⟨Fin.castAdd q j, eA.symm (Fin.last (ℓ' j))⟩ •
                (N ^ (eA.symm (Fin.last (ℓ' j))).1) (u (Fin.castAdd q j))) = 0 := by
              rw [map_smul, hu_cast j]
              have hval : (eA.symm (Fin.last (ℓ' j))).1 = ℓ' j := by simp [eA]
              rw [hval, ← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply,
                hu' j, ← hNW_pow, hℓ'_zero j, ZeroMemClass.coe_zero, smul_zero]
            rw [hlast, add_zero]
            apply Finset.sum_congr rfl
            intro a _
            rw [map_smul, SetLike.val_smul, hu_cast j, hNW_pow]
            have hval : (eA.symm a.castSucc).1 = a.1 := by simp [eA]
            have hg_eq : g ⟨Fin.castAdd q j, eA.symm a.castSucc⟩ = gW ⟨j, a⟩ :=
              congrArg g (Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hval))
            rw [hg_eq]
            congr 1
            change N ((N ^ (eA.symm a.castSucc).1) (u' j)) = (N ^ a.1) (w j).1
            rw [hval, ← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply, hu' j]
          exact fun j a => Fintype.linearIndependent_iff.mp hW_indep gW hsumW ⟨j, a⟩
        -- Step 2: the remaining terms lie in `K_bot ⊕ K' = ker N`!
        let cBot : Fin s → ℂ := fun j =>
          g ⟨Fin.castAdd q j, ⟨ℓ' j, by rw [hℓ_cast j]; omega⟩⟩
        let cK' : Fin q → ℂ := fun t =>
          g ⟨Fin.natAdd s t, ⟨0, by rw [hℓ_nat t]; omega⟩⟩
        have hker_sum : (∑ j : Fin s, cBot j • bot j) +
            (∑ t : Fin q, cK' t • (bK' t).1) = 0 := by
          apply Subtype.ext
          rw [AddSubmonoid.coe_add, Submodule.coe_sum, Submodule.coe_sum, ZeroMemClass.coe_zero]
          rw [← hg, Fintype.sum_sigma, Fin.sum_univ_add]
          congr 1
          · apply Finset.sum_congr rfl
            intro j _
            let aLast : Fin (ℓ (Fin.castAdd q j)) := ⟨ℓ' j, by rw [hℓ_cast j]; omega⟩
            rw [Finset.sum_eq_single aLast]
            · dsimp only [cBot, bot, aLast]; rw [hu_cast j]; rfl
            · intro a _ hne
              have ha_lt : a.1 < ℓ' j := by
                have ha2 : a.1 < ℓ' j + 1 := lt_of_lt_of_eq a.2 (hℓ_cast j)
                have hne' : a.1 ≠ ℓ' j := fun h => hne (Fin.ext h)
                omega
              have h0 := htop_zero j ⟨a.1, ha_lt⟩
              have hEq : g ⟨Fin.castAdd q j, a⟩ = 0 := by
                have heq : (⟨Fin.castAdd q j, a⟩ : Σ j, Fin (ℓ j)) =
                    ⟨Fin.castAdd q j, ⟨a.1, a.2⟩⟩ := rfl
                have h0' : g ⟨Fin.castAdd q j, ⟨a.1, a.2⟩⟩ = 0 := h0
                rw [heq]; exact h0'
              rw [hEq, zero_smul]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · apply Finset.sum_congr rfl
            intro t _
            let a0 : Fin (ℓ (Fin.natAdd s t)) := ⟨0, by rw [hℓ_nat t]; omega⟩
            rw [Finset.sum_eq_single a0]
            · dsimp only [cK', a0]; rw [hu_nat t, pow_zero, Module.End.one_apply]; rfl
            · intro a _ hne
              exfalso; apply hne; apply Fin.ext
              have ha2 : a.1 < 1 := lt_of_lt_of_eq a.2 (hℓ_nat t)
              dsimp [a0]; omega
            · intro h; exact False.elim (h (Finset.mem_univ _))
        have hbot_mem : (∑ j : Fin s, cBot j • bot j) ∈ K_bot :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hK'_mem : (∑ t : Fin q, cK' t • (bK' t).1) ∈ K' :=
          Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (bK' t).2
        have hbot0 : ∑ j : Fin s, cBot j • bot j = 0 := by
          have hmem : (∑ j : Fin s, cBot j • bot j) ∈ K_bot ⊓ K' :=
            ⟨hbot_mem, by
              have heq : ∑ j : Fin s, cBot j • bot j = -(∑ t : Fin q, cK' t • (bK' t).1) :=
                eq_neg_of_add_eq_zero_left hker_sum
              rw [heq]; exact Submodule.neg_mem _ hK'_mem⟩
          rw [hK'.inf_eq_bot, Submodule.mem_bot] at hmem
          exact hmem
        have hK'0 : ∑ t : Fin q, cK' t • bK' t = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          have := hker_sum
          rw [hbot0, zero_add] at this
          exact this
        have hcBot0 : ∀ j, cBot j = 0 := Fintype.linearIndependent_iff.mp hbot_indep cBot hbot0
        have hcK'0 : ∀ t, cK' t = 0 := Fintype.linearIndependent_iff.mp bK'.linearIndependent cK' hK'0
        rintro ⟨j, a⟩
        by_cases hj : j.1 < s
        · let j' : Fin s := ⟨j.1, hj⟩
          have hjeq : j = Fin.castAdd q j' := Fin.ext rfl
          have ha_le : a.1 ≤ ℓ' j' := by
            have ha2 : a.1 < ℓ' j' + 1 := lt_of_lt_of_eq a.2 ((congrArg ℓ hjeq).trans (hℓ_cast j'))
            omega
          rcases Nat.lt_or_eq_of_le ha_le with ha_lt | ha_eq
          · have hpair : (⟨j, a⟩ : Σ j, Fin (ℓ j)) =
                ⟨Fin.castAdd q j', ⟨a.1, by rw [hℓ_cast j']; omega⟩⟩ :=
              Sigma.ext hjeq ((Fin.heq_ext_iff (congrArg ℓ hjeq)).mpr rfl)
            rw [hpair]; exact htop_zero j' ⟨a.1, ha_lt⟩
          · have hpair : (⟨j, a⟩ : Σ j, Fin (ℓ j)) =
                ⟨Fin.castAdd q j', ⟨ℓ' j', by rw [hℓ_cast j']; omega⟩⟩ :=
              Sigma.ext hjeq ((Fin.heq_ext_iff (congrArg ℓ hjeq)).mpr ha_eq)
            rw [hpair]; exact hcBot0 j'
        · let t : Fin q := ⟨j.1 - s, by have := j.2; omega⟩
          have hjeq : j = Fin.natAdd s t := Fin.ext (by dsimp [t]; omega)
          have ha0 : a.1 = 0 := by
            have ha2 : a.1 < 1 := lt_of_lt_of_eq a.2 ((congrArg ℓ hjeq).trans (hℓ_nat t))
            omega
          have hpair : (⟨j, a⟩ : Σ j, Fin (ℓ j)) =
              ⟨Fin.natAdd s t, ⟨0, by rw [hℓ_nat t]; omega⟩⟩ :=
            Sigma.ext hjeq ((Fin.heq_ext_iff (congrArg ℓ hjeq)).mpr ha0)
          rw [hpair]; exact hcK'0 t
      · -- Spanning!
        rw [eq_top_iff]
        intro v _
        let S_span := Submodule.span ℂ
          (Set.range (fun p : Σ j : Fin (s + q), Fin (ℓ j) => (N ^ p.2.1) (u p.1)))
        -- First write `N v ∈ W` in the `W`-basis, and lift to `v₁ ∈ S_span` with `N v₁ = N v`
        have hNv_mem : (⟨N v, LinearMap.mem_range_self N v⟩ : W) ∈
            Submodule.span ℂ (Set.range (fun p : Σ j : Fin s, Fin (ℓ' j) => (NW ^ p.2.1) (w p.1))) := by
          rw [hW_span]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hNv_mem
        obtain ⟨c, hc⟩ := hNv_mem
        let v₁ : V := ∑ p : Σ j : Fin s, Fin (ℓ' j),
          c p • (N ^ p.2.1) (u' p.1)
        have hv₁_mem : v₁ ∈ S_span := by
          apply Submodule.sum_mem; intro p _
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨⟨Fin.castAdd q p.1, ⟨p.2.1, by rw [hℓ_cast p.1]; have := p.2.2; omega⟩⟩, ?_⟩
          dsimp only; rw [hu_cast p.1]
        have hNv₁ : N v₁ = N v := by
          have hc' : (∑ p : Σ j : Fin s, Fin (ℓ' j), (c p • (NW ^ p.2.1) (w p.1)).1) = N v := by
            have h1 := congrArg Subtype.val hc
            simpa only [Submodule.coe_sum] using h1
          rw [← hc']
          dsimp only [v₁]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [map_smul, SetLike.val_smul, hNW_pow, ← Module.End.mul_apply, ← pow_succ',
            pow_succ, Module.End.mul_apply, hu' p.1]
        have hdiff_ker : v - v₁ ∈ LinearMap.ker N := by
          rw [LinearMap.mem_ker, map_sub, hNv₁, sub_self]
        -- Write `⟨v - v₁, hdiff_ker⟩ ∈ K_bot ⊔ K' = ⊤`
        have hmem_sup : (⟨v - v₁, hdiff_ker⟩ : LinearMap.ker N) ∈ K_bot ⊔ K' := by
          rw [hK'.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hmem_sup
        obtain ⟨y1, hy1, y2, hy2, hy12⟩ := hmem_sup
        have hy1_span : y1.1 ∈ S_span := by
          rw [Submodule.mem_span_range_iff_exists_fun] at hy1
          obtain ⟨d, hd⟩ := hy1
          rw [← hd, Submodule.coe_sum]
          apply Submodule.sum_mem; intro j _
          rw [SetLike.val_smul]
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨⟨Fin.castAdd q j, ⟨ℓ' j, by rw [hℓ_cast j]; omega⟩⟩, ?_⟩
          dsimp only; rw [hu_cast j]
        have hy2_span : y2.1 ∈ S_span := by
          have hy2' : (⟨y2, hy2⟩ : K') ∈ Submodule.span ℂ (Set.range bK') := by
            rw [bK'.span_eq]; trivial
          rw [Submodule.mem_span_range_iff_exists_fun] at hy2'
          obtain ⟨d, hd⟩ := hy2'
          have hd' : y2.1 = ∑ t : Fin q, d t • (bK' t).1.1 := by
            have := congrArg (fun z : K' => z.1.1) hd
            simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
          rw [hd']
          apply Submodule.sum_mem; intro t _
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨⟨Fin.natAdd s t, ⟨0, by rw [hℓ_nat t]; omega⟩⟩, ?_⟩
          dsimp only; rw [hu_nat t, pow_zero, Module.End.one_apply]
        have hv_eq : v = v₁ + y1.1 + y2.1 := by
          have h : y1.1 + y2.1 = v - v₁ := congrArg Subtype.val hy12
          rw [show v = v₁ + (v - v₁) by abel, ← h]
          abel
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _ hv₁_mem hy1_span) hy2_span

/-- Every nilpotent endomorphism on an `n`-dimensional complex space is equivalent to `stdShift`
of its column-length partition `colPartOfNilp`. -/
theorem exists_equiv_stdShift {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (N : Module.End ℂ V) (hN : IsNilpotent N) (hn : Module.finrank ℂ V = n) :
    Nonempty { e : V ≃ₗ[ℂ] (Box n (colPartOfNilp N hN hn) → ℂ) //
      ∀ v, e (N v) = stdShift (colPartOfNilp N hN hn) (e v) } := by
  classical
  obtain ⟨r, ℓ, u, hℓ_pos, hℓ_zero, hind, hspan⟩ := exists_jordan_chains N hN
  -- Sort the `r` chain lengths in descending order using `Tuple.sort` on `OrderDual ℕ`
  let σ : Equiv.Perm (Fin r) := Tuple.sort (fun j : Fin r => OrderDual.toDual (ℓ j))
  let ℓs : Fin r → ℕ := fun j => ℓ (σ j)
  let us : Fin r → V := fun j => u (σ j)
  have hℓs_anti : Antitone ℓs := fun a b hab =>
    OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (fun j : Fin r => OrderDual.toDual (ℓ j)) hab)
  have hℓs_pos : ∀ j, 1 ≤ ℓs j := fun j => hℓ_pos (σ j)
  have hℓs_zero : ∀ j, (N ^ (ℓs j)) (us j) = 0 := fun j => hℓ_zero (σ j)
  -- Build the basis `b` indexed by `Σ j : Fin r, Fin (ℓs j)` with reversed order `(N ^ (ℓs j - 1 - k)) (us j)`
  let idxEquiv : (Σ j : Fin r, Fin (ℓs j)) ≃ (Σ j : Fin r, Fin (ℓ j)) :=
    { toFun := fun p => ⟨σ p.1, ⟨ℓs p.1 - 1 - p.2.1, by have := hℓs_pos p.1; have := p.2.2; dsimp only [ℓs] at *; omega⟩⟩
      invFun := fun p => ⟨σ.symm p.1, ⟨ℓ p.1 - 1 - p.2.1, by
        have h1 := hℓ_pos p.1; have h2 := p.2.2
        change ℓ p.1 - 1 - p.2.1 < ℓ (σ (σ.symm p.1))
        rw [Equiv.apply_symm_apply]; omega⟩⟩
      left_inv := fun ⟨j, k⟩ => by
        apply Sigma.ext (σ.symm_apply_apply j)
        exact (Fin.heq_ext_iff (by simp [ℓs])).mpr (by
          have h1 := hℓs_pos j; have h2 := k.2; dsimp [ℓs] at h1 h2 ⊢; omega)
      right_inv := fun ⟨j, k⟩ => by
        apply Sigma.ext (σ.apply_symm_apply j)
        exact (Fin.heq_ext_iff (by simp)).mpr (by
          have h1 := hℓ_pos j; have h2 := k.2; dsimp [ℓs] at *; rw [Equiv.apply_symm_apply]; omega) }
  let bFun : (Σ j : Fin r, Fin (ℓs j)) → V :=
    fun p => (N ^ (ℓs p.1 - 1 - p.2.1)) (us p.1)
  have hbFun_eq : bFun = (fun p : Σ j : Fin r, Fin (ℓ j) => (N ^ p.2.1) (u p.1)) ∘ idxEquiv := by
    funext ⟨j, k⟩; rfl
  let b : Module.Basis (Σ j : Fin r, Fin (ℓs j)) ℂ V :=
    Module.Basis.mk (hbFun_eq ▸ hind.comp idxEquiv idxEquiv.injective) (by
      rw [hbFun_eq, Set.range_comp, idxEquiv.range_eq_univ, Set.image_univ, hspan])
  -- Compute `c := colPartOfNilp N hN hn`: `c k = #{j : Fin r | k < ℓs j}`!
  set c := colPartOfNilp N hN hn
  have hc_eq : ∀ k : ℕ, c.val k = ((Finset.univ : Finset (Fin r)).filter fun j => k < ℓs j).card := by
    -- Compute `finrank (ker N^m) = ∑ j, min (ℓs j) m` directly from the basis `b`!
    have hker_m : ∀ m : ℕ, Module.finrank ℂ (LinearMap.ker (N ^ m)) =
        ∑ j : Fin r, min (ℓs j) m := by
      intro m
      have hker_eq : LinearMap.ker (N ^ m) =
          Submodule.span ℂ (b '' {p : Σ j : Fin r, Fin (ℓs j) | p.2.1 < m}) := by
        ext v
        rw [LinearMap.mem_ker]
        have hv_eq : v = ∑ p : Σ j : Fin r, Fin (ℓs j), (b.repr v p) • b p :=
          (b.sum_repr v).symm
        have hNv : (N ^ m) v = ∑ p : Σ j : Fin r, Fin (ℓs j),
            if h : m ≤ p.2.1 then (b.repr v p) • b ⟨p.1, ⟨p.2.1 - m, by have := p.2.2; omega⟩⟩ else 0 := by
          conv_lhs => rw [hv_eq]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [map_smul]
          have hbp : b p = (N ^ (ℓs p.1 - 1 - p.2.1)) (us p.1) := by simp [b, bFun]
          rw [hbp, ← Module.End.mul_apply, ← pow_add]
          split_ifs with hm
          · have hbp' : b ⟨p.1, ⟨p.2.1 - m, by have := p.2.2; omega⟩⟩ =
                (N ^ (ℓs p.1 - 1 - (p.2.1 - m))) (us p.1) := by simp [b, bFun]
            rw [hbp']
            have hexp : m + (ℓs p.1 - 1 - p.2.1) = ℓs p.1 - 1 - (p.2.1 - m) := by
              have := p.2.2; omega
            rw [hexp]
          · have hge : ℓs p.1 ≤ m + (ℓs p.1 - 1 - p.2.1) := by have := p.2.2; omega
            have heq : m + (ℓs p.1 - 1 - p.2.1) = (m + (ℓs p.1 - 1 - p.2.1) - ℓs p.1) + ℓs p.1 := by omega
            rw [heq, pow_add, Module.End.mul_apply, hℓs_zero p.1, map_zero, smul_zero]
        constructor
        · intro h0
          rw [hNv] at h0
          have hcoeff : ∀ p : Σ j : Fin r, Fin (ℓs j), m ≤ p.2.1 → b.repr v p = 0 := by
            intro p hmp
            let g : (Σ j : Fin r, Fin (ℓs j)) → ℂ := fun q =>
              if h : q.2.1 + m < ℓs q.1 then b.repr v ⟨q.1, ⟨q.2.1 + m, h⟩⟩ else 0
            have hsum_g : ∑ q : Σ j : Fin r, Fin (ℓs j), g q • b q = 0 := by
              rw [← h0]
              symm
              refine Finset.sum_bij_ne_zero
                (fun p _ hp => ⟨p.1, ⟨p.2.1 - m, by have := p.2.2; omega⟩⟩) ?_ ?_ ?_ ?_
              · intro _ _ _; exact Finset.mem_univ _
              · intro p₁ _ hp₁ p₂ _ hp₂ heq
                cases p₁ with | mk j₁ k₁ =>
                cases p₂ with | mk j₂ k₂ =>
                have hm1 : m ≤ k₁.1 := by by_contra h; rw [dif_neg h] at hp₁; exact hp₁ rfl
                have hm2 : m ≤ k₂.1 := by by_contra h; rw [dif_neg h] at hp₂; exact hp₂ rfl
                have h1 : j₁ = j₂ := congrArg Sigma.fst heq
                subst h1
                have h2 : k₁.1 - m = k₂.1 - m := congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2)
                exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by dsimp at *; omega))
              · intro q _ hq
                have hlt : q.2.1 + m < ℓs q.1 := by
                  by_contra h; dsimp [g] at hq; rw [dif_neg h, zero_smul] at hq; exact hq rfl
                let p : Σ j : Fin r, Fin (ℓs j) := ⟨q.1, ⟨q.2.1 + m, hlt⟩⟩
                refine ⟨p, Finset.mem_univ _, ?_, ?_⟩
                · dsimp only [p, g] at hq ⊢; rw [dif_pos hlt] at hq; rw [dif_pos (by omega)]
                  have hpeq : (⟨q.1, ⟨q.2.1 + m - m, by have := q.2.2; omega⟩⟩ : Σ j, Fin (ℓs j)) = q :=
                    Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega))
                  rw [hpeq]; exact hq
                · exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by dsimp [p]; omega))
              · intro p _ hp
                have hmp' : m ≤ p.2.1 := by by_contra h; rw [dif_neg h] at hp; exact hp rfl
                rw [dif_pos hmp']
                dsimp only [g]
                have hlt : p.2.1 - m + m < ℓs p.1 := by have := p.2.2; omega
                rw [dif_pos hlt]
                have hpeq : (⟨p.1, ⟨p.2.1 - m + m, hlt⟩⟩ : Σ j, Fin (ℓs j)) = p :=
                  Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega))
                rw [hpeq]
            have h0g := Fintype.linearIndependent_iff.mp b.linearIndependent g hsum_g
              ⟨p.1, ⟨p.2.1 - m, by have := p.2.2; omega⟩⟩
            dsimp only [g] at h0g
            have hlt : p.2.1 - m + m < ℓs p.1 := by have := p.2.2; omega
            rw [dif_pos hlt] at h0g
            have hpeq : (⟨p.1, ⟨p.2.1 - m + m, hlt⟩⟩ : Σ j, Fin (ℓs j)) = p :=
              Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega))
            rwa [hpeq] at h0g
          rw [hv_eq]
          apply Submodule.sum_mem; intro p _
          by_cases hlt : p.2.1 < m
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hlt, rfl⟩)
          · rw [hcoeff p (Nat.le_of_not_lt hlt), zero_smul]; exact Submodule.zero_mem _
        · intro hmem
          have hrange_eq : b '' {p : Σ j : Fin r, Fin (ℓs j) | p.2.1 < m} =
              Set.range (fun p : {p : Σ j : Fin r, Fin (ℓs j) // p.2.1 < m} => b p.1) := by
            ext w; simp
          rw [hrange_eq, Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨l, rfl⟩ := hmem
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro p _
          have hpm : p.1.2.1 < m := p.2
          rw [map_smul]
          have hbp : b p.1 = (N ^ (ℓs p.1.1 - 1 - p.1.2.1)) (us p.1.1) := by simp [b, bFun]
          rw [hbp, ← Module.End.mul_apply, ← pow_add]
          have hge : ℓs p.1.1 ≤ m + (ℓs p.1.1 - 1 - p.1.2.1) := by have := p.1.2.2; omega
          have heq : m + (ℓs p.1.1 - 1 - p.1.2.1) = (m + (ℓs p.1.1 - 1 - p.1.2.1) - ℓs p.1.1) + ℓs p.1.1 := by omega
          rw [heq, pow_add, Module.End.mul_apply, hℓs_zero p.1.1, map_zero, smul_zero]
      have hrange_eq : b '' {p : Σ j : Fin r, Fin (ℓs j) | p.2.1 < m} =
          Set.range (fun p : {p : Σ j : Fin r, Fin (ℓs j) // p.2.1 < m} => b p.1) := by
        ext v; simp
      have hind_sub : LinearIndependent ℂ
          (fun p : {p : Σ j : Fin r, Fin (ℓs j) // p.2.1 < m} => b p.1) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [hker_eq, hrange_eq, finrank_span_eq_card hind_sub, Fintype.card_subtype,
        Finset.card_filter, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_filter]
      have hbij : ((Finset.univ : Finset (Fin (ℓs j))).filter fun k => k.1 < m).card =
          (Finset.range (min (ℓs j) m)).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter] at hk
          rw [Finset.mem_range]
          exact lt_min k.2 hk.2
        · intro k₁ _ k₂ _ heq; exact Fin.ext heq
        · intro a ha
          rw [Finset.mem_range] at ha
          exact ⟨⟨a, lt_of_lt_of_le ha (min_le_left _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le ha (min_le_right _ _)⟩, rfl⟩
      rw [hbij, Finset.card_range]
    intro k
    dsimp [c, colPartOfNilp, colLenFun]
    rw [hker_m (k + 1), hker_m k]
    have hdiff : ∑ j : Fin r, min (ℓs j) (k + 1) =
        (∑ j : Fin r, min (ℓs j) k) + ((Finset.univ : Finset (Fin r)).filter fun j => k < ℓs j).card := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> omega
    omega
  -- Now construct the explicit bijection `eBox : (Σ j : Fin r, Fin (ℓs j)) ≃ Box n c`!
  have hr_le : r ≤ n := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    have hge : r ≤ ∑ j : Fin r, ℓs j := by
      calc r = ∑ _j : Fin r, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hℓs_pos j
    omega
  have hℓs_le : ∀ j : Fin r, ℓs j ≤ n := by
    intro j
    have hcard := Module.finrank_eq_card_basis b
    rw [Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    have hle := Finset.single_le_sum (f := ℓs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hiff : ∀ (j : Fin r) (k : ℕ), k < ℓs j ↔ j.1 < c.val k := by
    intro j k
    rw [hc_eq k]
    set S := (Finset.univ : Finset (Fin r)).filter fun t => k < ℓs t
    have hdown : ∀ a b : Fin r, b ∈ S → a.1 < b.1 → a ∈ S := by
      intro a b hb hab
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_of_lt_of_le hb (hℓs_anti (Nat.le_of_lt hab))
    constructor
    · intro hj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hsub : (Finset.univ.filter fun t : Fin r => t.1 ≤ j.1) ⊆ S := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rcases Nat.lt_or_eq_of_le ht.2 with hlt | heq
        · exact hdown t j hjS hlt
        · exact (Fin.ext heq) ▸ hjS
      have hcard := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter fun t : Fin r => t.1 ≤ j.1).card = j.1 + 1 := by
        have hbij : (Finset.univ.filter fun t : Fin r => t.1 ≤ j.1).card = (Finset.range (j.1 + 1)).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_filter] at ht; rw [Finset.mem_range]; omega
          · intro t₁ _ t₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      omega
    · intro hj
      by_contra hnot
      have hjnotS : j ∉ S := by simp [S, hnot]
      have hsub : S ⊆ Finset.univ.filter fun t : Fin r => t.1 < j.1 := by
        intro t ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · exact hjnotS ((Fin.ext heq) ▸ ht)
        · exact hjnotS (hdown j t ht hgt)
      have hcard := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter fun t : Fin r => t.1 < j.1).card = j.1 := by
        have hbij : (Finset.univ.filter fun t : Fin r => t.1 < j.1).card = (Finset.range j.1).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_filter] at ht; rw [Finset.mem_range]; exact ht.2
          · intro t₁ _ t₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        rw [hbij, Finset.card_range]
      omega
  let eBox : (Σ j : Fin r, Fin (ℓs j)) ≃ Box n c :=
    { toFun := fun p => ⟨(⟨p.1.1, by have := p.1.2; omega⟩, ⟨p.2.1, by have := p.2.2; have := hℓs_le p.1; omega⟩),
        (hiff p.1 p.2.1).mp p.2.2⟩
      invFun := fun b =>
        have hr_gt : b.1.1.1 < r := by
          have h0 : b.1.1.1 < c.val 0 := lt_of_lt_of_le b.2 (c.antitone (Nat.zero_le _))
          rw [hc_eq 0] at h0
          have hle : ((Finset.univ : Finset (Fin r)).filter fun j => 0 < ℓs j).card ≤ r := by
            calc _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
              _ = r := Finset.card_fin r
          omega
        ⟨⟨b.1.1.1, hr_gt⟩, ⟨b.1.2.1, (hiff ⟨b.1.1.1, hr_gt⟩ b.1.2.1).mpr b.2⟩⟩
      left_inv := fun ⟨j, k⟩ => by apply Sigma.ext <;> [exact Fin.ext rfl; (apply heq_of_eqRec_eq rfl; exact Fin.ext rfl)]
      right_inv := fun b => by apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl }
  let eLin : V ≃ₗ[ℂ] (Box n c → ℂ) :=
    b.repr.trans ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).trans (LinearEquiv.funCongrLeft ℂ ℂ eBox.symm))
  refine ⟨⟨eLin, ?_⟩⟩
  intro v
  ext box
  -- Check on basis vectors `b p`: both sides are linear!
  suffices hlin : ∀ w : V, eLin (N w) = stdShift c (eLin w) from congrFun (hlin v) box
  intro w
  rw [← b.sum_repr w, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  ext bx
  have heLin_b : ∀ (q : Σ j : Fin r, Fin (ℓs j)) (b' : Box n c),
      eLin (b q) b' = if eBox q = b' then 1 else 0 := by
    intro q b'
    dsimp only [eLin, LinearEquiv.trans_apply]
    rw [b.repr_self]
    change (Finsupp.single q (1 : ℂ)) (eBox.symm b') = if eBox q = b' then 1 else 0
    rw [Finsupp.single_apply]
    simp only [Equiv.eq_symm_apply]
  have hNbp : N (b p) = if h : 0 < p.2.1 then
      b ⟨p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩⟩ else 0 := by
    have hbp : b p = (N ^ (ℓs p.1 - 1 - p.2.1)) (us p.1) := by simp [b, bFun]
    rw [hbp, ← Module.End.mul_apply, ← pow_succ']
    split_ifs with hp
    · have hbp' : b ⟨p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩⟩ =
          (N ^ (ℓs p.1 - 1 - (p.2.1 - 1))) (us p.1) := by simp [b, bFun]
      rw [hbp']
      congr 2; have := p.2.2; omega
    · have hp0 : p.2.1 = 0 := Nat.eq_zero_of_not_pos hp
      have hexp : ℓs p.1 - 1 - p.2.1 + 1 = ℓs p.1 := by have := hℓs_pos p.1; omega
      rw [hexp, hℓs_zero p.1]
  rw [hNbp]
  dsimp only [stdShift, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2 h2
  · rw [heLin_b, heLin_b]
    by_cases heq : eBox ⟨p.1, ⟨p.2.1 - 1, by have := p.2.2; omega⟩⟩ = bx
    · rw [if_pos heq, if_pos]
      apply Subtype.ext; apply Prod.ext
      · have h1' := congrArg (fun z : Box n c => z.1.1.1) heq
        exact Fin.ext h1'
      · apply Fin.ext
        have h2' := congrArg (fun z : Box n c => z.1.2.1) heq
        dsimp [eBox] at h2' ⊢; omega
    · rw [if_neg heq, if_neg]
      intro h3; apply heq
      apply Subtype.ext; apply Prod.ext
      · have h1' := congrArg (fun z : Box n c => z.1.1.1) h3
        exact Fin.ext h1'
      · apply Fin.ext
        have h3' := congrArg (fun z : Box n c => z.1.2.1) h3
        dsimp [eBox] at h3' ⊢; omega
  · rw [heLin_b, if_neg]
    intro heq
    apply h2
    have hrow : p.1.1 = bx.1.1.1 := congrArg (fun z : Box n c => z.1.1.1) heq
    have hcol : p.2.1 - 1 = bx.1.2.1 := congrArg (fun z : Box n c => z.1.2.1) heq
    have hlt : bx.1.2.1 + 1 < ℓs p.1 := by have := p.2.2; omega
    refine ⟨lt_of_lt_of_le hlt (hℓs_le p.1), ?_⟩
    rw [← hrow]; exact (hiff p.1 (bx.1.2.1 + 1)).mp hlt
  · rw [map_zero, Pi.zero_apply, heLin_b, if_neg]
    intro h3
    have h3' := congrArg (fun z : Box n c => z.1.2.1) h3
    dsimp [eBox] at h3'
    omega
  · rw [map_zero, Pi.zero_apply]

lemma toLin'_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (Matrix.toLin' M) ^ k = Matrix.toLin' (M ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.toLin'_mul]; rfl

lemma isNilpotent_toLin' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsNilpotent M) :
    IsNilpotent (Matrix.toLin' M) := by
  obtain ⟨m, hm⟩ := hM
  exact ⟨m, by rw [toLin'_pow, hm, map_zero]⟩

def castBoxLinEquiv {n : ℕ} {c₁ c₂ : ColPart n} (h : c₁ = c₂) :
    (Box n c₁ → ℂ) ≃ₗ[ℂ] (Box n c₂ → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (Equiv.cast (congrArg (fun c => Box n c) h.symm))

lemma castBoxLinEquiv_stdShift {n : ℕ} {c₁ c₂ : ColPart n} (h : c₁ = c₂) (v : Box n c₁ → ℂ) :
    castBoxLinEquiv h (stdShift c₁ v) = stdShift c₂ (castBoxLinEquiv h v) := by
  subst h; rfl

/-- Unipotent matrices in `GL_n(ℂ)` with the same column-length partition are conjugate. -/
theorem isConj_of_colPart_eq {n : ℕ} (g h : GeneralLinearGroup (Fin n) ℂ)
    (hg : OMA.S_mo_328145.IsUnipotent g) (hh : OMA.S_mo_328145.IsUnipotent h)
    (heq : colPartOfNilp (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) ℂ) - 1))
        (isNilpotent_toLin' hh) (Module.finrank_fin_fun ℂ) =
      colPartOfNilp (Matrix.toLin' ((g : Matrix (Fin n) (Fin n) ℂ) - 1))
        (isNilpotent_toLin' hg) (Module.finrank_fin_fun ℂ)) :
    IsConj h g := by
  have hNh : IsNilpotent (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) ℂ) - 1)) := isNilpotent_toLin' hh
  have hNg : IsNilpotent (Matrix.toLin' ((g : Matrix (Fin n) (Fin n) ℂ) - 1)) := isNilpotent_toLin' hg
  obtain ⟨⟨eh, heh⟩⟩ := exists_equiv_stdShift _ hNh (Module.finrank_fin_fun ℂ)
  obtain ⟨⟨eg, heg⟩⟩ := exists_equiv_stdShift _ hNg (Module.finrank_fin_fun ℂ)
  let e_tr := castBoxLinEquiv heq
  let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := (eh.trans e_tr).trans eg.symm
  have hL_inter : ∀ v, L (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) ℂ) - 1) v) =
      Matrix.toLin' ((g : Matrix (Fin n) (Fin n) ℂ) - 1) (L v) := by
    intro v
    dsimp only [L, LinearEquiv.trans_apply]
    rw [heh v, castBoxLinEquiv_stdShift heq]
    apply eg.injective
    rw [eg.apply_symm_apply, heg, eg.apply_symm_apply]
  have hL_gh : ∀ v, L (Matrix.toLin' (h : Matrix (Fin n) (Fin n) ℂ) v) =
      Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ) (L v) := by
    intro v
    have h1 := hL_inter v
    simp only [map_sub, Matrix.toLin'_one, LinearMap.sub_apply] at h1
    exact sub_left_inj.mp h1
  let P_mat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
  let Q_mat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (L.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
  have hPQ : P_mat * Q_mat = 1 := by
    dsimp [P_mat, Q_mat]
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    exact LinearMap.toMatrix'_id
  have hQP : Q_mat * P_mat = 1 := by
    dsimp [P_mat, Q_mat]
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    exact LinearMap.toMatrix'_id
  let P : GeneralLinearGroup (Fin n) ℂ := ⟨P_mat, Q_mat, hPQ, hQP⟩
  rw [isConj_iff]
  refine ⟨P, ?_⟩
  apply Units.ext
  change P_mat * (h : Matrix (Fin n) (Fin n) ℂ) * Q_mat = (g : Matrix (Fin n) (Fin n) ℂ)
  have hPh : P_mat * (h : Matrix (Fin n) (Fin n) ℂ) = (g : Matrix (Fin n) (Fin n) ℂ) * P_mat := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    have := hL_gh v
    simpa [P_mat, Matrix.toLin'_mul, LinearMap.comp_apply] using this
  rw [hPh, Matrix.mul_assoc, hPQ, Matrix.mul_one]

/-- Commuting shear automorphism `A(a) = I + ∑_{t < j} a_t T_{j → t}` on `Box (n+1) c → ℂ`
sending `e_{(j, 0)}` to `e_{(j, 0)} + ∑_{t < j} a_t e_{(t, 0)}`. -/
def stdShear {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ) :
    Module.End ℂ (Box (n + 1) c → ℂ) where
  toFun v b :=
    if h : b.1.1.1 < j.1 ∧ j.1 < c.val b.1.2.1 then
      v b + a ⟨b.1.1.1, h.1⟩ * v ⟨(⟨j.1, by
        have hle := c.sum_le_total 1; simp only [Finset.sum_range_one] at hle; omega⟩, b.1.2), h.2⟩
    else v b
  map_add' u v := by
    ext b; dsimp; split_ifs <;> ring
  map_smul' s v := by
    ext b; dsimp; split_ifs <;> simp [mul_left_comm, mul_add]

lemma stdShear_comp_neg {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ) :
    (stdShear c j a).comp (stdShear c j (-a)) = LinearMap.id := by
  apply LinearMap.ext; intro v; funext b
  dsimp [stdShear]
  split_ifs with h1 h2
  · exfalso; exact absurd h2.1 (lt_irrefl _)
  · simp [add_assoc]
  · rfl

lemma stdShear_comm_stdShift {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ) :
    (stdShear c j a).comp (stdShift c) = (stdShift c).comp (stdShear c j a) := by
  apply LinearMap.ext; intro v; funext b
  dsimp only [LinearMap.comp_apply, stdShear, stdShift, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : b.1.1.1 < j.1 ∧ j.1 < c.val b.1.2.1
  · by_cases h2 : b.1.2.1 + 1 < n + 1 ∧ b.1.1.1 < c.val (b.1.2.1 + 1)
    · by_cases h3 : b.1.2.1 + 1 < n + 1 ∧ j.1 < c.val (b.1.2.1 + 1)
      · have h4 : b.1.1.1 < j.1 ∧ j.1 < c.val (b.1.2.1 + 1) := ⟨h1.1, h3.2⟩
        simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4]
      · have h4 : ¬ (b.1.1.1 < j.1 ∧ j.1 < c.val (b.1.2.1 + 1)) := fun h => h3 ⟨h2.1, h.2⟩
        simp only [dif_pos h1, dif_pos h2, dif_neg h3, dif_neg h4, mul_zero, add_zero]
    · have h3 : ¬ (b.1.2.1 + 1 < n + 1 ∧ j.1 < c.val (b.1.2.1 + 1)) := fun h =>
        h2 ⟨h.1, lt_trans h1.1 h.2⟩
      simp only [dif_pos h1, dif_neg h2, dif_neg h3, mul_zero, add_zero]
  · by_cases h2 : b.1.2.1 + 1 < n + 1 ∧ b.1.1.1 < c.val (b.1.2.1 + 1)
    · have h4 : ¬ (b.1.1.1 < j.1 ∧ j.1 < c.val (b.1.2.1 + 1)) := fun h =>
        h1 ⟨h.1, lt_of_lt_of_le h.2 (c.antitone (Nat.le_succ _))⟩
      simp only [dif_neg h1, dif_pos h2, dif_neg h4]
    · simp only [dif_neg h1, dif_neg h2]

lemma ColPart.lt_n_of_lt_val {n : ℕ} (c : ColPart n) {t k : ℕ} (h : t < c.val k) :
    t < n ∧ k < n := by
  have hk : k < n := by
    by_contra hge
    have h0 := c.zero_of_ge k (Nat.le_of_not_lt hge)
    omega
  have h1 : c.val k ≤ c.val 0 := c.antitone (Nat.zero_le k)
  have h2 : c.val 0 ≤ n := by
    have hle := c.sum_le_total 1
    simp only [Finset.sum_range_one] at hle
    exact hle
  exact ⟨by omega, hk⟩

/-- The distinguished box `(j, 0)` in column `0` of `Box (n + 1) c`. -/
def baseBox {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) : Box (n + 1) c :=
  ⟨(⟨j.1, (c.lt_n_of_lt_val j.2).1⟩, ⟨0, Nat.zero_lt_succ n⟩), j.2⟩

/-- Explicit bijection between `Box (n + 1) c \ {(j, 0)}` and `Box n (c.dec j.1 j.2)`
intertwining `stdShift` on the quotient `(Box (n + 1) c → ℂ) / ℂ e_{(j, 0)}`. -/
def quotBoxEquiv {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) :
    {b : Box (n + 1) c // b ≠ baseBox c j} ≃ Box n (c.dec j.1 j.2) :=
  let i₀ : ℕ := c.colIdx j.1
  let m : ℕ := c.val i₀ - 1
  have hspec : i₀ < n + 1 ∧ j.1 < c.val i₀ ∧ c.val (i₀ + 1) ≤ j.1 := c.colIdx_spec j.2
  have hjm : j.1 ≤ m := by dsimp only [m]; omega
  have hdec : ∀ k, (c.dec j.1 j.2).val k = if k = i₀ then m else c.val k := by
    intro k; dsimp only [ColPart.dec, m, i₀]; split_ifs with hk
    · rw [hk]
    · rfl
  have hdec_le : ∀ k, (c.dec j.1 j.2).val k ≤ c.val k := by
    intro k; rw [hdec]; split_ifs with hk
    · rw [hk]; dsimp only [m]; omega
    · exact le_rfl
  { toFun := fun ⟨b, hne⟩ =>
      if h1 : b.1.1.1 < j.1 then
        have ht : b.1.1.1 < (c.dec j.1 j.2).val b.1.2.1 := by
          rw [hdec]; split_ifs
          · omega
          · exact b.2
        ⟨(⟨b.1.1.1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).1⟩,
          ⟨b.1.2.1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).2⟩), ht⟩
      else if h2 : b.1.1.1 = j.1 then
        have hk_pos : 0 < b.1.2.1 := by
          by_contra hk0
          apply hne
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · exact h2
          · dsimp [baseBox]; omega
        have hk_le : b.1.2.1 ≤ i₀ := (c.le_colIdx_iff j.2).mpr (h2 ▸ b.2)
        have ht : m < (c.dec j.1 j.2).val (b.1.2.1 - 1) := by
          rw [hdec, if_neg (by omega)]
          have hanti := c.antitone (show b.1.2.1 - 1 ≤ i₀ by omega)
          dsimp only [m] at *; omega
        ⟨(⟨m, ((c.dec j.1 j.2).lt_n_of_lt_val ht).1⟩,
          ⟨b.1.2.1 - 1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).2⟩), ht⟩
      else if h3 : b.1.1.1 ≤ m then
        have ht : b.1.1.1 - 1 < (c.dec j.1 j.2).val b.1.2.1 := by
          rw [hdec]; split_ifs
          · omega
          · have := b.2; omega
        ⟨(⟨b.1.1.1 - 1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).1⟩,
          ⟨b.1.2.1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).2⟩), ht⟩
      else
        have ht : b.1.1.1 < (c.dec j.1 j.2).val b.1.2.1 := by
          rw [hdec]; split_ifs with hki
          · exfalso; have := b.2; rw [hki] at this; dsimp [m] at h3; omega
          · exact b.2
        ⟨(⟨b.1.1.1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).1⟩,
          ⟨b.1.2.1, ((c.dec j.1 j.2).lt_n_of_lt_val ht).2⟩), ht⟩
    invFun := fun b' =>
      if h1 : b'.1.1.1 < j.1 then
        have ht : b'.1.1.1 < c.val b'.1.2.1 := lt_of_lt_of_le b'.2 (hdec_le _)
        ⟨⟨(⟨b'.1.1.1, (c.lt_n_of_lt_val ht).1⟩, ⟨b'.1.2.1, (c.lt_n_of_lt_val ht).2⟩), ht⟩,
          fun heq => by have := congrArg (fun z : Box (n + 1) c => z.1.1.1) heq; dsimp [baseBox] at this; omega⟩
      else if h2 : b'.1.1.1 < m then
        have hk_le : b'.1.2.1 ≤ i₀ := by
          by_contra hgt
          have hanti := c.antitone (show i₀ + 1 ≤ b'.1.2.1 by omega)
          have hb' := b'.2; rw [hdec, if_neg (by omega)] at hb'
          omega
        have ht : b'.1.1.1 + 1 < c.val b'.1.2.1 := by
          have hanti := c.antitone hk_le
          dsimp only [m] at h2 ⊢; omega
        ⟨⟨(⟨b'.1.1.1 + 1, (c.lt_n_of_lt_val ht).1⟩, ⟨b'.1.2.1, (c.lt_n_of_lt_val ht).2⟩), ht⟩,
          fun heq => by have := congrArg (fun z : Box (n + 1) c => z.1.1.1) heq; dsimp [baseBox] at this; omega⟩
      else if h3 : b'.1.1.1 = m then
        have hk_lt : b'.1.2.1 < i₀ := by
          by_contra hge
          have hanti := (c.dec j.1 j.2).antitone (show i₀ ≤ b'.1.2.1 by omega)
          have hb' := b'.2
          rw [hdec i₀, if_pos rfl] at hanti
          omega
        have ht : j.1 < c.val (b'.1.2.1 + 1) := by
          have hanti := c.antitone (show b'.1.2.1 + 1 ≤ i₀ by omega)
          omega
        ⟨⟨(⟨j.1, (c.lt_n_of_lt_val ht).1⟩, ⟨b'.1.2.1 + 1, (c.lt_n_of_lt_val ht).2⟩), ht⟩,
          fun heq => by have := congrArg (fun z : Box (n + 1) c => z.1.2.1) heq; dsimp [baseBox] at this; omega⟩
      else
        have ht : b'.1.1.1 < c.val b'.1.2.1 := lt_of_lt_of_le b'.2 (hdec_le _)
        ⟨⟨(⟨b'.1.1.1, (c.lt_n_of_lt_val ht).1⟩, ⟨b'.1.2.1, (c.lt_n_of_lt_val ht).2⟩), ht⟩,
          fun heq => by have := congrArg (fun z : Box (n + 1) c => z.1.1.1) heq; dsimp [baseBox] at this; omega⟩
    left_inv := fun ⟨b, hne⟩ => by
      dsimp only
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · by_cases h1 : b.1.1.1 < j.1
        · rw [dif_pos h1]; dsimp only; rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : b.1.1.1 = j.1
          · rw [dif_pos h2]; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; exact h2.symm
          · rw [dif_neg h2]
            by_cases h3 : b.1.1.1 ≤ m
            · rw [dif_pos h3]; dsimp only
              rw [dif_neg (by omega), dif_pos (by omega)]; dsimp only; omega
            · rw [dif_neg h3]; dsimp only
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      · by_cases h1 : b.1.1.1 < j.1
        · rw [dif_pos h1]; dsimp only; rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : b.1.1.1 = j.1
          · rw [dif_pos h2]; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; dsimp only
            have hk_pos : 0 < b.1.2.1 := by
              by_contra hk0; apply hne; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
              · exact h2
              · dsimp [baseBox]; omega
            omega
          · rw [dif_neg h2]
            by_cases h3 : b.1.1.1 ≤ m
            · rw [dif_pos h3]; dsimp only
              rw [dif_neg (by omega), dif_pos (by omega)]
            · rw [dif_neg h3]; dsimp only
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    right_inv := fun b' => by
      dsimp only
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · by_cases h1 : b'.1.1.1 < j.1
        · rw [dif_pos h1]; dsimp only; rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : b'.1.1.1 < m
          · rw [dif_pos h2]; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; dsimp only; omega
          · rw [dif_neg h2]
            by_cases h3 : b'.1.1.1 = m
            · rw [dif_pos h3]; dsimp only
              rw [dif_neg (by omega), dif_pos rfl]; exact h3.symm
            · rw [dif_neg h3]; dsimp only
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      · by_cases h1 : b'.1.1.1 < j.1
        · rw [dif_pos h1]; dsimp only; rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : b'.1.1.1 < m
          · rw [dif_pos h2]; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          · rw [dif_neg h2]
            by_cases h3 : b'.1.1.1 = m
            · rw [dif_pos h3]; dsimp only
              rw [dif_neg (by omega), dif_pos rfl]; dsimp only; omega
            · rw [dif_neg h3]; dsimp only
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] }

/-- Matrix of `stdShift c` in the standard basis of `Box n c → ℂ`. -/
def stdShiftMat {n : ℕ} (c : ColPart n) : Matrix (Box n c) (Box n c) ℂ :=
  fun b₁ b₂ => if b₁.1.1 = b₂.1.1 ∧ b₂.1.2.1 = b₁.1.2.1 + 1 then 1 else 0

lemma mulVec_stdShiftMat {n : ℕ} (c : ColPart n) (v : Box n c → ℂ) :
    Matrix.mulVec (stdShiftMat c) v = stdShift c v := by
  ext b₁
  simp only [Matrix.mulVec, dotProduct, stdShiftMat, stdShift, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · let b₂ : Box n c := ⟨(b₁.1.1, ⟨b₁.1.2.1 + 1, h.1⟩), h.2⟩
    rw [Finset.sum_eq_single b₂]
    · simp [b₂]
    · intro x _ hne
      have hcond : ¬ (b₁.1.1 = x.1.1 ∧ x.1.2.1 = b₁.1.2.1 + 1) := by
        intro ⟨hr, hc⟩
        apply hne
        apply Subtype.ext; apply Prod.ext
        · exact hr.symm
        · exact Fin.ext hc
      rw [if_neg hcond, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · apply Finset.sum_eq_zero
    intro x _
    have hcond : ¬ (b₁.1.1 = x.1.1 ∧ x.1.2.1 = b₁.1.2.1 + 1) := by
      intro ⟨hr, hc⟩
      apply h
      refine ⟨by have := x.1.2.2; omega, ?_⟩
      rw [hr, ← hc]; exact x.2
    rw [if_neg hcond, zero_mul]

lemma stdShiftMat_baseBox {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (b : Box (n + 1) c) :
    stdShiftMat c b (baseBox c j) = 0 := by
  dsimp [stdShiftMat, baseBox]
  simp

lemma stdShiftMat_quotBoxEquiv {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (b₁ b₂ : Box n (c.dec j.1 j.2)) :
    stdShiftMat c ((quotBoxEquiv c j).symm b₁).1 ((quotBoxEquiv c j).symm b₂).1 =
      stdShiftMat (c.dec j.1 j.2) b₁ b₂ := by
  dsimp only [stdShiftMat]
  set i₀ := c.colIdx j.1
  set m := c.val i₀ - 1
  have hspec := c.colIdx_spec j.2
  have hjm : j.1 ≤ m := by dsimp [m, i₀]; omega
  suffices hiff :
      (((quotBoxEquiv c j).symm b₁).1.1.1.1 = ((quotBoxEquiv c j).symm b₂).1.1.1.1 ∧
       ((quotBoxEquiv c j).symm b₂).1.1.2.1 = ((quotBoxEquiv c j).symm b₁).1.1.2.1 + 1) ↔
      (b₁.1.1.1 = b₂.1.1.1 ∧ b₂.1.2.1 = b₁.1.2.1 + 1) by
    have hiff' :
        (((quotBoxEquiv c j).symm b₁).1.1.1 = ((quotBoxEquiv c j).symm b₂).1.1.1 ∧
         ((quotBoxEquiv c j).symm b₂).1.1.2.1 = ((quotBoxEquiv c j).symm b₁).1.1.2.1 + 1) ↔
        (b₁.1.1 = b₂.1.1 ∧ b₂.1.2.1 = b₁.1.2.1 + 1) := by
      simp only [Fin.ext_iff]; exact hiff
    by_cases h : b₁.1.1 = b₂.1.1 ∧ b₂.1.2.1 = b₁.1.2.1 + 1
    · rw [if_pos (hiff'.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff'.mp h')), if_neg h]
  dsimp only [quotBoxEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> dsimp only <;> omega

/-- Matrix of `stdShear c j a` in the standard basis of `Box (n + 1) c → ℂ`. -/
def stdShearMat {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ) :
    Matrix (Box (n + 1) c) (Box (n + 1) c) ℂ :=
  fun b₁ b₂ =>
    (if b₁ = b₂ then 1 else 0) +
    if h : b₁.1.1.1 < j.1 ∧ b₂.1.1.1 = j.1 ∧ b₁.1.2 = b₂.1.2 then a ⟨b₁.1.1.1, h.1⟩ else 0

lemma mulVec_stdShearMat {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ)
    (v : Box (n + 1) c → ℂ) :
    Matrix.mulVec (stdShearMat c j a) v = stdShear c j a v := by
  ext b₁
  simp only [Matrix.mulVec, dotProduct, stdShearMat, add_mul, Finset.sum_add_distrib,
    stdShear, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ b₂ : Box (n + 1) c, (if b₁ = b₂ then (1 : ℂ) else 0) * v b₂ = v b₁ := by
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro x _ hne; rw [if_neg (Ne.symm hne), zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [h1]
  split_ifs with h
  · let b₂ : Box (n + 1) c := ⟨(⟨j.1, (c.lt_n_of_lt_val j.2).1⟩, b₁.1.2), h.2⟩
    have h2 : ∑ x : Box (n + 1) c,
        (if h' : b₁.1.1.1 < j.1 ∧ x.1.1.1 = j.1 ∧ b₁.1.2 = x.1.2 then a ⟨b₁.1.1.1, h'.1⟩ else 0) * v x =
        a ⟨b₁.1.1.1, h.1⟩ * v b₂ := by
      rw [Finset.sum_eq_single b₂]
      · rw [dif_pos ⟨h.1, rfl, rfl⟩]
      · intro x _ hne
        have hcond : ¬ (b₁.1.1.1 < j.1 ∧ x.1.1.1 = j.1 ∧ b₁.1.2 = x.1.2) := by
          intro ⟨_, hr, hc⟩
          apply hne; apply Subtype.ext; apply Prod.ext
          · exact Fin.ext hr
          · exact hc.symm
        rw [dif_neg hcond, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [h2]
  · have h2 : ∑ x : Box (n + 1) c,
        (if h' : b₁.1.1.1 < j.1 ∧ x.1.1.1 = j.1 ∧ b₁.1.2 = x.1.2 then a ⟨b₁.1.1.1, h'.1⟩ else 0) * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hcond : ¬ (b₁.1.1.1 < j.1 ∧ x.1.1.1 = j.1 ∧ b₁.1.2 = x.1.2) := by
        intro ⟨h1', hr, hc⟩
        apply h
        refine ⟨h1', ?_⟩
        rw [← hr, hc]; exact x.2
      rw [dif_neg hcond, zero_mul]
    rw [h2, add_zero]

lemma stdShearMat_mul_neg {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ) :
    stdShearMat c j a * stdShearMat c j (-a) = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v; funext b
  have h := congrFun (congrArg (fun f => f v) (stdShear_comp_neg c j a)) b
  simpa only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply,
    mulVec_stdShearMat, Matrix.toLin'_one, Module.End.one_apply, LinearMap.id_apply] using h

lemma stdShearMat_comm_stdShiftMat {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) (a : Fin j.1 → ℂ) :
    stdShearMat c j a * stdShiftMat c = stdShiftMat c * stdShearMat c j a := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v; funext b
  have h := congrFun (congrArg (fun f => f v) (stdShear_comm_stdShift c j a)) b
  simpa only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply,
    mulVec_stdShearMat, mulVec_stdShiftMat] using h

lemma continuous_stdShearMat {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0)) :
    Continuous (fun a : Fin j.1 → ℂ => stdShearMat c j a) := by
  apply continuous_pi; intro b₁
  apply continuous_pi; intro b₂
  dsimp only [stdShearMat]
  apply Continuous.add continuous_const
  split_ifs with h
  · exact continuous_apply (⟨b₁.1.1.1, h.1⟩ : Fin j.1)
  · exact continuous_const

end MO328145

-- ===== MO328145/Paving.lean =====

namespace MO328145

open Matrix Topology Filter
open scoped Matrix

/-! ## Section 1: Continuous Orthogonal Projection Calculus -/

section OrthProj

/-- A matrix `P : Matrix I I ℂ` is an orthogonal projection if it is Hermitian and idempotent. -/
def IsOrthProj {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

lemma continuous_matrix_conjTranspose {I : Type} :
    Continuous (fun M : Matrix I I ℂ => Mᴴ) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

lemma continuous_matrix_mul {I : Type} [Fintype I] {T : Type*} [TopologicalSpace T]
    {f g : T → Matrix I I ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => f t * g t) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ =>
    (((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg)))

lemma continuous_matrix_det {I : Type} [Fintype I] [DecidableEq I] :
    Continuous (fun M : Matrix I I ℂ => M.det) := by
  have heq : (fun M : Matrix I I ℂ => M.det) =
      fun M => ∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℂ) * ∏ i : I, M (σ i) i := by
    funext M
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).comp (continuous_apply (σ i)))

lemma continuous_matrix_adjugate {I : Type} [Fintype I] [DecidableEq I] :
    Continuous (fun M : Matrix I I ℂ => M.adjugate) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  have heq : (fun M : Matrix I I ℂ => M.adjugate i j) =
      fun M => (M.updateRow j (Pi.single i 1)).det := by
    funext M; exact Matrix.adjugate_apply M i j
  rw [heq]
  refine continuous_matrix_det.comp ?_
  apply continuous_pi; intro r
  apply continuous_pi; intro c
  by_cases hr : r = j
  · subst hr
    have : (fun M : Matrix I I ℂ => M.updateRow r (Pi.single i (1 : ℂ)) r c) =
        fun (_ : Matrix I I ℂ) => (Pi.single i (1 : ℂ) : I → ℂ) c := by
      funext M; simp [Matrix.updateRow_self]
    rw [this]; exact continuous_const
  · have : (fun M : Matrix I I ℂ => M.updateRow j (Pi.single i (1 : ℂ)) r c) =
        fun M : Matrix I I ℂ => M r c := by
      funext M; simp [Matrix.updateRow_ne hr]
    rw [this]; exact (continuous_apply c).comp (continuous_apply r)

lemma continuous_matrix_inv {I : Type} [Fintype I] [DecidableEq I] {T : Type*} [TopologicalSpace T]
    {f : T → Matrix I I ℂ} (hf : Continuous f) (hdet : ∀ t, IsUnit (f t).det) :
    Continuous (fun t => (f t)⁻¹) := by
  have heq : (fun t => (f t)⁻¹) = fun t => ((f t).det)⁻¹ • (f t).adjugate := by
    funext t
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  have hdet_ne : ∀ t, (f t).det ≠ 0 := fun t => (hdet t).ne_zero
  exact ((continuous_matrix_det.comp hf).inv₀ hdet_ne).mul
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_matrix_adjugate.comp hf)))

lemma isClosed_isOrthProj {I : Type} [Fintype I] [DecidableEq I] :
    IsClosed {P : Matrix I I ℂ | IsOrthProj P} :=
  (isClosed_eq continuous_matrix_conjTranspose continuous_id).inter
    (isClosed_eq (continuous_matrix_mul continuous_id continuous_id) continuous_id)

lemma star_dotProduct_self_re {I : Type} [Fintype I] (w : I → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i : I, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma star_dotProduct_self_im {I : Type} [Fintype I] (w : I → ℂ) :
    (star w ⬝ᵥ w).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_eq_zero; intro i _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]

lemma star_dotProduct_self_nonneg {I : Type} [Fintype I] (w : I → ℂ) :
    0 ≤ (star w ⬝ᵥ w).re := by
  rw [star_dotProduct_self_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma star_dotProduct_self_re_eq_zero {I : Type} [Fintype I] {w : I → ℂ}
    (h : (star w ⬝ᵥ w).re = 0) : w = 0 := by
  rw [star_dotProduct_self_re] at h
  funext i
  have h0 : ‖w i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖w j‖).mp h i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

lemma norm_entry_le_one_of_isOrthProj {I : Type} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} (hP : IsOrthProj P) (a b : I) : ‖P a b‖ ≤ 1 := by
  have hsum : ∑ x : I, ‖P a x‖ ^ 2 = (P a a).re := by
    have hmul : (P * P) a a = P a a := congrFun (congrFun hP.2 a) a
    rw [← hmul, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hstar : P x a = star (P a x) := by
      have h1 := congrFun (congrFun hP.1 x) a
      simpa [Matrix.conjTranspose_apply] using h1.symm
    rw [hstar, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have ha_le : ‖P a a‖ ^ 2 ≤ (P a a).re := by
    rw [← hsum]
    exact Finset.single_le_sum (fun x _ => sq_nonneg ‖P a x‖) (Finset.mem_univ a)
  have hre_le : (P a a).re ≤ ‖P a a‖ := Complex.re_le_norm (P a a)
  have ha_le1 : ‖P a a‖ ≤ 1 := by nlinarith [norm_nonneg (P a a)]
  have hb_sq : ‖P a b‖ ^ 2 ≤ 1 := by
    have hle : ‖P a b‖ ^ 2 ≤ (P a a).re := by
      rw [← hsum]
      exact Finset.single_le_sum (fun x _ => sq_nonneg ‖P a x‖) (Finset.mem_univ b)
    linarith
  nlinarith [norm_nonneg (P a b)]

variable {I : Type} [Fintype I] [DecidableEq I]

lemma IsOrthProj.mulVec_eq_self_iff {P : Matrix I I ℂ} (hP : IsOrthProj P) (v : I → ℂ) :
    P.mulVec v = v ↔ v ∈ LinearMap.range (Matrix.toLin' P) := by
  constructor
  · intro hv; exact ⟨v, hv⟩
  · rintro ⟨w, rfl⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP.2]

lemma IsOrthProj.eq_of_range_eq {P Q : Matrix I I ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hr : LinearMap.range (Matrix.toLin' P) = LinearMap.range (Matrix.toLin' Q)) : P = Q := by
  have hPQ : P * Q = Q := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    have hv : Q.mulVec v ∈ LinearMap.range (Matrix.toLin' P) := hr ▸ ⟨v, rfl⟩
    have h1 := (hP.mulVec_eq_self_iff _).mpr hv
    simpa [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.mulVec_mulVec] using congrFun h1 i
  have hQP : Q * P = P := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    have hv : P.mulVec v ∈ LinearMap.range (Matrix.toLin' Q) := hr.symm ▸ ⟨v, rfl⟩
    have h1 := (hQ.mulVec_eq_self_iff _).mpr hv
    simpa [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.mulVec_mulVec] using congrFun h1 i
  calc P = Q * P := hQP.symm
    _ = Qᴴ * Pᴴ := by rw [hQ.1, hP.1]
    _ = (P * Q)ᴴ := (Matrix.conjTranspose_mul P Q).symm
    _ = Qᴴ := by rw [hPQ]
    _ = Q := hQ.1

lemma IsOrthProj.mul_eq_left_iff {P Q : Matrix I I ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    P * Q = P ↔ LinearMap.range (Matrix.toLin' P) ≤ LinearMap.range (Matrix.toLin' Q) := by
  have hsymm : P * Q = P ↔ Q * P = P := by
    constructor <;> intro h
    · calc Q * P = Qᴴ * Pᴴ := by rw [hQ.1, hP.1]
        _ = (P * Q)ᴴ := (Matrix.conjTranspose_mul P Q).symm
        _ = Pᴴ := by rw [h]
        _ = P := hP.1
    · calc P * Q = Pᴴ * Qᴴ := by rw [hP.1, hQ.1]
        _ = (Q * P)ᴴ := (Matrix.conjTranspose_mul Q P).symm
        _ = Pᴴ := by rw [h]
        _ = P := hP.1
  rw [hsymm]
  constructor
  · intro hQP v hv
    obtain ⟨w, rfl⟩ := hv
    refine ⟨P.mulVec w, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hQP]
  · intro hle
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    have hv : P.mulVec v ∈ LinearMap.range (Matrix.toLin' Q) := hle ⟨v, rfl⟩
    have h1 := (hQ.mulVec_eq_self_iff _).mpr hv
    simpa [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.mulVec_mulVec] using congrFun h1 i

lemma IsOrthProj.invariance_iff {P M : Matrix I I ℂ} (hP : IsOrthProj P) :
    (1 - P) * M * P = 0 ↔
      ∀ v ∈ LinearMap.range (Matrix.toLin' P), M.mulVec v ∈ LinearMap.range (Matrix.toLin' P) := by
  constructor
  · intro h0 v hv
    rw [← hP.mulVec_eq_self_iff] at hv ⊢
    have h1 := congrArg (fun X : Matrix I I ℂ => X.mulVec v) h0
    simp only [Matrix.zero_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv,
      Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    exact (sub_eq_zero.mp h1).symm
  · intro hinv
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    have hv : P.mulVec v ∈ LinearMap.range (Matrix.toLin' P) := ⟨v, rfl⟩
    have hMv := (hP.mulVec_eq_self_iff _).mpr (hinv _ hv)
    have h1 : ((1 - P) * M * P).mulVec v = 0 := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, hMv, sub_self]
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, h1]

lemma IsOrthProj.trace_eq_finrank {P : Matrix I I ℂ} (hP : IsOrthProj P) :
    P.trace = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) : ℂ) := by
  set S := LinearMap.range (Matrix.toLin' P)
  set K := LinearMap.ker (Matrix.toLin' P)
  have hcompl : IsCompl S K := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v ⟨hvS, hvK⟩
      have h1 : P.mulVec v = v := (hP.mulVec_eq_self_iff v).mpr hvS
      have h2 : P.mulVec v = 0 := LinearMap.mem_ker.mp hvK
      exact h1.symm.trans h2
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨P.mulVec v, ⟨v, rfl⟩, v - P.mulVec v, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.2, sub_self]
  let e : (↥S × ↥K) ≃ₗ[ℂ] (I → ℂ) := Submodule.prodEquivOfIsCompl S K hcompl
  have hconj : e.symm.toLinearMap.comp ((Matrix.toLin' P).comp e.toLinearMap) =
      LinearMap.prodMap LinearMap.id 0 := by
    apply LinearMap.ext; rintro ⟨s, k⟩
    apply e.injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change P.mulVec (s.1 + k.1) = s.1 + 0
    rw [Matrix.mulVec_add, (hP.mulVec_eq_self_iff s.1).mpr s.2,
      show P.mulVec k.1 = 0 from LinearMap.mem_ker.mp k.2]
  have htr1 : P.trace = LinearMap.trace ℂ (I → ℂ) (Matrix.toLin' P) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)]
    congr 1
    ext i j
    simp [Matrix.toLin'_apply, Matrix.mulVec_single]
  have htr2 : LinearMap.trace ℂ (I → ℂ) (Matrix.toLin' P) =
      LinearMap.trace ℂ (↥S × ↥K) (LinearMap.prodMap LinearMap.id 0) := by
    rw [← hconj]
    exact (LinearMap.trace_conj' (Matrix.toLin' P) e.symm).symm
  rw [htr1, htr2]
  let b := (Module.finBasis ℂ S).prod (Module.finBasis ℂ K)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply]
  have hS : ∑ i : Fin (Module.finrank ℂ S),
      LinearMap.toMatrix b b (LinearMap.prodMap LinearMap.id 0) (Sum.inl i) (Sum.inl i) =
      (Module.finrank ℂ S : ℂ) := by
    calc _ = ∑ _i : Fin (Module.finrank ℂ S), (1 : ℂ) := by
          apply Finset.sum_congr rfl; intro i _
          rw [LinearMap.toMatrix_apply]
          have hb : LinearMap.prodMap (LinearMap.id : S →ₗ[ℂ] S) (0 : K →ₗ[ℂ] K) (b (Sum.inl i)) =
              b (Sum.inl i) := by
            simp [b, Module.Basis.prod_apply]
          rw [hb, b.repr_self, Finsupp.single_eq_same]
      _ = (Module.finrank ℂ S : ℂ) := by simp
  have hK : ∑ j : Fin (Module.finrank ℂ K),
      LinearMap.toMatrix b b (LinearMap.prodMap LinearMap.id 0) (Sum.inr j) (Sum.inr j) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [LinearMap.toMatrix_apply]
    have hb : LinearMap.prodMap (LinearMap.id : S →ₗ[ℂ] S) (0 : K →ₗ[ℂ] K) (b (Sum.inr j)) = 0 := by
      simp [b, Module.Basis.prod_apply]
    rw [hb, map_zero, Finsupp.zero_apply]
  rw [hS, hK, add_zero]

/-- Positive definite Gram matrix `G(A, P) = P A^* A P + (1 - P)` for transporting
an orthogonal projection `P` along an invertible matrix `A`. -/
def gramMat (A P : Matrix I I ℂ) : Matrix I I ℂ :=
  P * Aᴴ * A * P + (1 - P)

/-- Continuous orthogonal projection onto `A(range P)`. -/
noncomputable def pushProj (A P : Matrix I I ℂ) : Matrix I I ℂ :=
  A * P * (gramMat A P)⁻¹ * P * Aᴴ

lemma isUnit_det_gramMat {A P : Matrix I I ℂ} (hA : IsUnit A.det) (hP : IsOrthProj P) :
    IsUnit (gramMat A P).det := by
  have hinj : Function.Injective (Matrix.toLin' (gramMat A P)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    have hdot : (star v ⬝ᵥ (gramMat A P).mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    have h1 : star v ⬝ᵥ (P * Aᴴ * A * P).mulVec v =
        star ((A * P).mulVec v) ⬝ᵥ (A * P).mulVec v := by
      have hs : star ((A * P).mulVec v) = star v ᵥ* (P * Aᴴ) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, hP.1]
      rw [hs, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : star v ⬝ᵥ (1 - P).mulVec v =
        star ((1 - P).mulVec v) ⬝ᵥ (1 - P).mulVec v := by
      have h1P_herm : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hP.1]
      have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hP.2]; abel
      have hs : star ((1 - P).mulVec v) = star v ᵥ* (1 - P) := by
        rw [Matrix.star_mulVec, h1P_herm]
      rw [hs, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1P_idem]
    have hexp : star v ⬝ᵥ (gramMat A P).mulVec v =
        star ((A * P).mulVec v) ⬝ᵥ (A * P).mulVec v +
        star ((1 - P).mulVec v) ⬝ᵥ (1 - P).mulVec v := by
      dsimp only [gramMat]
      rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
    rw [hexp, Complex.add_re] at hdot
    have hnn1 := star_dotProduct_self_nonneg ((A * P).mulVec v)
    have hnn2 := star_dotProduct_self_nonneg ((1 - P).mulVec v)
    have hAP0 : (A * P).mulVec v = 0 := star_dotProduct_self_re_eq_zero (by linarith)
    have h1P0 : (1 - P).mulVec v = 0 := star_dotProduct_self_re_eq_zero (by linarith)
    have hPv0 : P.mulVec v = 0 := by
      have hmul : (A⁻¹ * (A * P)).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hAP0, Matrix.mulVec_zero]
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul] at hmul
      exact hmul
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv0, sub_zero] at h1P0
    exact h1P0
  have hbij : Function.Bijective (Matrix.toLin' (gramMat A P)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (Matrix.toLin' (gramMat A P)) hbij
  let B : Matrix I I ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hBG : B * gramMat A P = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    have h1 := e.symm_apply_apply v
    simpa [B, Matrix.toLin'_mul, LinearMap.comp_apply, e] using congrFun h1 i
  exact Matrix.isUnit_det_of_left_inverse hBG

lemma gramMat_mul_proj {A P : Matrix I I ℂ} (hP : IsOrthProj P) :
    gramMat A P * P = P * Aᴴ * A * P := by
  dsimp only [gramMat]
  rw [add_mul, Matrix.mul_assoc, hP.2, sub_mul, one_mul, hP.2, sub_self, add_zero]

lemma gramMat_conjTranspose {A P : Matrix I I ℂ} (hP : IsOrthProj P) :
    (gramMat A P)ᴴ = gramMat A P := by
  dsimp only [gramMat]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.1, Matrix.mul_assoc]

lemma isOrthProj_pushProj {A P : Matrix I I ℂ} (hA : IsUnit A.det) (hP : IsOrthProj P) :
    IsOrthProj (pushProj A P) := by
  have hG := isUnit_det_gramMat hA hP
  constructor
  · dsimp only [pushProj]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, gramMat_conjTranspose hP, hP.1, Matrix.mul_assoc]
  · dsimp only [pushProj]
    calc (A * P * (gramMat A P)⁻¹ * P * Aᴴ) * (A * P * (gramMat A P)⁻¹ * P * Aᴴ)
        = A * P * (gramMat A P)⁻¹ * (P * Aᴴ * A * P) * (gramMat A P)⁻¹ * P * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = A * P * (gramMat A P)⁻¹ * (gramMat A P * P) * (gramMat A P)⁻¹ * P * Aᴴ := by
          rw [← gramMat_mul_proj hP]
      _ = A * P * ((gramMat A P)⁻¹ * gramMat A P) * P * (gramMat A P)⁻¹ * P * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = A * P * P * (gramMat A P)⁻¹ * P * Aᴴ := by
          rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
      _ = A * P * (gramMat A P)⁻¹ * P * Aᴴ := by
          rw [Matrix.mul_assoc A P P, hP.2]

lemma range_pushProj {A P : Matrix I I ℂ} (hA : IsUnit A.det) (hP : IsOrthProj P) :
    LinearMap.range (Matrix.toLin' (pushProj A P)) =
      Submodule.map (Matrix.toLin' A) (LinearMap.range (Matrix.toLin' P)) := by
  have hG := isUnit_det_gramMat hA hP
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨P.mulVec (((gramMat A P)⁻¹ * P * Aᴴ).mulVec v), ⟨_, rfl⟩, ?_⟩
    simp only [pushProj, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨w, hw, rfl⟩
    have hPw : P.mulVec w = w := (hP.mulVec_eq_self_iff w).mpr hw
    refine ⟨A.mulVec w, ?_⟩
    change (pushProj A P).mulVec (A.mulVec w) = A.mulVec w
    calc (A * P * (gramMat A P)⁻¹ * P * Aᴴ).mulVec (A.mulVec w)
        = (A * P * (gramMat A P)⁻¹ * P * Aᴴ).mulVec (A.mulVec (P.mulVec w)) := by rw [hPw]
      _ = (A * P * (gramMat A P)⁻¹ * (P * Aᴴ * A * P)).mulVec w := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (A * P * (gramMat A P)⁻¹ * (gramMat A P * P)).mulVec w := by
          rw [← gramMat_mul_proj hP]
      _ = (A * P * ((gramMat A P)⁻¹ * gramMat A P) * P).mulVec w := by
          simp only [Matrix.mul_assoc]
      _ = (A * P).mulVec w := by
          rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, Matrix.mul_assoc, hP.2]
      _ = A.mulVec w := by rw [← Matrix.mulVec_mulVec, hPw]

lemma pushProj_one {P : Matrix I I ℂ} (hP : IsOrthProj P) : pushProj 1 P = P := by
  have h1 : IsUnit (1 : Matrix I I ℂ).det := by simp
  apply (isOrthProj_pushProj h1 hP).eq_of_range_eq hP
  rw [range_pushProj h1 hP, Matrix.toLin'_one, Submodule.map_id]

lemma pushProj_mul {A B P : Matrix I I ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hP : IsOrthProj P) : pushProj (A * B) P = pushProj A (pushProj B P) := by
  have hAB : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
  have hBP : IsOrthProj (pushProj B P) := isOrthProj_pushProj hB hP
  apply (isOrthProj_pushProj hAB hP).eq_of_range_eq (isOrthProj_pushProj hA hBP)
  rw [range_pushProj hAB hP, range_pushProj hA hBP, range_pushProj hB hP,
    Matrix.toLin'_mul, Submodule.map_comp]

lemma trace_pushProj {A P : Matrix I I ℂ} (hA : IsUnit A.det) (hP : IsOrthProj P) :
    (pushProj A P).trace = P.trace := by
  have hAP := isOrthProj_pushProj hA hP
  rw [hAP.trace_eq_finrank, hP.trace_eq_finrank, range_pushProj hA hP]
  have hinj : Function.Injective (Matrix.toLin' A) := by
    intro u v huv
    have h1 := congrArg (Matrix.mulVec A⁻¹) huv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using h1
  rw [(Submodule.equivMapOfInjective (Matrix.toLin' A) hinj _).finrank_eq.symm]

lemma pushProj_mono {A P Q : Matrix I I ℂ} (hA : IsUnit A.det) (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (hPQ : P * Q = P) :
    pushProj A P * pushProj A Q = pushProj A P := by
  rw [(isOrthProj_pushProj hA hP).mul_eq_left_iff (isOrthProj_pushProj hA hQ),
    range_pushProj hA hP, range_pushProj hA hQ]
  exact Submodule.map_mono ((hP.mul_eq_left_iff hQ).mp hPQ)

lemma pushProj_invariant {A P M₁ M₂ : Matrix I I ℂ} (hA : IsUnit A.det) (hP : IsOrthProj P)
    (hconj : A * M₁ = M₂ * A) (hinv : (1 - P) * M₁ * P = 0) :
    (1 - pushProj A P) * M₂ * pushProj A P = 0 := by
  rw [(isOrthProj_pushProj hA hP).invariance_iff, range_pushProj hA hP]
  rintro _ ⟨v, hv, rfl⟩
  have hMv : M₁.mulVec v ∈ LinearMap.range (Matrix.toLin' P) :=
    (hP.invariance_iff.mp hinv) v hv
  refine ⟨M₁.mulVec v, hMv, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hconj]

lemma continuous_pushProj {T : Type*} [TopologicalSpace T]
    {f g : T → Matrix I I ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfdet : ∀ t, IsUnit (f t).det) (hgproj : ∀ t, IsOrthProj (g t)) :
    Continuous (fun t => pushProj (f t) (g t)) := by
  have hgram : Continuous (fun t => gramMat (f t) (g t)) := by
    unfold gramMat
    exact (continuous_matrix_mul
      (continuous_matrix_mul (continuous_matrix_mul hg (continuous_matrix_conjTranspose.comp hf)) hf) hg).add
      (continuous_const.sub hg)
  have hinv : Continuous (fun t => (gramMat (f t) (g t))⁻¹) :=
    continuous_matrix_inv hgram (fun t => isUnit_det_gramMat (hfdet t) (hgproj t))
  unfold pushProj
  exact continuous_matrix_mul
    (continuous_matrix_mul
      (continuous_matrix_mul (continuous_matrix_mul hf hg) hinv) hg)
    (continuous_matrix_conjTranspose.comp hf)

/-- Rank-1 orthogonal projections have outer-product form `u a * star (u b)`. -/
lemma exists_unit_vec_of_rank_one_proj {P : Matrix I I ℂ} (hP : IsOrthProj P)
    (htr : P.trace = 1) :
    ∃ u : I → ℂ, (star u ⬝ᵥ u = 1) ∧
      LinearMap.range (Matrix.toLin' P) = ℂ ∙ u ∧
      ∀ a b : I, P a b = u a * star (u b) := by
  have hfr : Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) = 1 := by
    have h1 := hP.trace_eq_finrank
    rw [htr, ← Nat.cast_one] at h1
    exact Nat.cast_injective (R := ℂ) h1.symm
  have hne : LinearMap.range (Matrix.toLin' P) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfr; omega
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re :=
    lt_of_le_of_ne (star_dotProduct_self_nonneg v) fun h0 => hv0 (star_dotProduct_self_re_eq_zero h0.symm)
  let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  let u : I → ℂ := (r : ℂ)⁻¹ • v
  have hu_dot : star u ⬝ᵥ u = 1 := by
    have hvv : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [star_dotProduct_self_im]
    have hstar_r : star (r : ℂ)⁻¹ = (r : ℂ)⁻¹ := by simp
    calc star u ⬝ᵥ u = (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (star v ⬝ᵥ v) := by
          simp only [u, star_smul, hstar_r, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      _ = (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ)) := by
          rw [hvv]
          congr 1
          have hsq : r * r = (star v ⬝ᵥ v).re := Real.mul_self_sqrt (le_of_lt hnorm_pos)
          exact_mod_cast hsq.symm
      _ = 1 := by field_simp [hr_ne]
  have huS : u ∈ LinearMap.range (Matrix.toLin' P) := Submodule.smul_mem _ _ hvS
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, star_zero, dotProduct_zero] at hu_dot; exact zero_ne_one hu_dot
  have hspan : LinearMap.range (Matrix.toLin' P) = ℂ ∙ u := by
    have hle : ℂ ∙ u ≤ LinearMap.range (Matrix.toLin' P) :=
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr huS
    have hfr_u : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton hu0
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  let Q : Matrix I I ℂ := fun a b => u a * star (u b)
  have hQ : IsOrthProj Q := by
    constructor
    · ext a b
      rw [Matrix.conjTranspose_apply]
      dsimp only [Q]
      rw [star_mul, star_star, mul_comm]
    · ext a b
      rw [Matrix.mul_apply]
      dsimp only [Q]
      calc ∑ x : I, u a * star (u x) * (u x * star (u b))
          = u a * (∑ x : I, star (u x) * u x) * star (u b) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _; ring
        _ = u a * (star u ⬝ᵥ u) * star (u b) := rfl
        _ = u a * star (u b) := by rw [hu_dot, mul_one]
  have hQ_range : LinearMap.range (Matrix.toLin' Q) = ℂ ∙ u := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hQw : Q.mulVec w = (star u ⬝ᵥ w) • u := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Q, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [Matrix.toLin'_apply, hQw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨u, ?_⟩
      ext a
      change ∑ x : I, u a * star (u x) * u x = u a
      calc ∑ x : I, u a * star (u x) * u x
          = u a * ∑ x : I, star (u x) * u x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        _ = u a * (star u ⬝ᵥ u) := rfl
        _ = u a := by rw [hu_dot, mul_one]
  have hPQ : P = Q := hP.eq_of_range_eq hQ (hspan.trans hQ_range.symm)
  exact ⟨u, hu_dot, hspan, fun a b => congrFun (congrFun hPQ a) b⟩

end OrthProj

/-! ## Section 2: Compact Flag Fibers and Homeomorphism with `SpringerFiber` -/

/-- The compact Hausdorff space of complete orthogonal-projection flags on `I → ℂ`
preserved by a matrix `M : Matrix I I ℂ`. -/
abbrev FlagFiber (I : Type) [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) : Type :=
  { F : Fin (Fintype.card I) → Matrix I I ℂ //
    (∀ k, IsOrthProj (F k)) ∧
    (∀ k, (F k).trace = ((k.1 + 1 : ℕ) : ℂ)) ∧
    (∀ k₁ k₂ : Fin (Fintype.card I), k₁ ≤ k₂ → F k₁ * F k₂ = F k₁) ∧
    (∀ k, (1 - F k) * M * F k = 0) }

lemma isClosed_flagFiber {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    IsClosed { F : Fin (Fintype.card I) → Matrix I I ℂ |
      (∀ k, IsOrthProj (F k)) ∧
      (∀ k, (F k).trace = ((k.1 + 1 : ℕ) : ℂ)) ∧
      (∀ k₁ k₂ : Fin (Fintype.card I), k₁ ≤ k₂ → F k₁ * F k₂ = F k₁) ∧
      (∀ k, (1 - F k) * M * F k = 0) } := by
  have hc1 : IsClosed {F : Fin (Fintype.card I) → Matrix I I ℂ | ∀ k, IsOrthProj (F k)} := by
    have : {F : Fin (Fintype.card I) → Matrix I I ℂ | ∀ k, IsOrthProj (F k)} =
        ⋂ k, (fun F : Fin (Fintype.card I) → Matrix I I ℂ => F k) ⁻¹' {P | IsOrthProj P} := by
      ext F; simp
    rw [this]
    exact isClosed_iInter fun k => isClosed_isOrthProj.preimage (continuous_apply k)
  have hc2 : IsClosed {F : Fin (Fintype.card I) → Matrix I I ℂ |
      ∀ k, (F k).trace = ((k.1 + 1 : ℕ) : ℂ)} := by
    have : {F : Fin (Fintype.card I) → Matrix I I ℂ | ∀ k, (F k).trace = ((k.1 + 1 : ℕ) : ℂ)} =
        ⋂ k, {F | (F k).trace = ((k.1 + 1 : ℕ) : ℂ)} := by ext F; simp
    rw [this]
    refine isClosed_iInter fun k => isClosed_eq ?_ continuous_const
    have htr : Continuous (fun P : Matrix I I ℂ => P.trace) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact htr.comp (continuous_apply k)
  have hc3 : IsClosed {F : Fin (Fintype.card I) → Matrix I I ℂ |
      ∀ k₁ k₂ : Fin (Fintype.card I), k₁ ≤ k₂ → F k₁ * F k₂ = F k₁} := by
    have : {F : Fin (Fintype.card I) → Matrix I I ℂ |
        ∀ k₁ k₂ : Fin (Fintype.card I), k₁ ≤ k₂ → F k₁ * F k₂ = F k₁} =
        ⋂ k₁, ⋂ k₂, ⋂ (_ : k₁ ≤ k₂), {F | F k₁ * F k₂ = F k₁} := by ext F; simp
    rw [this]
    exact isClosed_iInter fun k₁ => isClosed_iInter fun k₂ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_matrix_mul (continuous_apply k₁) (continuous_apply k₂))
        (continuous_apply k₁)
  have hc4 : IsClosed {F : Fin (Fintype.card I) → Matrix I I ℂ |
      ∀ k, (1 - F k) * M * F k = 0} := by
    have : {F : Fin (Fintype.card I) → Matrix I I ℂ | ∀ k, (1 - F k) * M * F k = 0} =
        ⋂ k, {F | (1 - F k) * M * F k = 0} := by ext F; simp
    rw [this]
    exact isClosed_iInter fun k => isClosed_eq
      (continuous_matrix_mul
        (continuous_matrix_mul (continuous_const.sub (continuous_apply k)) continuous_const)
        (continuous_apply k))
      continuous_const
  exact hc1.inter (hc2.inter (hc3.inter hc4))

instance {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    CompactSpace (FlagFiber I M) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (Fintype.card I) =>
      Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : I => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset (isClosed_flagFiber M) ?_
  intro (F : Fin (Fintype.card I) → Matrix I I ℂ) hF k _ a _ b _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one_of_isOrthProj (hF.1 k) a b

lemma gl_isUnit_det {n : ℕ} (x : GeneralLinearGroup (Fin n) ℂ) :
    IsUnit (x : Matrix (Fin n) (Fin n) ℂ).det :=
  Matrix.isUnit_det_of_left_inverse x.inv_mul

/-- Standard coordinate projections on `ℂ^n`. -/
def stdProj (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j ∧ i.1 ≤ k.1 then 1 else 0

lemma isOrthProj_stdProj (n : ℕ) (k : Fin n) : IsOrthProj (stdProj n k) := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, stdProj]
    by_cases h : i = j ∧ i.1 ≤ k.1
    · rcases h with ⟨rfl, hle⟩; simp [hle]
    · have h' : ¬ (j = i ∧ j.1 ≤ k.1) := fun ⟨heq, hle⟩ => h ⟨heq.symm, heq ▸ hle⟩
      rw [if_neg h, if_neg h', star_zero]
  · ext i j
    simp only [Matrix.mul_apply, stdProj]
    by_cases hij : i = j ∧ i.1 ≤ k.1
    · rcases hij with ⟨rfl, hle⟩
      rw [if_pos ⟨rfl, hle⟩, Finset.sum_eq_single i]
      · simp [hle]
      · intro x _ hne; rw [if_neg (fun h => hne h.1.symm), zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [if_neg hij]
      apply Finset.sum_eq_zero; intro x _
      by_cases hx : i = x ∧ i.1 ≤ k.1
      · rcases hx with ⟨rfl, hle⟩
        rw [if_pos ⟨rfl, hle⟩, if_neg hij, mul_zero]
      · rw [if_neg hx, zero_mul]

lemma mem_range_stdProj (n : ℕ) (k : Fin n) (v : Fin n → ℂ) :
    v ∈ LinearMap.range (Matrix.toLin' (stdProj n k)) ↔
      ∀ i : Fin n, k.1 < i.1 → v i = 0 := by
  rw [← (isOrthProj_stdProj n k).mulVec_eq_self_iff]
  have hmul : ∀ i : Fin n, (stdProj n k).mulVec v i = if i.1 ≤ k.1 then v i else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, stdProj]
    rw [Finset.sum_eq_single i]
    · by_cases h : i.1 ≤ k.1 <;> simp [h]
    · intro x _ hne; rw [if_neg (fun h => hne h.1.symm), zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  constructor
  · intro hv i hi
    have h1 := congrFun hv i
    rw [hmul, if_neg (by omega)] at h1
    exact h1.symm
  · intro hv
    funext i
    rw [hmul]
    by_cases h : i.1 ≤ k.1
    · rw [if_pos h]
    · rw [if_neg h]; exact (hv i (by omega)).symm

lemma trace_stdProj (n : ℕ) (k : Fin n) : (stdProj n k).trace = ((k.1 + 1 : ℕ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, stdProj, true_and]
  rw [Finset.sum_boole]
  have hbij : ((Finset.univ : Finset (Fin n)).filter fun i => i.1 ≤ k.1).card =
      (Finset.range (k.1 + 1)).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨⟨m, by have := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma mem_upperB_iff_pushProj {n : ℕ} (b : GeneralLinearGroup (Fin n) ℂ) :
    b ∈ OMA.S_mo_328145.upperB n ↔
      ∀ k : Fin n, pushProj (b : Matrix (Fin n) (Fin n) ℂ) (stdProj n k) = stdProj n k := by
  have hbdet := gl_isUnit_det b
  constructor
  · intro hb k
    apply (isOrthProj_pushProj hbdet (isOrthProj_stdProj n k)).eq_of_range_eq (isOrthProj_stdProj n k)
    rw [range_pushProj hbdet (isOrthProj_stdProj n k)]
    have hle : Submodule.map (Matrix.toLin' (b : Matrix (Fin n) (Fin n) ℂ))
        (LinearMap.range (Matrix.toLin' (stdProj n k))) ≤
        LinearMap.range (Matrix.toLin' (stdProj n k)) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_range_stdProj] at hv
      rw [mem_range_stdProj]
      intro i hi
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : j.1 ≤ k.1
      · have hlt : j < i := by show j.1 < i.1; omega
        have h0 : (b : Matrix (Fin n) (Fin n) ℂ) i j = 0 := hb hlt
        rw [h0, zero_mul]
      · rw [hv j (by omega), mul_zero]
    have hinj : Function.Injective (Matrix.toLin' (b : Matrix (Fin n) (Fin n) ℂ)) := by
      intro u v huv
      have h1 := congrArg (Matrix.mulVec ((b⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) huv
      simpa [Matrix.mulVec_mulVec, b.inv_mul] using h1
    exact Submodule.eq_of_le_of_finrank_eq hle
      (Submodule.equivMapOfInjective (Matrix.toLin' (b : Matrix (Fin n) (Fin n) ℂ)) hinj _).finrank_eq.symm
  · intro hall i j hji
    have hlt : j.1 < i.1 := hji
    have hrange := congrArg (fun P => LinearMap.range (Matrix.toLin' P)) (hall j)
    rw [range_pushProj hbdet (isOrthProj_stdProj n j)] at hrange
    have hej : Pi.single j (1 : ℂ) ∈ LinearMap.range (Matrix.toLin' (stdProj n j)) := by
      rw [mem_range_stdProj]; intro r hr
      exact Pi.single_eq_of_ne (fun heq => by rw [heq] at hr; omega) _
    have hbej : (b : Matrix (Fin n) (Fin n) ℂ).mulVec (Pi.single j 1) ∈
        LinearMap.range (Matrix.toLin' (stdProj n j)) := by
      rw [← hrange]; exact ⟨Pi.single j 1, hej, rfl⟩
    rw [mem_range_stdProj] at hbej
    have h0 := hbej i hlt
    simpa [Matrix.mulVec_single] using h0

/-- Compact unitary matrix space `U(n)` used to establish compactness of `GL_n(ℂ) ⧸ B`. -/
abbrev UnitaryMat (n : ℕ) : Type :=
  {U : Matrix (Fin n) (Fin n) ℂ // Uᴴ * U = 1}

lemma isClosed_unitaryMat (n : ℕ) :
    IsClosed {U : Matrix (Fin n) (Fin n) ℂ | Uᴴ * U = 1} :=
  isClosed_eq (continuous_matrix_mul continuous_matrix_conjTranspose continuous_id) continuous_const

instance (n : ℕ) : CompactSpace (UnitaryMat n) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset (isClosed_unitaryMat n) ?_
  intro (U : Matrix (Fin n) (Fin n) ℂ) hU i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum : ∑ k : Fin n, ‖U k j‖ ^ 2 = 1 := by
    have hjj : (Uᴴ * U) j j = 1 := by rw [hU]; simp
    have hre := congrArg Complex.re hjj
    have hlhs : ((Uᴴ * U) j j).re = ∑ k : Fin n, ‖U k j‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def]
      apply Finset.sum_congr rfl; intro k _
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hlhs, Complex.one_re] at hre
    exact hre
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- Map `U(n) → GL_n(ℂ)`. -/
def unitaryToGL (n : ℕ) (U : UnitaryMat n) : GeneralLinearGroup (Fin n) ℂ :=
  ⟨U.1, U.1ᴴ, by
    have hdet : IsUnit U.1.det := Matrix.isUnit_det_of_left_inverse U.2
    have hinv : U.1ᴴ = U.1⁻¹ := by
      calc U.1ᴴ = U.1ᴴ * (U.1 * U.1⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (U.1ᴴ * U.1) * U.1⁻¹ := by rw [Matrix.mul_assoc]
        _ = U.1⁻¹ := by rw [U.2, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv _ hdet], U.2⟩

lemma continuous_unitaryToGL (n : ℕ) : Continuous (unitaryToGL n) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val, continuous_matrix_conjTranspose.comp continuous_subtype_val⟩

/-- Every complete orthogonal-projection flag on `ℂ^n` is realized by a unitary matrix `U ∈ U(n)`. -/
lemma exists_unitary_of_flag {n : ℕ} (F : FlagFiber (Fin n) 0) :
    ∃ U : UnitaryMat n, ∀ k : Fin n,
      pushProj (unitaryToGL n U : Matrix (Fin n) (Fin n) ℂ) (stdProj n k) =
        F.1 (Fin.cast (Fintype.card_fin n).symm k) := by
  let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun k => F.1 (Fin.cast (Fintype.card_fin n).symm k)
  have hP_proj : ∀ k, IsOrthProj (P k) := fun k => F.2.1 _
  have hP_tr : ∀ k, (P k).trace = ((k.1 + 1 : ℕ) : ℂ) := fun k => by
    simpa [P] using F.2.2.1 (Fin.cast (Fintype.card_fin n).symm k)
  have hP_mono : ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ → P k₁ * P k₂ = P k₁ := fun k₁ k₂ h =>
    F.2.2.2.1 _ _ h
  let D : Fin n → Matrix (Fin n) (Fin n) ℂ := fun k =>
    if h : k.1 = 0 then P k else P k - P ⟨k.1 - 1, by have := k.2; omega⟩
  have hD_proj : ∀ k, IsOrthProj (D k) := by
    intro k; dsimp only [D]
    split_ifs with hk
    · exact hP_proj k
    · let k' : Fin n := ⟨k.1 - 1, by have := k.2; omega⟩
      have hle : k' ≤ k := by show k.1 - 1 ≤ k.1; omega
      have h1 : P k' * P k = P k' := hP_mono k' k hle
      have h2 : P k * P k' = P k' := by
        calc P k * P k' = (P k)ᴴ * (P k')ᴴ := by rw [(hP_proj k).1, (hP_proj k').1]
          _ = (P k' * P k)ᴴ := (Matrix.conjTranspose_mul _ _).symm
          _ = P k' := by rw [h1, (hP_proj k').1]
      constructor
      · change (P k - P k')ᴴ = P k - P k'
        rw [Matrix.conjTranspose_sub, (hP_proj k).1, (hP_proj k').1]
      · change (P k - P k') * (P k - P k') = P k - P k'
        rw [sub_mul, mul_sub, mul_sub, (hP_proj k).2, (hP_proj k').2, h1, h2]
        abel
  have hD_tr : ∀ k, (D k).trace = 1 := by
    intro k; dsimp only [D]
    split_ifs with hk
    · rw [hP_tr k, hk]; simp
    · rw [Matrix.trace_sub, hP_tr k, hP_tr ⟨k.1 - 1, by have := k.2; omega⟩]
      have h1 : k.1 - 1 + 1 = k.1 := by omega
      simp [h1]
  have hD_orth : ∀ i j : Fin n, i ≠ j → D i * D j = 0 := by
    have hlt_case : ∀ i j : Fin n, i.1 < j.1 → D i * D j = 0 := by
      intro i j hij
      have hj0 : j.1 ≠ 0 := by omega
      let j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
      have hij' : i ≤ j' := by show i.1 ≤ j.1 - 1; omega
      have hPi_j : P i * P j = P i := hP_mono i j (le_of_lt hij)
      have hPi_j' : P i * P j' = P i := hP_mono i j' hij'
      dsimp only [D]; rw [dif_neg hj0]
      split_ifs with hi0
      · rw [mul_sub, hPi_j, hPi_j', sub_self]
      · let i' : Fin n := ⟨i.1 - 1, by have := i.2; omega⟩
        have hi'j : i' ≤ j := by show i.1 - 1 ≤ j.1; omega
        have hi'j' : i' ≤ j' := by show i.1 - 1 ≤ j.1 - 1; omega
        rw [sub_mul, mul_sub, mul_sub, hPi_j, hPi_j', hP_mono i' j hi'j, hP_mono i' j' hi'j',
          sub_self, sub_self, sub_self]
    intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_case i j hlt
    · calc D i * D j = (D i)ᴴ * (D j)ᴴ := by rw [(hD_proj i).1, (hD_proj j).1]
        _ = (D j * D i)ᴴ := (Matrix.conjTranspose_mul _ _).symm
        _ = 0 := by rw [hlt_case j i hgt, Matrix.conjTranspose_zero]
  have hD_vec : ∀ k : Fin n, ∃ u : Fin n → ℂ, (star u ⬝ᵥ u = 1) ∧
      LinearMap.range (Matrix.toLin' (D k)) = ℂ ∙ u ∧ ∀ a b, D k a b = u a * star (u b) :=
    fun k => exists_unit_vec_of_rank_one_proj (hD_proj k) (hD_tr k)
  choose u hu_dot hu_range hu_mat using hD_vec
  let Umat : Matrix (Fin n) (Fin n) ℂ := fun i k => u k i
  have hU_unitary : Umatᴴ * Umat = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Umat]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]; exact hu_dot j
    · rw [if_neg hjk]
      have hDj : u j ∈ LinearMap.range (Matrix.toLin' (D j)) := by
        rw [hu_range j]; exact Submodule.subset_span (Set.mem_singleton _)
      have hDk : u k ∈ LinearMap.range (Matrix.toLin' (D k)) := by
        rw [hu_range k]; exact Submodule.subset_span (Set.mem_singleton _)
      have h1 : (D j).mulVec (u j) = u j := ((hD_proj j).mulVec_eq_self_iff _).mpr hDj
      have h2 : (D k).mulVec (u k) = u k := ((hD_proj k).mulVec_eq_self_iff _).mpr hDk
      calc ∑ x : Fin n, star (u j x) * u k x
          = star (u j) ⬝ᵥ u k := rfl
        _ = star ((D j).mulVec (u j)) ⬝ᵥ (D k).mulVec (u k) := by rw [h1, h2]
        _ = (star (u j) ᵥ* D j) ⬝ᵥ (D k).mulVec (u k) := by rw [Matrix.star_mulVec, (hD_proj j).1]
        _ = star (u j) ⬝ᵥ (D j * D k).mulVec (u k) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hD_orth j k hjk, Matrix.zero_mulVec, dotProduct_zero]
  refine ⟨⟨Umat, hU_unitary⟩, fun k => ?_⟩
  have hUdet : IsUnit Umat.det := Matrix.isUnit_det_of_left_inverse hU_unitary
  apply (isOrthProj_pushProj hUdet (isOrthProj_stdProj n k)).eq_of_range_eq (hP_proj k)
  rw [range_pushProj hUdet (isOrthProj_stdProj n k)]
  have hle : Submodule.map (Matrix.toLin' Umat) (LinearMap.range (Matrix.toLin' (stdProj n k))) ≤
      LinearMap.range (Matrix.toLin' (P k)) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_range_stdProj] at hv
    have hmul : Umat.mulVec v = ∑ j : Fin n, v j • u j := by
      ext i; simp [Matrix.mulVec, dotProduct, Umat, mul_comm]
    rw [Matrix.toLin'_apply, hmul]
    apply Submodule.sum_mem
    intro j _
    by_cases hjk : j.1 ≤ k.1
    · apply Submodule.smul_mem
      have huj : u j ∈ LinearMap.range (Matrix.toLin' (D j)) := by
        rw [hu_range j]; exact Submodule.subset_span (Set.mem_singleton _)
      have hDP : D j * P k = D j := by
        dsimp only [D]
        split_ifs with hj0
        · exact hP_mono j k hjk
        · let j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
          have hj'k : j' ≤ k := by show j.1 - 1 ≤ k.1; omega
          rw [sub_mul, hP_mono j k hjk, hP_mono j' k hj'k]
      exact ((hD_proj j).mul_eq_left_iff (hP_proj k)).mp hDP huj
    · rw [hv j (by omega), zero_smul]; exact Submodule.zero_mem _
  have hfr_lhs : Module.finrank ℂ (Submodule.map (Matrix.toLin' Umat)
      (LinearMap.range (Matrix.toLin' (stdProj n k)))) = k.1 + 1 := by
    have hinj : Function.Injective (Matrix.toLin' Umat) := by
      intro x y hxy
      have h1 := congrArg (Matrix.mulVec Umatᴴ) hxy
      simpa [Matrix.mulVec_mulVec, hU_unitary] using h1
    rw [(Submodule.equivMapOfInjective (Matrix.toLin' Umat) hinj _).finrank_eq.symm]
    have htr := (isOrthProj_stdProj n k).trace_eq_finrank
    rw [trace_stdProj n k] at htr
    exact Nat.cast_injective (R := ℂ) htr.symm
  have hfr_rhs : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (P k))) = k.1 + 1 := by
    have htr := (hP_proj k).trace_eq_finrank
    rw [hP_tr k] at htr
    exact Nat.cast_injective (R := ℂ) htr.symm
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- The canonical map `GL_n(ℂ) → FlagFiber (Fin n) 0` sending `x` to `(pushProj x (stdProj n k))_k`. -/
noncomputable def glToFlag (n : ℕ) (x : GeneralLinearGroup (Fin n) ℂ) : FlagFiber (Fin n) 0 :=
  have hxdet := gl_isUnit_det x
  ⟨fun k => pushProj (x : Matrix (Fin n) (Fin n) ℂ) (stdProj n (Fin.cast (Fintype.card_fin n) k)),
    ⟨fun k => isOrthProj_pushProj hxdet (isOrthProj_stdProj n _),
     fun k => by rw [trace_pushProj hxdet (isOrthProj_stdProj n _), trace_stdProj]; rfl,
     fun k₁ k₂ hle => pushProj_mono hxdet (isOrthProj_stdProj n _) (isOrthProj_stdProj n _) (by
       rw [(isOrthProj_stdProj n _).mul_eq_left_iff (isOrthProj_stdProj n _)]
       intro v hv
       rw [mem_range_stdProj] at hv ⊢
       intro i hi; exact hv i (lt_of_le_of_lt hle hi)),
     fun k => by simp⟩⟩

lemma glToFlag_mul_upperB {n : ℕ} (x : GeneralLinearGroup (Fin n) ℂ)
    {b : GeneralLinearGroup (Fin n) ℂ} (hb : b ∈ OMA.S_mo_328145.upperB n) :
    glToFlag n (x * b) = glToFlag n x := by
  have hxdet := gl_isUnit_det x
  have hbdet := gl_isUnit_det b
  apply Subtype.ext; funext k
  change pushProj ((x : Matrix (Fin n) (Fin n) ℂ) * (b : Matrix (Fin n) (Fin n) ℂ)) (stdProj n _) =
    pushProj (x : Matrix (Fin n) (Fin n) ℂ) (stdProj n _)
  rw [pushProj_mul hxdet hbdet (isOrthProj_stdProj n _),
    (mem_upperB_iff_pushProj b).mp hb]

lemma glToFlag_eq_iff {n : ℕ} (x y : GeneralLinearGroup (Fin n) ℂ) :
    glToFlag n x = glToFlag n y ↔
      (x : GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n) = y := by
  rw [QuotientGroup.eq]
  have hxdet := gl_isUnit_det x
  have hxinv_det := gl_isUnit_det x⁻¹
  have hydet := gl_isUnit_det y
  constructor
  · intro heq
    rw [mem_upperB_iff_pushProj]
    intro k
    have hk := congrFun (congrArg Subtype.val heq) (Fin.cast (Fintype.card_fin n).symm k)
    change pushProj (x : Matrix (Fin n) (Fin n) ℂ) (stdProj n k) =
      pushProj (y : Matrix (Fin n) (Fin n) ℂ) (stdProj n k) at hk
    change pushProj (((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (y : Matrix (Fin n) (Fin n) ℂ)) (stdProj n k) = stdProj n k
    rw [pushProj_mul hxinv_det hydet (isOrthProj_stdProj n k), ← hk,
      ← pushProj_mul hxinv_det hxdet (isOrthProj_stdProj n k),
      x.inv_mul, pushProj_one (isOrthProj_stdProj n k)]
  · intro hb
    have hxy : y = x * (x⁻¹ * y) := by group
    rw [hxy, glToFlag_mul_upperB x hb]

instance compactSpace_flagManifold (n : ℕ) :
    CompactSpace (GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n) := by
  let q : UnitaryMat n → GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n :=
    fun U => (unitaryToGL n U : GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n)
  have hq_cont : Continuous q :=
    QuotientGroup.continuous_mk.comp (continuous_unitaryToGL n)
  have hq_surj : Function.Surjective q := by
    intro p
    induction p using QuotientGroup.induction_on with | _ x =>
    obtain ⟨U, hU⟩ := exists_unitary_of_flag (glToFlag n x)
    refine ⟨U, ?_⟩
    exact (glToFlag_eq_iff (unitaryToGL n U) x).mp (by
      apply Subtype.ext; funext k
      have hk := hU (Fin.cast (Fintype.card_fin n) k)
      simpa [glToFlag] using hk)
  have hcomp : IsCompact (Set.range q) := isCompact_range hq_cont
  rw [hq_surj.range_eq] at hcomp
  exact ⟨hcomp⟩

/-- Homeomorphism `GL_n(ℂ) ⧸ upperB n ≃ₜ FlagFiber (Fin n) 0`. -/
noncomputable def flagManifoldHomeomorph (n : ℕ) :
    (GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n) ≃ₜ FlagFiber (Fin n) 0 := by
  let f : (GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n) → FlagFiber (Fin n) 0 :=
    Quotient.lift (glToFlag n) (fun x y hxy =>
      (glToFlag_eq_iff x y).mpr (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hxy)))
  have hf_cont : Continuous f := by
    apply Continuous.quotient_lift
    apply Continuous.subtype_mk
    apply continuous_pi; intro k
    exact continuous_pushProj Units.continuous_val continuous_const
      (fun x => gl_isUnit_det x) (fun _ => isOrthProj_stdProj n _)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using QuotientGroup.induction_on with | _ x =>
      induction b using QuotientGroup.induction_on with | _ y =>
      exact (glToFlag_eq_iff x y).mp hab
    · intro F
      obtain ⟨U, hU⟩ := exists_unitary_of_flag F
      refine ⟨(unitaryToGL n U : GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n), ?_⟩
      apply Subtype.ext; funext k
      have hk := hU (Fin.cast (Fintype.card_fin n) k)
      simpa [f, glToFlag] using hk
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

/-- Homeomorphism between `SpringerFiber n u` and `FlagFiber (Fin n) (u - 1)`. -/
lemma springerFiber_homeomorph_flagFiber {n : ℕ} (u : GeneralLinearGroup (Fin n) ℂ) :
    Nonempty (OMA.S_mo_328145.SpringerFiber n u ≃ₜ
      FlagFiber (Fin n) ((u : Matrix (Fin n) (Fin n) ℂ) - 1)) := by
  let e0 := flagManifoldHomeomorph n
  have hmem : ∀ p : GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n,
      p ∈ OMA.S_mo_328145.SpringerFiber n u ↔
        ∀ k : Fin (Fintype.card (Fin n)),
          (1 - (e0 p).1 k) * ((u : Matrix (Fin n) (Fin n) ℂ) - 1) * (e0 p).1 k = 0 := by
    intro p
    induction p using QuotientGroup.induction_on with | _ x =>
    have hxdet := gl_isUnit_det x
    have hxinv_det := gl_isUnit_det x⁻¹
    have hsp : (x : GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n) ∈
        OMA.S_mo_328145.SpringerFiber n u ↔ x⁻¹ * u * x ∈ OMA.S_mo_328145.upperB n := by
      constructor
      · intro h; exact h x rfl
      · intro hx y hy
        have hxy : x⁻¹ * y ∈ OMA.S_mo_328145.upperB n := QuotientGroup.eq.mp hy.symm
        have heq : y⁻¹ * u * y = (x⁻¹ * y)⁻¹ * (x⁻¹ * u * x) * (x⁻¹ * y) := by group
        rw [heq]
        exact (OMA.S_mo_328145.upperB n).mul_mem
          ((OMA.S_mo_328145.upperB n).mul_mem ((OMA.S_mo_328145.upperB n).inv_mem hxy) hx) hxy
    rw [hsp]
    have htri : x⁻¹ * u * x ∈ OMA.S_mo_328145.upperB n ↔
        ∀ k : Fin n, (1 - stdProj n k) *
          (((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((u : Matrix (Fin n) (Fin n) ℂ) - 1) * (x : Matrix (Fin n) (Fin n) ℂ)) *
          stdProj n k = 0 := by
      have hmat : ((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((u : Matrix (Fin n) (Fin n) ℂ) - 1) * (x : Matrix (Fin n) (Fin n) ℂ) =
          ((x⁻¹ * u * x : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1 := by
        simp only [Units.val_mul, mul_sub, sub_mul, mul_one]
        rw [x.inv_mul]
      rw [hmat]
      constructor
      · intro hB k
        rw [(isOrthProj_stdProj n k).invariance_iff]
        intro v hv
        rw [mem_range_stdProj] at hv ⊢
        intro i hi
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        have h0 : ((x⁻¹ * u * x : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v i = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          apply Finset.sum_eq_zero; intro j _
          by_cases hj : j.1 ≤ k.1
          · have hlt : j < i := by show j.1 < i.1; omega
            rw [hB hlt, zero_mul]
          · rw [hv j (by omega), mul_zero]
        rw [h0, hv i hi, sub_self]
      · intro hall i j hji
        have hlt : j.1 < i.1 := hji
        have hinv := (isOrthProj_stdProj n j).invariance_iff.mp (hall j)
        have hej : Pi.single j (1 : ℂ) ∈ LinearMap.range (Matrix.toLin' (stdProj n j)) := by
          rw [mem_range_stdProj]; intro r hr
          exact Pi.single_eq_of_ne (fun heq => by rw [heq] at hr; omega) _
        have hmem := hinv _ hej
        rw [mem_range_stdProj] at hmem
        have h0 := hmem i hlt
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h0
        simp only [Matrix.mulVec_single, Matrix.col_apply, Pi.smul_apply, op_smul_eq_smul,
          one_smul, Pi.single_eq_of_ne (show i ≠ j by intro h; rw [h] at hlt; omega), sub_zero] at h0
        exact h0
    rw [htri]
    have he0x : ∀ k, (e0 (x : GeneralLinearGroup (Fin n) ℂ ⧸ OMA.S_mo_328145.upperB n)).1 k =
        pushProj (x : Matrix (Fin n) (Fin n) ℂ) (stdProj n (Fin.cast (Fintype.card_fin n) k)) :=
      fun _ => rfl
    constructor
    · intro hall k
      rw [he0x k]
      have hk := hall (Fin.cast (Fintype.card_fin n) k)
      have hconj : (x : Matrix (Fin n) (Fin n) ℂ) *
          (((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((u : Matrix (Fin n) (Fin n) ℂ) - 1) * (x : Matrix (Fin n) (Fin n) ℂ)) =
          ((u : Matrix (Fin n) (Fin n) ℂ) - 1) * (x : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [← Matrix.mul_assoc, x.mul_inv, Matrix.one_mul]
      exact pushProj_invariant hxdet (isOrthProj_stdProj n _) hconj hk
    · intro hall k
      have hk := hall (Fin.cast (Fintype.card_fin n).symm k)
      rw [he0x] at hk
      have hcast : Fin.cast (Fintype.card_fin n) (Fin.cast (Fintype.card_fin n).symm k) = k :=
        Fin.ext rfl
      rw [hcast] at hk
      have hconj : ((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((u : Matrix (Fin n) (Fin n) ℂ) - 1) =
          (((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((u : Matrix (Fin n) (Fin n) ℂ) - 1) * (x : Matrix (Fin n) (Fin n) ℂ)) *
          ((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [Matrix.mul_assoc, x.mul_inv, Matrix.mul_one]
      have hinv := pushProj_invariant hxinv_det
        (isOrthProj_pushProj hxdet (isOrthProj_stdProj n k)) hconj hk
      have hback : pushProj ((x⁻¹ : GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
          (pushProj (x : Matrix (Fin n) (Fin n) ℂ) (stdProj n k)) = stdProj n k := by
        rw [← pushProj_mul hxinv_det hxdet (isOrthProj_stdProj n k),
          x.inv_mul, pushProj_one (isOrthProj_stdProj n k)]
      rwa [hback] at hinv
  refine ⟨{
    toFun := fun p => ⟨(e0 p.1).1, ⟨(e0 p.1).2.1, (e0 p.1).2.2.1, (e0 p.1).2.2.2.1, (hmem p.1).mp p.2⟩⟩
    invFun := fun F => ⟨e0.symm ⟨F.1, ⟨F.2.1, F.2.2.1, F.2.2.2.1, fun _ => by simp⟩⟩, by
      rw [hmem, e0.apply_symm_apply]; exact F.2.2.2.2⟩
    left_inv := fun p => by
      apply Subtype.ext
      dsimp only
      have : (⟨(e0 p.1).1, ⟨(e0 p.1).2.1, (e0 p.1).2.2.1, (e0 p.1).2.2.2.1, fun _ => by simp⟩⟩ :
          FlagFiber (Fin n) 0) = e0 p.1 := Subtype.ext rfl
      rw [this, e0.symm_apply_apply]
    right_inv := fun F => by
      apply Subtype.ext
      change (e0 (e0.symm ⟨F.1, _⟩)).1 = F.1
      rw [e0.apply_symm_apply]
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (e0.continuous.comp continuous_subtype_val)
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact e0.symm.continuous.comp (continuous_subtype_val.subtype_mk fun F =>
        ⟨F.2.1, F.2.2.1, F.2.2.2.1, fun _ => by simp⟩) }⟩

/-- Conjugation by an invertible matrix induces a homeomorphism of `FlagFiber`. -/
noncomputable def flagFiberConjHomeomorph {I : Type} [Fintype I] [DecidableEq I]
    {M₁ M₂ P : Matrix I I ℂ} (hP : IsUnit P.det) (hconj : P * M₁ = M₂ * P) :
    FlagFiber I M₁ ≃ₜ FlagFiber I M₂ :=
  have hPinv : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hP.ringInverse
  have hconj_inv : P⁻¹ * M₂ = M₁ * P⁻¹ := by
    calc P⁻¹ * M₂ = P⁻¹ * (M₂ * P) * P⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
      _ = P⁻¹ * (P * M₁) * P⁻¹ := by rw [← hconj]
      _ = M₁ * P⁻¹ := by simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
  { toFun := fun F => ⟨fun k => pushProj P (F.1 k),
      ⟨fun k => isOrthProj_pushProj hP (F.2.1 k),
       fun k => by rw [trace_pushProj hP (F.2.1 k), F.2.2.1 k],
       fun k₁ k₂ h => pushProj_mono hP (F.2.1 k₁) (F.2.1 k₂) (F.2.2.2.1 k₁ k₂ h),
       fun k => pushProj_invariant hP (F.2.1 k) hconj (F.2.2.2.2 k)⟩⟩
    invFun := fun F => ⟨fun k => pushProj P⁻¹ (F.1 k),
      ⟨fun k => isOrthProj_pushProj hPinv (F.2.1 k),
       fun k => by rw [trace_pushProj hPinv (F.2.1 k), F.2.2.1 k],
       fun k₁ k₂ h => pushProj_mono hPinv (F.2.1 k₁) (F.2.1 k₂) (F.2.2.2.1 k₁ k₂ h),
       fun k => pushProj_invariant hPinv (F.2.1 k) hconj_inv (F.2.2.2.2 k)⟩⟩
    left_inv := fun F => by
      apply Subtype.ext; funext k
      change pushProj P⁻¹ (pushProj P (F.1 k)) = F.1 k
      rw [← pushProj_mul hPinv hP (F.2.1 k), Matrix.nonsing_inv_mul P hP, pushProj_one (F.2.1 k)]
    right_inv := fun F => by
      apply Subtype.ext; funext k
      change pushProj P (pushProj P⁻¹ (F.1 k)) = F.1 k
      rw [← pushProj_mul hP hPinv (F.2.1 k), Matrix.mul_nonsing_inv P hP, pushProj_one (F.2.1 k)]
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_pi; intro k
      exact continuous_pushProj continuous_const ((continuous_apply k).comp continuous_subtype_val)
        (fun _ => hP) (fun F => F.2.1 k)
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply continuous_pi; intro k
      exact continuous_pushProj continuous_const ((continuous_apply k).comp continuous_subtype_val)
        (fun _ => hPinv) (fun F => F.2.1 k) }

lemma reindex_mul_eq {A B : Type} [Fintype A] [Fintype B]
    (σ : A ≃ B) (X Y : Matrix A A ℂ) :
    Matrix.reindex σ σ X * Matrix.reindex σ σ Y = Matrix.reindex σ σ (X * Y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)

/-- Reindexing the finite basis `I ≃ J` induces a homeomorphism of `FlagFiber`. -/
def flagFiberReindexHomeomorph {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (M : Matrix I I ℂ) :
    FlagFiber I M ≃ₜ FlagFiber J (Matrix.reindex e e M) :=
  have hcard : Fintype.card I = Fintype.card J := Fintype.card_congr e
  have hproj_re : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : A ≃ B) {P : Matrix A A ℂ}, IsOrthProj P → IsOrthProj (Matrix.reindex σ σ P) := by
    intro A B _ _ _ _ σ P hP
    constructor
    · ext a b; simp [Matrix.conjTranspose_apply, Matrix.reindex_apply,
        show P (σ.symm b) (σ.symm a) = star (P (σ.symm a) (σ.symm b)) from by
          have := congrFun (congrFun hP.1 (σ.symm b)) (σ.symm a)
          simpa [Matrix.conjTranspose_apply] using this.symm]
    · rw [reindex_mul_eq, hP.2]
  have htr_re : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : A ≃ B) (P : Matrix A A ℂ), (Matrix.reindex σ σ P).trace = P.trace := by
    intro A B _ _ _ _ σ P
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)
  have hcont_re : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : A ≃ B), Continuous (fun P : Matrix A A ℂ => Matrix.reindex σ σ P) := by
    intro A B _ _ _ _ σ
    apply continuous_pi; intro a
    apply continuous_pi; intro b
    exact (continuous_apply (σ.symm b)).comp (continuous_apply (σ.symm a))
  { toFun := fun F => ⟨fun k => Matrix.reindex e e (F.1 (Fin.cast hcard.symm k)),
      ⟨fun k => hproj_re e (F.2.1 _),
       fun k => by rw [htr_re e, F.2.2.1]; rfl,
       fun k₁ k₂ h => by
         rw [reindex_mul_eq]
         exact congrArg (Matrix.reindex e e) (F.2.2.2.1 _ _ h),
       fun k => by
         have h1 : (1 : Matrix J J ℂ) - Matrix.reindex e e (F.1 (Fin.cast hcard.symm k)) =
             Matrix.reindex e e (1 - F.1 (Fin.cast hcard.symm k)) := by
           ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
         rw [h1, reindex_mul_eq, reindex_mul_eq, F.2.2.2.2]
         ext a b; simp [Matrix.reindex_apply]⟩⟩
    invFun := fun F => ⟨fun k => Matrix.reindex e.symm e.symm (F.1 (Fin.cast hcard k)),
      ⟨fun k => hproj_re e.symm (F.2.1 _),
       fun k => by rw [htr_re e.symm, F.2.2.1]; rfl,
       fun k₁ k₂ h => by
         rw [reindex_mul_eq]
         exact congrArg (Matrix.reindex e.symm e.symm) (F.2.2.2.1 _ _ h),
       fun k => by
         have h1 : (1 : Matrix I I ℂ) - Matrix.reindex e.symm e.symm (F.1 (Fin.cast hcard k)) =
             Matrix.reindex e.symm e.symm (1 - F.1 (Fin.cast hcard k)) := by
           ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
         have hM : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
           ext a b; simp [Matrix.reindex_apply]
         have h0 : Matrix.reindex e.symm e.symm
             ((1 - F.1 (Fin.cast hcard k)) * Matrix.reindex e e M * F.1 (Fin.cast hcard k)) = 0 := by
           rw [F.2.2.2.2]; ext a b; simp [Matrix.reindex_apply]
         rw [← reindex_mul_eq, ← reindex_mul_eq, hM, ← h1] at h0
         exact h0⟩⟩
    left_inv := fun F => by
      apply Subtype.ext; funext k; ext a b
      simp [Matrix.reindex_apply]
    right_inv := fun F => by
      apply Subtype.ext; funext k; ext a b
      simp [Matrix.reindex_apply]
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_pi; intro k
      exact (hcont_re e).comp ((continuous_apply _).comp continuous_subtype_val)
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply continuous_pi; intro k
      exact (hcont_re e.symm).comp ((continuous_apply _).comp continuous_subtype_val) }

/-- Every Springer fiber `SpringerFiber n u` of a unipotent `u ∈ GL_n(ℂ)` is homeomorphic
to the standard flag fiber `FlagFiber (Box n c) (stdShiftMat c)` for `c = colPartOfNilp (u - 1)`. -/
theorem springerFiber_homeomorph_stdFlagFiber {n : ℕ} (u : GeneralLinearGroup (Fin n) ℂ)
    (hu : OMA.S_mo_328145.IsUnipotent u) :
    Nonempty (OMA.S_mo_328145.SpringerFiber n u ≃ₜ
      FlagFiber (Box n (colPartOfNilp (Matrix.toLin' ((u : Matrix (Fin n) (Fin n) ℂ) - 1))
          (isNilpotent_toLin' hu) (Module.finrank_fin_fun ℂ)))
        (stdShiftMat (colPartOfNilp (Matrix.toLin' ((u : Matrix (Fin n) (Fin n) ℂ) - 1))
          (isNilpotent_toLin' hu) (Module.finrank_fin_fun ℂ)))) := by
  have hNu : IsNilpotent (Matrix.toLin' ((u : Matrix (Fin n) (Fin n) ℂ) - 1)) :=
    isNilpotent_toLin' hu
  set c := colPartOfNilp (Matrix.toLin' ((u : Matrix (Fin n) (Fin n) ℂ) - 1)) hNu (Module.finrank_fin_fun ℂ)
  obtain ⟨⟨e_lin, he_lin⟩⟩ := exists_equiv_stdShift _ hNu (Module.finrank_fin_fun ℂ)
  let σ : Box n c ≃ Fin n := Fintype.equivFinOfCardEq (card_box c)
  let e_fin : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    e_lin.trans (LinearEquiv.funCongrLeft ℂ ℂ σ.symm)
  let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e_fin.toLinearMap
  let Q : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e_fin.symm.toLinearMap
  have hQP : Q * P = 1 := by
    dsimp [P, Q]
    rw [← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (e_fin.trans e_fin.symm).toLinearMap = 1
    rw [LinearEquiv.self_trans_symm]
    exact LinearMap.toMatrix'_id
  have hPdet : IsUnit P.det := Matrix.isUnit_det_of_left_inverse hQP
  have hconj : P * ((u : Matrix (Fin n) (Fin n) ℂ) - 1) =
      Matrix.reindex σ σ (stdShiftMat c) * P := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v; funext i
    have h1 := congrFun (he_lin v) (σ.symm i)
    have h2 : (Matrix.reindex σ σ (stdShiftMat c)).mulVec (e_fin v) i =
        (stdShiftMat c).mulVec (e_lin v) (σ.symm i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        e_fin, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
      exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    have hPv : ∀ w, Matrix.toLin' P w = e_fin w := fun w => by
      dsimp only [P]; rw [Matrix.toLin'_toMatrix']; rfl
    rw [hPv, hPv]
    change e_fin (Matrix.toLin' ((u : Matrix (Fin n) (Fin n) ℂ) - 1) v) i =
      (Matrix.reindex σ σ (stdShiftMat c)).mulVec (e_fin v) i
    rw [h2, mulVec_stdShiftMat]
    simpa [e_fin] using h1
  obtain ⟨e1⟩ := springerFiber_homeomorph_flagFiber u
  let e2 := flagFiberConjHomeomorph hPdet hconj
  let e3 := (flagFiberReindexHomeomorph σ (stdShiftMat c)).symm
  exact ⟨(e1.trans e2).trans e3⟩

/-! ## Section 3: Recursive Shimomura Affine Paving of `FlagFiber (Box n c) (stdShiftMat c)` -/

/-- The rank-1 orthogonal projection onto the standard basis vector `e_b` in `Box n c → ℂ`. -/
def basisProj {n : ℕ} (c : ColPart n) (b : Box n c) : Matrix (Box n c) (Box n c) ℂ :=
  fun x y => if x = b ∧ y = b then 1 else 0

lemma isOrthProj_basisProj {n : ℕ} (c : ColPart n) (b : Box n c) :
    IsOrthProj (basisProj c b) := by
  constructor
  · ext x y; simp only [Matrix.conjTranspose_apply, basisProj]
    by_cases h : x = b ∧ y = b
    · simp [h.1, h.2]
    · have h' : ¬ (y = b ∧ x = b) := fun ⟨hy, hx⟩ => h ⟨hx, hy⟩
      simp [h, h']
  · ext x y; simp only [Matrix.mul_apply, basisProj]
    rw [Finset.sum_eq_single b]
    · by_cases hx : x = b <;> by_cases hy : y = b <;> simp [hx, hy]
    · intro z _ hz; simp [hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma range_basisProj {n : ℕ} (c : ColPart n) (b : Box n c) :
    LinearMap.range (Matrix.toLin' (basisProj c b)) = ℂ ∙ (Pi.single b (1 : ℂ)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hmul : (basisProj c b).mulVec v = v b • Pi.single b (1 : ℂ) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, basisProj, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · by_cases hx : x = b
        · subst hx; simp
        · simp [hx]
      · intro z _ hz; simp [hz]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [Matrix.toLin'_apply, hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨Pi.single b 1, ?_⟩
    ext x
    simp only [Matrix.toLin'_apply, Matrix.mulVec_single, Matrix.col_apply, Pi.smul_apply,
      op_smul_eq_smul, one_smul, basisProj]
    by_cases hx : x = b
    · subst hx; simp
    · simp [hx]

/-- Lift a projection `Q` on `Box n (c.dec j.1 j.2)` to `1 ⊕ Q` on `Box (n + 1) c`. -/
def liftProj {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (Q : Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ) :
    Matrix (Box (n + 1) c) (Box (n + 1) c) ℂ :=
  fun x y =>
    if hx : x = baseBox c j then
      if y = baseBox c j then 1 else 0
    else if hy : y = baseBox c j then 0
    else Q (quotBoxEquiv c j ⟨x, hx⟩) (quotBoxEquiv c j ⟨y, hy⟩)

/-- Restrict a projection `P` on `Box (n + 1) c` to `Box n (c.dec j.1 j.2)`. -/
def restrictProj {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (P : Matrix (Box (n + 1) c) (Box (n + 1) c) ℂ) :
    Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ :=
  fun a b => P ((quotBoxEquiv c j).symm a).1 ((quotBoxEquiv c j).symm b).1

lemma sum_erase_baseBox {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (f : Box (n + 1) c → ℂ) :
    ∑ z ∈ Finset.univ.erase (baseBox c j), f z =
      ∑ z' : Box n (c.dec j.1 j.2), f ((quotBoxEquiv c j).symm z').1 := by
  refine Finset.sum_bij (fun z hz => quotBoxEquiv c j ⟨z, (Finset.mem_erase.mp hz).1⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ h
    exact congrArg Subtype.val ((quotBoxEquiv c j).injective h)
  · intro z' _
    refine ⟨((quotBoxEquiv c j).symm z').1,
      Finset.mem_erase.mpr ⟨((quotBoxEquiv c j).symm z').2, Finset.mem_univ _⟩, ?_⟩
    exact (quotBoxEquiv c j).apply_symm_apply z'
  · intro z hz
    have h1 : ((quotBoxEquiv c j).symm (quotBoxEquiv c j ⟨z, (Finset.mem_erase.mp hz).1⟩)).1 = z := by
      simp
    rw [h1]

lemma restrictProj_liftProj {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (Q : Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ) :
    restrictProj c j (liftProj c j Q) = Q := by
  ext a b
  dsimp only [restrictProj, liftProj]
  rw [dif_neg ((quotBoxEquiv c j).symm a).2, dif_neg ((quotBoxEquiv c j).symm b).2]
  simp

lemma liftProj_restrictProj {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    {P : Matrix (Box (n + 1) c) (Box (n + 1) c) ℂ}
    (hP : IsOrthProj P) (hbase : basisProj c (baseBox c j) * P = basisProj c (baseBox c j)) :
    liftProj c j (restrictProj c j P) = P := by
  have hcol : ∀ x : Box (n + 1) c, P x (baseBox c j) = if x = baseBox c j then 1 else 0 := by
    have hmem : Pi.single (baseBox c j) (1 : ℂ) ∈ LinearMap.range (Matrix.toLin' P) := by
      have hle := ((isOrthProj_basisProj c (baseBox c j)).mul_eq_left_iff hP).mp hbase
      rw [range_basisProj] at hle
      exact hle (Submodule.subset_span (Set.mem_singleton _))
    have hfix := (hP.mulVec_eq_self_iff _).mpr hmem
    intro x
    have hx := congrFun hfix x
    simpa [Matrix.mulVec_single, Pi.single_apply] using hx
  have hrow : ∀ y : Box (n + 1) c, P (baseBox c j) y = if y = baseBox c j then 1 else 0 := by
    intro y
    have h1 := congrFun (congrFun hP.1 (baseBox c j)) y
    simp only [Matrix.conjTranspose_apply] at h1
    rw [← h1, hcol y]
    split_ifs <;> simp
  ext x y
  dsimp only [liftProj, restrictProj]
  by_cases hx : x = baseBox c j
  · rw [dif_pos hx, hx, hrow y]
  · rw [dif_neg hx]
    by_cases hy : y = baseBox c j
    · rw [dif_pos hy, hy, hcol x, if_neg hx]
    · rw [dif_neg hy]; simp

lemma liftProj_mul {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (Q₁ Q₂ : Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ) :
    liftProj c j Q₁ * liftProj c j Q₂ = liftProj c j (Q₁ * Q₂) := by
  ext x y
  simp only [Matrix.mul_apply]
  by_cases hx : x = baseBox c j
  · subst hx
    rw [Finset.sum_eq_single (baseBox c j)]
    · by_cases hy : y = baseBox c j <;> simp [liftProj, hy]
    · intro z _ hz; simp [liftProj, hz]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · by_cases hy : y = baseBox c j
    · subst hy
      simp only [liftProj, dif_neg hx, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro z _
      by_cases hz : z = baseBox c j <;> simp [hz]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (baseBox c j))]
      have h0 : liftProj c j Q₁ x (baseBox c j) * liftProj c j Q₂ (baseBox c j) y = 0 := by
        simp [liftProj, dif_neg hx]
      rw [h0, zero_add, sum_erase_baseBox c j]
      simp only [liftProj, dif_neg hx, dif_neg hy, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro z' _
      rw [dif_neg ((quotBoxEquiv c j).symm z').2, dif_neg ((quotBoxEquiv c j).symm z').2]
      simp

lemma isOrthProj_liftProj {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    {Q : Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ} (hQ : IsOrthProj Q) :
    IsOrthProj (liftProj c j Q) := by
  constructor
  · ext x y
    simp only [Matrix.conjTranspose_apply, liftProj]
    by_cases hy : y = baseBox c j
    · by_cases hx : x = baseBox c j
      · simp [hx, hy]
      · simp [hx, hy]
    · by_cases hx : x = baseBox c j
      · simp [hx, hy]
      · rw [dif_neg hy, dif_neg hx, dif_neg hx, dif_neg hy]
        have h1 := congrFun (congrFun hQ.1 (quotBoxEquiv c j ⟨x, hx⟩)) (quotBoxEquiv c j ⟨y, hy⟩)
        simpa [Matrix.conjTranspose_apply] using h1
  · rw [liftProj_mul, hQ.2]

lemma trace_liftProj {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (Q : Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ) :
    (liftProj c j Q).trace = Q.trace + 1 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (baseBox c j)), add_comm]
  congr 1
  · rw [sum_erase_baseBox c j]
    apply Finset.sum_congr rfl; intro z' _
    simp only [liftProj, dif_neg ((quotBoxEquiv c j).symm z').2, Subtype.coe_eta,
      Equiv.apply_symm_apply]
  · simp [liftProj]

lemma liftProj_invariance_iff {n : ℕ} (c : ColPart (n + 1)) (j : Fin (c.val 0))
    (Q : Matrix (Box n (c.dec j.1 j.2)) (Box n (c.dec j.1 j.2)) ℂ) :
    (1 - liftProj c j Q) * stdShiftMat c * liftProj c j Q = 0 ↔
      (1 - Q) * stdShiftMat (c.dec j.1 j.2) * Q = 0 := by
  have h1L : ∀ a b : Box (n + 1) c, (1 - liftProj c j Q) a b =
      if ha : a = baseBox c j then 0
      else if hb : b = baseBox c j then 0
      else (1 - Q) (quotBoxEquiv c j ⟨a, ha⟩) (quotBoxEquiv c j ⟨b, hb⟩) := by
    intro a b
    simp only [Matrix.sub_apply, Matrix.one_apply, liftProj]
    by_cases ha : a = baseBox c j
    · by_cases hb : b = baseBox c j
      · simp [ha, hb]
      · simp [ha, hb, Ne.symm hb]
    · by_cases hb : b = baseBox c j
      · simp [ha, hb]
      · rw [dif_neg ha, dif_neg hb, dif_neg ha, dif_neg hb]
        by_cases hab : a = b
        · subst hab; simp
        · have hne' : quotBoxEquiv c j ⟨a, ha⟩ ≠ quotBoxEquiv c j ⟨b, hb⟩ :=
            fun h => hab (congrArg Subtype.val ((quotBoxEquiv c j).injective h))
          simp [hab, hne']
  have hentry : ∀ (x y : Box (n + 1) c),
      ((1 - liftProj c j Q) * stdShiftMat c * liftProj c j Q) x y =
      if hx : x = baseBox c j then 0
      else if hy : y = baseBox c j then 0
      else ((1 - Q) * stdShiftMat (c.dec j.1 j.2) * Q)
        (quotBoxEquiv c j ⟨x, hx⟩) (quotBoxEquiv c j ⟨y, hy⟩) := by
    intro x y
    by_cases hx : x = baseBox c j
    · rw [dif_pos hx]
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro w _
      have h0 : ∑ z : Box (n + 1) c, (1 - liftProj c j Q) x z * stdShiftMat c z w = 0 := by
        apply Finset.sum_eq_zero; intro z _
        rw [h1L, dif_pos hx, zero_mul]
      rw [h0, zero_mul]
    · rw [dif_neg hx]
      by_cases hy : y = baseBox c j
      · rw [dif_pos hy]
        simp only [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro w _
        by_cases hw : w = baseBox c j
        · subst hw
          have h0 : ∑ z : Box (n + 1) c, (1 - liftProj c j Q) x z * stdShiftMat c z (baseBox c j) = 0 := by
            apply Finset.sum_eq_zero; intro z _
            rw [stdShiftMat_baseBox, mul_zero]
          rw [h0, zero_mul]
        · simp [liftProj, dif_neg hw, hy]
      · rw [dif_neg hy]
        simp only [Matrix.mul_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (baseBox c j))]
        have h0w : (∑ z : Box (n + 1) c, (1 - liftProj c j Q) x z * stdShiftMat c z (baseBox c j)) *
            liftProj c j Q (baseBox c j) y = 0 := by
          have h0 : liftProj c j Q (baseBox c j) y = 0 := by simp [liftProj, hy]
          rw [h0, mul_zero]
        rw [h0w, zero_add, sum_erase_baseBox c j]
        apply Finset.sum_congr rfl; intro w' _
        have hw := ((quotBoxEquiv c j).symm w').2
        have hL : liftProj c j Q ((quotBoxEquiv c j).symm w').1 y =
            Q w' (quotBoxEquiv c j ⟨y, hy⟩) := by
          dsimp only [liftProj]; rw [dif_neg hw, dif_neg hy]; simp
        rw [hL]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (baseBox c j))]
        have h0z : (1 - liftProj c j Q) x (baseBox c j) *
            stdShiftMat c (baseBox c j) ((quotBoxEquiv c j).symm w').1 = 0 := by
          rw [h1L, dif_neg hx, dif_pos rfl, zero_mul]
        rw [h0z, zero_add, sum_erase_baseBox c j]
        apply Finset.sum_congr rfl; intro z' _
        have hz := ((quotBoxEquiv c j).symm z').2
        rw [h1L, dif_neg hx, dif_neg hz, stdShiftMat_quotBoxEquiv c j z' w']
        simp
  constructor
  · intro h0
    ext a b
    have hxy := congrFun (congrFun h0 ((quotBoxEquiv c j).symm a).1) ((quotBoxEquiv c j).symm b).1
    rw [hentry, dif_neg ((quotBoxEquiv c j).symm a).2, dif_neg ((quotBoxEquiv c j).symm b).2] at hxy
    simpa using hxy
  · intro h0
    ext x y
    rw [hentry]
    by_cases hx : x = baseBox c j
    · rw [dif_pos hx]; rfl
    · rw [dif_neg hx]
      by_cases hy : y = baseBox c j
      · rw [dif_pos hy]; rfl
      · rw [dif_neg hy, h0]; rfl

/-- Any 1-dimensional `stdShiftMat c`-invariant subspace lies in `ker (stdShift c)`,
so every vector in it is supported on column `0`. -/
lemma rank_one_invariant_supported_col_zero {n : ℕ} (c : ColPart (n + 1))
    {P : Matrix (Box (n + 1) c) (Box (n + 1) c) ℂ}
    (hP : IsOrthProj P) (htr : P.trace = 1)
    (hinv : (1 - P) * stdShiftMat c * P = 0)
    {u : Box (n + 1) c → ℂ} (hu : LinearMap.range (Matrix.toLin' P) = ℂ ∙ u)
    (b : Box (n + 1) c) (hb : b.1.2.1 ≠ 0) : u b = 0 := by
  have huS : u ∈ LinearMap.range (Matrix.toLin' P) := by
    rw [hu]; exact Submodule.subset_span (Set.mem_singleton u)
  have hMu : (stdShiftMat c).mulVec u ∈ ℂ ∙ u := by
    rw [← hu]; exact (hP.invariance_iff.mp hinv) u huS
  rw [Submodule.mem_span_singleton] at hMu
  obtain ⟨μ, hμ⟩ := hMu
  have hpow : ∀ m : ℕ, ((stdShift c) ^ m) u = μ ^ m • u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, ← mulVec_stdShiftMat, ← hμ, smul_smul,
        ← pow_succ]
  obtain ⟨m, hm⟩ := stdShift_isNilpotent c
  have h0 : μ ^ m • u = 0 := by rw [← hpow m, hm]; rfl
  have hu0 : u ≠ 0 := by
    intro hzero
    have hfr := hP.trace_eq_finrank
    rw [htr, hu, hzero, Submodule.span_zero_singleton, finrank_bot] at hfr
    norm_num at hfr
  have hμ0 : μ = 0 := by
    rcases smul_eq_zero.mp h0 with hpow0 | hu0'
    · exact eq_zero_of_pow_eq_zero hpow0
    · exact False.elim (hu0 hu0')
  have hshift0 : stdShift c u = 0 := by
    rw [← mulVec_stdShiftMat, ← hμ, hμ0, zero_smul]
  have hprev_lt : b.1.1.1 < c.val (b.1.2.1 - 1) :=
    lt_of_lt_of_le b.2 (c.antitone (Nat.sub_le _ 1))
  let bprev : Box (n + 1) c :=
    ⟨(b.1.1, ⟨b.1.2.1 - 1, by have := b.1.2.2; omega⟩), hprev_lt⟩
  have hval := congrFun hshift0 bprev
  dsimp only [stdShift, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
  have hcond : bprev.1.2.1 + 1 < n + 1 ∧ bprev.1.1.1 < c.val (bprev.1.2.1 + 1) := by
    refine ⟨by dsimp [bprev]; have := b.1.2.2; omega, ?_⟩
    have heq : bprev.1.2.1 + 1 = b.1.2.1 := by dsimp [bprev]; omega
    rw [heq]; exact b.2
  rw [dif_pos hcond] at hval
  have hbeq : (⟨(bprev.1.1, ⟨bprev.1.2.1 + 1, hcond.1⟩), hcond.2⟩ : Box (n + 1) c) = b := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp [bprev]; omega
  rwa [hbeq] at hval

/-- Main paving theorem: `FlagFiber (Box n c) (stdShiftMat c)` has an even affine paving
with cell-count polynomial `poincare c`. -/
theorem hasEvenPaving_stdFlagFiber :
    ∀ {n : ℕ} (c : ColPart n),
      HasEvenPaving (FlagFiber (Box n c) (stdShiftMat c)) (poincare c)
  | 0, c => by
    have hcard0 : Fintype.card (Box 0 c) = 0 := card_box c
    let e0 : FlagFiber (Box 0 c) (stdShiftMat c) ≃ₜ (Fin 0 → ℂ) :=
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ⟨fun k => Fin.elim0 (hcard0 ▸ k),
          ⟨fun k => Fin.elim0 (hcard0 ▸ k),
           fun k => Fin.elim0 (hcard0 ▸ k),
           fun k => Fin.elim0 (hcard0 ▸ k),
           fun k => Fin.elim0 (hcard0 ▸ k)⟩⟩
        left_inv := fun F => by
          apply Subtype.ext; funext k; exact Fin.elim0 (hcard0 ▸ k)
        right_inv := fun v => by funext k; exact Fin.elim0 k
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    let eEmpty : ((∅ : Set (FlagFiber (Box 0 c) (stdShiftMat c)))ᶜ : Set _) ≃ₜ (Fin 0 → ℂ) :=
      { toFun := fun x => e0 x.1
        invFun := fun v => ⟨e0.symm v, Set.notMem_empty _⟩
        left_inv := fun x => Subtype.ext (e0.symm_apply_apply x.1)
        right_inv := fun v => e0.apply_symm_apply v
        continuous_toFun := e0.continuous.comp continuous_subtype_val
        continuous_invFun := by apply Continuous.subtype_mk; exact e0.symm.continuous }
    have hbase : HasEvenPaving (∅ : Set (FlagFiber (Box 0 c) (stdShiftMat c))) (fun _ => 0) :=
      HasEvenPaving.empty _
    have hpav := HasEvenPaving.attach isClosed_empty 0 _ hbase ⟨eEmpty⟩
    exact hpav.congr fun k => by simp [poincare]
  | n + 1, c => by
    set M := stdShiftMat c
    have hcard : Fintype.card (Box (n + 1) c) = n + 1 := card_box c
    let k0 : Fin (Fintype.card (Box (n + 1) c)) := ⟨0, by omega⟩
    let Z : ℕ → Set (FlagFiber (Box (n + 1) c) M) := fun r =>
      {F | ∀ t : Fin (c.val 0), r ≤ t.1 → (F.1 k0) (baseBox c t) (baseBox c t) = 0}
    have hZ_closed : ∀ r, IsClosed (Z r) := by
      intro r
      have heq : Z r = ⋂ t : Fin (c.val 0), ⋂ (_ : r ≤ t.1),
          {F : FlagFiber (Box (n + 1) c) M | (F.1 k0) (baseBox c t) (baseBox c t) = 0} := by
        ext F; simp [Z]
      rw [heq]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq
          ((continuous_apply (baseBox c t)).comp
            ((continuous_apply (baseBox c t)).comp
              ((continuous_apply k0).comp continuous_subtype_val)))
          continuous_const
    have hZ0 : Z 0 = ∅ := by
      ext F
      simp only [Z, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨u, hu_dot, hu_range, hu_mat⟩ :=
        exists_unit_vec_of_rank_one_proj (F.2.1 k0) (by simpa [k0] using F.2.2.1 k0)
      have hu0 : u = 0 := by
        funext b
        by_cases hb : b.1.2.1 = 0
        · have ht : b.1.1.1 < c.val 0 := hb ▸ b.2
          let t : Fin (c.val 0) := ⟨b.1.1.1, ht⟩
          have hbeq : b = baseBox c t := by
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
            · rfl
            · exact hb
          have h0 := hall t (Nat.zero_le _)
          rw [hu_mat, ← hbeq] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact h1
          · exact star_eq_zero.mp h2
        · exact rank_one_invariant_supported_col_zero c (F.2.1 k0)
            (by simpa [k0] using F.2.2.1 k0) (F.2.2.2.2 k0) hu_range b hb
      rw [hu0, star_zero, dotProduct_zero] at hu_dot
      exact zero_ne_one hu_dot
    have hZtop : Z (c.val 0) = Set.univ := by
      ext F
      simp only [Z, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro t ht; omega
    have hZ_pav : ∀ r (hr : r ≤ c.val 0),
        HasEvenPaving (Z r) (fun k =>
          ∑ t ∈ Finset.range r,
            if ht : t < c.val 0 then
              if t ≤ k then poincare (c.dec t ht) (k - t) else 0
            else 0) := by
      intro r
      induction r with
      | zero =>
        intro _
        have : IsEmpty (Z 0) := by rw [hZ0]; exact Set.isEmpty_coe_sort.mpr rfl
        exact (HasEvenPaving.empty (Z 0)).congr fun k => by simp
      | succ r ih =>
        intro hr
        have hr_lt : r < c.val 0 := by omega
        let j : Fin (c.val 0) := ⟨r, hr_lt⟩
        have hZr_pav := ih (Nat.le_of_lt hr_lt)
        have hsub_pav : HasEvenPaving (FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)))
            (poincare (c.dec r hr_lt)) := hasEvenPaving_stdFlagFiber (c.dec r hr_lt)
        have hZr_sub : Z r ⊆ Z (r + 1) := fun F hF t ht => hF t (by omega)
        have : CompactSpace (Z (r + 1)) := isCompact_iff_compactSpace.mp (hZ_closed (r + 1)).isCompact
        have : T2Space (Z (r + 1)) := inferInstance
        let Z' : Set (Z (r + 1)) := Subtype.val ⁻¹' Z r
        have hZ'_closed : IsClosed Z' := (hZ_closed r).preimage continuous_subtype_val
        let eZ' : Z' ≃ₜ Z r :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hZr_sub x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by
              apply Continuous.subtype_mk; exact continuous_subtype_val.comp continuous_subtype_val
            continuous_invFun := by
              apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val }
        have hZ'_pav := hZr_pav.of_homeomorph eZ'
        have hdiag_ne : ∀ x : (Z'ᶜ : Set (Z (r + 1))),
            (x.1.1.1 k0) (baseBox c j) (baseBox c j) ≠ 0 := by
          intro x h0
          apply x.2
          intro t ht
          rcases Nat.eq_or_lt_of_le ht with heq | hgt
          · have htj : t = j := Fin.ext heq.symm
            rw [htj]; exact h0
          · exact x.1.2 t (by omega)
        have hshear_det : ∀ a : Fin r → ℂ, IsUnit (stdShearMat c j a).det := fun a =>
          Matrix.isUnit_det_of_left_inverse (by
            have h := stdShearMat_mul_neg c j (-a); simpa using h)
        let aOf : (Z'ᶜ : Set (Z (r + 1))) → (Fin r → ℂ) := fun x t =>
          (x.1.1.1 k0) (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩) (baseBox c j) /
            (x.1.1.1 k0) (baseBox c j) (baseBox c j)
        have haOf_cont : Continuous aOf := by
          apply continuous_pi; intro t
          refine Continuous.div ?_ ?_ (fun x => hdiag_ne x)
          · exact (continuous_apply (baseBox c j)).comp
              ((continuous_apply (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩)).comp
                ((continuous_apply k0).comp
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
          · exact (continuous_apply (baseBox c j)).comp
              ((continuous_apply (baseBox c j)).comp
                ((continuous_apply k0).comp
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
        have hcard_dec : Fintype.card (Box n (c.dec r hr_lt)) = n := card_box (c.dec r hr_lt)
        have hshear_k0 : ∀ x : (Z'ᶜ : Set (Z (r + 1))),
            pushProj (stdShearMat c j (-aOf x)) (x.1.1.1 k0) = basisProj c (baseBox c j) := by
          intro x
          obtain ⟨u, hu_dot, hu_range, hu_mat⟩ :=
            exists_unit_vec_of_rank_one_proj (x.1.1.2.1 k0) (by simpa [k0] using x.1.1.2.2.1 k0)
          have huj_ne : u (baseBox c j) ≠ 0 := by
            intro h0
            apply hdiag_ne x
            rw [hu_mat, h0, zero_mul]
          have hstar_ne : star (u (baseBox c j)) ≠ 0 := fun h => huj_ne (star_eq_zero.mp h)
          have ha_eq : ∀ t : Fin r, aOf x t = u (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩) / u (baseBox c j) := by
            intro t
            dsimp only [aOf]
            rw [hu_mat, hu_mat]
            field_simp [huj_ne, hstar_ne]
          have hvec : (stdShearMat c j (-aOf x)).mulVec u = u (baseBox c j) • Pi.single (baseBox c j) (1 : ℂ) := by
            rw [mulVec_stdShearMat]
            ext b
            dsimp only [stdShear, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
              Pi.neg_apply]
            by_cases hcol : b.1.2.1 = 0
            · have hrow_lt : b.1.1.1 < c.val 0 := hcol ▸ b.2
              by_cases hbj : b.1.1.1 < r
              · have hcond : b.1.1.1 < j.1 ∧ j.1 < c.val b.1.2.1 := ⟨hbj, by rw [hcol]; exact hr_lt⟩
                rw [dif_pos hcond]
                have hne : b ≠ baseBox c j := fun heq => by
                  have := congrArg (fun z : Box (n + 1) c => z.1.1.1) heq
                  dsimp [baseBox, j] at this; omega
                rw [Pi.single_eq_of_ne hne, mul_zero]
                have hbeq1 : b = baseBox c ⟨b.1.1.1, hrow_lt⟩ := by
                  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                  · rfl
                  · exact hcol
                have hbeq2 : (⟨(⟨j.1, (c.lt_n_of_lt_val j.2).1⟩, b.1.2), hcond.2⟩ : Box (n + 1) c) =
                    baseBox c j := by
                  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                  · rfl
                  · exact hcol
                rw [hbeq2, ha_eq ⟨b.1.1.1, hbj⟩, ← hbeq1]
                field_simp [huj_ne]; ring
              · rw [dif_neg (by intro ⟨h1, _⟩; exact hbj h1)]
                by_cases hbe : b.1.1.1 = r
                · have hbeq : b = baseBox c j := by
                    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                    · exact hbe
                    · exact hcol
                  rw [hbeq, Pi.single_eq_same, mul_one]
                · have hne : b ≠ baseBox c j := fun heq => by
                    have := congrArg (fun z : Box (n + 1) c => z.1.1.1) heq
                    dsimp [baseBox, j] at this; omega
                  rw [Pi.single_eq_of_ne hne, mul_zero]
                  have hbeq : b = baseBox c ⟨b.1.1.1, hrow_lt⟩ := by
                    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                    · rfl
                    · exact hcol
                  have h0 := x.1.2 ⟨b.1.1.1, hrow_lt⟩ (by dsimp; omega)
                  rw [hu_mat, ← hbeq] at h0
                  rcases mul_eq_zero.mp h0 with h1 | h2
                  · exact h1
                  · exact star_eq_zero.mp h2
            · have hne : b ≠ baseBox c j := fun heq => by
                have := congrArg (fun z : Box (n + 1) c => z.1.2.1) heq
                dsimp [baseBox] at this; exact hcol this
              rw [Pi.single_eq_of_ne hne, mul_zero]
              have hu_b : u b = 0 :=
                rank_one_invariant_supported_col_zero c (x.1.1.2.1 k0)
                  (by simpa [k0] using x.1.1.2.2.1 k0) (x.1.1.2.2.2.2 k0) hu_range b hcol
              split_ifs with hcond
              · let bj : Box (n + 1) c := ⟨(⟨j.1, (c.lt_n_of_lt_val j.2).1⟩, b.1.2), hcond.2⟩
                have hu_j : u bj = 0 :=
                  rank_one_invariant_supported_col_zero c (x.1.1.2.1 k0)
                    (by simpa [k0] using x.1.1.2.2.1 k0) (x.1.1.2.2.2.2 k0) hu_range bj hcol
                change u b + -aOf x ⟨b.1.1.1, hcond.1⟩ * u bj = 0
                rw [hu_b, hu_j, mul_zero, add_zero]
              · exact hu_b
          apply (isOrthProj_pushProj (hshear_det _) (x.1.1.2.1 k0)).eq_of_range_eq
            (isOrthProj_basisProj c (baseBox c j))
          rw [range_pushProj (hshear_det _) (x.1.1.2.1 k0), hu_range, range_basisProj,
            Submodule.map_span, Set.image_singleton, Matrix.toLin'_apply, hvec,
            Submodule.span_singleton_smul_eq (IsUnit.mk0 _ huj_ne)]
        let fwdFlag : (Z'ᶜ : Set (Z (r + 1))) →
            FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)) := fun x =>
          let A := stdShearMat c j (-aOf x)
          have hAdet := hshear_det (-aOf x)
          have hP_proj : ∀ k : Fin (Fintype.card (Box n (c.dec r hr_lt))),
              IsOrthProj (pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩)) :=
            fun k => isOrthProj_pushProj hAdet (x.1.1.2.1 _)
          have hP_base : ∀ k : Fin (Fintype.card (Box n (c.dec r hr_lt))),
              basisProj c (baseBox c j) * pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩) =
                basisProj c (baseBox c j) := fun k => by
            rw [← hshear_k0 x]
            exact pushProj_mono hAdet (x.1.1.2.1 k0) (x.1.1.2.1 _) (x.1.1.2.2.2.1 k0 _ (Nat.zero_le _))
          have hlift : ∀ k : Fin (Fintype.card (Box n (c.dec r hr_lt))),
              liftProj c j (restrictProj c j (pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩))) =
                pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩) :=
            fun k => liftProj_restrictProj c j (hP_proj k) (hP_base k)
          ⟨fun k => restrictProj c j (pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩)),
            ⟨fun k => by
              constructor
              · ext a b
                have h1 := congrFun (congrFun (hP_proj k).1 ((quotBoxEquiv c j).symm a).1)
                  ((quotBoxEquiv c j).symm b).1
                simpa [restrictProj, Matrix.conjTranspose_apply] using h1
              · have hmul := liftProj_mul c j
                  (restrictProj c j (pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩)))
                  (restrictProj c j (pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩)))
                rw [hlift k, (hP_proj k).2] at hmul
                have h2 := congrArg (restrictProj c j) hmul
                simpa [restrictProj_liftProj] using h2.symm,
             fun k => by
              have htr := trace_liftProj c j (restrictProj c j (pushProj A (x.1.1.1 ⟨k.1 + 1, by omega⟩)))
              rw [hlift k, trace_pushProj hAdet (x.1.1.2.1 _), x.1.1.2.2.1] at htr
              push_cast at htr ⊢
              linear_combination htr.symm,
             fun k₁ k₂ hle => by
              have hmul := liftProj_mul c j
                (restrictProj c j (pushProj A (x.1.1.1 ⟨k₁.1 + 1, by omega⟩)))
                (restrictProj c j (pushProj A (x.1.1.1 ⟨k₂.1 + 1, by omega⟩)))
              rw [hlift k₁, hlift k₂] at hmul
              have hmono := pushProj_mono hAdet (x.1.1.2.1 ⟨k₁.1 + 1, by omega⟩)
                (x.1.1.2.1 ⟨k₂.1 + 1, by omega⟩)
                (x.1.1.2.2.2.1 _ _ (show k₁.1 + 1 ≤ k₂.1 + 1 by omega))
              rw [hmono, ← hlift k₁] at hmul
              have h2 := congrArg (restrictProj c j) hmul
              simpa [restrictProj_liftProj] using h2.symm,
             fun k => by
              rw [← liftProj_invariance_iff c j, hlift k]
              exact pushProj_invariant hAdet (x.1.1.2.1 _)
                (stdShearMat_comm_stdShiftMat c j (-aOf x)) (x.1.1.2.2.2.2 _)⟩⟩
        let liftFlag : FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)) →
            FlagFiber (Box (n + 1) c) M := fun F' =>
          ⟨fun k => if hk : k.1 = 0 then basisProj c (baseBox c j)
            else liftProj c j (F'.1 ⟨k.1 - 1, by omega⟩),
            ⟨fun k => by
              dsimp only
              split_ifs with hk
              · exact isOrthProj_basisProj c (baseBox c j)
              · exact isOrthProj_liftProj c j (F'.2.1 _),
             fun k => by
              dsimp only
              split_ifs with hk
              · simp only [Matrix.trace, Matrix.diag_apply, basisProj, hk, zero_add, Nat.cast_one]
                rw [Finset.sum_eq_single (baseBox c j)]
                · simp
                · intro z _ hz; simp [hz]
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
              · rw [trace_liftProj, F'.2.2.1]
                push_cast; norm_cast; omega,
             fun k₁ k₂ hle => by
              dsimp only
              split_ifs with h1 h2 h2
              · exact (isOrthProj_basisProj c (baseBox c j)).2
              · ext x y
                simp only [Matrix.mul_apply, basisProj, liftProj]
                by_cases hx : x = baseBox c j
                · subst hx
                  rw [Finset.sum_eq_single (baseBox c j)]
                  · by_cases hy : y = baseBox c j <;> simp [hy]
                  · intro z _ hz; simp [hz]
                  · intro hm; exact False.elim (hm (Finset.mem_univ _))
                · simp [hx]
              · exfalso; have : k₁.1 ≤ k₂.1 := hle; omega
              · rw [liftProj_mul]
                exact congrArg (liftProj c j) (F'.2.2.2.1 _ _ (show k₁.1 - 1 ≤ k₂.1 - 1 by omega)),
             fun k => by
              dsimp only
              split_ifs with hk
              · ext x y
                simp only [Matrix.mul_apply, Matrix.zero_apply]
                apply Finset.sum_eq_zero; intro w _
                by_cases hw : w = baseBox c j
                · subst hw
                  have h0 : ∑ z, (1 - basisProj c (baseBox c j)) x z * M z (baseBox c j) = 0 := by
                    apply Finset.sum_eq_zero; intro z _
                    change (1 - basisProj c (baseBox c j)) x z * stdShiftMat c z (baseBox c j) = 0
                    rw [stdShiftMat_baseBox, mul_zero]
                  rw [h0, zero_mul]
                · simp [basisProj, hw]
              · rw [liftProj_invariance_iff]; exact F'.2.2.2.2 _⟩⟩
        let invFlag : (Fin r → ℂ) × FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)) →
            FlagFiber (Box (n + 1) c) M := fun p =>
          let A := stdShearMat c j p.1
          have hAdet := hshear_det p.1
          let L := liftFlag p.2
          ⟨fun k => pushProj A (L.1 k),
            ⟨fun k => isOrthProj_pushProj hAdet (L.2.1 k),
             fun k => by rw [trace_pushProj hAdet (L.2.1 k), L.2.2.1 k],
             fun k₁ k₂ h => pushProj_mono hAdet (L.2.1 k₁) (L.2.1 k₂) (L.2.2.2.1 k₁ k₂ h),
             fun k => pushProj_invariant hAdet (L.2.1 k)
               (stdShearMat_comm_stdShiftMat c j p.1) (L.2.2.2.2 k)⟩⟩
        have hinv_k0 : ∀ (a : Fin r → ℂ)
            (F' : FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt))),
            ∃ (s : ℝ), 0 < s ∧
              let v : Box (n + 1) c → ℂ := (stdShearMat c j a).mulVec (Pi.single (baseBox c j) 1)
              (∀ x y : Box (n + 1) c, ((invFlag (a, F')).1 k0) x y = ((s : ℂ)⁻¹) * (v x * star (v y))) ∧
              v (baseBox c j) = 1 ∧
              (∀ t : Fin r, v (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩) = a t) ∧
              (∀ t : Fin (c.val 0), r < t.1 → v (baseBox c t) = 0) := by
          intro a F'
          let v : Box (n + 1) c → ℂ := (stdShearMat c j a).mulVec (Pi.single (baseBox c j) 1)
          have hv_j : v (baseBox c j) = 1 := by
            dsimp only [v]; rw [mulVec_stdShearMat]
            dsimp only [stdShear, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_neg (by intro h; exact lt_irrefl _ h.1), Pi.single_eq_same]
          have hv_lt : ∀ t : Fin r, v (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩) = a t := by
            intro t
            dsimp only [v]; rw [mulVec_stdShearMat]
            dsimp only [stdShear, LinearMap.coe_mk, AddHom.coe_mk]
            have hcond : (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩).1.1.1 < j.1 ∧
                j.1 < c.val (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩).1.2.1 := ⟨t.2, hr_lt⟩
            rw [dif_pos hcond]
            have hne : baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩ ≠ baseBox c j := fun h => by
              have := congrArg (fun z : Box (n + 1) c => z.1.1.1) h
              dsimp [baseBox, j] at this; omega
            rw [Pi.single_eq_of_ne hne, zero_add]
            have heq : (⟨(⟨j.1, _⟩, (baseBox c ⟨t.1, lt_trans t.2 hr_lt⟩).1.2), hcond.2⟩ : Box (n + 1) c) =
                baseBox c j := rfl
            rw [heq, Pi.single_eq_same, mul_one]; rfl
          have hv_gt : ∀ t : Fin (c.val 0), r < t.1 → v (baseBox c t) = 0 := by
            intro t ht
            dsimp only [v]; rw [mulVec_stdShearMat]
            dsimp only [stdShear, LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_neg (by intro h; have h1 : t.1 < r := h.1; omega)]
            have hne : baseBox c t ≠ baseBox c j := fun h => by
              have := congrArg (fun z : Box (n + 1) c => z.1.1.1) h
              dsimp [baseBox, j] at this; omega
            exact Pi.single_eq_of_ne hne _
          obtain ⟨u, hu_dot, hu_range, hu_mat⟩ :=
            exists_unit_vec_of_rank_one_proj ((invFlag (a, F')).2.1 k0)
              (by simpa [k0] using (invFlag (a, F')).2.2.1 k0)
          have hv_span : LinearMap.range (Matrix.toLin' ((invFlag (a, F')).1 k0)) = ℂ ∙ v := by
            have hL0 : (liftFlag F').1 k0 = basisProj c (baseBox c j) := by simp [liftFlag, k0]
            change LinearMap.range (Matrix.toLin' (pushProj (stdShearMat c j a) ((liftFlag F').1 k0))) = ℂ ∙ v
            rw [hL0, range_pushProj (hshear_det a) (isOrthProj_basisProj c (baseBox c j)),
              range_basisProj, Submodule.map_span, Set.image_singleton, Matrix.toLin'_apply]
          have hv_mem : v ∈ ℂ ∙ u := by
            rw [← hu_range, hv_span]; exact Submodule.subset_span (Set.mem_singleton v)
          rw [Submodule.mem_span_singleton] at hv_mem
          obtain ⟨α, hα⟩ := hv_mem
          have hα_ne : α ≠ 0 := by
            intro h0; rw [h0, zero_smul] at hα
            have h1 := congrFun hα (baseBox c j)
            rw [Pi.zero_apply, hv_j] at h1; exact zero_ne_one h1
          let s : ℝ := ‖α‖ ^ 2
          have hs_pos : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hα_ne)
          have hα_mul : α * star α = (s : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          refine ⟨s, hs_pos, ?_, hv_j, hv_lt, hv_gt⟩
          intro x y
          rw [hu_mat]
          change u x * star (u y) = ((s : ℂ)⁻¹) * (v x * star (v y))
          have hx : v x = α * u x := (congrFun hα x).symm
          have hy : v y = α * u y := (congrFun hα y).symm
          rw [hx, hy, star_mul]
          have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
          calc u x * star (u y) = (s : ℂ)⁻¹ * (s : ℂ) * (u x * star (u y)) := by field_simp [hs_ne]
            _ = (s : ℂ)⁻¹ * (α * star α) * (u x * star (u y)) := by rw [hα_mul]
            _ = (s : ℂ)⁻¹ * (α * u x * (star (u y) * star α)) := by ring
        have hinv_mem_Z : ∀ p : (Fin r → ℂ) × FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)),
            invFlag p ∈ Z (r + 1) := by
          intro ⟨a, F'⟩ t ht
          obtain ⟨s, _, hmat, _, _, hv_gt⟩ := hinv_k0 a F'
          rw [hmat, hv_gt t (by omega), zero_mul, mul_zero]
        have hinv_not_Zr : ∀ p : (Fin r → ℂ) × FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)),
            invFlag p ∉ Z r := by
          intro ⟨a, F'⟩ hmem
          obtain ⟨s, hs_pos, hmat, hv_j, _, _⟩ := hinv_k0 a F'
          have h0 := hmem j (le_refl r)
          rw [hmat, hv_j, star_one, mul_one, mul_one] at h0
          exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) h0
        let eStratum : (Z'ᶜ : Set (Z (r + 1))) ≃ₜ
            (Fin r → ℂ) × FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)) :=
          { toFun := fun x => (aOf x, fwdFlag x)
            invFun := fun p => ⟨⟨invFlag p, hinv_mem_Z p⟩, hinv_not_Zr p⟩
            left_inv := fun x => by
              apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext k
              change pushProj (stdShearMat c j (aOf x)) ((liftFlag (fwdFlag x)).1 k) = x.1.1.1 k
              have hLift_k : (liftFlag (fwdFlag x)).1 k =
                  pushProj (stdShearMat c j (-aOf x)) (x.1.1.1 k) := by
                dsimp only [liftFlag]
                split_ifs with hk0
                · have hkeq : k = k0 := Fin.ext hk0
                  rw [hkeq, hshear_k0 x]
                · dsimp only [fwdFlag]
                  have hk1 : (⟨(k.1 - 1) + 1, by omega⟩ : Fin (Fintype.card (Box (n + 1) c))) = k :=
                    Fin.ext (by dsimp; omega)
                  have hbase : basisProj c (baseBox c j) * pushProj (stdShearMat c j (-aOf x)) (x.1.1.1 k) =
                      basisProj c (baseBox c j) := by
                    rw [← hshear_k0 x]
                    exact pushProj_mono (hshear_det _) (x.1.1.2.1 k0) (x.1.1.2.1 k)
                      (x.1.1.2.2.2.1 k0 k (Nat.zero_le _))
                  simpa only [hk1] using liftProj_restrictProj c j
                    (isOrthProj_pushProj (hshear_det _) (x.1.1.2.1 k)) hbase
              rw [hLift_k, ← pushProj_mul (hshear_det _) (hshear_det _) (x.1.1.2.1 k),
                stdShearMat_mul_neg c j (aOf x), pushProj_one (x.1.1.2.1 k)]
            right_inv := fun ⟨a, F'⟩ => by
              have ha_eq : aOf ⟨⟨invFlag (a, F'), hinv_mem_Z (a, F')⟩, hinv_not_Zr (a, F')⟩ = a := by
                funext t
                obtain ⟨s, hs_pos, hmat, hv_j, hv_lt, _⟩ := hinv_k0 a F'
                dsimp only [aOf]
                rw [hmat, hmat, hv_lt t, hv_j, star_one, mul_one, mul_one, mul_one]
                have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
                field_simp [hs_ne]
              apply Prod.ext
              · exact ha_eq
              · apply Subtype.ext; funext k
                change restrictProj c j
                  (pushProj (stdShearMat c j (-aOf ⟨⟨invFlag (a, F'), _⟩, _⟩))
                    (pushProj (stdShearMat c j a) ((liftFlag F').1 ⟨k.1 + 1, by omega⟩))) = F'.1 k
                rw [ha_eq, ← pushProj_mul (hshear_det (-a)) (hshear_det a) ((liftFlag F').2.1 _)]
                have hneg_mul : stdShearMat c j (-a) * stdShearMat c j a = 1 := by
                  have h := stdShearMat_mul_neg c j (-a); simpa using h
                rw [hneg_mul, pushProj_one ((liftFlag F').2.1 _)]
                dsimp only [liftFlag]
                rw [dif_neg (by omega)]
                have hk_eq : (⟨k.1 + 1 - 1, by omega⟩ : Fin (Fintype.card (Box n (c.dec r hr_lt)))) = k :=
                  Fin.ext (by simp)
                rw [hk_eq, restrictProj_liftProj]
            continuous_toFun := by
              refine haOf_cont.prodMk ?_
              apply Continuous.subtype_mk
              apply continuous_pi; intro k
              apply continuous_pi; intro a
              apply continuous_pi; intro b
              have hpush_cont : Continuous (fun x : (Z'ᶜ : Set (Z (r + 1))) =>
                  pushProj (stdShearMat c j (-aOf x)) (x.1.1.1 ⟨k.1 + 1, by omega⟩)) :=
                continuous_pushProj
                  ((continuous_stdShearMat c j).comp haOf_cont.neg)
                  ((continuous_apply _).comp
                    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
                  (fun x => hshear_det (-aOf x))
                  (fun x => x.1.1.2.1 _)
              exact (continuous_apply ((quotBoxEquiv c j).symm b).1).comp
                ((continuous_apply ((quotBoxEquiv c j).symm a).1).comp hpush_cont)
            continuous_invFun := by
              apply Continuous.subtype_mk
              apply Continuous.subtype_mk
              apply Continuous.subtype_mk
              apply continuous_pi; intro k
              have hlift_cont : Continuous (fun p : (Fin r → ℂ) ×
                  FlagFiber (Box n (c.dec r hr_lt)) (stdShiftMat (c.dec r hr_lt)) =>
                  (liftFlag p.2).1 k) := by
                dsimp only [liftFlag]
                split_ifs with hk0
                · exact continuous_const
                · apply continuous_pi; intro x
                  apply continuous_pi; intro y
                  dsimp only [liftProj]
                  split_ifs
                  · exact continuous_const
                  · exact continuous_const
                  · exact continuous_const
                  · exact (continuous_apply _).comp ((continuous_apply _).comp
                      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)))
              exact continuous_pushProj
                ((continuous_stdShearMat c j).comp continuous_fst)
                hlift_cont
                (fun p => hshear_det p.1)
                (fun p => (liftFlag p.2).2.1 k) }
        have hstep := HasEvenPaving.attach_prod_complex hZ'_closed r hZ'_pav hsub_pav ⟨eStratum⟩
        exact hstep.congr fun k => by
          rw [Finset.sum_range_succ, dif_pos hr_lt]
    have hfull := hZ_pav (c.val 0) (le_refl _)
    let eTop : FlagFiber (Box (n + 1) c) M ≃ₜ Z (c.val 0) :=
      { toFun := fun F => ⟨F, by rw [hZtop]; trivial⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by apply Continuous.subtype_mk; exact continuous_id
        continuous_invFun := continuous_subtype_val }
    exact (hfull.of_homeomorph eTop).congr fun k => by
      rw [poincare_succ_eq_sum_range c k]

end MO328145

-- ===== MO328145/Main.lean =====

namespace MO328145

open Matrix

/-- Main theorem proving `the Springer fiber conjugacy theorem`: homeomorphic Springer fibers of unipotent
elements in `GL_n(ℂ)` imply conjugacy in `GL_n(ℂ)`. -/
theorem main_solution :
    ∀ (n : ℕ) (g h : GeneralLinearGroup (Fin n) ℂ),
      OMA.S_mo_328145.IsUnipotent g → OMA.S_mo_328145.IsUnipotent h →
      Nonempty (OMA.S_mo_328145.SpringerFiber n h ≃ₜ OMA.S_mo_328145.SpringerFiber n g) →
      IsConj h g := by
  intro n g h hg hh ⟨ehg⟩
  have hNh : IsNilpotent (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) ℂ) - 1)) :=
    isNilpotent_toLin' hh
  have hNg : IsNilpotent (Matrix.toLin' ((g : Matrix (Fin n) (Fin n) ℂ) - 1)) :=
    isNilpotent_toLin' hg
  set ch := colPartOfNilp (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) ℂ) - 1)) hNh
    (Module.finrank_fin_fun ℂ)
  set cg := colPartOfNilp (Matrix.toLin' ((g : Matrix (Fin n) (Fin n) ℂ) - 1)) hNg
    (Module.finrank_fin_fun ℂ)
  obtain ⟨eh_std⟩ := springerFiber_homeomorph_stdFlagFiber h hh
  obtain ⟨eg_std⟩ := springerFiber_homeomorph_stdFlagFiber g hg
  let e_std : FlagFiber (Box n ch) (stdShiftMat ch) ≃ₜ FlagFiber (Box n cg) (stdShiftMat cg) :=
    (eh_std.symm.trans ehg).trans eg_std
  have hbetti_h := (hasEvenPaving_stdFlagFiber ch).betti
  have hbetti_g := (hasEvenPaving_stdFlagFiber cg).betti
  have hpoinc_eq : ∀ k : ℕ, poincare ch k = poincare cg k := by
    intro k
    have heq_cohom : AbsH (FlagFiber (Box n cg) (stdShiftMat cg)) (2 * k) ≃ₗ[ℚ]
        AbsH (FlagFiber (Box n ch) (stdShiftMat ch)) (2 * k) :=
      absH_equiv_of_homeomorph e_std (2 * k)
    have hfr := heq_cohom.finrank_eq
    rw [(hbetti_g.2 k).2, (hbetti_h.2 k).2] at hfr
    exact hfr.symm
  have hpart_eq : ch = cg := poincare_injective hpoinc_eq
  exact isConj_of_colPart_eq g h hg hh hpart_eq

end MO328145

theorem OMA.solution : type_of% @OMA.S_mo_328145.main :=
  MO328145.main_solution

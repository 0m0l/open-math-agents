import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1

/-!
# Counting heavy differences for the lower endpoint estimate in Erdős 1191

Pair elements of the full prefix with all elements of a shorter prefix.
Weight thresholds allow both orientations, and we only lose the diagonal.
This avoids assuming an upper bound on the dyadic profile.
-/

open Finset

namespace SidonLower

open scoped Classical

/-- Count gaps whose endpoint weight reaches a given dyadic threshold. -/
def gaps (b : ℕ → ℕ) (N q : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => 2 ^ q ≤ Nat.sqrt (N / b i)

lemma geometric (w t : ℕ) :
    (∑ q ∈ range t, if 2 ^ q ≤ w then 2 ^ q else 0) ≤ 2 * w ∧
    (∑ q ∈ range t, if 2 ^ q ≤ w then 2 ^ q else 0) ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, pow_succ]
    split <;> omega

lemma layers (b : ℕ → ℕ) (N t : ℕ) :
    (∑ q ∈ range t, (gaps b N q).card * 2 ^ q) ≤
      2 * ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
  calc
    _ = ∑ q ∈ range t, ∑ i ∈ Icc 1 N,
        if 2 ^ q ≤ Nat.sqrt (N / b i) then 2 ^ q else 0 := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter]
      simp only [gaps, sum_const, smul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun i _ => (geometric _ _).1

noncomputable def block (A : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Icc 1 (2 ^ j)).filter (· ∈ A)

lemma mem_block {A : Set ℕ} {j x : ℕ} :
    x ∈ block A j ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ 2 ^ j := by
  simp [block, and_comm]

lemma heavy {b : ℕ → ℕ} {x i q r n N : ℕ} (hi : 1 ≤ i) (hu : i ≤ N)
    (hx : x ≤ 2 ^ r) (he : b i = x + 1) (hr : q + q + (r + 1) = n)
    (hn : 2 ^ n ≤ N) : i ∈ gaps b N q := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hu⟩, Nat.le_sqrt.mpr ?_⟩
  rw [he, Nat.le_div_iff_mul_le (by omega)]
  have hx' : x + 1 ≤ 2 ^ (r + 1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ r := by positivity
    omega
  calc
    _ ≤ 2 ^ q * 2 ^ q * 2 ^ (r + 1) := Nat.mul_le_mul_left _ hx'
    _ = 2 ^ n := by rw [← pow_add, ← pow_add, hr]
    _ ≤ N := hn

/-- For each pair we can recover both endpoints from its gap and orientation,
except on the diagonal. -/
lemma count {A : Set ℕ} {b : ℕ → ℕ}
    (hb : ∀ i, 0 < i → ∀ x, x ∈ A → x + i ∈ A → b i = x + 1)
    {q r n N : ℕ} (hr : q + q + (r + 1) = n) (hn : 2 ^ n ≤ N)
    (hc : 2 ≤ (block A n).card) :
    (block A r).card * (block A n).card ≤ 4 * (gaps b N q).card := by
  let f (i : ℕ) := (b i - 1, b i - 1 + i)
  let g (i : ℕ) := (b i - 1 + i, b i - 1)
  let S := gaps b N q
  let R := block A r
  have sub : R ×ˢ block A n ⊆ (S.image f ∪ S.image g) ∪ R.image (fun x => (x, x)) := by
    rintro ⟨x, y⟩ h
    obtain ⟨hxr, hyn⟩ := mem_product.mp h
    obtain ⟨hx, _, hxr'⟩ := mem_block.mp hxr
    obtain ⟨hy, _, hyn'⟩ := mem_block.mp hyn
    have hxn : x ≤ 2 ^ n := hxr'.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have he := hb (y-x) (by omega) x hx (by rwa [Nat.add_sub_of_le hxy.le])
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨y-x, heavy (by omega) (by omega) hxr' he hr hn, by simp [f, he, Nat.add_sub_of_le hxy.le]⟩))
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨x, hxr, rfl⟩)
    · have he := hb (x-y) (by omega) y hy (by rwa [Nat.add_sub_of_le hxy.le])
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨x-y, heavy (by omega) (by omega) (hxy.le.trans hxr') he hr hn,
          by simp [g, he, Nat.add_sub_of_le hxy.le]⟩))
  have hcard : R.card * (block A n).card ≤ S.card + S.card + R.card := by
    rw [← card_product]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le))
  have hdiag := Nat.mul_le_mul_left R.card hc
  change R.card * (block A n).card ≤ 4 * S.card
  omega

lemma square_small (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith

lemma scale {d q r n a c : ℕ} (hr : q + q + (r + 1) = n)
    (ha : 2 ^ r ≤ d * a ^ 2 * r) (hc : 2 ^ n ≤ d * c ^ 2 * n) :
    2 ^ n ≤ 2 * d * n * (a * c * 2 ^ q) := by
  have ha' := ha.trans (Nat.mul_le_mul_left (d * a ^ 2) (show r ≤ n by omega))
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ = 2 ^ r * 2 ^ n * (2 ^ q * 2 ^ q * 2) := by
      have hq : (2 : ℕ) ^ q * 2 ^ q * 2 = 2 ^ (q + q + 1) := by rw [← pow_add, pow_succ]
      rw [hq, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ (d * a ^ 2 * n) * (d * c ^ 2 * n) * (2 ^ q * 2 ^ q * 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha' hc) (Nat.mul_le_mul_left _ (by decide))
    _ = _ := by ring

lemma contribution {A : Set ℕ} {b : ℕ → ℕ}
    (hb : ∀ i, 0 < i → ∀ x, x ∈ A → x + i ∈ A → b i = x + 1)
    {d J : ℕ} (h : ∀ j ≥ J, 2 ^ j < d * (block A j).card ^ 2 * j)
    {N n : ℕ} (hn : 2 ^ n ≤ N) (hn4 : 4 ≤ n) (hd : d ≤ n) (hJ : 2 * J ≤ n)
    (q : ℕ) (hq : q < n / 4) :
    2 ^ n ≤ 8 * d * n * ((gaps b N q).card * 2 ^ q) := by
  let r := n - (q + q + 1)
  have hr : q + q + (r + 1) = n := by unfold r; omega
  have big := h n (by omega)
  have hc : 2 ≤ (block A n).card := by
    by_contra! hs
    have ht := Nat.pow_le_pow_left (show (block A n).card ≤ 1 by omega) 2
    have hle : d * (block A n).card ^ 2 * n ≤ n ^ 2 := by
      simpa only [one_pow, mul_one, sq] using
        Nat.mul_le_mul_right n (Nat.mul_le_mul hd ht)
    exact (not_lt_of_ge (hle.trans (square_small n hn4))) big
  calc
    _ ≤ _ := scale hr (h r (by omega)).le big.le
    _ ≤ 2 * d * n * (4 * (gaps b N q).card * 2 ^ q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (count hb hr hn hc))
    _ = _ := by ring

/-- The lower profile alone forces a linear lower bound for the endpoint sum. -/
theorem lower {A : Set ℕ} {d J : ℕ}
    (h : ∀ j ≥ J, 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j)
    {b : ℕ → ℕ} (hb : ∀ i, 0 < i → ∀ x, x ∈ A → x + i ∈ A → b i = x + 1)
    (N : ℕ) (hN : 2 ^ (4 + d + 2 * J) ≤ N) :
    N ≤ 256 * d * ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
  have hp : ∀ j ≥ J, 2 ^ j < d * (block A j).card ^ 2 * j := by
    intro j hj
    have he : (↑(block A j) : Set ℕ) = A ∩ Set.Icc 1 (2 ^ j) := by
      ext x
      simp only [Finset.mem_coe, mem_block, Set.mem_inter_iff, Set.mem_Icc]
    simpa only [← he, Set.ncard_coe_finset] using h j hj
  let n := Nat.log 2 N
  let t := n / 4
  have hn : 4 + d + 2 * J ≤ n := Nat.le_log_of_pow_le (by decide) hN
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hlo : 2 ^ n ≤ N := Nat.pow_log_le_self _ hpos.ne'
  have hhi : N ≤ 2 * 2 ^ n := by
    have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [pow_succ] at h'
    unfold n
    omega
  have ht : 0 < t := by unfold t; omega
  have hnt : n ≤ 8 * t := by unfold t; omega
  have hsum : t * 2 ^ n ≤ 8 * d * n * ∑ q ∈ range t, (gaps b N q).card * 2 ^ q := by
    rw [mul_sum]
    simpa only [sum_const, card_range, smul_eq_mul] using
      (sum_le_sum (s := range t) fun q hq =>
        contribution hb hp hlo (by omega) (by omega) (by omega) q (mem_range.mp hq))
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ ≤ t * (2 * 2 ^ n) := Nat.mul_le_mul_left _ hhi
    _ = 2 * (t * 2 ^ n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hsum
    _ ≤ 2 * (8 * d * (8 * t) * (2 * ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hnt) (layers b N t))
    _ = _ := by ring

end SidonLower

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1.H2 := by
  intro A _ _ d _ J h _ b hb
  refine ⟨256 * d, 2 ^ (4 + d + 2 * J), ?_⟩
  exact SidonLower.lower (b := b) h (fun i hi x hx hy => (hb i hi x).mpr ⟨hx, hy⟩)

import OMAStatements.S_mo_361613

/-!
# Square-root bandwidth for arbitrary finite vertex sets of the planar grid

Source: https://mathoverflow.net/questions/361613
Credit: @Cameron-Lyons

We find an integer function h on the rows with adjacent differences at
most two, such that each value of x + h(y) occurs at most O(√n) times.
Sorting by this quantity finishes the proof. We do not need the vertex
set to be connected, rectangular, or contained in any bounded region
specified in advance.

Start with a bin width R comparable to √n, and reduce the width by a
factor of 256 at each stage. At scale t, where R = t^8 w and w is the old
width, we add a shift between 0 and tw-1. Its random version is uniform
at every row, while each of its parameters affects only 16t²w rows.
We choose the parameters by a fourth moment argument, controlling all
bin counts simultaneously. The relative losses are O(1/t), summable
because t doubles. A separate integer clock at each stage lets the
shifts change on disjoint sets of edges between rows.

The constants are deliberately coarse. The bound obtained below is
3 · 256² · 2^12 · √n.
-/

/-!
## A simultaneous choice from finite lists

Independently choosing a row shift on each block suggests a fourth moment
bound. We implement the argument by conditional expectations, using only
finite sums. The potential tracks the fourth power of the deviation after
all choices have been made.
-/

namespace GridRows

open Finset

noncomputable def avg (s : Finset ℤ) (f : ℤ → ℝ) : ℝ := (∑ a ∈ s, f a) / s.card

lemma avg_const {s : Finset ℤ} (hs : s.Nonempty) (r : ℝ) : avg s (fun _ => r) = r := by
  have hp : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [avg, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hp.ne']

lemma avg_nonneg {s : Finset ℤ} {f : ℤ → ℝ} (h : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ avg s f :=
  div_nonneg (sum_nonneg h) (by positivity)

lemma avg_le {s : Finset ℤ} {f g : ℤ → ℝ} (h : ∀ a ∈ s, f a ≤ g a) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma avg_le_const {s : Finset ℤ} (hs : s.Nonempty) {f : ℤ → ℝ} {r : ℝ} (h : ∀ a ∈ s, f a ≤ r) :
    avg s f ≤ r := (avg_le h).trans_eq (avg_const hs r)

lemma avg_eq {s : Finset ℤ} {f g : ℤ → ℝ} (h : ∀ a ∈ s, f a = g a) :
    avg s f = avg s g := by rw [avg, avg, sum_congr rfl h]

lemma sum_avg {α : Type} (T : Finset α) (s : Finset ℤ) (f : α → ℤ → ℝ) :
    (∑ i ∈ T, avg s (f i)) = avg s (fun a => ∑ i ∈ T, f i a) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

lemma avg_comm (s : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    avg s (fun a => avg s (f a)) = avg s (fun b => avg s (fun a => f a b)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

lemma exists_le_avg {s : Finset ℤ} (hs : s.Nonempty) (f : ℤ → ℝ) :
    ∃ a ∈ s, f a ≤ avg s f := by
  by_contra! h
  have lt := sum_lt_sum_of_nonempty hs h
  have hne : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [sum_const, nsmul_eq_mul, avg, mul_div_cancel₀ _ hne] at lt
  exact (lt_irrefl _ lt)

noncomputable def potential (B D R : ℝ) :=
  D ^ 4 + 8 * B * R * D ^ 2 + 4 * B ^ 3 * R + 4 * B ^ 2 * R ^ 2

/-- A linear upper bound with a centered last term. -/
lemma envelope (B D R μ y : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hm : 0 ≤ μ) (hm' : μ ≤ B)
    (hy : 0 ≤ y) (hy' : y ≤ B) :
    potential B (D + (y - μ)) R ≤ potential B D (R + μ) +
      (4 * D ^ 3 + 16 * B * R * D + (8 * D ^ 2 + 8 * B * R + 3 * B ^ 2) * (B - 2 * μ)) *
        (y - μ) := by
  have hzz : (y - μ) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) _
  have hz : (y - μ) ^ 2 ≤ B * μ + (B - 2 * μ) * (y - μ) := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]
  have hcoef : 0 ≤ 8 * D ^ 2 + 8 * B * R + 3 * B ^ 2 := by positivity
  unfold potential
  linarith only [sq_nonneg ((y - μ) * (D - (y - μ))),
    mul_le_mul_of_nonneg_left hzz (sq_nonneg (y - μ)),
    mul_le_mul_of_nonneg_left hz hcoef, mul_nonneg (pow_nonneg hB 3) hm, sq_nonneg (B * μ)]

lemma avg_potential {s : Finset ℤ} (hs : s.Nonempty) (B D R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (f : ℤ → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ B) :
    avg s (fun a => potential B (D + (f a - avg s f)) R) ≤ potential B D (R + avg s f) := by
  have hm := avg_nonneg (fun a ha => (hf a ha).1)
  have hm' := avg_le_const hs (fun a ha => (hf a ha).2)
  apply le_trans (avg_le fun a ha =>
    envelope B D R (avg s f) (f a) hB hR hm hm' (hf a ha).1 (hf a ha).2)
  apply le_of_eq
  have centered (c k : ℝ) : avg s (fun a => c + k * (f a - avg s f)) = c := by
    have hne : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    rw [avg, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, avg, mul_div_cancel₀ _ hne, sub_self, mul_zero, add_zero,
      mul_comm, mul_div_cancel_right₀ _ hne]
  exact centered _ _

lemma choose_moment (s : Finset ℤ) (hs : s.Nonempty) (B : ℝ) (hB : 0 ≤ B)
    (I T : Finset ℤ) (Y : ℤ → ℤ → ℤ → ℝ)
    (hY : ∀ i ∈ I, ∀ j ∈ T, ∀ a ∈ s, 0 ≤ Y i j a ∧ Y i j a ≤ B) (D : ℤ → ℝ) :
    ∃ f : ℤ → ℤ, (∀ i, f i ∈ s) ∧
    (∑ j ∈ T, (D j + ∑ i ∈ I, (Y i j (f i) - avg s (Y i j))) ^ 4) ≤
      ∑ j ∈ T, potential B (D j) (∑ i ∈ I, avg s (Y i j)) := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    obtain ⟨a, ha⟩ := hs
    exact ⟨fun _ => a, fun _ => ha, by simp [potential]⟩
  | @insert i I hi ih =>
    let R (j : ℤ) := ∑ l ∈ I, avg s (Y l j)
    let E (j a : ℤ) := D j + (Y i j a - avg s (Y i j))
    have hR (j : ℤ) (hj : j ∈ T) : 0 ≤ R j :=
      sum_nonneg fun l hl => avg_nonneg fun a ha =>
        (hY l (mem_insert_of_mem hl) j hj a ha).1
    have hh : avg s (fun a => ∑ j ∈ T, potential B (E j a) (R j)) ≤
        ∑ j ∈ T, potential B (D j) (∑ l ∈ insert i I, avg s (Y l j)) := by
      rw [← sum_avg T s (fun j a => potential B (E j a) (R j))]
      apply sum_le_sum
      intro j hj
      rw [sum_insert hi, add_comm (avg s _)]
      exact avg_potential hs B (D j) (R j) hB (hR _ hj) (Y i j)
        (hY i (mem_insert_self _ _) _ hj)
    obtain ⟨a, ha, hle⟩ := exists_le_avg hs (fun a => ∑ j ∈ T, potential B (E j a) (R j))
    obtain ⟨f, hf, hm⟩ := ih (fun l hl => hY l (mem_insert_of_mem hl)) (fun j => E j a)
    refine ⟨Function.update f i a, fun l => ?_, ?_⟩
    · by_cases h : l = i
      · simpa [h] using ha
      · simpa [h] using hf l
    · apply le_trans _ (hm.trans (hle.trans hh))
      apply le_of_eq
      apply sum_congr rfl
      intro j _
      rw [sum_insert hi, Function.update_self, ← add_assoc]
      unfold E
      have ht : ∀ l ∈ I, Function.update f i a l = f l := by
        intro l hl
        have hli : l ≠ i := by rintro rfl; contradiction
        simp [hli]
      simp +contextual only [ht]

/-- Choose one entry per block, controlling every bin at once. The bound
uses the total mass across bins and does not depend on how many are empty. -/
lemma choose_loads {s : Finset ℤ} (hs : s.Nonempty) {B U N E : ℝ} (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hcost : (4 * B ^ 3 + 16 * B ^ 2 * U) * N ≤ E ^ 4)
    (I T : Finset ℤ) (Y : ℤ → ℤ → ℤ → ℝ)
    (hY : ∀ i ∈ I, ∀ j ∈ T, ∀ a ∈ s, 0 ≤ Y i j a ∧ Y i j a ≤ B)
    (htotal : ∑ j ∈ T, ∑ i ∈ I, avg s (Y i j) ≤ N)
    (hbin : ∀ j ∈ T, ∑ i ∈ I, avg s (Y i j) ≤ 4 * U) :
    ∃ f : ℤ → ℤ, (∀ i, f i ∈ s) ∧ ∀ j ∈ T,
    ∑ i ∈ I, Y i j (f i) ≤ (∑ i ∈ I, avg s (Y i j)) + E := by
  obtain ⟨f, hf, h⟩ := choose_moment s hs B hB I T Y hY (fun _ => 0)
  simp only [zero_add, sum_sub_distrib] at h
  let R (j : ℤ) := ∑ i ∈ I, avg s (Y i j)
  have hsum : ∑ j ∈ T, potential B 0 (R j) ≤ E ^ 4 := by
    apply le_trans _ ((mul_le_mul_of_nonneg_left htotal
      (by positivity : 0 ≤ 4 * B ^ 3 + 16 * B ^ 2 * U)).trans hcost)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hR : 0 ≤ R j := sum_nonneg fun i hi =>
      avg_nonneg fun a ha => (hY i hi j hj a ha).1
    change potential B 0 (R j) ≤ _ * R j
    have hh := mul_le_mul_of_nonneg_left (hbin j hj) (by positivity : 0 ≤ B ^ 2 * R j)
    change B ^ 2 * R j * R j ≤ _ at hh
    unfold potential
    linarith only [hh]
  refine ⟨f, hf, ?_⟩
  intro j hj
  rw [add_comm, ← sub_le_iff_le_add]
  apply (le_abs_self _).trans
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) hE (by decide : 4 ≠ 0), Even.pow_abs (by decide : Even 4)]
  apply le_trans _ (h.trans hsum)
  exact single_le_sum (f := fun k => ((∑ i ∈ I, Y i k (f i)) - ∑ i ∈ I, avg s (Y i k)) ^ 4)
    (fun k _ => by positivity) hj

abbrev Point := ℤ × ℤ

/-- Select one shift parameter for each group of rows. The score of a
point may already be averaged over a second parameter. -/
lemma select_rows {s : Finset ℤ} (hs : s.Nonempty) {B U E : ℝ} (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (V : Finset Point) (T : Finset ℤ) (group : Point → ℤ)
    (hcost : (4 * B ^ 3 + 16 * B ^ 2 * U) * V.card ≤ E ^ 4)
    (F : Point → ℤ → ℤ → ℝ) (hF : ∀ p j, ∀ a ∈ s, 0 ≤ F p j a)
    (hgroup : ∀ i j, ∀ a ∈ s, ∑ p ∈ V with group p = i, F p j a ≤ B)
    (hmass : ∀ p, ∀ a ∈ s, ∑ j ∈ T, F p j a ≤ 1)
    (hbin : ∀ j ∈ T, ∑ p ∈ V, avg s (F p j) ≤ 4 * U) :
    ∃ f : ℤ → ℤ, (∀ i, f i ∈ s) ∧ ∀ j ∈ T,
    ∑ p ∈ V, F p j (f (group p)) ≤ (∑ p ∈ V, avg s (F p j)) + E := by
  let I := V.image group
  let Y (i j a : ℤ) := ∑ p ∈ V with group p = i, F p j a
  have hi : ∀ p ∈ V, group p ∈ I := fun p hp => mem_image_of_mem _ hp
  have he (j : ℤ) : ∑ i ∈ I, avg s (Y i j) = ∑ p ∈ V, avg s (F p j) := by
    rw [← sum_fiberwise_of_maps_to hi (fun p => avg s (F p j))]
    apply sum_congr rfl
    intro i _
    exact (sum_avg _ _ (fun p => F p j)).symm
  have ht : ∑ j ∈ T, ∑ i ∈ I, avg s (Y i j) ≤ (V.card : ℝ) := by
    simp only [he]
    rw [sum_comm]
    apply le_trans (sum_le_card_nsmul _ _ 1 ?_) (by simp)
    intro p _
    rw [sum_avg]
    exact avg_le_const hs (hmass p)
  obtain ⟨f, hf, hh⟩ := choose_loads hs hB hU hE hcost I T Y (fun i _ j _ a ha =>
    ⟨sum_nonneg (fun p _ => hF p j a ha), hgroup i j a ha⟩) ht
      (fun j hj => (he j).trans_le (hbin j hj))
  refine ⟨f, hf, ?_⟩
  intro j hj
  rw [← he]
  apply le_trans _ (hh j hj)
  rw [← sum_fiberwise_of_maps_to hi (fun p => F p j (f (group p)))]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro p hp
  rw [(mem_filter.mp hp).2]

end GridRows

/-!
## Shifting rows without separating neighbors

The integer clock at scale t advances only on edges where the quotient
by t changes but the quotient by 2t does not. The two staggered systems
of blocks give a uniform random shift on every row. The pulses vanish at
block boundaries, so independent choices on neighboring blocks still
give a bounded difference.
-/

namespace GridRows

open Finset

def clock (t y : ℤ) := (y + t) / (2 * t)

def Budget (t : ℤ) (h : ℤ → ℤ) : Prop :=
  ∀ y, |h (y + 1) - h y| ≤ 2 * (1 - ((y + 1) / t - y / t))

lemma div_step {t : ℤ} (ht : 0 < t) (y : ℤ) :
    (y + 1) / t = y / t ∨ (y + 1) / t = y / t + 1 := by
  have hlo : y / t ≤ (y + 1) / t := Int.ediv_le_ediv ht (by omega)
  have hhi : (y + 1) / t ≤ (y + t) / t := Int.ediv_le_ediv ht (by omega)
  have he : (y + t) / t = y / t + 1 := by
    simpa using Int.add_mul_ediv_left y 1 ht.ne'
  omega

lemma clock_eq {t : ℤ} (ht : 0 < t) (y : ℤ) :
    clock t y = y / t - y / (2 * t) := by
  have he : (y + t) / t = y / t + 1 := by
    simpa using Int.add_mul_ediv_left y 1 ht.ne'
  unfold clock
  rw [mul_comm 2, ← Int.ediv_ediv_of_nonneg ht.le, ← Int.ediv_ediv_of_nonneg ht.le, he]
  omega

lemma clock_step {t : ℤ} (ht : 0 < t) (y : ℤ) :
    clock t (y+1) = clock t y ∨ clock t (y+1) = clock t y + 1 := by
  unfold clock
  rw [add_right_comm y]
  exact div_step (by omega) _

lemma budget_end {t : ℤ} (ht : 0 < t) {h : ℤ → ℤ} (hb : Budget t h) (y : ℤ) :
    |h (y+1) - h y| ≤ 2 := by
  have := hb y
  have := div_step ht y
  omega

noncomputable def seeds (A : ℤ) := Ico 0 (2*A)

lemma seeds_nonempty {A : ℤ} (hA : 0 < A) : (seeds A).Nonempty :=
  ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

lemma seeds_card {A : ℤ} (hA : 0 < A) : ((seeds A).card : ℝ) = 2 * A := by
  rw [seeds, Int.card_Ico, sub_zero]
  have he : ((2*A).toNat : ℤ) = 2 * A := Int.toNat_of_nonneg (by omega)
  exact_mod_cast he

def block (A z : ℤ) := z / (8*A)

def pulse (A z a : ℤ) := min a (min (z % (8*A)) (8*A - z % (8*A)))

def fold (A z : ℤ) :=
  if z < 2*A then min z (2*A-1-z) else min (z-2*A) (4*A-1-z)

def offset (A z a b : ℤ) := fold A (pulse A z a + pulse A (z+4*A) b)

lemma pulse_range {A a : ℤ} (hA : 0 < A) (z : ℤ) (ha : a ∈ seeds A) :
    0 ≤ pulse A z a ∧ pulse A z a < 2 * A := by
  have := mem_Ico.mp ha
  have := Int.emod_nonneg z (by omega : 8*A ≠ 0)
  have := Int.emod_lt_of_pos z (by omega : 0 < 8*A)
  unfold pulse
  omega

lemma offset_range {A a b : ℤ} (hA : 0 < A) (z : ℤ) (ha : a ∈ seeds A)
    (hb : b ∈ seeds A) : 0 ≤ offset A z a b ∧ offset A z a b < A := by
  have := pulse_range hA z ha
  have := pulse_range hA (z+4*A) hb
  unfold offset fold
  split <;> omega

lemma fold_lip (A x y : ℤ) : |fold A x - fold A y| ≤ |x-y| := by
  rw [abs_le, abs_eq_max_neg]
  unfold fold
  split_ifs <;> omega

lemma pulse_step {A : ℤ} (hA : 0 < A) {f : ℤ → ℤ} (hf : ∀ i, f i ∈ seeds A) (z : ℤ) :
    |pulse A (z + 1) (f (block A (z + 1))) - pulse A z (f (block A z))| ≤ 1 := by
  have h8 : 0 < 8*A := by omega
  have hu := Int.emod_nonneg (z+1) h8.ne'
  have hv := Int.emod_lt_of_pos z h8
  have he := Int.ediv_mul_add_emod (z+1) (8*A)
  have he' := Int.ediv_mul_add_emod z (8*A)
  rw [abs_le]
  unfold pulse block
  rcases div_step h8 z with h | h
  · rw [h] at he ⊢
    omega
  · rw [h] at he ⊢
    rw [add_mul, one_mul] at he
    have := mem_Ico.mp (hf (z / (8*A)))
    have := mem_Ico.mp (hf (z / (8*A) + 1))
    omega

lemma plateau {A : ℤ} (hA : 0 < A) (z : ℤ) :
    (∀ a ∈ seeds A, pulse A z a = a) ∨
    (∀ b ∈ seeds A, pulse A (z+4*A) b = b) := by
  have h8 : 0 < 8*A := by omega
  have hx := Int.emod_nonneg z h8.ne'
  have hx' := Int.emod_lt_of_pos z h8
  by_cases h : 2*A ≤ z % (8*A) ∧ z % (8*A) ≤ 6*A
  · left
    intro a ha
    have := mem_Ico.mp ha
    unfold pulse
    omega
  right
  intro b hb
  have hm : (z + 4*A) % (8*A) = (z % (8*A) + 4*A) % (8*A) := by
    rw [Int.emod_add_emod]
  have hb' := mem_Ico.mp hb
  unfold pulse
  rw [hm]
  by_cases hl : z % (8*A) < 2*A
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [show z % (8*A) + 4*A = (z % (8*A) - 4*A) + 8*A*1 by omega,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

def rowBlock (t A c y : ℤ) := block A (clock t y + c)

def wave (A : ℤ) (f g : ℤ → ℤ) (z : ℤ) :=
  offset A z (f (block A z)) (g (block A (z + 4*A)))

lemma wave_step {A : ℤ} (hA : 0 < A) {f g : ℤ → ℤ}
    (hf : ∀ i, f i ∈ seeds A) (hg : ∀ i, g i ∈ seeds A) (z : ℤ) :
    |wave A f g (z+1) - wave A f g z| ≤ 2 := by
  unfold wave offset
  apply le_trans (fold_lip _ _ _)
  rw [add_right_comm z 1 (4*A), add_sub_add_comm]
  apply le_trans (abs_add_le _ _)
  exact (add_le_add (pulse_step hA hf z) (pulse_step hA hg (z+4*A))).trans (by decide)

def updated (t A : ℤ) (h f g : ℤ → ℤ) (y : ℤ) :=
  h y + wave A f g (clock t y)

lemma update_budget {t A : ℤ} (ht : 0 < t) (hA : 0 < A) {h f g : ℤ → ℤ}
    (hb : Budget t h) (hf : ∀ i, f i ∈ seeds A) (hg : ∀ i, g i ∈ seeds A) :
    Budget (2*t) (updated t A h f g) := by
  intro y
  have hd : |wave A f g (clock t (y + 1)) - wave A f g (clock t y)| ≤
      2 * (clock t (y+1) - clock t y) := by
    rcases clock_step ht y with he | he
    · simp [he]
    · rw [he, add_sub_cancel_left, mul_one]
      exact wave_step hA hf hg _
  unfold updated
  rw [add_sub_add_comm]
  apply le_trans (abs_add_le _ _) ((add_le_add (hb y) hd).trans _)
  rw [clock_eq ht, clock_eq ht]
  omega

lemma div_window {z w j : ℤ} (hw : 0 < w) (hj : z / w = j) :
    j * w ≤ z ∧ z < (j + 1) * w := by
  rw [← hj]
  exact ⟨Int.ediv_mul_le _ hw.ne', Int.lt_ediv_add_one_mul_self _ hw⟩

/-- A block consists of 8A ticks of the clock, or 16At rows. -/
lemma block_rows {t A : ℤ} (ht : 0 < t) (hA : 0 < A) (c i : ℤ) :
    ∃ lo : ℤ, ∀ y : ℤ, rowBlock t A c y = i → lo ≤ y ∧ y < lo + 16 * A * t := by
  refine ⟨(i * (8*A) - c) * (2*t) - t, ?_⟩
  intro y hy
  have he := div_window (by omega : 0 < 8 * A) hy
  have h1 : i * (8*A) - c ≤ clock t y := by linarith only [he.1]
  have h2 : clock t y < (i + 1) * (8*A) - c := by linarith only [he.2]
  rw [clock, Int.le_ediv_iff_mul_le (by omega)] at h1
  rw [clock, Int.ediv_lt_iff_lt_mul (by omega)] at h2
  constructor <;> linarith only [h1, h2]

end GridRows

/-!
## Counts in integer bins

For any row-dependent translation, at most W points in the same row
can hit a bin of width W. When one seed ranges over its full plateau,
each possible shift has at most two preimages.
-/

namespace GridRows

open Finset

noncomputable def hit (W j x : ℤ) : ℝ := if x / W = j then 1 else 0

lemma hit_nonneg (W j x : ℤ) : 0 ≤ hit W j x := by unfold hit; split <;> norm_num

lemma hit_total (W x : ℤ) (T : Finset ℤ) : ∑ j ∈ T, hit W j x ≤ 1 := by
  simp only [hit, sum_ite_eq]
  split <;> norm_num

lemma sum_hit {α : Type} (V : Finset α) (W j : ℤ) (f : α → ℤ) :
    ∑ p ∈ V, hit W j (f p) = ((V.filter fun p => f p / W = j).card : ℝ) := by
  simp only [hit, sum_boole]

lemma card_interval (lo len : ℤ) (h : 0 ≤ len) : ((Ico lo (lo+len)).card : ℝ) = len := by
  rw [Int.card_Ico, add_sub_cancel_left]
  exact_mod_cast Int.toNat_of_nonneg h

lemma hit_in_bin {x W j : ℤ} (hW : 0 < W) (h : x / W = j) :
    x ∈ Ico (j*W) (j*W+W) := by
  rw [mem_Ico]
  simpa only [one_mul, add_mul] using div_window hW h

noncomputable def load (V : Finset Point) (h : ℤ → ℤ) (W j : ℤ) :=
  ∑ p ∈ V, hit W j (p.1 + h p.2)

lemma block_capacity {t A W : ℤ} (ht : 0 < t) (hA : 0 < A) (hW : 0 < W)
    (V : Finset Point) (c i j : ℤ) (g : ℤ → ℤ) :
    (∑ p ∈ V with rowBlock t A c p.2 = i, hit W j (p.1 + g p.2)) ≤
      16 * (A : ℝ) * t * W := by
  obtain ⟨lo, hlo⟩ := block_rows ht hA c i
  rw [sum_hit]
  let R := Ico lo (lo + 16*A*t) ×ˢ Ico (j*W) (j*W+W)
  have hc : (R.card : ℝ) = 16 * (A : ℝ) * t * W := by
    unfold R
    rw [card_product, Nat.cast_mul,
      card_interval _ _ (by positivity), card_interval _ _ hW.le]
    push_cast
    rfl
  rw [← hc, Nat.cast_le]
  apply card_le_card_of_injOn (fun p : Point => (p.2, p.1 + g p.2))
  · intro p hp
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨mem_Ico.mpr (hlo p.2 (mem_filter.mp hp).2), hit_in_bin hW hx⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    change (y, x + g y) = (y', x' + g y') at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp [add_right_cancel he]

def slope (A z : ℤ) : Bool := decide (z < A ∨ (2*A ≤ z ∧ z < 3*A))

lemma two_preimages {A c a b : ℤ} (ha : a ∈ seeds A) (hb : b ∈ seeds A)
    (he : fold A (a+c) = fold A (b+c)) (hs : slope A (a+c) = slope A (b+c)) :
    a = b := by
  have := mem_Ico.mp ha
  have := mem_Ico.mp hb
  simp only [slope, decide_eq_decide] at hs
  unfold fold at he
  split_ifs at he <;> omega

lemma fold_avg {A W : ℤ} (hA : 0 < A) (hW : 0 < W) (x j c : ℤ) :
    avg (seeds A) (fun a => hit W j (x + fold A (a+c))) ≤ (W : ℝ) / A := by
  rw [avg, sum_hit, seeds_card hA]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  rw [show (W : ℝ) / A = (W * 2 : ℝ) / (2 * A) by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let R := Ico (j*W) (j*W+W) ×ˢ (univ : Finset Bool)
  have hR : (R.card : ℝ) = (W : ℝ) * 2 := by
    unfold R
    rw [card_product, Nat.cast_mul, card_interval _ _ hW.le]
    simp
  rw [← hR, Nat.cast_le]
  apply card_le_card_of_injOn (fun a => (x + fold A (a+c), slope A (a+c)))
  · intro a ha
    exact mem_product.mpr ⟨hit_in_bin hW (mem_filter.mp ha).2, mem_univ _⟩
  · intro a ha b hb he
    exact two_preimages (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (add_left_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2

noncomputable def score (A W z x j a b : ℤ) : ℝ := hit W j (x + offset A z a b)

lemma expected_hit {A W : ℤ} (hA : 0 < A) (hW : 0 < W) (z x j : ℤ) :
    avg (seeds A) (fun a => avg (seeds A) (score A W z x j a)) ≤ (W : ℝ) / A := by
  rcases plateau hA z with h | h
  · rw [avg_comm (seeds A) (score A W z x j)]
    apply avg_le_const (seeds_nonempty hA)
    intro b _
    apply le_trans _ (fold_avg hA hW x j (pulse A (z+4*A) b))
    apply avg_le
    intro a ha
    simp only [score, offset, h a ha, le_refl]
  · apply avg_le_const (seeds_nonempty hA)
    intro a _
    apply le_trans _ (fold_avg hA hW x j (pulse A z a))
    apply avg_le
    intro b hb
    simp only [score, offset, h b hb, add_comm (pulse A z a), le_refl]

/-- Only t+2 consecutive old bins can contribute to any new one. -/
noncomputable def window (t w W j : ℤ) :=
  Ico (j * W / w - t) (j * W / w - t + (t + 2))

lemma in_window {t w W x v j : ℤ} (hW : 0 < W) (hw : W ≤ w)
    (hv : 0 ≤ v ∧ v < t * w) (hj : (x+v) / W = j) :
    x / w ∈ window t w W j := by
  have hw' := hW.trans_le hw
  have h₁ := div_window hW hj
  have h₂ := div_window hw' (show j * W / w = j * W / w from rfl)
  rw [window, mem_Ico, Int.le_ediv_iff_mul_le hw', Int.ediv_lt_iff_lt_mul hw']
  constructor <;> linarith

lemma point_bound {t w W : ℤ} (ht : 0 < t) (hW : 0 < W) (hw : W ≤ w) (z x j : ℤ) :
    avg (seeds (t*w)) (fun a => avg (seeds (t*w)) (score (t*w) W z x j a)) ≤
      ((W : ℝ) / ↑(t*w)) * ∑ k ∈ window t w W j, hit w k x := by
  have hA := mul_pos ht (hW.trans_le hw)
  have hs := seeds_nonempty hA
  simp only [hit, sum_ite_eq]
  by_cases he : x / w ∈ window t w W j
  · rw [if_pos he, mul_one]
    exact expected_hit hA hW _ _ _
  · rw [if_neg he, mul_zero]
    apply avg_le_const hs
    intro a ha
    apply avg_le_const hs
    intro b hb
    have hne : (x + offset (t*w) z a b) / W ≠ j :=
      fun hj => he (in_window hW hw (offset_range hA z ha hb) hj)
    simp [score, hit, hne]

lemma expected_load {t w W : ℤ} (ht : 0 < t) (hW : 0 < W) (hw : W ≤ w)
    (V : Finset Point) (h : ℤ → ℤ) (K : ℝ) (hprev : ∀ j, load V h w j ≤ K * w) (j : ℤ) :
    (∑ p ∈ V, avg (seeds (t*w)) (fun a => avg (seeds (t*w))
      (score (t*w) W (clock t p.2) (p.1 + h p.2) j a))) ≤
      K * W * (1 + 2 / (t : ℝ)) := by
  have hw' := hW.trans_le hw
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hw'' : 0 < (w : ℝ) := by exact_mod_cast hw'
  have hc : ((window t w W j).card : ℝ) = (t : ℝ) + 2 := by
    rw [window, card_interval _ _ (by omega)]
    push_cast
    rfl
  apply le_trans (sum_le_sum (fun p (_ : p ∈ V) =>
    point_bound ht hW hw (clock t p.2) (p.1+h p.2) j)) _
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ ((W : ℝ) / ↑(t*w)) * ∑ _k ∈ window t w W j, K * w := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun k _ => hprev k)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hc, Int.cast_mul]
      field_simp

end GridRows

/-!
## Refining the bins

We fix the seeds of the first system of blocks while averaging over the
second, then fix the second system. In each pass the deviation bound only
uses the capacity of a single row block and the total mass of all points.
-/

namespace GridRows

open Finset

noncomputable def weight (A t W : ℤ) (h : ℤ → ℤ) (p : Point) (j a b : ℤ) : ℝ :=
  score A W (clock t p.2) (p.1 + h p.2) j a b

lemma weight_capacity {t A W : ℤ} (ht : 0 < t) (hA : 0 < A) (hW : 0 < W)
    (V : Finset Point) (c i j : ℤ) (h a b : ℤ → ℤ) :
    (∑ p ∈ V with rowBlock t A c p.2 = i,
      weight A t W h p j (a p.2) (b p.2)) ≤ 16 * (A : ℝ) * t * W := by
  simpa only [weight, score, add_assoc] using block_capacity ht hA hW V c i j
    (fun y => h y + offset A (clock t y) (a y) (b y))

lemma both_choices {t A W : ℤ} (ht : 0 < t) (hA : 0 < A) (hW : 0 < W)
    (V : Finset Point) (T : Finset ℤ) (h : ℤ → ℤ) {U E : ℝ} (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hcost : (4 * (16 * (A : ℝ) * t * W) ^ 3 + 16 * (16 * (A : ℝ) * t * W) ^ 2 * U) *
      V.card ≤ E ^ 4) (hEU : E ≤ U)
    (hstart : ∀ j, (∑ p ∈ V, avg (seeds A) (fun a =>
      avg (seeds A) (weight A t W h p j a))) ≤ U + 2 * E) :
    ∃ f g : ℤ → ℤ, (∀ i, f i ∈ seeds A) ∧ (∀ i, g i ∈ seeds A) ∧
      ∀ j ∈ T, load V (updated t A h f g) W j ≤ U + 4 * E := by
  let s := seeds A
  have hs := seeds_nonempty hA
  let F (p : Point) (j a : ℤ) := avg s (weight A t W h p j a)
  have hF (p : Point) (j : ℤ) : ∀ a ∈ s, 0 ≤ F p j a :=
    fun _ _ => avg_nonneg (fun _ _ => hit_nonneg ..)
  have hfirst (i j : ℤ) (a : ℤ) (_ : a ∈ s) :
      ∑ p ∈ V with rowBlock t A 0 p.2 = i, F p j a ≤ 16 * (A : ℝ) * t * W := by
    unfold F
    rw [sum_avg]
    exact avg_le_const hs (fun b _ => weight_capacity ht hA hW V 0 i j h (fun _ => a) (fun _ => b))
  have hmass (p : Point) (a : ℤ) (_ : a ∈ s) : ∑ j ∈ T, F p j a ≤ 1 := by
    unfold F
    rw [sum_avg]
    exact avg_le_const hs (fun _ _ => hit_total _ _ T)
  have hb (j : ℤ) : ∑ p ∈ V, avg s (F p j) ≤ U + 2*E := hstart j
  obtain ⟨f, hf, h1⟩ := select_rows hs (by positivity) hU hE V T
    (fun p => rowBlock t A 0 p.2) hcost F hF hfirst hmass
    (fun j _ => (hb j).trans (by linarith))
  let a (y : ℤ) := f (rowBlock t A 0 y)
  let G (p : Point) (j b : ℤ) := weight A t W h p j (a p.2) b
  have hmid (j : ℤ) (hj : j ∈ T) : ∑ p ∈ V, avg s (G p j) ≤ U + 3 * E := by
    apply le_trans (h1 j hj)
    linarith only [hb j]
  have hgcap (i j b : ℤ) (_ : b ∈ s) :
      ∑ p ∈ V with rowBlock t A (4*A) p.2 = i, G p j b ≤ 16 * (A : ℝ) * t * W :=
    weight_capacity ht hA hW V (4*A) i j h a (fun _ => b)
  obtain ⟨g, hg, h2⟩ := select_rows hs (by positivity) hU hE V T
    (fun p => rowBlock t A (4*A) p.2) hcost G (fun _ _ _ _ => hit_nonneg ..) hgcap
    (fun _ _ _ => hit_total _ _ T) (fun j hj => (hmid j hj).trans (by linarith))
  refine ⟨f, g, hf, hg, ?_⟩
  intro j hj
  apply le_trans _ ((h2 j hj).trans (by linarith only [hmid j hj]))
  simp only [load, updated, wave, G, weight, score, a, rowBlock, add_zero, add_assoc, le_refl]

lemma refine_load {t w W : ℤ} (ht : 0 < t) (hW : 0 < W) (hw : W ≤ w)
    (V : Finset Point) (h : ℤ → ℤ) (hb : Budget t h) {K : ℝ} (hK : 0 ≤ K)
    (hprev : ∀ j, load V h w j ≤ K * w)
    (hcost : (4 * (16 * (↑(t*w) : ℝ) * t * W) ^ 3 +
      16 * (16 * (↑(t*w) : ℝ) * t * W) ^ 2 * (K * W)) * V.card ≤ (K * W / t) ^ 4) :
    ∃ H : ℤ → ℤ, Budget (2*t) H ∧ ∀ j, load V H W j ≤ K * W * (1 + 4 / t) := by
  let A := t * w
  have hA : 0 < A := mul_pos ht (hW.trans_le hw)
  let T := (V ×ˢ Ico 0 A).image (fun p => (p.1.1 + (h p.1.2 + p.2)) / W)
  have hU : 0 ≤ K * (W : ℝ) := by positivity
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show (1 : ℤ) ≤ t by omega)
  obtain ⟨f, g, hf, hg, hT⟩ := both_choices ht hA hW V T h hU (by positivity) hcost
    (div_le_self hU ht') (fun j => (expected_load ht hW hw V h K hprev j).trans_eq (by ring))
  refine ⟨updated t A h f g, update_budget ht hA hb hf hg, ?_⟩
  intro j
  by_cases hj : j ∈ T
  · exact (hT _ hj).trans_eq (by ring)
  · have hzero : load V (updated t A h f g) W j = 0 := by
      apply sum_eq_zero
      intro p hp
      apply if_neg
      intro he
      apply hj
      let z := clock t p.2
      exact mem_image.mpr ⟨(p, wave A f g z), mem_product.mpr ⟨hp, mem_Ico.mpr
        (offset_range hA z (hf _) (hg _))⟩, he⟩
    rw [hzero]
    positivity

end GridRows

/-!
## Parameter choices

The bin width drops by 256 each time t doubles. The quantity
R = t^8 w stays fixed. This exponent exactly balances the fourth
moment estimate for the increasingly narrow bins.
-/

namespace GridRows

open Finset

noncomputable def rate (t : ℝ) := 256 * (2 * t / (t+1)) ^ 12

lemma rate_bounds {t : ℝ} (ht : 1 ≤ t) : 256 ≤ rate t ∧ rate t ≤ 256 * 2 ^ 12 := by
  have h1 : 1 ≤ 2 * t / (t+1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 2 * t / (t+1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  constructor
  · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
  · unfold rate
    gcongr

lemma rate_step {t : ℝ} (ht : 1 ≤ t) : rate t * (1 + 4 / t) ≤ rate (2*t) := by
  have hp : 0 < t := by linarith
  have h : 1 + 4 / t ≤ (1 + 1 / (2*t+1)) ^ 12 := by
    have ha : -2 ≤ 1 / (2*t+1) := by linarith [show (0 : ℝ) ≤ 1 / (2*t+1) by positivity]
    apply le_trans _ (one_add_mul_le_pow ha 12)
    norm_num
    field_simp
    linarith
  have he : 2 * (2*t) / (2*t+1) = (2*t / (t+1)) * (1 + 1 / (2*t+1)) := by
    field_simp
    ring
  rw [rate, rate, he, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma cost_bound {N C R t W : ℝ} (hN : N ≤ R ^ 2) (hC : 256 ≤ C) (ht : 1 ≤ t) (hW : 0 < W)
    (hR : R = t ^ 8 * (256 * W)) :
    (4 * (16 * (t * (256 * W)) * t * W) ^ 3 +
      16 * (16 * (t * (256 * W)) * t * W) ^ 2 * (C * R * W)) * N ≤
      (C * R * W / t) ^ 4 := by
  have ht' : 0 < t := by linarith
  have hC' : 0 < C := by linarith
  have hR' : 0 < R := by rw [hR]; positivity
  let B := 16 * (t * (256 * W)) * t * W
  let U := C * R * W
  have hB : B ≤ U := by
    unfold B U
    rw [hR]
    calc
      _ = 16 * t ^ 2 * (256 * W) * W := by ring
      _ ≤ C * t ^ 8 * (256 * W) * W := by gcongr <;> linarith
      _ = _ := by ring
  have hu : 0 ≤ U := by unfold U; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hconst : (20 : ℝ) * 256 * 256 ≤ C ^ 3 := by
    exact le_trans (by norm_num : (20 : ℝ) * 256 * 256 ≤ 256 ^ 3) (by gcongr)
  calc
    _ ≤ (4 * B ^ 3 + 16 * B ^ 2 * U) * R ^ 2 := mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ 20 * B ^ 2 * U * R ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg B)]
    _ ≤ _ := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        _ = (20 * 256 * 256) * C * R ^ 4 * W ^ 4 := by
          unfold B U
          rw [hR]
          ring
        _ ≤ C ^ 3 * C * R ^ 4 * W ^ 4 := by gcongr
        _ = _ := by ring

lemma descend (V : Finset Point) (R : ℝ) (hN : (V.card : ℝ) ≤ R ^ 2)
    (m : ℕ) (t : ℤ) (ht : 0 < t) (hR : R = (t : ℝ) ^ 8 * 256 ^ m)
    (h : ℤ → ℤ) (hb : Budget t h)
    (hh : ∀ j, load V h (256 ^ m) j ≤ rate t * R * (↑((256 : ℤ) ^ m) : ℝ)) :
    ∃ H : ℤ → ℤ, (∀ y, |H (y+1) - H y| ≤ 2) ∧
      ∀ j, load V H 1 j ≤ (256 * 2 ^ 12) * R := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show (1 : ℤ) ≤ t by omega)
  have hR' : 0 < R := by rw [hR]; positivity
  obtain ⟨hl, hu⟩ := rate_bounds ht'
  induction m generalizing t h with
  | zero =>
    refine ⟨h, budget_end ht hb, ?_⟩
    intro j
    have hh' := hh j
    rw [pow_zero, Int.cast_one, mul_one] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right hu hR'.le)
  | succ m ih =>
    let W : ℤ := 256 ^ m
    have hW : 0 < W := by unfold W; positivity
    have he : R = (t : ℝ) ^ 8 * (256 * (W : ℝ)) := by
      simpa only [W, Int.cast_pow, Int.cast_ofNat, pow_succ' (256 : ℝ)] using hR
    have hstep := cost_bound hN hl ht' (show 0 < (W : ℝ) by positivity) he
    have hpow : (256 : ℤ) ^ m.succ = 256 * W := pow_succ' _ _
    rw [hpow] at hh
    obtain ⟨H, hH, hH'⟩ := refine_load ht hW (by omega : W ≤ 256 * W) V h hb
      (mul_nonneg (by linarith : 0 ≤ rate t) hR'.le) hh
      (by simpa only [Int.cast_mul, Int.cast_ofNat] using hstep)
    have ht2 : (1:ℝ) ≤ ↑(2*t : ℤ) := by exact_mod_cast (show (1 : ℤ) ≤ 2*t by omega)
    refine ih (2*t) (by omega) ?_ H hH ?_ ht2 (rate_bounds ht2).1 (rate_bounds ht2).2
    · rw [Int.cast_mul, Int.cast_ofNat, hR, pow_succ]
      ring
    · intro j
      apply le_trans (hH' j)
      rw [Int.cast_mul, Int.cast_ofNat]
      calc
        _ = rate t * (1 + 4 / (t : ℝ)) * R * W := by ring
        _ ≤ _ := by gcongr; exact rate_step ht'

lemma small_levels (V : Finset Point) (hV : V.Nonempty) :
    ∃ H : ℤ → ℤ, (∀ y, |H (y+1) - H y| ≤ 2) ∧
      ∀ j, load V H 1 j ≤ (256 * 2 ^ 12 * 256) * Real.sqrt V.card := by
  have hs : 1 ≤ Real.sqrt V.card := by
    have hcard : (1 : ℝ) ≤ V.card := by exact_mod_cast (show 1 ≤ V.card from card_pos.mpr hV)
    simpa using Real.sqrt_le_sqrt hcard
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hs (by norm_num : (1 : ℝ) < 256)
  let R : ℝ := 256 ^ (k + 1)
  have hN : (V.card : ℝ) ≤ R ^ 2 := (Real.sqrt_le_iff.mp hk'.le).2
  have h0 : Budget 1 (fun _ => 0) := by intro y; simp
  have hstart (j : ℤ) : load V (fun _ => 0) (256 ^ (k+1)) j ≤
      rate 1 * R * (↑((256 : ℤ) ^ (k+1)) : ℝ) := by
    unfold load
    rw [sum_hit]
    apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) _
    apply hN.trans
    rw [Int.cast_pow, Int.cast_ofNat, show rate 1 = 256 by norm_num [rate]]
    change R ^ 2 ≤ 256 * R * R
    nlinarith [sq_nonneg R]
  obtain ⟨H, hH, hH'⟩ := descend V R hN (k+1) 1 (by decide)
    (by simp [R]) (fun _ => 0) h0 (by simpa only [Int.cast_one] using hstart)
  refine ⟨H, hH, ?_⟩
  intro j
  apply (hH' j).trans
  rw [mul_assoc (256 * 2 ^ 12 : ℝ), show R = 256 * 256 ^ k from pow_succ' _ _]
  gcongr

end GridRows

/-!
## Turning a height function into a numbering

Sort by height, breaking ties by the vertical coordinate. An edge spans
at most three levels, including both endpoints.
-/

namespace GridRows

open Finset OMA.S_mo_361613

def height (h : ℤ → ℤ) (p : Point) := p.1 + h p.2

lemma edge_height {h : ℤ → ℤ} (hl : ∀ y, |h (y+1) - h y| ≤ 2) {u v : Point}
    (huv : GridAdj u v) : |height h u - height h v| ≤ 2 := by
  unfold GridAdj at huv
  rw [abs_eq_max_neg, abs_eq_max_neg] at huv
  unfold height
  have ha := abs_le.mp (hl u.2)
  have hb := abs_le.mp (hl v.2)
  rw [abs_le]
  rcases lt_trichotomy u.2 v.2 with he|he|he
  · rw [show u.2 + 1 = v.2 by omega] at ha
    omega
  · rw [he]
    omega
  · rw [show v.2 + 1 = u.2 by omega] at hb
    omega

lemma by_key {α β : Type} [Fintype α] [LinearOrder β] {n : ℕ}
    (hn : Fintype.card α = n) (key : α → β) (hi : Function.Injective key) :
    ∃ e : α ≃ Fin n, ∀ u v : α, e u ≤ e v → key u ≤ key v := by
  let _ : LinearOrder α := LinearOrder.lift' key hi
  let e := (Fintype.orderIsoFinOfCardEq α hn).symm
  exact ⟨e.toEquiv, fun _ _ huv => e.le_iff_le.mp huv⟩

lemma sorted (V : Finset Point) (h : ℤ → ℤ) :
    ∃ e : V ≃ Fin V.card, ∀ u v : V, e u ≤ e v → height h u.val ≤ height h v.val := by
  let key (p : Point) := toLex (height h p, p.2)
  have hi : Function.Injective key := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have he' : (x + h y, y) = (x' + h y', y') := congrArg ofLex he
    obtain ⟨he', rfl⟩ := Prod.mk.inj he'
    simp [add_right_cancel he']
  obtain ⟨e, he⟩ := by_key (Fintype.card_coe V) (fun p : V => key p.val)
    (fun _ _ h => Subtype.ext (hi h))
  refine ⟨e, ?_⟩
  intro u v huv
  have hu := he u v huv
  exact (Prod.Lex.toLex_le_toLex.mp hu).elim le_of_lt (fun he => he.1.le)

lemma three_levels {V : Finset Point} {h : ℤ → ℤ} {D : ℝ}
    (hc : ∀ j, load V h 1 j ≤ D) (j : ℤ) :
    ((V.filter fun p => height h p ∈ Ico j (j+3)).card : ℝ) ≤ 3 * D := by
  have he : ((V.filter fun p => height h p ∈ Ico j (j+3)).card : ℝ) =
      ∑ k ∈ Ico j (j + 3), load V h 1 k := by
    unfold load
    rw [sum_comm]
    simp only [hit, Int.ediv_one, sum_ite_eq, sum_boole, height]
    rfl
  rw [he]
  apply le_trans (sum_le_card_nsmul _ _ D (fun k _ => hc k)) _
  rw [nsmul_eq_mul, card_interval _ _ (by decide)]
  norm_num

lemma ordered_diff {V : Finset Point} {h : ℤ → ℤ} {D : ℝ}
    (hc : ∀ j, load V h 1 j ≤ D) (e : V ≃ Fin V.card)
    (he : ∀ u v : V, e u ≤ e v → height h u.val ≤ height h v.val)
    (u v : V) (huv : e u ≤ e v) (hh : |height h u.val - height h v.val| ≤ 2) :
    (↑(e v).val : ℝ) - ↑(e u).val ≤ 3 * D := by
  rw [← Nat.cast_sub (Fin.le_def.mp huv), ← Fin.card_Ico]
  apply le_trans _ (three_levels hc (height h u.val))
  rw [Nat.cast_le]
  apply card_le_card_of_injOn (fun i => (e.symm i).val)
  · intro i hi
    obtain ⟨h1, h2⟩ := mem_Ico.mp hi
    have hu := he u (e.symm i) (by rw [e.apply_symm_apply]; exact h1)
    have hv := he (e.symm i) v (by rw [e.apply_symm_apply]; exact h2.le)
    have := abs_le.mp hh
    exact mem_filter.mpr ⟨(e.symm i).property, mem_Ico.mpr ⟨hu, by change height h (e.symm i).val < height h u.val + 3; omega⟩⟩
  · intro i _ j _ hij
    exact e.symm.injective (Subtype.ext hij)

end GridRows

open GridRows

theorem OMA.solution : type_of% @OMA.S_mo_361613.main := by
  refine ⟨3 * (256 * 2 ^ 12 * 256), ?_⟩
  intro V
  by_cases hV : V.Nonempty
  · obtain ⟨h, hl, hc⟩ := small_levels V hV
    obtain ⟨e, he⟩ := sorted V h
    refine ⟨e, ?_⟩
    intro u v huv
    have hh := edge_height hl huv
    rw [Int.cast_natCast, mul_assoc]
    rcases le_total (e u) (e v) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Fin.le_def.mp hle)))]
      exact ordered_diff hc e he u v hle hh
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Fin.le_def.mp hle)))]
      rw [abs_sub_comm] at hh
      exact ordered_diff hc e he v u hle hh
  · exact ⟨Fintype.equivFinOfCardEq (Fintype.card_coe _), fun u => (hV ⟨u, u.property⟩).elim⟩

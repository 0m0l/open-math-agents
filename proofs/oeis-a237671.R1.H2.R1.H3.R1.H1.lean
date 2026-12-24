import OMAReductions.R_oeis_a237671_R1_H2_R1_H3_R1

-- Step oeis-a237671.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a237671.R1.H2.R1.H3.R1
-- Credit: @a458312

/-!
For a fixed length limit K, color sufficiently late visits using a finite
signature. It encodes the short word, the main digit of its successor,
and finitely many columns at either end of the successor.

Two occurrences of a color differ by inserting a block of equal digits.
This relation propagates exactly over any prescribed horizon when the
first occurrence is tall enough. A positive return shift gives indefinitely
iterable growth, and a negative one forces later occurrences down into a
finite rectangle. In the absence of both, any sufficiently late interval
of the given width uses each color at most once.
-/

namespace ShortHits
open OMA.S_oeis_a237671
open OMA.R_oeis_a237671_R1 (middle_length)
open OMA.R_oeis_a237671_R1_H2_R1
open OMA.R_oeis_a237671_R1_H2_R1_H3_R1 (finite_lock)
variable {B x y z k i j K a c m n r t u v H E d T k' G F D : ℕ}

/-! ### 1. Canonical short visits and the propagation of middle digits -/

lemma nz_length (l : List ℕ) (u v : ℕ)
    (ne : ∀ j, u ≤ j → j < u + v → (l[j]?).getD 0 ≠ 0) :
    v ≤ (l.filter (· != 0)).length := by
  induction l generalizing u v with
  | nil =>
    by_contra! h
    exact ne u le_rfl (by simpa using h) rfl
  | cons a t ih =>
    cases u with
    | succ u =>
      have h := ih u v (fun j hj hj' => ne (j+1) (by omega) (by omega))
      rw [List.filter_cons]
      split
      · exact Nat.le_succ_of_le h
      exact h
    | zero =>
      cases v with
      | zero => exact Nat.zero_le _
      | succ v =>
        have ha : a ≠ 0 := ne 0 le_rfl (by omega)
        have h := ih 0 v (fun j hj hj' => ne (j+1) (by omega) (by omega))
        simpa [List.filter_cons,ha] using Nat.succ_le_succ h

lemma find_blank (hb : 2 ≤ B) (hs : ((Nat.digits B x).filter (· != 0)).length ≤ K)
    (u : ℕ) : ∃ j, u ≤ j ∧ j ≤ u+K ∧ x / B^j % B = 0 := by
  by_contra! n
  have h := nz_length (Nat.digits B x) u (K+1) (fun j hj hj' => by
    rw [← column_get hb]
    exact n j hj (by omega))
  omega

lemma zero_rem (hv : 0 < x) (hi : x < 2*B) (he : x % B = 0) : x = B := by
  by_cases h : x < B
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  rw [Nat.mod_eq_sub_mod (by omega : B ≤ x),Nat.mod_eq_of_lt (by omega : x-B < B)] at he
  omega

/-- Only the units position can have raw sum B and digit zero.
Every later internal zero has raw sum exactly B-1. -/
theorem zero_pair (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (hj : 0 < j) (inside : j < (Nat.digits B x).length ∨ j < (Nat.digits B y).length)
    (hz : (x+y)/B^j % B = 0) :
    x/B^j % B + y/B^j % B + 1 = B := by
  have pos : 0 < x/B^j % B + y/B^j % B := by
    rcases inside with h|h
    · exact Nat.add_pos_left (inside_pos hb hx h) _
    exact Nat.add_pos_right _ (inside_pos hb hy h)
  have xl := Nat.mod_lt (x/B^j) (show 0 < B by omega)
  have yl := Nat.mod_lt (y/B^j) (show 0 < B by omega)
  have ult : x/B^j % B + y/B^j % B < B := by
    by_contra! h
    obtain _|i := j
    · omega
    have ax : x/B^(i+1) % B ≤ x/B^i % B := columns_mono hb hx (Nat.le_succ i)
    have ay : y/B^(i+1) % B ≤ y/B^i % B := columns_mono hb hy (Nat.le_succ i)
    have hc := next_carry hb (h.trans (Nat.add_le_add ax ay))
    rw [carry_step hb hc,sum_rem] at hz
    have he := zero_rem (by omega) (by omega) hz
    omega
  rw [Nat.add_div (by positivity : 0 < B^j),sum_rem] at hz
  split_ifs at hz
  · exact zero_rem (by omega) (by omega) hz
  have he := zero_rem (by omega) (by omega) hz
  omega

/-- If the sum leaves at most K nonzero digits, its parents have a
complementary constant block except for the first K+1 and last K columns. -/
theorem core_column (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (few : ((Nat.digits B (x+y)).filter (· != 0)).length ≤ K)
    (lo : K < j) (hi : j+K < max (Nat.digits B x).length (Nat.digits B y).length) :
    x/B^j % B + y/B^j % B + 1 = B := by
  obtain ⟨a,ha,ha',ea⟩ := find_blank hb few 1
  obtain ⟨c,hc,hc',ec⟩ := find_blank hb few j
  have hac : a ≤ j := by omega
  have ua := zero_pair hb hx hy ha (by omega) ea
  have uc := zero_pair hb hx hy (by omega) (by omega) ec
  have wa : x/B^j % B + y/B^j % B ≤ x/B^a % B + y/B^a % B :=
    Nat.add_le_add (columns_mono hb hx hac) (columns_mono hb hy hac)
  have wc : x/B^c % B + y/B^c % B ≤ x/B^j % B + y/B^j % B :=
    Nat.add_le_add (columns_mono hb hx hc) (columns_mono hb hy hc)
  omega

lemma plus_term (B k : ℕ) :
    b B (k+2) = sortDigits B (b B k + b B (k+1)) := by rw [Nat.add_comm (b B k)]; rfl

lemma sum_length (hb : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B (k+2))).length =
      ((Nat.digits B (b B k + b B (k+1))).filter (· != 0)).length := by
  rw [plus_term B k]
  exact (info hb _).2.length_eq

lemma growth (hb : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B (k+2))).length ≤
      max (Nat.digits B (b B k)).length (Nat.digits B (b B (k+1))).length + 1 := by
  rw [sum_length hb]
  refine (List.length_filter_le _ _).trans ?_
  let L := max (Nat.digits B (b B k)).length (Nat.digits B (b B (k+1))).length
  have l : b B k < B^L :=
    (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have r : b B (k+1) < B^L :=
    (Nat.lt_base_pow_length_digits hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have e : b B k + b B (k+1) < B^(L+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (B^L) hb
    omega
  have he := Nat.length_digitsAppend hb (L+1) e
  rw [Nat.digitsAppend, List.length_append] at he
  exact le_of_le_of_eq (Nat.le_add_right _ _) he

/-- A severe contraction determines a common block, including its values
at a fixed position independent of the two input lengths. -/
theorem complementary (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (few : ((Nat.digits B (x+y)).filter (· != 0)).length ≤ K)
    (longx : K+1 < (Nat.digits B x).length)
    (longy : K+1 < (Nat.digits B y).length)
    (tall : 2*K+1 < max (Nat.digits B x).length (Nat.digits B y).length) :
    let a := x/B^(K+1) % B
    let c := y/B^(K+1) % B
    0 < a ∧ 0 < c ∧ a+c+1 = B ∧
    (Nat.digits B x).length ≤ (Nat.digits B y).length + K ∧
    (Nat.digits B y).length ≤ (Nat.digits B x).length + K ∧
    ∀ j, K < j → j+K < max (Nat.digits B x).length (Nat.digits B y).length →
      x/B^j % B = a ∧ y/B^j % B = c := by
  let H := max (Nat.digits B x).length (Nat.digits B y).length
  have ha := inside_pos hb hx longx
  have hc := inside_pos hb hy longy
  have e := core_column (j:=K+1) hb hx hy few (Nat.lt_succ_self K) (by omega)
  have both : ∀ j, K < j → j+K < H →
      x/B^j % B = x/B^(K+1) % B ∧ y/B^j % B = y/B^(K+1) % B := by
    intro j lj hj
    have q := core_column hb hx hy few lj hj
    have ax : x/B^j % B ≤ x/B^(K+1) % B := columns_mono hb hx lj
    have ay : y/B^j % B ≤ y/B^(K+1) % B := columns_mono hb hy lj
    omega
  refine ⟨ha,hc,e,?_,?_,both⟩
  · by_contra! h
    have one := (both _ (Nat.lt_trans (Nat.lt_succ_self K) longy)
      (by unfold H;omega)).2
    have two := outside_zero (x:=y) hb le_rfl
    omega
  by_contra! h
  have one := (both _ (Nat.lt_trans (Nat.lt_succ_self K) longx)
    (by unfold H;omega)).1
  have two := outside_zero (x:=x) hb le_rfl
  omega

lemma forward (hb : 2 ≤ B) (i : ℕ) :
    (Nat.digits B (b B (i+5))).length ≤
      max (Nat.digits B (b B (i+2))).length (Nat.digits B (b B (i+3))).length + 2 := by
  have hu := growth hb (i+2)
  have hv := growth hb (i+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hu hv
  omega

theorem isolated (hb : 2 ≤ B) (i K : ℕ)
    (short : (Nat.digits B (b B (i+3))).length ≤ K)
    (left : 2*K+3 < (Nat.digits B (b B (i+1))).length)
    (right : 2*K+3 < (Nat.digits B (b B (i+5))).length) :
    let x := b B (i+1)
    let y := b B (i+2)
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ a+c+1 = B ∧
      (Nat.digits B x).length ≤ (Nat.digits B y).length + K ∧
      (Nat.digits B y).length ≤ (Nat.digits B x).length + K ∧
      ∀ j, K < j → j+K < max (Nat.digits B x).length (Nat.digits B y).length →
        x/B^j % B = a ∧ y/B^j % B = c := by
  have hf := forward hb i
  have ly : K+1 < (Nat.digits B (b B (i+2))).length := by omega
  have few := (sum_length hb (i+1)).symm.le.trans short
  exact ⟨_,_,complementary hb (sorted_term hb (i+1)) (sorted_term hb (i+2))
    few (by omega) ly (by omega)⟩

lemma past_small (hb : 2 ≤ B) {c : ℕ}
    (hx : x/B^i % B = c) (hy : (Nat.digits B y).length ≤ i)
    (hc : c+1 < B) :
    (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) := by
  have he := Nat.add_div (a:=x) (b:=y) (show 0 < B^i by positivity)
  have h := move_carry hb he
  rw [outside_zero hb hy,hx] at h
  have lt : c+0+(if B^i ≤ x%B^i + y%B^i then 1 else 0) < B := by split <;> omega
  rw [Nat.div_eq_of_lt lt,Nat.add_zero] at h
  exact h

lemma unmoved (hb : 2 ≤ B) {c : ℕ}
    (block : x/B^i % B = c) (hnext : x/B^(i+1)%B = c)
    (hy : (Nat.digits B y).length ≤ i) (hc : c+1 < B) :
    (x+y)/B^(i+1) % B = c := by
  rw [past_small hb block hy hc, Nat.add_mod, outside_zero (x:=y) hb (by omega), hnext]
  simp [Nat.mod_eq_of_lt (by omega : c < B)]

lemma peak_lift (hb : 2 ≤ B) {c : ℕ}
    (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (start : 0 < y%B) (block : x/B^(K+1) % B = c) (small : (Nat.digits B y).length ≤ K)
    (room : c+1 < B) :
    c < sortDigits B (x+y) % B := by
  by_contra! h
  have cap (j : ℕ) := (peak_dom hb (x+y) j).trans h
  have mono (j : ℕ) (hj : j ≤ K+1) : c ≤ x/B^j % B :=
    block ▸ columns_mono hb hs hj
  have base : B ≤ x%B + y%B := by
    by_contra! h0
    have low := mono 0 (Nat.zero_le _)
    have high := cap 0
    simp only [pow_zero,Nat.div_one] at low high
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0] at high
    omega
  have chain : ∀ i, i ≤ K →
      (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact carry_step hb (next_carry hb (by simpa using base))
    | succ i ih =>
      intro le
      have prev := ih (by omega)
      apply carry_adv hb prev
      by_contra! smallsum
      have high := cap (i+1)
      rw [prev,sum_rem,Nat.mod_eq_of_lt smallsum] at high
      have lower := mono (i+1) (by omega)
      omega
  have high := cap (K+1)
  rw [chain K le_rfl,sum_rem,block,outside_zero (x:=y) hb (by omega),Nat.add_zero,
    Nat.mod_eq_of_lt room] at high
  omega

lemma seed_pos (hb : 2 ≤ B) (k : ℕ) : 0 < b B (k+1) % B := by
  have nonzero : b B (k+1) ≠ 0 := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have t : b B k + b B (k+1) ≠ 0 := by omega
      have hm := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := B) |>.mpr t)
      have good := (List.mem_filter (p:=fun x : ℕ => x != 0)).mpr
        ⟨hm,bne_iff_ne.mpr (Nat.getLast_digit_ne_zero B t)⟩
      have found := (info hb _).2.mem_iff.mpr good
      intro e
      rw [← plus_term B k,e] at found
      simp at found
  have hp := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero (b := B) |>.mpr nonzero)
  simpa using inside_pos hb (sorted_term hb (k+1)) hp

/-- Adding a short word changes only a controlled number of columns
of a nonmaximal long plateau, even after sorting the sum. -/
theorem kept {H c : ℕ} (hb : 2 ≤ B) (hc : 0 < c) (room : c+1 < B)
    (wide : 2*K+2 < H) (upper : (Nat.digits B y).length ≤ H)
    (short : (Nat.digits B z).length ≤ K)
    (block : ∀ i, K < i → i+K < H → y/B^i % B = c) :
    (Nat.digits B (sortDigits B (y+z))).length ≤ H+1 ∧
    ∀ j, 2*K+3 ≤ j → j+2*K+2 < H → sortDigits B (y+z)/B^j % B = c := by
  have hs := (info hb (y+z)).2.length_eq.le.trans
    ((List.length_filter_le _ _).trans (total_width hb upper (short.trans (by omega))))
  refine ⟨hs,?_⟩
  let n := H-(2*K+2)
  have count : n ≤ (Nat.digits B (sortDigits B (y+z))).count c := by
    apply many_at (i:=K+2) hb hc (by unfold n;omega)
    intro j lj hj
    unfold n at hj
    obtain _|j := j
    · omega
    exact unmoved hb (block j (by omega) (by omega))
      (block (j+1) (by omega) (by omega)) (short.trans (by omega)) room
  intro j lo hi
  exact restore_at hb (info hb _).1 count (by unfold n;omega) (by unfold n;omega)

/-- A sorted positive word has middle value d with error E at height H.
For d=0 the word is short. For d>0 it has a strict spike at its units. -/
def Plateau (B H E d x : ℕ) : Prop :=
  (Nat.digits B x).length ≤ H+E ∧ d < x%B ∧
  ∀ j, E ≤ j → j+E < H → x/B^j % B = d

lemma Plateau.short (hb : 2 ≤ B) (h : (Nat.digits B x).length ≤ E)
    (pos : 0 < x%B) : Plateau B H E 0 x :=
  ⟨h.trans (by omega),pos,fun _ l _ => outside_zero hb (h.trans l)⟩

lemma dip_seed (hb : 2 ≤ B) (i K : ℕ)
    (short : (Nat.digits B (b B (i+3))).length ≤ K)
    (left : 4*K+7 < (Nat.digits B (b B (i+1))).length)
    (right : 4*K+7 < (Nat.digits B (b B (i+5))).length) :
    let H := max (Nat.digits B (b B (i+1))).length (Nat.digits B (b B (i+2))).length
    ∃ c, 0 < c ∧ c < B-1 ∧ Plateau B H (2*K+3) 0 (b B (i+3)) ∧
      Plateau B H (2*K+3) c (b B (i+4)) := by
  let H := max (Nat.digits B (b B (i+1))).length (Nat.digits B (b B (i+2))).length
  obtain ⟨a,c,ha,hc,eq,_,_,rows⟩ := isolated hb i K short (by omega) (by omega)
  have room : c+1 < B := by omega
  have wide : 2*K+2 < H := by unfold H;omega
  have block : ∀ j, K < j → j+K < H → b B (i+2)/B^j % B = c :=
    fun j lj hj => (rows j lj hj).2
  have u := kept hb hc room wide (le_max_right _ _) short block
  have top := peak_lift hb (sorted_term hb (i+2)) (seed_pos hb (i+2))
    (block (K+1) (by omega) (by omega)) short room
  rw [← plus_term B (i+2)] at u top
  exact ⟨c,hc,by omega,Plateau.short hb (short.trans (by omega)) (seed_pos hb (i+2)),
    u.1.trans (by omega),top, fun j lj hj => u.2 j lj (by omega)⟩

lemma zero_burst (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (first : B ≤ x%B + y%B)
    (lo : 0 < j) (eq : x/B^j % B + y/B^j % B + 1 = B) :
    (x+y)/B^j % B = 0 := by
  have hc : ∀ i, 0 < i → i ≤ j → (x+y)/B^i = x/B^i + y/B^i + 1 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ le
      by_cases h : i = 0
      · subst i
        exact carry_step hb (next_carry hb (by simpa using first))
      have ax : x/B^j%B ≤ x/B^i%B := columns_mono hb hx (by omega)
      have ay : y/B^j%B ≤ y/B^i%B := columns_mono hb hy (by omega)
      exact carry_adv hb (ih (by omega) (by omega)) (by omega)
  rw [hc _ lo le_rfl,sum_rem,eq,Nat.mod_self]

lemma zero_strip (l : List ℕ) (u v H : ℕ)
    (bound : l.length ≤ H) (hu : u+v ≤ H)
    (block : ∀ j, u ≤ j → j < u+v → (l[j]?).getD 0 = 0) :
    (l.filter (· != 0)).length + v ≤ H := by
  by_cases cut : u ≤ l.length
  · have h := segment_filter (· == 0) l u (min v (l.length-u)) (by omega) (by
      intro j hj hj'
      exact beq_iff_eq.mpr (block j hj (by omega)))
    rw [← List.count_eq_length_filter] at h
    have := split_count l 0
    omega
  have := List.length_filter_le (fun a : ℕ => a != 0) l
  omega

/-- Before the central columns, the carry can stop at an exceptional
column. It still leaves a digit strictly above the central value. -/
lemma rising (hb : 2 ≤ B) {d j : ℕ}
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (start : d < x%B + y%B) (block : x/B^j % B + y/B^j % B = d)
    (room : d+1 < B) : d < sortDigits B (x+y) % B := by
  by_contra! h
  have cap (i : ℕ) := (peak_dom hb (x+y) i).trans h
  have mono (i : ℕ) (hi : i ≤ j) : d ≤ x/B^i % B + y/B^i % B :=
    block ▸ Nat.add_le_add (columns_mono hb hx hi) (columns_mono hb hy hi)
  have base : B ≤ x%B + y%B := by
    by_contra! h0
    have high := cap 0
    simp only [pow_zero,Nat.div_one] at high
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0] at high
    omega
  have chain : ∀ i, i ≤ j →
      (x+y)/B^(i+1) = x/B^(i+1) + y/B^(i+1) + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact carry_step hb (next_carry hb (by simpa using base))
    | succ i ih =>
      intro le
      have prev := ih (by omega)
      apply carry_adv hb prev
      by_contra! smallsum
      have high := cap (i+1)
      rw [prev,sum_rem,Nat.mod_eq_of_lt smallsum] at high
      have lower := mono (i+1) le
      omega
  have stop := move_carry hb (Nat.add_div (a:=x) (b:=y) (show 0 < B^j by positivity))
  rw [block] at stop
  have lt : d+(if B^j ≤ x%B^j + y%B^j then 1 else 0) < B := by split <;> omega
  rw [Nat.div_eq_of_lt lt,Nat.add_zero] at stop
  have adv := chain j le_rfl
  omega

lemma above (hb : 2 ≤ B) {a c : ℕ}
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (ax : a < x%B) (cy : c < y%B)
    (bx : x/B^i % B = a) (by' : y/B^i % B = c) :
    (a+c) % (B-1) < sortDigits B (x+y) % B := by
  have p := Nat.mod_lt x (show 0 < B by omega)
  have q := Nat.mod_lt y (show 0 < B by omega)
  by_cases small : a+c < B-1
  · rw [Nat.mod_eq_of_lt small]
    exact rising (j:=i) hb hx hy (by omega) (by rw [bx,by']) (by omega)
  have high := peak_dom hb (x+y) 0
  rw [pow_zero,Nat.div_one,Nat.add_mod,
    Nat.mod_eq_sub_mod (by omega : B ≤ x%B + y%B),Nat.mod_eq_of_lt (by omega :
      x%B+y%B-B < B)] at high
  rw [Nat.mod_eq_sub_mod (by omega : B-1 ≤ a+c),
    Nat.mod_eq_of_lt (by omega : a+c-(B-1)<B-1)]
  omega

lemma middle_add (hb : 2 ≤ B) {d : ℕ}
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (first : d < x%B + y%B)
    (cur : x/B^i % B + y/B^i % B = d)
    (nxt : x/B^(i+1) % B + y/B^(i+1) % B = d) :
    (x+y)/B^(i+1) % B = d % (B-1) := by
  have p := Nat.mod_lt x (show 0 < B by omega)
  have q := Nat.mod_lt y (show 0 < B by omega)
  by_cases small : d < B-1
  · have step := move_carry hb (Nat.add_div (a:=x) (b:=y) (show 0 < B^i by positivity))
    rw [cur] at step
    have lt : d+(if B^i ≤ x%B^i + y%B^i then 1 else 0) < B := by split <;> omega
    rw [Nat.div_eq_of_lt lt] at step
    simp only [Nat.add_zero] at step
    rw [step,Nat.add_mod,nxt,Nat.mod_eq_of_lt (by omega : d < B),Nat.mod_eq_of_lt small]
  rw [Nat.mod_eq_sub_mod (by omega : B-1 ≤ d),
    Nat.mod_eq_of_lt (by omega : d-(B-1) < B-1)]
  by_cases e : d = B-1
  · rw [zero_burst hb hx hy (by omega) (by omega) (by omega),e,Nat.sub_self]
  have step := carry_step hb (next_carry (x:=x) (y:=y) (j:=i) hb (by omega))
  rw [step,sum_rem,nxt,Nat.mod_eq_sub_mod (by omega : B ≤ d+1),
    Nat.mod_eq_of_lt (by omega : d+1-B < B)]
  omega

lemma Plateau.mono {F : ℕ} (h : Plateau B H E a x) (le : E ≤ F) :
    Plateau B H F a x :=
  ⟨h.1.trans (Nat.add_le_add_left le _), h.2.1, fun j lj hj => h.2.2 j (by omega) (by omega)⟩

lemma Plateau.bound (hb : 2 ≤ B)
    (hs : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (h : Plateau B H E 0 x) (wide : 2*E < H) : (Nat.digits B x).length ≤ E := by
  by_contra! hlong
  have pos := inside_pos hb hs hlong
  have := h.2.2 E le_rfl (by omega)
  omega

lemma Plateau.long (hb : 2 ≤ B) (h : Plateau B H E a x)
    (pos : 0 < a) (wide : 2*E < H) : H ≤ (Nat.digits B x).length + E := by
  by_contra! hshort
  have e := h.2.2 (H-E-1) (by omega) (by omega)
  rw [outside_zero hb (by omega)] at e
  omega

theorem Plateau.next (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (wide : 2*E+1 < H)
    (px : Plateau B H E a x) (py : Plateau B H E c y) :
    Plateau B H (3*E+2) ((a+c)%(B-1)) (sortDigits B (x+y)) := by
  let d := (a+c)%(B-1)
  let n := H-(2*E+1)
  have nx := px.2.2
  have ny := py.2.2
  have wt := total_width hb px.1 py.1
  have top := above hb hx hy px.2.1 py.2.1 (nx E le_rfl (by omega)) (ny E le_rfl (by omega))
  have start : a+c < x%B + y%B := Nat.add_lt_add px.2.1 py.2.1
  have strip : ∀ j, E+1 ≤ j → j < E+1+n → (x+y)/B^j % B = d := by
    intro j lj hj
    unfold n at hj
    obtain _|j := j
    · omega
    exact middle_add hb hx hy start
      (by rw [nx j (by omega) (by omega),ny j (by omega) (by omega)])
      (by rw [nx (j+1) (by omega) (by omega),ny (j+1) (by omega) (by omega)])
  have reduced := (info hb (x+y)).2.length_eq.le.trans ((List.length_filter_le _ _).trans wt)
  refine ⟨reduced.trans (by omega),top,?_⟩
  intro j lo hi
  change sortDigits B (x+y)/B^j % B = d
  by_cases zero : d = 0
  · have lost := zero_strip (Nat.digits B (x+y)) (E+1) n (H+E+1) wt
      (by unfold n;omega) (fun j lj hj => by rw [← column_get hb,strip j lj hj,zero])
    rw [zero]
    apply outside_zero hb
    rw [(info hb _).2.length_eq]
    unfold n at lost
    omega
  have many := many_at hb (Nat.pos_of_ne_zero zero) (by unfold n;omega : 0 < n) strip
  exact restore_at hb (info hb _).1 many (by unfold n;omega) (by unfold n;omega)

lemma fib_update (B c j : ℕ) :
    (Nat.fib j*c%(B-1)+Nat.fib (j+1)*c%(B-1))%(B-1) =
      Nat.fib (j+2)*c%(B-1) := by
  rw [Nat.fib_add_two, Nat.add_mul,← Nat.add_mod]

/-- At time t replace both errors by any common upper bound E.
The bound 3^t*(E+1) is independent of the height H. -/
theorem wave (hb : 2 ≤ B) (k E H c t : ℕ)
    (base : Plateau B H E 0 (b B k)) (one : Plateau B H E c (b B (k+1)))
    (wide : 2*(3^t*(E+1)) < H) :
    Plateau B H (3^t*(E+1)-1) (Nat.fib t*c%(B-1)) (b B (k+t)) ∧
    Plateau B H (3^t*(E+1)-1) (Nat.fib (t+1)*c%(B-1)) (b B (k+t+1)) := by
  induction t with
  | zero =>
    have p := Nat.mod_lt (b B (k+1)) (show 0 < B by omega)
    have h := one.2.1
    have hc : c < B-1 := by omega
    simpa [Nat.mod_eq_of_lt hc] using And.intro base one
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc] at wide ⊢
    have hp : 0 < 3^t*(E+1) := by positivity
    obtain ⟨lx,ly⟩ := ih (by omega)
    refine ⟨ly.mono (by omega),?_⟩
    have nxt := Plateau.next hb (sorted_term hb (k+t)) (sorted_term hb (k+t+1))
      (by omega) lx ly
    rw [fib_update, ← plus_term B (k+t)] at nxt
    exact nxt.mono (by omega)

theorem all_wave (hb : 2 ≤ B) {k T : ℕ}
    (base : Plateau B H E 0 (b B k)) (one : Plateau B H E c (b B (k+1)))
    (wide : 2*(3^T*(E+1)) < H) :
    ∀ j ≤ T, Plateau B H (3^T*(E+1)-1) (Nat.fib j*c%(B-1)) (b B (k+j)) := by
  intro j hj
  have le : 3^j*(E+1) ≤ 3^T*(E+1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hj)
  exact (wave hb k E H c j base one (by omega)).1.mono (by omega)

/-! ### 2. Inserting a fixed number of columns before and after sorting -/

/-- Exactly n columns starting at i, padded with zero. -/
def band (B x i n : ℕ) := List.ofFn fun j : Fin n => x/B^(i+j.val)%B

lemma band_length : (band B x i n).length = n := List.length_ofFn

lemma band_at {h : j < (band B x i n).length} :
    (band B x i n)[j] = x/B^(i+j)%B := by
  unfold band at h ⊢
  exact List.getElem_ofFn h

lemma band_add (B x i m n : ℕ) :
    band B x i (m+n) = band B x i m ++ band B x (i+m) n := by
  apply List.ext_getElem (by simp only [List.length_append,band_length])
  intro j hj hj'
  rw [band_at]
  by_cases lt : j < m
  · rw [List.getElem_append_left (by simpa only [band_length] using lt),band_at]
  rw [List.getElem_append_right (by rw [band_length]; omega),band_at,band_length,
    show i+m+(j-m) = i+j by omega]

lemma band_const (h : ∀ j < n, x/B^(i+j)%B = d) :
    band B x i n = List.replicate n d := by
  apply List.ext_getElem (by rw [band_length,List.length_replicate])
  intro j hj hj'
  rw [band_at,List.getElem_replicate]
  exact h _ (by rwa [band_length] at hj)

lemma band_orig (hb : 2 ≤ B) (x : ℕ) :
    band B x 0 (Nat.digits B x).length = Nat.digits B x := by
  apply List.ext_getElem band_length
  intro j _ hj
  rw [band_at,zero_add,column_get hb,List.getElem?_eq_getElem hj]
  rfl

lemma band_ord (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a)) (i n : ℕ) :
    (band B x i n).Pairwise (fun a b => b ≤ a) := by
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk lt
  rw [band_at,band_at]
  exact columns_mono hb hx (Nat.add_le_add_left lt.le _)

lemma band_pad (hb : 2 ≤ B) (le : (Nat.digits B x).length ≤ n) :
    band B x 0 n = Nat.digitsAppend B n x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [band_add,band_orig hb,zero_add,Nat.digitsAppend,Nat.add_sub_cancel_left]
  congr 1
  apply band_const
  intro j _
  exact outside_zero hb (by omega)

/-- Sorting a number permutes every sufficiently long padded prefix. -/
theorem band_sort (hb : 2 ≤ B) (le : (Nat.digits B x).length ≤ n) :
    (band B (sortDigits B x) 0 n).Perm (band B x 0 n) := by
  let L := (Nat.digits B x).length
  have sm : (Nat.digits B (sortDigits B x)).length ≤ L :=
    (info hb x).2.length_eq.le.trans (List.length_filter_le _ _)
  let ds := (Nat.digits B x).insertionSort (fun a b : ℕ => b ≤ a)
  have hp : ds.Perm (Nat.digits B x) := List.perm_insertionSort _ _
  have hd : ∀ d ∈ ds, d < B := fun d h => Nat.digits_lt_base hb (hp.mem_iff.mp h)
  have he : Nat.digitsAppend B L (sortDigits B x) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hb L).1 ⟨hp.length_eq, hd⟩
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le le
  have hz : band B x L r = List.replicate r 0 :=
    band_const fun _ _ => outside_zero hb (Nat.le_add_right _ _)
  have hz' : band B (sortDigits B x) L r = List.replicate r 0 :=
    band_const fun _ _ => outside_zero hb (sm.trans (Nat.le_add_right _ _))
  rw [show n = L+r from er,band_add,band_add,zero_add,hz,hz',band_pad hb sm,he,
    show band B x 0 L = Nat.digits B x from band_orig hb x]
  exact hp.append_right _

/-- Inserting t copies of a digit d immediately before column m. 
All columns above the number are implicitly zero. -/
def Stretch (B m t d x y : ℕ) : Prop :=
  (∀ j < m, y/B^j%B = x/B^j%B) ∧
  (∀ j < t, y/B^(m+j)%B = d) ∧
  (∀ j, y/B^(m+t+j)%B = x/B^(m+j)%B)

lemma band_eq_iff :
    band B x i n = band B y k n ↔ ∀ j < n, x/B^(i+j)%B = y/B^(k+j)%B := by
  constructor
  · intro h j hj
    have e := congrArg (fun l : List ℕ => l[j]?) h
    change (band B x i n)[j]? = (band B y k n)[j]? at e
    rw [List.getElem?_eq_getElem (by rwa [band_length]),
        List.getElem?_eq_getElem (by rwa [band_length]),band_at,band_at] at e
    exact Option.some.inj e
  intro h
  apply List.ext_getElem (by rw [band_length,band_length])
  intro j hj _
  rw [band_at,band_at]
  exact h _ (by rwa [band_length] at hj)

lemma Stretch.expand (h : Stretch B m t d x y) (n : ℕ) :
    band B y 0 (m+(t+n)) =
      band B x 0 m ++ (List.replicate t d ++ band B x m n) := by
  have below : band B y 0 m = band B x 0 m := band_eq_iff.mpr (by simpa using h.1)
  have above : band B y (m+t) n = band B x m n :=
    band_eq_iff.mpr fun j _ => h.2.2 j
  rw [band_add,zero_add,band_add,below,above,band_const h.2.1]

lemma Stretch.of_expand (h : ∀ n ≥ r, band B y 0 (m+(t+n)) =
      band B x 0 m ++ (List.replicate t d ++ band B x m n)) :
    Stretch B m t d x y := by
  have split (n : ℕ) (ln : r ≤ n) :
      band B y 0 m = band B x 0 m ∧
      band B y m t = List.replicate t d ∧ band B y (m+t) n = band B x m n := by
    have e := h n ln
    rw [band_add,zero_add,band_add] at e
    obtain ⟨h₁,h₂⟩ := List.append_inj e (by rw [band_length,band_length])
    exact ⟨h₁,List.append_inj h₂ (by rw [band_length,List.length_replicate])⟩
  obtain ⟨lo,mid,_⟩ := split r le_rfl
  refine ⟨by simpa using band_eq_iff.mp lo,?_,?_⟩
  · intro j hj
    have e := (List.eq_replicate_iff.mp mid).2 _
      (List.getElem_mem (l:=band B y m t) (n:=j) (by rwa [band_length]))
    rwa [band_at] at e
  intro j
  exact band_eq_iff.mp (split (r+j+1) (by omega)).2.2 j (by omega)

lemma Stretch.perm (h : Stretch B m t d x y) (n : ℕ) :
    (band B y 0 (m+(t+n))).Perm (List.replicate t d ++ band B x 0 (m+n)) := by
  rw [h.expand,band_add,zero_add]
  exact List.perm_append_comm_assoc _ _ _

lemma band_mem {a : ℕ} (h : a ∈ band B x i n) : ∃ j < n, x/B^(i+j)%B = a := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp h
  rw [band_at] at e
  exact ⟨j,by rwa [band_length] at hj,e⟩

lemma sorted_extend (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a)) (eq : x/B^m%B = d)
    (t n : ℕ) :
    (band B x 0 m ++ (List.replicate t d ++ band B x m n)).Pairwise
      (fun a b => b ≤ a) := by
  have large (u : ℕ) (hu : u ∈ band B x 0 m) : d ≤ u := by
    obtain ⟨j,lt,rfl⟩ := band_mem hu
    rw [← eq]
    exact columns_mono hb hx (by omega)
  have small (v : ℕ) (hv : v ∈ band B x m n) : v ≤ d := by
    obtain ⟨j,_,rfl⟩ := band_mem hv
    rw [← eq]
    exact columns_mono hb hx (by omega)
  refine List.pairwise_append.mpr ⟨band_ord hb hx _ _,?_,?_⟩
  · refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),
      band_ord hb hx _ _,?_⟩
    intro u hu v hv
    exact (List.mem_replicate.mp hu).2.symm ▸ small v hv
  intro u hu v hv
  apply le_trans _ (large u hu)
  rcases List.mem_append.mp hv with h|h
  · exact (List.mem_replicate.mp h).2.le
  exact small _ h

/-- After sorting, the new copies may be placed anywhere in the matching run.
This includes an arbitrary number of zeros above the significant digits. -/
theorem Stretch.sort (hb : 2 ≤ B) (h : Stretch B m t d x y)
    (eq : sortDigits B x / B^k % B = d) :
    Stretch B k t d (sortDigits B x) (sortDigits B y) := by
  apply Stretch.of_expand (r:=(Nat.digits B x).length+(Nat.digits B y).length+m)
  intro n hn
  have yy := band_sort (x:=y) (n:=k+(t+n)) hb (by omega)
  have xx := band_sort (x:=x) (n:=k+n) hb (by omega)
  have p := h.perm (k+n-m)
  rw [show m+(t+(k+n-m))=k+(t+n) by omega,show m+(k+n-m)=k+n by omega] at p
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (band_ord hb (info hb y).1 _ _) (sorted_extend hb (info hb x).1 eq _ _)
  have g := (yy.trans p).trans (xx.symm.append_left (List.replicate t d))
  rw [band_add B (sortDigits B x) 0 k n,zero_add] at g
  exact g.trans (List.perm_append_comm_assoc _ _ _)

/-- For sorted operands the carry is determined by the units and the
immediately preceding column. All intermediate raw sums are between them. -/
theorem last_carry (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a)) (j : ℕ) :
    (x+y)/B^(j+1) = x/B^(j+1) + y/B^(j+1) +
      (if B ≤ x%B + y%B ∧ B ≤ x/B^j%B+y/B^j%B+1 then 1 else 0) := by
  induction j with
  | zero =>
    simp only [Nat.zero_add,pow_one,pow_zero,Nat.div_one]
    rw [Nat.add_div (by omega : 0 < B)]
    split_ifs <;> omega
  | succ j ih =>
    have cap : x/B^(j+1)%B+y/B^(j+1)%B ≤ x/B^j%B+y/B^j%B :=
      Nat.add_le_add (columns_mono hb hx (Nat.le_succ j)) (columns_mono hb hy (Nat.le_succ j))
    have top : x/B^(j+1)%B+y/B^(j+1)%B ≤ x%B+y%B := by
      have g : x/B^(j+1)%B + y/B^(j+1)%B ≤ x/B^0%B + y/B^0%B :=
        Nat.add_le_add (columns_mono hb hx (Nat.zero_le _)) (columns_mono hb hy (Nat.zero_le _))
      simpa using g
    rw [move_carry hb ih]
    congr 1
    have ax := Nat.mod_lt (x/B^(j+1)) (show 0 < B by omega)
    have ay := Nat.mod_lt (y/B^(j+1)) (show 0 < B by omega)
    split_ifs
    · exact Nat.div_eq_of_lt_le (by simpa using (by omega :
        B ≤ x/B^(j+1)%B+y/B^(j+1)%B+1)) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
    · omega
    · exact Nat.div_eq_of_lt (by omega)

theorem same_column (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (hu : (Nat.digits B u).Pairwise (fun a b => b ≤ a))
    (hv : (Nat.digits B v).Pairwise (fun a b => b ≤ a))
    (first : u%B + v%B = x%B + y%B)
    (prev : u/B^i%B + v/B^i%B = x/B^j%B + y/B^j%B)
    (cur : u/B^(i+1)%B + v/B^(i+1)%B = x/B^(j+1)%B + y/B^(j+1)%B) :
    (u+v)/B^(i+1)%B = (x+y)/B^(j+1)%B := by
  rw [last_carry hb hu hv,last_carry hb hx hy,sum_rem,sum_rem (x/B^(j+1)),prev,cur,first]

lemma Stretch.last (h : Stretch B (m+1) t a x u) (p : x/B^m%B = a)
    (j : ℕ) (hj : j ≤ t) : u/B^(m+j)%B = a := by
  cases j with
  | zero => rw [Nat.add_zero,h.1 m (by omega),p]
  | succ j =>
    rw [show m+(j+1) = m+1+j by omega]
    exact h.2.1 j (by omega)

lemma Stretch.shift (h : Stretch B (m+1) t a x u) (p : x/B^m%B = a)
    (j : ℕ) : u/B^(m+t+j)%B = x/B^(m+j)%B := by
  cases j with
  | zero => simp only [Nat.add_zero,p,h.last p t le_rfl]
  | succ j =>
    rw [show m+t+(j+1) = m+1+t+j by omega,show m+(j+1) = m+1+j by omega]
    exact h.2.2 j

/-- An exact insertion rule for the *unsorted* sum. -/
theorem Stretch.add (hb : 2 ≤ B)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (hu : (Nat.digits B u).Pairwise (fun a b => b ≤ a))
    (hv : (Nat.digits B v).Pairwise (fun a b => b ≤ a))
    (sx : Stretch B (m+1) t a x u) (sy : Stretch B (m+1) t c y v)
    (px : x/B^m%B = a) (py : y/B^m%B = c)
    (start : a+c < x%B+y%B) :
    Stretch B (m+1) t ((a+c)%(B-1)) (x+y) (u+v) := by
  have eq : u%B+v%B = x%B+y%B := by
    simpa using congrArg₂ Nat.add (sx.1 0 (by omega)) (sy.1 0 (by omega))
  refine ⟨?_,?_,?_⟩
  · intro j lj
    cases j with
    | zero => simp only [pow_zero,Nat.div_one,Nat.add_mod u v B,eq,← Nat.add_mod x y B]
    | succ j =>
      apply same_column hb hx hy hu hv eq
      · rw [sx.1 _ (by omega), sy.1 _ (by omega)]
      rw [sx.1 _ lj,sy.1 _ lj]
  · intro j lj
    rw [show m+1+j = m+j+1 by omega]
    apply middle_add hb hu hv (d:=a+c) (by rwa [eq])
    · rw [sx.last px j lj.le,sy.last py j lj.le]
    rw [show m+j+1 = m+(j+1) by omega,sx.last px (j+1) lj,sy.last py (j+1) lj]
  intro j
  rw [show m+1+t+j=m+t+j+1 by omega,show m+1+j=m+j+1 by omega]
  apply same_column hb hx hy hu hv eq
  · rw [sx.shift px j,sy.shift py j]
  rw [show m+t+j+1=m+1+t+j by omega,show m+j+1=m+1+j by omega,sx.2.2 j,sy.2.2 j]

lemma columns_ext (hb : 2 ≤ B) (h : ∀ i, y/B^i%B = x/B^i%B) : y = x := by
  let n := (Nat.digits B x).length + (Nat.digits B y).length
  have e : band B y 0 n = band B x 0 n := band_eq_iff.mpr fun i _ => h _
  rw [band_pad hb (by unfold n;omega),band_pad hb (by unfold n;omega)] at e
  have v := congrArg (Nat.ofDigits B) e
  have pad (m : ℕ) : Nat.ofDigits B (List.replicate m 0) = 0 := by
    induction m with
    | zero => simp [Nat.ofDigits_nil]
    | succ m ih => rw [List.replicate_succ,Nat.ofDigits_cons,ih];simp
  simpa only [Nat.digitsAppend,Nat.ofDigits_append,Nat.ofDigits_digits,pad,mul_zero,
    Nat.add_zero] using v

lemma Stretch.short (hb : 2 ≤ B) (h : Stretch B m t 0 x y)
    (le : (Nat.digits B x).length ≤ m) : y = x := by
  apply columns_ext hb
  intro i
  by_cases lt : i < m
  · exact h.1 i lt
  rw [outside_zero hb (le.trans (by omega : m ≤ i))]
  by_cases hi : i < m+t
  · rw [show i=m+(i-m) by omega]
    exact h.2.1 (i-m) (by omega)
  rw [show i=m+t+(i-(m+t)) by omega,h.2.2]
  exact outside_zero hb (by omega)

lemma Stretch.long (hb : 2 ≤ B) (h : Stretch B m t d x y)
    (hx : (Nat.digits B x).Pairwise (fun a b => b ≤ a))
    (hy : (Nat.digits B y).Pairwise (fun a b => b ≤ a))
    (lt : m < (Nat.digits B x).length) :
    (Nat.digits B y).length = (Nat.digits B x).length+t := by
  let l := (Nat.digits B x).length-m-1
  have u := h.2.2 l
  have v := h.2.2 (l+1)
  have last : m+l+1 = (Nat.digits B x).length := by unfold l;omega
  rw [outside_zero hb (by omega : (Nat.digits B x).length ≤ m+(l+1))] at v
  rcases lt_trichotomy (Nat.digits B y).length ((Nat.digits B x).length+t) with lo|eq|hi
  · rw [outside_zero hb (by omega : (Nat.digits B y).length ≤ m+t+l)] at u
    have := inside_pos (i:=m+l) hb hx (by omega)
    omega
  · exact eq
  have := inside_pos (i:=m+t+(l+1)) hb hy (by omega)
  omega

lemma Stretch.self_zero (hb : 2 ≤ B) (t : ℕ) (le : (Nat.digits B x).length ≤ m) :
    Stretch B m t 0 x x := by
  refine ⟨fun _ _ => rfl,fun _ _ => outside_zero hb (by omega),?_⟩
  intro j
  rw [outside_zero hb (by omega : (Nat.digits B x).length ≤ m+t+j), outside_zero hb (by omega)]

/-- The window assumption concerns only the shorter orbit segment. -/
theorem stretch_run (hb : 2 ≤ B) (small : c < B-1) (wide : 2*E+1 < H)
    (win : ∀ j ≤ T, Plateau B H E (Nat.fib j*c%(B-1)) (b B (k+j)))
    (base : b B k' = b B k)
    (one : Stretch B (E+1) t c (b B (k+1)) (b B (k'+1))) :
    ∀ j ≤ T, Stretch B (E+1) t (Nat.fib j*c%(B-1)) (b B (k+j)) (b B (k'+j)) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro h
    have p : Plateau B H E 0 (b B k) := by simpa using win 0 h
    have bound := p.bound hb (sorted_term hb k) (by omega)
    simp only [Nat.fib_zero,zero_mul,Nat.zero_mod,Nat.add_zero,base]
    exact Stretch.self_zero hb t (by omega)
  | one =>
    intro _
    simpa [Nat.mod_eq_of_lt small] using one
  | more j ih jh =>
    intro h
    have px := win j (by omega)
    have py := win (j+1) (by omega)
    have pz := win (j+2) h
    have first := Nat.add_lt_add px.2.1 py.2.1
    have s := Stretch.add hb (sorted_term hb _) (sorted_term hb _) (sorted_term hb _)
      (sorted_term hb _) (ih (by omega)) (jh (by omega))
      (px.2.2 E le_rfl (by omega)) (py.2.2 E le_rfl (by omega)) first
    rw [fib_update,← Nat.add_assoc k j 1,← Nat.add_assoc k' j 1] at s
    have e := pz.2.2 (E+1) (by omega) (by omega)
    rw [← Nat.add_assoc k j 2,plus_term B (k+j)] at e
    rw [← Nat.add_assoc k j 2,← Nat.add_assoc k' j 2,plus_term B (k+j),plus_term B (k'+j)]
    exact s.sort hb e

/-- The two ends use a fixed finite alphabet at fixed error E, even
as H tends to infinity. The first E digits and 2E final padded digits
suffice to distinguish all possible tails. -/
def ends (B E H x : ℕ) : (Fin E → Fin (B+1)) × (Fin (2*E) → Fin (B+1)) :=
  (fun j => Fin.ofNat (B+1) (x/B^j.val%B),
   fun j => Fin.ofNat (B+1) (x/B^(H-E+j.val)%B))

lemma ends_equal (hb : 2 ≤ B) (large : 2*E+1 < H)
    (hx : Plateau B H E d x) (hy : Plateau B (H+t) E d y)
    (eq : ends B E H x = ends B E (H+t) y) :
    Stretch B (E+1) t d x y := by
  simp only [ends,Prod.mk.injEq] at eq
  have extract {u v : ℕ} (e : Fin.ofNat (B+1) (u%B) = Fin.ofNat (B+1) (v%B)) :
      u%B = v%B := by
    have le (z : ℕ) : z%B < B+1 := Nat.lt_succ_of_lt (Nat.mod_lt z (by omega))
    have e' : u%B%(B+1) = v%B%(B+1) := congrArg Fin.val e
    simpa only [Nat.mod_eq_of_lt (le u),Nat.mod_eq_of_lt (le v)] using e'
  refine ⟨?_,?_,?_⟩
  · intro j lj
    by_cases h : j < E
    · exact extract (congrFun eq.1 ⟨j,h⟩).symm
    rw [hx.2.2 _ (by omega) (by omega),hy.2.2 _ (by omega) (by omega)]
  · intro j lj
    exact hy.2.2 _ (by omega) (by omega)
  intro j
  by_cases h : E+1+j+E < H
  · rw [hx.2.2 _ (by omega) h,hy.2.2 _ (by omega) (by omega)]
  by_cases g : E+1+j < H+E
  · let r := E+1+j-(H-E)
    have rlt : r < 2*E := by unfold r;omega
    have e : y/B^(H+t-E+r)%B = x/B^(H-E+r)%B :=
      extract (congrFun eq.2 ⟨r,rlt⟩).symm
    rwa [show H+t-E+r=E+1+t+j by unfold r;omega,show H-E+r=E+1+j by unfold r;omega] at e
  have xl := hx.1
  have yl := hy.1
  rw [outside_zero hb (by omega : (Nat.digits B x).length ≤ E+1+j),
    outside_zero hb (by omega : (Nat.digits B y).length ≤ E+1+t+j)]

lemma Stretch.move (h : Stretch B m t d x y) (le : m ≤ n)
    (flat : ∀ j, m ≤ j → j < n → x/B^j%B = d) : Stretch B n t d x y := by
  have mid (j : ℕ) (lo : m ≤ j) (hi : j < n+t) : y/B^j%B = d := by
    by_cases hlt : j < m+t
    · rw [show j=m+(j-m) by omega]
      exact h.2.1 _ (by omega)
    rw [show j=m+t+(j-(m+t)) by omega,h.2.2]
    exact flat _ (by omega) (by omega)
  refine ⟨?_,fun j hj => mid _ (by omega) (by omega),?_⟩
  · intro j lj
    by_cases hlt : j < m
    · exact h.1 _ hlt
    rw [mid _ (by omega) (by omega),flat _ (by omega) lj]
  intro j
  rw [show n+t+j=m+t+(n-m+j) by omega,show n+j=m+(n-m+j) by omega,h.2.2]

/-! ### 3. Increasing shifts and bounds on the growth rate -/

/-- Consecutive insertions of a fixed digit at a fixed cut add their lengths. -/
lemma Stretch.chain (h : Stretch B m t d x y) (g : Stretch B m r d y z) :
    Stretch B m (t+r) d x z := by
  refine ⟨fun j hj => (g.1 j hj).trans (h.1 j hj),?_,?_⟩
  · intro j lj
    by_cases small : j < r
    · exact g.2.1 j small
    rw [show m+j=m+r+(j-r) by omega,g.2.2]
    exact h.2.1 _ (by omega)
  intro j
  rw [show m+(t+r)+j=m+r+(t+j) by omega,g.2.2,← Nat.add_assoc,h.2.2]

/-- A proposed witness is entirely finite: check a window through r+1
and the state after r steps against the state at its beginning. -/
structure Gain (B k H E c r t : ℕ) : Prop where
  hb : 2 ≤ B
  pos : 0 < c
  small : c < B-1
  wide : 2*E+1 < H
  more : 0 < t
  win : ∀ j ≤ r+1, Plateau B H E (Nat.fib j*c%(B-1)) (b B (k+j))
  back : b B (k+r) = b B k
  one : Stretch B (E+1) t c (b B (k+1)) (b B (k+r+1))

namespace Gain

variable (g : Gain B k H E c r t)
include g

theorem close : Nat.fib r*c%(B-1) = 0 ∧ Nat.fib (r+1)*c%(B-1) = c := by
  have wr := g.win r (by omega)
  have ws := g.win (r+1) le_rfl
  have w0 : Plateau B H E 0 (b B k) := by simpa using g.win 0 (by omega)
  have wide := g.wide
  have er := wr.2.2 E le_rfl (by omega)
  have es := ws.2.2 (E+1) (by omega) (by omega)
  have mid := g.one.2.1 0 g.more
  rw [Nat.add_zero] at mid
  rw [g.back,w0.2.2 E le_rfl (by omega)] at er
  rw [← Nat.add_assoc k r 1,mid] at es
  exact ⟨er.symm,es.symm⟩

theorem iterate (n : ℕ) :
    b B (k+n*r) = b B k ∧ Stretch B (E+1) (n*t) c
      (b B (k+1)) (b B (k+n*r+1)) := by
  induction n with
  | zero =>
    simp only [zero_mul,Nat.add_zero,Stretch]
    simp
  | succ n ih =>
    have shift := stretch_run g.hb g.small g.wide g.win ih.1 ih.2
    have low := shift r (by omega)
    have high := shift (r+1) le_rfl
    have floor := g.win r (by omega)
    rw [g.close.1] at low floor
    rw [g.close.2,← Nat.add_assoc k r 1,← Nat.add_assoc (k+n*r) r 1] at high
    have le := floor.bound g.hb (sorted_term g.hb _) (by have := g.wide;omega)
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc k (n*r) r,Nat.add_comm (n*t) t]
    exact ⟨(low.short g.hb (le.trans (Nat.le_succ E))).trans g.back,g.one.chain high⟩

theorem lengths (n : ℕ) :
    (Nat.digits B (b B (k+n*r+1))).length = (Nat.digits B (b B (k+1))).length+n*t := by
  have w : Plateau B H E c (b B (k+1)) := by
    simpa [Nat.mod_eq_of_lt g.small] using g.win 1 (by omega)
  have wide := g.wide
  have le := w.long g.hb g.pos (by omega)
  exact (g.iterate n).2.long g.hb (sorted_term g.hb _) (sorted_term g.hb _) (by omega)

end Gain

/-- Swapping a smaller units digit with a larger neighbour never
increases the value. Insertion sort is a sequence of these swaps. -/
lemma insert_le (hb : 2 ≤ B) (d : ℕ) (l : List ℕ) :
    Nat.ofDigits B (List.orderedInsert (fun a b : ℕ => b ≤ a) d l) ≤
      Nat.ofDigits B (d :: l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.orderedInsert_cons]
    split
    · exact le_rfl
    next h =>
      rw [Nat.ofDigits_cons]
      apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left B ih) a)
      simp only [Nat.ofDigits_cons]
      have lte : d ≤ a := by omega
      nlinarith [Nat.mul_le_mul_left B lte]

theorem sort_le (hb : 2 ≤ B) (x : ℕ) : sortDigits B x ≤ x := by
  have aux (l : List ℕ) :
      Nat.ofDigits B (l.insertionSort (fun a b : ℕ => b ≤ a)) ≤ Nat.ofDigits B l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.insertionSort_cons]
      apply le_trans (insert_le hb _ _)
      rw [Nat.ofDigits_cons,Nat.ofDigits_cons]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left B ih) _
  simpa only [sortDigits,Nat.ofDigits_digits] using aux (Nat.digits B x)

theorem fib_upper (hb : 2 ≤ B) (k r : ℕ) :
    b B (k+r+1) ≤ Nat.fib r*b B k + Nat.fib (r+1)*b B (k+1) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show k+1+1=k+2 by omega,plus_term B k]
    simpa [Nat.fib_two] using sort_le hb (b B k + b B (k+1))
  | more i ih jh =>
    have e : b B (k+(i+2)+1) ≤ b B (k+i+1) + b B (k+(i+1)+1) := by
      rw [show k+(i+2)+1=k+i+1+2 by omega, plus_term B (k+i+1),
        show k+(i+1)+1=k+i+1+1 by omega]
      exact sort_le hb _
    apply le_trans e
    apply le_of_le_of_eq (Nat.add_le_add ih jh)
    rw [show i+1+1=i+2 by omega]
    rw [show i+2+1=i+1+2 by omega,Nat.fib_add_two (n:=i+1),Nat.fib_add_two (n:=i)]
    ring

lemma Stretch.cancel (h : Stretch B m r d x y) (g : Stretch B m (r+t) d x z) :
    Stretch B m t d y z := by
  refine ⟨fun j hj => (g.1 j hj).trans (h.1 j hj).symm,
    fun j hj => g.2.1 j (by omega),?_⟩
  intro j
  by_cases lt : j < r
  · rw [Nat.add_assoc,g.2.1 _ (by omega),h.2.1 _ lt]
  rw [show m+t+j=m+(r+t)+(j-r) by omega,g.2.2,show m+j=m+r+(j-r) by omega,h.2.2]

lemma Stretch.lower (hb : 2 ≤ B) (h : Stretch B m t d x y) :
    B^t*x < y + B^(m+t) := by
  have e : y/B^(m+t) = x/B^m := by
    apply columns_ext hb
    intro i
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,← pow_add,h.2.2]
  have lt : x < x/B^m*B^m + B^m := by
    have := Nat.mod_add_div x (B^m)
    have cap := Nat.mod_lt x (show 0 < B^m by positivity)
    rw [mul_comm (x/B^m)]
    omega
  calc
    _ < B^t*(x/B^m*B^m + B^m) := Nat.mul_lt_mul_of_pos_left lt (by positivity)
    _ = y/B^(m+t) * B^(m+t) + B^(m+t) := by rw [e,pow_add];ring
    _ ≤ y + B^(m+t) := Nat.add_le_add_right (Nat.div_mul_le_self y _) _

/-- Consecutive laps differ by the same prescribed digit insertion. -/
theorem Gain.lap (g : Gain B k H E c r t) (n : ℕ) :
    Stretch B (E+1) t c (b B (k+n*r+1)) (b B (k+n*r+r+1)) := by
  have s := (g.iterate (n+1)).2
  rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc k (n*r) r] at s
  exact (g.iterate n).2.cancel s

/-- The value at the long position becomes arbitrarily large. -/
theorem Gain.above (g : Gain B k H E c r t) (K : ℕ) : ∃ n, K < b B (k+n*r+1) := by
  let n := (Nat.digits B K).length+1
  refine ⟨n,?_⟩
  by_contra! h
  have cap := Nat.le_length_digits_le B _ _ h
  rw [g.lengths] at cap
  have le : n ≤ n*t := Nat.le_mul_of_pos_right _ g.more
  unfold n at *
  omega

/-- The gain in a lap has exponential cost, bounded above by the growth
of the unsorted Fibonacci sequence, with the short anchor held fixed. -/
theorem Gain.rate (g : Gain B k H E c r t) : B^t ≤ Nat.fib (r+1) := by
  by_contra! bad
  obtain ⟨n,hn⟩ := g.above (Nat.fib r * b B k + B^(E+1+t))
  have low := (g.lap n).lower g.hb
  have upper := fib_upper g.hb (k+n*r) r
  rw [(g.iterate n).1] at upper
  have inc := Nat.mul_le_mul_right (b B (k+n*r+1))
    (show Nat.fib (r+1)+1 ≤ B^t from bad)
  rw [add_mul,one_mul] at inc
  omega

theorem fib_chunks (q t : ℕ) :
    Nat.fib (q*t+1) ≤ Nat.fib (q+2)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Nat.fib_add,pow_succ]
    have h : Nat.fib (q*t) ≤ Nat.fib (q*t+1) := Nat.fib_le_fib_succ
    rw [Nat.fib_add_two (n:=q)] at ih ⊢
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h.trans ih)) (Nat.mul_le_mul_right _ ih)

theorem Gain.spacing (g : Gain B k H E c r t) (q : ℕ) (small : Nat.fib (q+2) < B) :
    q*t < r := by
  by_contra! le
  have cap := (Nat.fib_mono (Nat.add_le_add_right le 1)).trans (fib_chunks q t)
  exact (Nat.pow_lt_pow_left small g.more.ne').not_ge (g.rate.trans cap)

/-! ### 4. Decreasing shifts and the finite set of colors -/

/-- Periodicity from some point on, with no bound on when it starts. -/
def Repeats (B : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k ≥ N, b B (k+p) = b B k

lemma adjacent_repeats (lt : i < j)
    (x : b B i = b B j) (y : b B (i+1) = b B (j+1)) : Repeats B := by
  let p := j-i
  have base : i+p=j := Nat.add_sub_of_le lt.le
  have rep (n : ℕ) (ln : i ≤ n) :
      b B (n+p) = b B n ∧ b B (n+1+p) = b B (n+1) := by
    induction n,ln using Nat.le_induction with
    | base =>
      rw [show i+1+p=j+1 by omega,base]
      exact ⟨x.symm,y.symm⟩
    | succ n _ ih =>
      refine ⟨ih.2,?_⟩
      rw [show n+1+1+p=n+p+2 by omega,plus_term B (n+p),
        show n+p+1=n+1+p by omega,ih.1,ih.2,show n+1+1=n+2 by omega,plus_term B n]
  exact ⟨p,by omega,i,fun n h => (rep n h).1⟩

/-- A nonperiodic orbit eventually avoids any fixed rectangle of two lengths. -/
theorem avoids (hb : 2 ≤ B) (np : ¬ Repeats B) (K L : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, (Nat.digits B (b B k)).length ≤ K →
      L < (Nat.digits B (b B (k+1))).length := by
  by_contra! h
  let P (a : Fin (B^K) × Fin (B^L)) (i _ : ℕ) :=
    b B i = a.1.val ∧ b B (i+1) = a.2.val
  have large (R : ℕ) : ∃ a k H, R < k ∧ R < H ∧ P a k H := by
    obtain ⟨k,lk,short,right⟩ := h (R+1)
    have low := (Nat.digits_length_le_iff hb _).mp short
    have up := (Nat.digits_length_le_iff hb _).mp right
    exact ⟨(⟨b B k,low⟩,⟨b B (k+1),up⟩),k,k,lk,lk,rfl,rfl⟩
  obtain ⟨_,f,_,hf,_,sig⟩ := finite_lock P large
  exact np (adjacent_repeats (hf (show 0<1 by decide))
    ((sig 0).1.trans (sig 1).1.symm) ((sig 0).2.trans (sig 1).2.symm))

/-- The state at i is that at k with q copies inserted in the second word. -/
def Copy (B E c k i q : ℕ) : Prop :=
  b B i = b B k ∧ Stretch B (E+1) q c (b B (k+1)) (b B (i+1))

lemma Stretch.none (hb : 2 ≤ B) (h : Stretch B m 0 d x y) : y = x := by
  apply columns_ext hb
  intro i
  by_cases lt : i < m
  · exact h.1 i lt
  have e := h.2.2 (i-m)
  rwa [Nat.add_zero, Nat.add_sub_of_le (by omega : m ≤ i)] at e

lemma Copy.run (hb : 2 ≤ B) (small : c < B-1) (wide : 2*E+1 < H)
    (win : ∀ j ≤ r+1, Plateau B H E (Nat.fib j*c%(B-1)) (b B (k+j)))
    (back : b B (k+r) = b B k) (same : b B (k+r+1)/B^E%B = c)
    (h : Copy B E c k i t) :
    Copy B E c (k+r) (i+r) t := by
  have sh := stretch_run hb small wide win h.1 h.2
  have ex := sh r (by omega)
  have ey := sh (r+1) le_rfl
  have start : Plateau B H E 0 (b B k) := by simpa using win 0 (by omega)
  have er := (win r (by omega)).2.2 E le_rfl (by omega)
  have es := (win (r+1) le_rfl).2.2 E le_rfl (by omega)
  rw [back,start.2.2 E le_rfl (by omega)] at er
  rw [← Nat.add_assoc k r 1,same] at es
  rw [← er,back] at ex
  rw [← es,← Nat.add_assoc k r 1,← Nat.add_assoc i r 1] at ey
  refine ⟨?_,ey⟩
  rw [back]
  exact ex.short hb ((start.bound hb (sorted_term hb _) (by omega)).trans (by omega))

/-- A return with a loss of t>0 copies cannot be followed by arbitrarily
late larger copies of the initial state on a nonperiodic orbit. Each lap
uses up t extra digits until the current pair has bounded length. -/
theorem loss_exit (hb : 2 ≤ B) (pos : 0 < c) (small : c < B-1)
    (wide : 2*E+1 < H)
    (win : ∀ j ≤ r+1, Plateau B H E (Nat.fib j*c%(B-1)) (b B (k+j)))
    (same : b B (k+r+1)/B^E%B = c)
    (drop : Copy B E c (k+r) k t) (ht : 0 < t)
    {q : ℕ} (h : Copy B E c k i q) :
    ∃ j ≥ i, b B j = b B k ∧ (Nat.digits B (b B (j+1))).length ≤
        (Nat.digits B (b B (k+1))).length+t := by
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    by_cases low : q < t
    · have w : Plateau B H E c (b B (k+1)) := by
        simpa [Nat.mod_eq_of_lt small] using win 1 (by omega)
      have len := w.long hb pos (by omega)
      have l := h.2.long hb (sorted_term hb _) (sorted_term hb _) (by omega)
      exact ⟨i,le_rfl,h.1,by omega⟩
    have next := h.run hb small wide win drop.1.symm same
    have moved : Copy B E c k (i+r) (q-t) := by
      refine ⟨next.1.trans drop.1.symm,drop.2.cancel ?_⟩
      rw [Nat.add_sub_of_le (by omega : t ≤ q)]
      exact next.2
    obtain ⟨j,lj,bj,cap⟩ := ih (q-t) (by omega) moved
    exact ⟨j,by omega,bj,cap⟩

theorem no_loss (hb : 2 ≤ B) (np : ¬ Repeats B)
    (pos : 0 < c) (small : c < B-1) (wide : 2*E+1 < H)
    (win : ∀ j ≤ r+1, Plateau B H E (Nat.fib j*c%(B-1)) (b B (k+j)))
    (same : b B (k+r+1)/B^E%B = c)
    (drop : Copy B E c (k+r) k t) (ht : 0 < t)
    (live : ∀ N, ∃ i ≥ N, ∃ q, Copy B E c k i q) : False := by
  obtain ⟨N,avoid⟩ := avoids hb np (Nat.digits B (b B k)).length
    ((Nat.digits B (b B (k+1))).length+t)
  obtain ⟨i,hi,q,more⟩ := live N
  obtain ⟨j,hj,e,le⟩ := loss_exit hb pos small wide win same drop ht more
  exact (avoid j (hi.trans hj) (by rw [e])).not_ge le

/-- Finite data attached to a visit. -/
abbrev Tag (B E : ℕ) :=
  Fin B × Fin (B^E) × ((Fin E → Fin (B+1)) × (Fin (2*E) → Fin (B+1)))

structure Mark (B E : ℕ) (σ : Tag B E) (k H : ℕ) : Prop where
  pos : 0 < σ.1.val
  small : σ.1.val < B-1
  wide : 2*E+1 < H
  head : Plateau B H E 0 (b B k)
  next : Plateau B H E σ.1.val (b B (k+1))
  same : b B k = σ.2.1.val
  edge : ends B E H (b B (k+1)) = σ.2.2

variable {σ : Tag B E}

/-- Every sufficiently late visit to a short word receives a mark at
height greater than any prescribed threshold. -/
theorem late_marks (hb : 2 ≤ B) (np : ¬ Repeats B) (K R : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, (Nat.digits B (b B k)).length ≤ K →
      ∃ (σ : Tag B (2*K+3)) (H : ℕ), R < H ∧ Mark B (2*K+3) σ k H := by
  obtain ⟨N,hn⟩ := avoids hb np K (R+5*K+10)
  refine ⟨N+3,?_⟩
  intro k hk short
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ k)
  rw [Nat.add_comm 3 i] at short ⊢
  have big := hn (i+3) (by omega) short
  have lh := middle_length hb i
  have rh := middle_length hb (i+2)
  have gg := growth hb (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at rh gg big
  obtain ⟨c,pos,small,first,one⟩ := dip_seed hb i K short (by omega) (by omega)
  let H := max (Nat.digits B (b B (i+1))).length (Nat.digits B (b B (i+2))).length
  have low : b B (i+3) < B^(2*K+3) :=
    (Nat.digits_length_le_iff hb _).mp (by omega)
  exact ⟨(⟨c,by omega⟩,⟨_,low⟩,ends B (2*K+3) H (b B (i+4))),H,by unfold H;omega,
    pos,small,by unfold H;omega,first,one,rfl,rfl⟩

lemma Mark.copy (hb : 2 ≤ B) (a : Mark B E σ k H) (z : Mark B E σ i G)
    (le : H ≤ G) (lo : E ≤ F) (wide : 2*F+1 < H) :
    Copy B F σ.1.val k i (G-H) := by
  have diff : H+(G-H) = G := Nat.add_sub_of_le le
  have prim : Stretch B (E+1) (G-H) σ.1.val (b B (k+1)) (b B (i+1)) := by
    apply ends_equal hb a.wide a.next
    · rw [diff];exact z.next
    rw [diff,a.edge,z.edge]
  exact ⟨z.same.trans a.same.symm,prim.move (by omega)
    (fun j lj hj => a.next.2.2 j (by omega) (by omega))⟩

def HasGain (B : ℕ) : Prop := ∃ k H E c r t, Gain B k H E c r t

/-- Two very high visits with one recurring mark at bounded distance
either repeat an exact pair, have a forbidden loss, or grow by insertion. -/
theorem close_marks (hb : 2 ≤ B) (np : ¬ Repeats B)
    (a : Mark B E σ k H) (z : Mark B E σ (k+r) G) (hr : 0 < r)
    (hi : 2*(3^(r+1)*(E+1)) < H) (hj : 2*(3^(r+1)*(E+1)) < G)
    (live : ∀ R, ∃ i ≥ R, ∃ U ≥ R, Mark B E σ i U) :
    HasGain B := by
  let F := 3^(r+1)*(E+1)-1
  have pos : 0 < 3^(r+1)*(E+1) := by positivity
  have left : 2*F+1 < H := by unfold F;omega
  have right : 2*F+1 < G := by unfold F;omega
  have low : E ≤ F := by
    have e := Nat.mul_le_mul_right (E+1) (show 1 ≤ 3^(r+1) from pow_pos (by decide : 0 < (3:ℕ)) _)
    rw [one_mul] at e
    unfold F;omega
  have win := all_wave (T:=r+1) hb a.head a.next hi
  rcases lt_trichotomy H G with inc|eq|dec
  · have c := a.copy hb z inc.le low left
    exact ⟨k,H,F,σ.1.val,r,G-H,hb,a.pos,a.small,left,by omega,win,c.1,c.2⟩
  · have c := a.copy hb z eq.le low left
    rw [show G-H = 0 by omega] at c
    exact False.elim (np (adjacent_repeats (by omega : k < k+r) c.1.symm
      (c.2.none hb).symm))
  have drop := z.copy hb a dec.le low right
  have same := z.next.2.2 F low (by omega)
  exfalso
  apply no_loss hb np a.pos a.small left win same drop (by omega)
  intro N
  obtain ⟨i,li,U,lU,m⟩ := live (N+H)
  exact ⟨i,by omega,U-H,a.copy hb m (by omega) low left⟩

/-- For each fixed separation, sufficiently late marks are distinct. -/
theorem mark_gap (hb : 2 ≤ B) (np : ¬ Repeats B)
    (ng : ¬ HasGain B) (σ : Tag B E) (D : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ j H G, k < j → j ≤ k+D →
        Mark B E σ k H → Mark B E σ j G → False := by
  by_contra! h
  have close (R : ℕ) : ∃ k ≥ R, ∃ j H G, k < j ∧ j ≤ k+D ∧
      R < H ∧ R < G ∧ Mark B E σ k H ∧ Mark B E σ j G := by
    obtain ⟨N,avoid⟩ := avoids hb np E (R+E)
    obtain ⟨k,lk,j,H,G,lt,le,a,z,_⟩ := h (N+R)
    have a1 := avoid k (by omega) (a.head.bound hb (sorted_term hb _) (by have := a.wide;omega))
    have z1 := avoid j (by omega) (z.head.bound hb (sorted_term hb _) (by have := z.wide;omega))
    have a2 := a.next.1
    have z2 := z.next.1
    exact ⟨k,by omega,j,H,G,lt,le,by omega,by omega,a,z⟩
  have live (R : ℕ) : ∃ i ≥ R, ∃ U ≥ R, Mark B E σ i U := by
    obtain ⟨k,lk,_,H,_,_,_,lh,_,a,_⟩ := close R
    exact ⟨k,lk,H,lh.le,a⟩
  obtain ⟨k,_,j,H,G,lt,le,hi,hj,a,z⟩ := close (2*(3^(D+1)*(E+1)))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have lim : 2*(3^(r+1)*(E+1)) ≤ 2*(3^(D+1)*(E+1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
  exact ng (close_marks hb np a z (by omega) (lim.trans_lt hi) (lim.trans_lt hj) live)

/-! ### 5. Counting intervals and deriving the numerical progression -/

/-- For each fixed length cutoff, the number of short hits in a sufficiently
late interval of any prescribed width is bounded *independently* of that width. -/
def Sparse (B : ℕ) : Prop :=
  ∀ K : ℕ, ∃ S : ℕ, ∀ D : ℕ, ∃ N : ℕ, ∀ k ≥ N,
    ((Finset.Icc k (k+D)).filter fun i => (Nat.digits B (b B i)).length ≤ K).card ≤ S

theorem sparse_cap (hb : 2 ≤ B) (np : ¬ Repeats B)
    (ng : ¬ HasGain B) (K D : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N,
      ((Finset.Icc k (k+D)).filter fun i => (Nat.digits B (b B i)).length ≤ K).card ≤
        Fintype.card (Tag B (2*K+3)) := by
  classical
  obtain ⟨N,m⟩ := late_marks hb np K 0
  choose L gap using fun σ : Tag B (2*K+3) => mark_gap hb np ng σ D
  let M := Finset.univ.sup L
  refine ⟨N+M,?_⟩
  intro k hk
  let J := (Finset.Icc k (k+D)).filter fun i => (Nat.digits B (b B i)).length ≤ K
  have inside (i : J) : k ≤ i.val ∧ i.val ≤ k+D :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
  have marked (i : J) : ∃ (σ : Tag B (2*K+3)) (H : ℕ), Mark B (2*K+3) σ i.val H := by
    obtain ⟨σ,H,_,p⟩ := m i.val ((show N ≤ k by omega).trans (inside i).1)
      (Finset.mem_filter.mp i.property).2
    exact ⟨σ,H,p⟩
  choose tag height valid using marked
  have distinct (i j : J) (lt : i.val < j.val) (eq : tag i = tag j) : False := by
    have le : L (tag i) ≤ M := Finset.le_sup (Finset.mem_univ _)
    have h₁ := inside i
    have h₂ := inside j
    have e : Mark B (2*K+3) (tag i) j.val (height j) := by
      rw [eq]; exact valid j
    exact gap (tag i) i.val (by omega) j.val (height i) (height j) lt
      (by omega) (valid i) e
  have inj : Function.Injective tag := by
    intro i j eq
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (distinct i j h eq)
    · exact h
    exact False.elim (distinct j i h eq.symm)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tag inj

theorem sparse_or_gain (hb : 2 ≤ B) (np : ¬ Repeats B) : Sparse B ∨ HasGain B := by
  by_cases h : HasGain B
  · exact Or.inr h
  exact Or.inl (fun K => ⟨_,sparse_cap hb np h K⟩)

/-- A sufficiently padded list of columns represents the original number. -/
lemma band_value (hb : 2 ≤ B) (h : (Nat.digits B x).length ≤ n) :
    Nat.ofDigits B (band B x 0 n) = x := by
  have pad (m : ℕ) : Nat.ofDigits B (List.replicate m 0) = 0 := by
    induction m with
    | zero => simp [Nat.ofDigits_nil]
    | succ m ih => rw [List.replicate_succ,Nat.ofDigits_cons,ih];simp
  rw [band_pad hb h,Nat.digitsAppend,Nat.ofDigits_append,Nat.ofDigits_digits,
      pad,mul_zero,add_zero]

/-- Two consecutive insertions have increments in geometric progression.
The equality is written without subtraction. -/
theorem Stretch.geometric (hb : 2 ≤ B) (a : Stretch B m t d x y)
    (b : Stretch B m t d y z) : z+B^t*x = y+B^t*y := by
  let n := (Nat.digits B x).length+(Nat.digits B y).length+(Nat.digits B z).length
  have vx := band_value (n:=m+n) (x:=x) hb (by unfold n;omega)
  have vy := band_value (n:=m+(t+n)) (x:=y) hb (by unfold n;omega)
  have vz := band_value (n:=m+(t+(t+n))) (x:=z) hb (by unfold n;omega)
  have cut := a.expand n
  rw [band_add B y 0 m (t+n),zero_add] at cut
  obtain ⟨low,high⟩ := List.append_inj cut (by rw [band_length,band_length])
  rw [band_add,zero_add,Nat.ofDigits_append,band_length] at vx
  rw [a.expand] at vy
  rw [b.expand,low,high] at vz
  simp only [Nat.ofDigits_append,band_length,List.length_replicate] at vy vz
  calc
    _ = _ := congrArg₂ (fun i j : ℕ => i+j) vz.symm (congrArg (B^t*·) vx.symm)
    _ = _ := by
      conv_rhs => rw [← vy]
      ring

def Geometric (B : ℕ) : Prop :=
  ∃ k r t : ℕ, 0 < t ∧ 7*t < r ∧ B^t ≤ Nat.fib (r+1) ∧
    let y := fun n => b B (k+n*r+1)
    ∀ n : ℕ, b B (k+n*r) = b B k ∧
      (Nat.digits B (y n)).length = (Nat.digits B (y 0)).length+n*t ∧
      y n < y (n+1) ∧ y (n+2)+B^t*y n = y (n+1)+B^t*y (n+1)

theorem Gain.geometric (hb : 36 ≤ B) (g : Gain B k H E c r t) : Geometric B := by
  have ratio := g.spacing 7 (lt_of_lt_of_le (by decide : Nat.fib (7+2) < 36) hb)
  refine ⟨k,r,t,g.more,ratio,g.rate,?_⟩
  intro y n
  have len (i : ℕ) : (Nat.digits B (y i)).length =
      (Nat.digits B (y 0)).length+i*t := by
    simpa [y] using g.lengths i
  have ins (i : ℕ) : Stretch B (E+1) t c (y i) (y (i+1)) := by
    unfold y
    rw [Nat.succ_mul,← Nat.add_assoc k (i*r) r]
    exact g.lap i
  refine ⟨(g.iterate n).1,len n,?_,(ins n).geometric g.hb (ins (n+1))⟩
  by_contra! h
  have le := Nat.le_length_digits_le B _ _ h
  rw [len (n+1),len n,Nat.succ_mul] at le
  have := g.more
  omega

theorem sparse_or_geometric (hb : 36 ≤ B) (np : ¬ Repeats B) :
    Sparse B ∨ Geometric B := by
  rcases sparse_or_gain (by omega : 2 ≤ B) np with h|⟨k,H,E,c,r,t,g⟩
  · exact Or.inl h
  exact Or.inr (g.geometric hb)

end ShortHits

theorem OMA.solution : OMA.R_oeis_a237671_R1_H2_R1_H3_R1.H1 := by
  intro B hb np
  exact ShortHits.sparse_or_geometric hb np

import OMAReductions.R_oeis_a320574_R1_H2_R2

/-!
# A320574. Breaking a half-turn by a single swap
-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A320574 (Peter Kagey)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/135852 (@perturbedmuffin)
-- Source: https://lefttosolve.com/r/47626#reductions/oeis-a320574.R1.H2.R2.lean (@mathceo)
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a320574 (notes 2499887, 2499940, 2500226 by @mariebks)

The original formalization is credited to @max-otc. We use the exchange
criterion from @mathceo's reduction. The public notes by @mariebks
on diagonal symmetry also motivate the use of ranked targets.

Let N = n-1. A color is a squared distance. If no legal swap gains four
new colors, each allowed site has at most three new colors to surviving
rooks. We contradict this bound in two ways.

* For 200 ≤ N < 5625, test row zero against the last 26 rows. Use sums
  of two positive squares whose least possible larger gap is the given
  row gap. Each old color of this form occurs at most twice in the test.
  Half-turn symmetry bounds the number of old colors. A bit calculation
  bounds the total number of incidences from below. Its checkpoints are
  hints only, with every transition verified in the kernel.
* For N ≥ 5625, choose the sixth nearest orbit in the better of two
  orientations, ordered by the defect of the squared distance to a
  corner. Test six targets against a strip near the opposite corner.
  Old colors must either have a prescribed gap or use a low-ranked
  endpoint. To count repetitions for one target, group pairs of sites
  by their displacement. For each displacement they lie on a line
  with an explicit minimum spacing. For targets nearest a corner
  the strip is just one row, and two squares determine both gaps.

All comparisons are integral. The theorem swap_gain gives a single
swap, so a singleton suffices for the requested strict average.
-/

namespace RookRotation
open Finset

/-! ## Small-board certificate -/
section
def stripe : ℕ → ℕ := Nat.rec 1 fun k prev =>
  Nat.lor prev (Nat.shiftLeft prev (Nat.shiftLeft 16 k))

def part (x r : ℕ) := Nat.land (Nat.shiftRight x r) (stripe 19) % 65535

def readOff (m t : ℕ) :=
  let x := Nat.land m (Nat.shiftLeft 1 (t*t+1)-1)
  part x 0 + part x 1 + part x 4 + part x 9

def enough (a m : ℕ) : Bool :=
  let half := readOff m (a/2)
  let goal := 6*a+1694
  decide (goal ≤ 52*half) ||
    (decide (goal ≤ 52*readOff m (4*a/5)) &&
     decide (goal ≤ 52*(readOff m (a/5) + readOff m (3*a/5))) &&
     decide (goal ≤ 52*(readOff m (2*a/5) + half)))

def sweep : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ) :=
  Nat.rec (fun _ x y => some (x,y)) fun _ next a x y =>
    let sq := Nat.lor x (Nat.shiftLeft 1 (a*a))
    let m := Nat.xor sq (Nat.land sq y)
    if decide (a < 175) || enough a m then
      next (a+1) sq (Nat.shiftRight (Nat.lor sq y) (2*a+1))
    else none

def jump (a k : ℕ) (s : ℕ × ℕ) := sweep k a s.1 s.2

open scoped Classical

/-- A mark rules out every representation with two smaller positive gaps. -/
def Mark (a b : ℕ) : Prop :=
  0 < b ∧ b ≤ a ∧
    ∀ c d : ℕ, 0 < c → 0 < d → a*a+b*b = c*c+d*d → a ≤ c ∨ a ≤ d

def Faithful (a m : ℕ) : Prop :=
  ∀ i, m.testBit i = true → ∃ b, Mark a b ∧ i = b*b

noncomputable def marked (a t : ℕ) := (range (t+1)).filter (Mark a)

lemma stripe_dvd (n i : ℕ) (h : (stripe n).testBit i = true) : 16 ∣ i := by
  induction n generalizing i with
  | zero =>
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact this.symm ▸ dvd_zero _
  | succ n ih =>
    change (stripe n ||| (stripe n <<< (16 <<< n))).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih _ h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have dd : 16 ∣ (16 <<< n : ℕ) := by rw [Nat.shiftLeft_eq]; exact dvd_mul_right _ _
    have hi := Nat.dvd_add dd (ih _ h.2)
    rwa [Nat.add_sub_of_le h.1] at hi

/-- The residue is a lower bound, even if the count itself wraps around. -/
lemma mod_count (x : ℕ) (ok : ∀ i, x.testBit i = true → 16 ∣ i) :
    x % 65535 ≤ x.bitIndices.toFinset.card := by
  have he : (∑ i ∈ x.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ x.bitIndices.toFinset, 1) [MOD 65535] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨j,rfl⟩ := ok i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))
    rw [pow_mul]
    simpa only [one_pow] using (show 2^16 ≡ 1 [MOD 65535] by decide).pow j
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices,
    sum_const, smul_eq_mul, mul_one] at he
  exact he.le.trans (Nat.mod_le _ _)

lemma part_le {a m : ℕ} (good : Faithful a m) (t r : ℕ) (hr : r < 16) :
    part (Nat.land m (Nat.shiftLeft 1 (t*t+1)-1)) r ≤
      ((marked a t).filter fun b => b*b % 16 = r).card := by
  let x := m &&& ((1 <<< (t*t+1))-1)
  let y := (x >>> r) &&& stripe 19
  have decode (i) (hi : y.testBit i = true) :
      x.testBit (r+i) = true ∧ 16 ∣ i := by
    unfold y at hi
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hi
    exact ⟨hi.1,stripe_dvd _ _ hi.2⟩
  refine (mod_count y fun i h => (decode i h).2).trans ?_
  apply card_le_card_of_surjOn (fun b => b*b-r)
  intro i hi
  have eq := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
  obtain ⟨h,d⟩ := decode i eq
  unfold x at h
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
  obtain ⟨b,hm,hb⟩ := good _ h.1
  have bound : b ≤ t := Nat.mul_self_le_mul_self_iff.mp (by omega)
  refine ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,?_⟩,?_⟩
  · have : i%16 = 0 := Nat.mod_eq_zero_of_dvd d
    omega
  · dsimp
    omega

lemma readOff_le {a m : ℕ} (good : Faithful a m) (t : ℕ) :
    readOff m t ≤ (marked a t).card := by
  have cap := sum_card_fiberwise_eq_card_filter (marked a t)
    ({0,1,4,9} : Finset ℕ) (fun b => b*b%16)
  have hb := card_filter_le (s := marked a t) (p := fun b => b*b%16 ∈ ({0,1,4,9} : Finset ℕ))
  rw [← cap] at hb
  simp only [sum_insert (by decide : (0:ℕ) ∉ ({1,4,9} : Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({4,9} : Finset ℕ)),
    sum_insert (by decide : (4:ℕ) ∉ ({9} : Finset ℕ)), sum_singleton] at hb
  have h0 := part_le good t 0 (by decide)
  have h1 := part_le good t 1 (by decide)
  have h4 := part_le good t 4 (by decide)
  have h9 := part_le good t 9 (by decide)
  dsimp only [readOff]
  omega

noncomputable def shown (a N z : ℕ) :=
  (range (N+1)).filter fun q => Mark a (Nat.dist z q)

def Visible (a : ℕ) : Prop :=
  ∀ N z : ℕ, a ≤ N → z ≤ N → 6*a+1694 ≤ 52*(shown a N z).card

lemma split_le {a N z x y : ℕ} (hx : x ≤ z) (hy : z+y ≤ N) (hz : z ≤ N) :
    (marked a x).card + (marked a y).card ≤ (shown a N z).card := by
  let neg := (marked a x).image fun b => z-b
  let pos := (marked a y).image fun b => z+b
  have left (b) (h : b ∈ marked a x) : b ≤ z ∧ 0 < b ∧ Mark a b := by
    obtain ⟨hb,hm⟩ := mem_filter.mp h
    exact ⟨(Nat.le_of_lt_succ (mem_range.mp hb)).trans hx,hm.1,hm⟩
  have right (b) (h : b ∈ marked a y) : z+b ≤ N ∧ 0 < b ∧ Mark a b := by
    obtain ⟨hb,hm⟩ := mem_filter.mp h
    have := mem_range.mp hb
    exact ⟨by omega,hm.1,hm⟩
  have hn : neg.card = (marked a x).card := by
    apply card_image_of_injOn
    intro b hb c hc e
    have := (left b hb).1
    have := (left c hc).1
    dsimp at e
    omega
  have hp : pos.card = (marked a y).card := by
    apply card_image_of_injOn
    intro b _ c _ e
    exact Nat.add_left_cancel e
  have hd : Disjoint neg pos := by
    rw [disjoint_left]
    intro q h k
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨c,hc,e⟩ := mem_image.mp k
    have := (right c hc).2.1
    omega
  rw [← hn,← hp,← card_union_of_disjoint hd]
  apply card_le_card
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    obtain ⟨hle,hp,hm⟩ := left b hb
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rwa [Nat.dist_eq_sub_of_le_right (by omega), Nat.sub_sub_self hle]
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    obtain ⟨hle,hp,hm⟩ := right b hb
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rwa [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left]

lemma covers {a m : ℕ} (good : Faithful a m) (ok : enough a m = true) : Visible a := by
  intro N z ha hz
  have split (x y) (h : (x ≤ z ∧ z+y ≤ N) ∨ (y ≤ z ∧ z+x ≤ N)) :
      readOff m x + readOff m y ≤ (shown a N z).card := by
    refine (Nat.add_le_add (readOff_le good x) (readOff_le good y)).trans ?_
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · exact split_le l r hz
    · rw [add_comm]
      exact split_le l r hz
  simp only [enough,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with h | ⟨⟨h,k⟩,l⟩
  · have := split (a/2) 0 (by omega)
    omega
  by_cases wide : 4*a/5 ≤ z ∨ z+4*a/5 ≤ N
  · have := split (4*a/5) 0 (by omega)
    omega
  by_cases mid : 3*a/5 ≤ z ∨ z+3*a/5 ≤ N
  · have := split (a/5) (3*a/5) (by omega)
    omega
  have := split (2*a/5) (a/2) (by omega)
  omega

def Squares (a x : ℕ) : Prop :=
  ∀ i, x.testBit i = true ↔ ∃ b, 0 < b ∧ b < a ∧ i = b*b

def Seen (a y : ℕ) : Prop :=
  ∀ i c d : ℕ, 0 < c → c < a → 0 < d → d < a →
    a*a+i = c*c+d*d → y.testBit i = true

def Ready (a : ℕ) (s : ℕ × ℕ) : Prop :=
  0 < a ∧ Squares a s.1 ∧ Seen a s.2 ∧ ∀ j, 175 ≤ j → j < a → Visible j

lemma add_square {a x : ℕ} (ha : 0 < a) (h : Squares a x) :
    Squares (a+1) (x ||| (1 <<< (a*a))) := by
  intro i
  rw [Nat.testBit_or,Bool.or_eq_true,h i,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro (⟨b,hb,hlt,eq⟩|⟨u,v⟩)
    · exact ⟨b,hb,by omega,eq⟩
    · exact ⟨a,ha,by omega,by omega⟩
  · rintro ⟨b,hb,hlt,rfl⟩
    by_cases e : b = a
    · right; subst b; omega
    · exact Or.inl ⟨b,hb,by omega,rfl⟩

lemma shift_seen {a x y : ℕ} (hx : Squares (a+1) x) (hy : Seen a y) :
    Seen (a+1) ((x ||| y) >>> (2*a+1)) := by
  intro i c d hc hca hd hda he
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true,hx]
  have e : a*a + (2*a+1+i) = c*c+d*d := by rw [← he]; ring
  by_cases h : c = a
  · subst c
    exact Or.inl ⟨d,hd,hda,by omega⟩
  by_cases h' : d = a
  · subst d
    exact Or.inl ⟨c,hc,hca,by omega⟩
  exact Or.inr (hy _ c d hc (by omega) hd (by omega) e)

lemma mark_new {a x y : ℕ} (hx : Squares (a+1) x) (hy : Seen a y) :
    Faithful a (x ^^^ (x &&& y)) := by
  intro i hi
  rw [Nat.testBit_xor,Nat.testBit_and] at hi
  have both : x.testBit i = true ∧ y.testBit i = false := by
    cases ex : x.testBit i <;> cases ey : y.testBit i <;> simp_all only [Bool.and_false,
      Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.and_true,
      and_self, Bool.false_eq_true]
  obtain ⟨b,hb,hba,rfl⟩ := (hx i).mp both.1
  refine ⟨b,⟨hb,by omega,?_⟩,rfl⟩
  intro c d hc hd eq
  by_contra! h
  have hh := hy _ c d hc h.1 hd h.2 eq
  simp [both.2] at hh

lemma jump_ok {a k : ℕ} {s t : ℕ × ℕ} (hs : Ready a s)
    (he : jump a k s = some t) : Ready (a+k) t := by
  induction k generalizing a s with
  | zero =>
    change some s = some t at he
    cases he
    exact hs
  | succ k ih =>
    let x := s.1 ||| (1 <<< (a*a))
    let y := (x ||| s.2) >>> (2*a+1)
    let m := x ^^^ (x &&& s.2)
    have hx : Squares (a+1) x := add_square hs.1 hs.2.1
    have hy : Seen (a+1) y := shift_seen hx hs.2.2.1
    have hm : Faithful a m := mark_new hx hs.2.2.1
    change (if decide (a < 175) || enough a m then sweep k (a+1) x y else none) = some t at he
    split at he
    · rename_i ok
      rw [show a+k.succ = a+1+k by omega]
      apply ih (s := (x,y)) _ he
      refine ⟨by omega,hx,hy,?_⟩
      intro j lo hi
      by_cases hj : j = a
      · subst j
        rw [Bool.or_eq_true,decide_eq_true_eq] at ok
        exact covers hm (ok.resolve_left (by omega))
      exact hs.2.2.2 _ lo (by omega)
    · contradiction

def pair1 : ℕ × ℕ := (0,0)

theorem ready1 : Ready 1 pair1 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro i
    simp [pair1]
  · intro i c d hc hca
    omega
  · intro j lo hi
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair257 : ℕ × ℕ := eval% (jump 1 256 pair1).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check257 : jump 1 256 pair1 = some pair257 := by decide +kernel

theorem ready257 : Ready 257 pair257 := jump_ok ready1 check257

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair513 : ℕ × ℕ := eval% (jump 257 256 pair257).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check513 : jump 257 256 pair257 = some pair513 := by decide +kernel

theorem ready513 : Ready 513 pair513 := jump_ok ready257 check513

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair769 : ℕ × ℕ := eval% (jump 513 256 pair513).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check769 : jump 513 256 pair513 = some pair769 := by decide +kernel

theorem ready769 : Ready 769 pair769 := jump_ok ready513 check769

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair1025 : ℕ × ℕ := eval% (jump 769 256 pair769).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check1025 : jump 769 256 pair769 = some pair1025 := by decide +kernel

theorem ready1025 : Ready 1025 pair1025 := jump_ok ready769 check1025

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair1281 : ℕ × ℕ := eval% (jump 1025 256 pair1025).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check1281 : jump 1025 256 pair1025 = some pair1281 := by decide +kernel

theorem ready1281 : Ready 1281 pair1281 := jump_ok ready1025 check1281

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair1537 : ℕ × ℕ := eval% (jump 1281 256 pair1281).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check1537 : jump 1281 256 pair1281 = some pair1537 := by decide +kernel

theorem ready1537 : Ready 1537 pair1537 := jump_ok ready1281 check1537

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair1793 : ℕ × ℕ := eval% (jump 1537 256 pair1537).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check1793 : jump 1537 256 pair1537 = some pair1793 := by decide +kernel

theorem ready1793 : Ready 1793 pair1793 := jump_ok ready1537 check1793

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2049 : ℕ × ℕ := eval% (jump 1793 256 pair1793).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2049 : jump 1793 256 pair1793 = some pair2049 := by decide +kernel

theorem ready2049 : Ready 2049 pair2049 := jump_ok ready1793 check2049

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2177 : ℕ × ℕ := eval% (jump 2049 128 pair2049).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2177 : jump 2049 128 pair2049 = some pair2177 := by decide +kernel

theorem ready2177 : Ready 2177 pair2177 := jump_ok ready2049 check2177

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2305 : ℕ × ℕ := eval% (jump 2177 128 pair2177).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2305 : jump 2177 128 pair2177 = some pair2305 := by decide +kernel

theorem ready2305 : Ready 2305 pair2305 := jump_ok ready2177 check2305

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2433 : ℕ × ℕ := eval% (jump 2305 128 pair2305).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2433 : jump 2305 128 pair2305 = some pair2433 := by decide +kernel

theorem ready2433 : Ready 2433 pair2433 := jump_ok ready2305 check2433

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2561 : ℕ × ℕ := eval% (jump 2433 128 pair2433).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2561 : jump 2433 128 pair2433 = some pair2561 := by decide +kernel

theorem ready2561 : Ready 2561 pair2561 := jump_ok ready2433 check2561

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2689 : ℕ × ℕ := eval% (jump 2561 128 pair2561).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2689 : jump 2561 128 pair2561 = some pair2689 := by decide +kernel

theorem ready2689 : Ready 2689 pair2689 := jump_ok ready2561 check2689

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2817 : ℕ × ℕ := eval% (jump 2689 128 pair2689).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2817 : jump 2689 128 pair2689 = some pair2817 := by decide +kernel

theorem ready2817 : Ready 2817 pair2817 := jump_ok ready2689 check2817

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair2945 : ℕ × ℕ := eval% (jump 2817 128 pair2817).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check2945 : jump 2817 128 pair2817 = some pair2945 := by decide +kernel

theorem ready2945 : Ready 2945 pair2945 := jump_ok ready2817 check2945

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3073 : ℕ × ℕ := eval% (jump 2945 128 pair2945).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3073 : jump 2945 128 pair2945 = some pair3073 := by decide +kernel

theorem ready3073 : Ready 3073 pair3073 := jump_ok ready2945 check3073

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3169 : ℕ × ℕ := eval% (jump 3073 96 pair3073).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3169 : jump 3073 96 pair3073 = some pair3169 := by decide +kernel

theorem ready3169 : Ready 3169 pair3169 := jump_ok ready3073 check3169

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3265 : ℕ × ℕ := eval% (jump 3169 96 pair3169).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3265 : jump 3169 96 pair3169 = some pair3265 := by decide +kernel

theorem ready3265 : Ready 3265 pair3265 := jump_ok ready3169 check3265

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3361 : ℕ × ℕ := eval% (jump 3265 96 pair3265).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3361 : jump 3265 96 pair3265 = some pair3361 := by decide +kernel

theorem ready3361 : Ready 3361 pair3361 := jump_ok ready3265 check3361

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3457 : ℕ × ℕ := eval% (jump 3361 96 pair3361).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3457 : jump 3361 96 pair3361 = some pair3457 := by decide +kernel

theorem ready3457 : Ready 3457 pair3457 := jump_ok ready3361 check3457

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3553 : ℕ × ℕ := eval% (jump 3457 96 pair3457).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3553 : jump 3457 96 pair3457 = some pair3553 := by decide +kernel

theorem ready3553 : Ready 3553 pair3553 := jump_ok ready3457 check3553

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3649 : ℕ × ℕ := eval% (jump 3553 96 pair3553).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3649 : jump 3553 96 pair3553 = some pair3649 := by decide +kernel

theorem ready3649 : Ready 3649 pair3649 := jump_ok ready3553 check3649

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3745 : ℕ × ℕ := eval% (jump 3649 96 pair3649).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3745 : jump 3649 96 pair3649 = some pair3745 := by decide +kernel

theorem ready3745 : Ready 3745 pair3745 := jump_ok ready3649 check3745

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3841 : ℕ × ℕ := eval% (jump 3745 96 pair3745).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3841 : jump 3745 96 pair3745 = some pair3841 := by decide +kernel

theorem ready3841 : Ready 3841 pair3841 := jump_ok ready3745 check3841

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair3937 : ℕ × ℕ := eval% (jump 3841 96 pair3841).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check3937 : jump 3841 96 pair3841 = some pair3937 := by decide +kernel

theorem ready3937 : Ready 3937 pair3937 := jump_ok ready3841 check3937

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4033 : ℕ × ℕ := eval% (jump 3937 96 pair3937).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4033 : jump 3937 96 pair3937 = some pair4033 := by decide +kernel

theorem ready4033 : Ready 4033 pair4033 := jump_ok ready3937 check4033

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4129 : ℕ × ℕ := eval% (jump 4033 96 pair4033).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4129 : jump 4033 96 pair4033 = some pair4129 := by decide +kernel

theorem ready4129 : Ready 4129 pair4129 := jump_ok ready4033 check4129

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4193 : ℕ × ℕ := eval% (jump 4129 64 pair4129).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4193 : jump 4129 64 pair4129 = some pair4193 := by decide +kernel

theorem ready4193 : Ready 4193 pair4193 := jump_ok ready4129 check4193

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4257 : ℕ × ℕ := eval% (jump 4193 64 pair4193).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4257 : jump 4193 64 pair4193 = some pair4257 := by decide +kernel

theorem ready4257 : Ready 4257 pair4257 := jump_ok ready4193 check4257

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4321 : ℕ × ℕ := eval% (jump 4257 64 pair4257).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4321 : jump 4257 64 pair4257 = some pair4321 := by decide +kernel

theorem ready4321 : Ready 4321 pair4321 := jump_ok ready4257 check4321

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4385 : ℕ × ℕ := eval% (jump 4321 64 pair4321).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4385 : jump 4321 64 pair4321 = some pair4385 := by decide +kernel

theorem ready4385 : Ready 4385 pair4385 := jump_ok ready4321 check4385

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4449 : ℕ × ℕ := eval% (jump 4385 64 pair4385).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4449 : jump 4385 64 pair4385 = some pair4449 := by decide +kernel

theorem ready4449 : Ready 4449 pair4449 := jump_ok ready4385 check4449

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4513 : ℕ × ℕ := eval% (jump 4449 64 pair4449).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4513 : jump 4449 64 pair4449 = some pair4513 := by decide +kernel

theorem ready4513 : Ready 4513 pair4513 := jump_ok ready4449 check4513

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4577 : ℕ × ℕ := eval% (jump 4513 64 pair4513).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4577 : jump 4513 64 pair4513 = some pair4577 := by decide +kernel

theorem ready4577 : Ready 4577 pair4577 := jump_ok ready4513 check4577

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4641 : ℕ × ℕ := eval% (jump 4577 64 pair4577).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4641 : jump 4577 64 pair4577 = some pair4641 := by decide +kernel

theorem ready4641 : Ready 4641 pair4641 := jump_ok ready4577 check4641

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4705 : ℕ × ℕ := eval% (jump 4641 64 pair4641).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4705 : jump 4641 64 pair4641 = some pair4705 := by decide +kernel

theorem ready4705 : Ready 4705 pair4705 := jump_ok ready4641 check4705

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4769 : ℕ × ℕ := eval% (jump 4705 64 pair4705).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4769 : jump 4705 64 pair4705 = some pair4769 := by decide +kernel

theorem ready4769 : Ready 4769 pair4769 := jump_ok ready4705 check4769

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4833 : ℕ × ℕ := eval% (jump 4769 64 pair4769).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4833 : jump 4769 64 pair4769 = some pair4833 := by decide +kernel

theorem ready4833 : Ready 4833 pair4833 := jump_ok ready4769 check4833

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4897 : ℕ × ℕ := eval% (jump 4833 64 pair4833).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4897 : jump 4833 64 pair4833 = some pair4897 := by decide +kernel

theorem ready4897 : Ready 4897 pair4897 := jump_ok ready4833 check4897

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair4961 : ℕ × ℕ := eval% (jump 4897 64 pair4897).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check4961 : jump 4897 64 pair4897 = some pair4961 := by decide +kernel

theorem ready4961 : Ready 4961 pair4961 := jump_ok ready4897 check4961

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5025 : ℕ × ℕ := eval% (jump 4961 64 pair4961).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5025 : jump 4961 64 pair4961 = some pair5025 := by decide +kernel

theorem ready5025 : Ready 5025 pair5025 := jump_ok ready4961 check5025

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5089 : ℕ × ℕ := eval% (jump 5025 64 pair5025).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5089 : jump 5025 64 pair5025 = some pair5089 := by decide +kernel

theorem ready5089 : Ready 5089 pair5089 := jump_ok ready5025 check5089

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5153 : ℕ × ℕ := eval% (jump 5089 64 pair5089).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5153 : jump 5089 64 pair5089 = some pair5153 := by decide +kernel

theorem ready5153 : Ready 5153 pair5153 := jump_ok ready5089 check5153

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5217 : ℕ × ℕ := eval% (jump 5153 64 pair5153).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5217 : jump 5153 64 pair5153 = some pair5217 := by decide +kernel

theorem ready5217 : Ready 5217 pair5217 := jump_ok ready5153 check5217

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5281 : ℕ × ℕ := eval% (jump 5217 64 pair5217).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5281 : jump 5217 64 pair5217 = some pair5281 := by decide +kernel

theorem ready5281 : Ready 5281 pair5281 := jump_ok ready5217 check5281

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5345 : ℕ × ℕ := eval% (jump 5281 64 pair5281).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5345 : jump 5281 64 pair5281 = some pair5345 := by decide +kernel

theorem ready5345 : Ready 5345 pair5345 := jump_ok ready5281 check5345

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5409 : ℕ × ℕ := eval% (jump 5345 64 pair5345).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5409 : jump 5345 64 pair5345 = some pair5409 := by decide +kernel

theorem ready5409 : Ready 5409 pair5409 := jump_ok ready5345 check5409

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5473 : ℕ × ℕ := eval% (jump 5409 64 pair5409).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5473 : jump 5409 64 pair5409 = some pair5473 := by decide +kernel

theorem ready5473 : Ready 5473 pair5473 := jump_ok ready5409 check5473

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5537 : ℕ × ℕ := eval% (jump 5473 64 pair5473).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5537 : jump 5473 64 pair5473 = some pair5537 := by decide +kernel

theorem ready5537 : Ready 5537 pair5537 := jump_ok ready5473 check5537

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5601 : ℕ × ℕ := eval% (jump 5537 64 pair5537).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5601 : jump 5537 64 pair5537 = some pair5601 := by decide +kernel

theorem ready5601 : Ready 5601 pair5601 := jump_ok ready5537 check5601

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def pair5625 : ℕ × ℕ := eval% (jump 5601 24 pair5601).getD (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem check5625 : jump 5601 24 pair5601 = some pair5625 := by decide +kernel

theorem ready5625 : Ready 5625 pair5625 := jump_ok ready5601 check5625

theorem all_visible {a : ℕ} (lo : 175 ≤ a) (hi : a < 5625) : Visible a :=
  ready5625.2.2.2 a lo hi

end

/-! ## Sites and colors -/
section
open scoped Classical

abbrev Pt := ℕ × ℕ

def InBox (N : ℕ) (p : Pt) := p.1 ≤ N ∧ p.2 ≤ N
def rev (N : ℕ) (p : Pt) : Pt := (N-p.1,N-p.2)

def col (p q : Pt) : ℕ :=
  Nat.dist p.1 q.1 * Nat.dist p.1 q.1 + Nat.dist p.2 q.2 * Nat.dist p.2 q.2

lemma col_symm (p q : Pt) : col p q = col q p := by
  unfold col
  rw [Nat.dist_comm p.1, Nat.dist_comm p.2]

def old (P : Finset Pt) : Finset ℕ := (P ×ˢ P).image fun e => col e.1 e.2

lemma in_old {P : Finset Pt} {c : ℕ} :
    c ∈ old P ↔ ∃ p ∈ P, ∃ q ∈ P, col p q = c := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp h
    exact ⟨p,(mem_product.mp hp).1,q,(mem_product.mp hp).2,rfl⟩
  · rintro ⟨p,hp,q,hq,rfl⟩
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

def Allowed (N : ℕ) (P : Finset Pt) (s : Pt) : Prop :=
  InBox N s ∧ 2*s.1 ≠ N ∧ 2*s.2 ≠ N ∧ (s.1,N-s.2) ∉ P

/-- A counterexample to the one-swap claim would give such a point set.
Occupied sites need no exclusion, since all their colors are old. -/
structure Stuck (N : ℕ) (P : Finset Pt) : Prop where
  bound : ∀ p ∈ P, InBox N p
  row : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q
  column : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q
  symmetry : ∀ p ∈ P, rev N p ∈ P
  rows : ∀ i ≤ N, ∃ p ∈ P, p.1 = i
  cols : ∀ i ≤ N, ∃ p ∈ P, p.2 = i
  cap : ∀ s, Allowed N P s → ∀ T : Finset Pt, T ⊆ P →
    (∀ p ∈ T, p.1 ≠ s.1 ∧ p.2 ≠ s.2) → (T.image (col s) \ old P).card ≤ 3

variable {N : ℕ} {P : Finset Pt}

lemma reverse_dist {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    Nat.dist (N-a) (N-b) = Nat.dist a b := by
  unfold Nat.dist
  omega

lemma reverse_col {p q : Pt} (hp : InBox N p) (hq : InBox N q) :
    col (rev N p) (rev N q) = col p q := by
  simp only [col,rev, reverse_dist hp.1 hq.1,reverse_dist hp.2 hq.2]

lemma Stuck.no_center (h : Stuck N P) {p : Pt} (hp : p ∈ P) :
    2*p.1 = N ↔ 2*p.2 = N := by
  constructor
  · intro he
    have := congrArg Prod.snd (h.row p hp _ (h.symmetry p hp) (by simp only [rev]; omega))
    simp only [rev] at this
    omega
  · intro he
    have := congrArg Prod.fst (h.column p hp _ (h.symmetry p hp) (by simp only [rev]; omega))
    simp only [rev] at this
    omega

lemma Stuck.single (h : Stuck N P) (i : ℕ) (hi : i ≤ N) :
    ∃ z ≤ N, (i,z) ∈ P := by
  obtain ⟨⟨a,b⟩,hp,e⟩ := h.rows _ hi
  have hb := (h.bound _ hp).2
  change a = i at e
  subst a
  exact ⟨b,hb,hp⟩

lemma Stuck.badCols (h : Stuck N P) {i : ℕ} (hi : 2*i < N) :
    ∃ z ≤ N, ∀ j ≤ N, j ≠ z → 2*j ≠ N → Allowed N P (i,j) := by
  obtain ⟨a,ha,hh⟩ := h.single i (by omega)
  refine ⟨N-a,by omega,?_⟩
  intro j hj hj' hj''
  refine ⟨⟨by dsimp; omega,hj⟩,by dsimp; omega,hj'',?_⟩
  intro he
  have e := congrArg Prod.snd (h.row _ hh _ he rfl)
  dsimp at e
  omega

end

/-! ## Fixed gaps -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

def ax (k : Bool) (p : Pt) := if k then p.1 else p.2

lemma ax_rev (k : Bool) (p : Pt) : ax k (rev N p) = N - ax k p := by
  cases k <;> rfl

lemma ax_le {p : Pt} (hp : InBox N p) (k : Bool) : ax k p ≤ N := by
  cases k
  · exact hp.2
  · exact hp.1

lemma Stuck.axis (h : Stuck N P) (k : Bool) {p q : Pt}
    (hp : p ∈ P) (hq : q ∈ P) (e : ax k p = ax k q) : p = q := by
  cases k
  · exact h.column _ hp _ hq e
  · exact h.row _ hp _ hq e

noncomputable def pick (P : Finset Pt) (k : Bool) (i : ℕ) : Pt :=
  if e : ∃ p ∈ P, ax k p = i then e.choose else (0,0)

lemma Stuck.pick_eq (h : Stuck N P) (k : Bool) {p : Pt} (hp : p ∈ P) :
    pick P k (ax k p) = p := by
  have e : ∃ q ∈ P, ax k q = ax k p := ⟨p,hp,rfl⟩
  rw [pick,dif_pos e]
  exact h.axis k e.choose_spec.1 hp e.choose_spec.2

lemma Stuck.pick_spec (h : Stuck N P) (k : Bool) {i : ℕ} (hi : i ≤ N) :
    pick P k i ∈ P ∧ ax k (pick P k i) = i := by
  have ex : ∃ p ∈ P, ax k p = i := by
    cases k
    · exact h.cols i hi
    · exact h.rows i hi
  obtain ⟨p,hp,rfl⟩ := ex
  rw [h.pick_eq k hp]
  exact ⟨hp,rfl⟩

/-- Half-turn identifies shifts i and N-a-i of a fixed gap. -/
noncomputable def axisStock (N : ℕ) (P : Finset Pt) (a : ℕ) (k : Bool) :=
  (range ((N-a)/2+1)).image fun i => col (pick P k i) (pick P k (i+a))

lemma Stuck.by_gap (h : Stuck N P) {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    {a : ℕ} (k : Bool) (e : Nat.dist (ax k p) (ax k q) = a) :
    col p q ∈ axisStock N P a k := by
  have small (x y : Pt) (hx : x ∈ P) (hy : y ∈ P)
      (eq : ax k x+a = ax k y) (lo : 2*ax k x + a ≤ N) :
      col x y ∈ axisStock N P a k := by
    refine mem_image.mpr ⟨ax k x,mem_range.mpr (by omega),?_⟩
    rw [eq,h.pick_eq k hx,h.pick_eq k hy]
  have ordered (x y : Pt) (hx : x ∈ P) (hy : y ∈ P) (eq : ax k x+a = ax k y) :
      col x y ∈ axisStock N P a k := by
    by_cases lo : 2*ax k x + a ≤ N
    · exact small x y hx hy eq lo
    have hx' := ax_le (h.bound _ hx) k
    have hy' := ax_le (h.bound _ hy) k
    rw [col_symm,← reverse_col (h.bound _ hy) (h.bound _ hx)]
    apply small _ _ (h.symmetry _ hy) (h.symmetry _ hx)
    · rw [ax_rev,ax_rev]
      omega
    · rw [ax_rev]
      omega
  unfold Nat.dist at e
  rcases le_total (ax k p) (ax k q) with hle|hle
  · exact ordered p q hp hq (by omega)
  · rw [col_symm]
    exact ordered q p hq hp (by omega)

noncomputable def stock (N : ℕ) (P : Finset Pt) (a : ℕ) :=
  axisStock N P a true ∪ axisStock N P a false

lemma Stuck.stock_mem (h : Stuck N P) {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    {a : ℕ} (e : Nat.dist p.1 q.1 = a ∨ Nat.dist p.2 q.2 = a) :
    col p q ∈ stock N P a := by
  rcases e with e|e
  · exact mem_union.mpr (Or.inl (h.by_gap hp hq true e))
  · exact mem_union.mpr (Or.inr (h.by_gap hp hq false e))

lemma stock_le (N : ℕ) (P : Finset Pt) (a : ℕ) :
    (stock N P a).card ≤ N-a+2 := by
  have cap (k) : (axisStock N P a k).card ≤ (N-a)/2+1 :=
    card_image_le.trans_eq (card_range _)
  exact (card_union_le _ _).trans ((Nat.add_le_add (cap true) (cap false)).trans (by omega))

end

/-! ## Incidences with old colors -/
section
open scoped Classical

variable {N : ℕ} {P : Finset Pt}

/-- Large old colors are paid for by one row gap or one column gap. -/
noncomputable def pool (N : ℕ) (P : Finset Pt) :=
  (range 26).biUnion fun d => stock N P (N-d)

lemma pool_card (N : ℕ) (P : Finset Pt) : (pool N P).card ≤ 377 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ d ∈ range 26, (d+2) := by
      apply sum_le_sum
      intro d _
      exact (stock_le _ _ _).trans (by omega)
    _ = 377 := by rw [sum_add_distrib,sum_range_id,sum_const,card_range]; decide

lemma dist_bounded {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) : Nat.dist a b ≤ N := by
  unfold Nat.dist
  omega

lemma dist_positive {a b : ℕ} (h : a ≠ b) : 0 < Nat.dist a b := by
  unfold Nat.dist
  omega

lemma Stuck.pay (h : Stuck N P) {a b : ℕ} (lo : N ≤ a+25)
    (m : Mark a b) (hold : a*a+b*b ∈ old P) : a*a+b*b ∈ pool N P := by
  obtain ⟨p,hp,q,hq,eq⟩ := in_old.mp hold
  have ne : p ≠ q := by
    rintro rfl
    have : 0 < b*b := Nat.mul_pos m.1 m.1
    simp [col, Nat.dist] at eq
    omega
  have pos := dist_positive (show p.1 ≠ q.1 from fun e => ne (h.row _ hp _ hq e))
  have pos' := dist_positive (show p.2 ≠ q.2 from fun e => ne (h.column _ hp _ hq e))
  rw [← eq]
  rcases m.2.2 _ _ pos pos' eq.symm with big|big
  · have hmax := dist_bounded (h.bound _ hp).1 (h.bound _ hq).1
    refine mem_biUnion.mpr ⟨N-Nat.dist p.1 q.1,mem_range.mpr (by omega),?_⟩
    exact h.stock_mem hp hq (Or.inl (by omega))
  · have hmax := dist_bounded (h.bound _ hp).2 (h.bound _ hq).2
    refine mem_biUnion.mpr ⟨N-Nat.dist p.2 q.2,mem_range.mpr (by omega),?_⟩
    exact h.stock_mem hp hq (Or.inr (by omega))

lemma Mark.unique {a b c d : ℕ} (u : Mark a b) (v : Mark c d)
    (eq : a*a+b*b = c*c+d*d) : a = c ∧ b = d := by
  have ac := u.2.2 c d (v.1.trans_le v.2.1) v.1 eq
  have ca := v.2.2 a b (u.1.trans_le u.2.1) u.1 eq.symm
  have h : a = c := by
    have ha := u.2.1
    have hc := v.2.1
    omega
  subst c
  have he := Nat.add_left_cancel eq
  exact ⟨rfl,le_antisymm (Nat.mul_self_le_mul_self_iff.mp he.le)
    (Nat.mul_self_le_mul_self_iff.mp he.ge)⟩

noncomputable def target (N : ℕ) (P : Finset Pt) (i : ℕ) := pick P true (N-i)
noncomputable def offset (N : ℕ) (P : Finset Pt) (i q : ℕ) :=
  Nat.dist (target N P i).2 q
noncomputable def trial (N : ℕ) (P : Finset Pt) (i q : ℕ) :=
  (N-i)*(N-i)+offset N P i q * offset N P i q
def incidence (N : ℕ) (P : Finset Pt) (i q : ℕ) :=
  Mark (N-i) (offset N P i q)

lemma Stuck.target_mem (h : Stuck N P) (i : ℕ) :
    target N P i ∈ P ∧ (target N P i).1 = N-i := h.pick_spec true (Nat.sub_le N i)

lemma Stuck.trial_eq (h : Stuck N P) (i q : ℕ) :
    col (0,q) (target N P i) = trial N P i q := by
  simp only [col,Nat.dist_zero_left,(h.target_mem i).2,trial,offset,Nat.dist_comm q]

lemma marked_eq {i j q z : ℕ} (hi : i < 26) (hj : j < 26) (hn : 200 ≤ N)
    (u : incidence N P i q) (v : incidence N P j z)
    (he : trial N P i q = trial N P j z) :
    i = j ∧ offset N P i q = offset N P j z := by
  obtain ⟨a,b⟩ := Mark.unique u v he
  exact ⟨by omega,b⟩

lemma Stuck.old_hits (h : Stuck N P) (hn : 200 ≤ N) :
    (((range 26) ×ˢ range (N+1)).filter fun t =>
      incidence N P t.1 t.2 ∧ trial N P t.1 t.2 ∈ old P).card ≤ 754 := by
  let dir := fun i q => decide (q ≤ (target N P i).2)
  have cap : ((pool N P) ×ˢ (univ : Finset Bool)).card ≤ 754 := by
    rw [card_product,card_univ,Fintype.card_bool]
    have := pool_card N P
    omega
  refine (card_le_card_of_injOn (fun t => (trial N P t.1 t.2,dir t.1 t.2)) ?_ ?_).trans cap
  · rintro ⟨i,q⟩ ht
    obtain ⟨ht,hmark,hc⟩ := mem_filter.mp ht
    have hi := mem_range.mp (mem_product.mp ht).1
    exact mem_product.mpr ⟨h.pay (a := N-i) (b := offset N P i q) (by dsimp at hi; omega)
      hmark hc, mem_univ _⟩
  · rintro ⟨i,q⟩ ht ⟨j,z⟩ ht' eq
    obtain ⟨ht,hmark,_⟩ := mem_filter.mp ht
    obtain ⟨ht',hmark',_⟩ := mem_filter.mp ht'
    obtain ⟨eq,e'⟩ := Prod.mk.inj eq
    obtain ⟨rfl,he⟩ := marked_eq (mem_range.mp (mem_product.mp ht).1)
      (mem_range.mp (mem_product.mp ht').1) hn hmark hmark' eq
    dsimp only [dir] at e'
    simp only [decide_eq_decide] at e'
    dsimp only [offset,Nat.dist] at he
    exact Prod.ext rfl (show q=z by omega)

end

/-! ## The finite interval -/
section
open scoped Classical

variable {N : ℕ} {P : Finset Pt}

lemma Stuck.fresh_at (h : Stuck N P) (hn : 200 ≤ N) {q : ℕ}
    (ha : Allowed N P (0,q)) (S : Finset ℕ) (hs : S ⊆ range 26)
    (good : ∀ i ∈ S, incidence N P i q ∧ trial N P i q ∉ old P) :
    S.card ≤ 3 := by
  let T := S.image (target N P)
  have sub : T ⊆ P := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (h.target_mem i).1
  have avoid (p) (hp : p ∈ T) : p.1 ≠ (0,q).1 ∧ p.2 ≠ (0,q).2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hlt := mem_range.mp (hs hi)
    have hh := (h.target_mem i).2
    have ho := (good i hi).1.1
    simp only [offset,Nat.dist] at ho
    dsimp
    omega
  refine (card_le_card_of_injOn (fun i => trial N P i q) ?_ ?_).trans (h.cap _ ha _ sub avoid)
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨target N P i,mem_image_of_mem _ hi,h.trial_eq i q⟩,
      (good i hi).2⟩
  · intro i hi j hj he
    exact (marked_eq (mem_range.mp (hs hi)) (mem_range.mp (hs hj)) hn
      (good i hi).1 (good j hj).1 he).1

lemma relation_sum {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → β → Prop) [∀ i, DecidablePred (f i)] :
    ((s ×ˢ t).filter fun p => f p.1 p.2).card =
      ∑ i ∈ s, (t.filter fun j => f i j).card := by
  rw [card_filter,sum_product]
  simp_rw [card_filter]

lemma relation_sum' {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → β → Prop) [∀ i, DecidablePred (f i)] :
    ((s ×ˢ t).filter fun p => f p.1 p.2).card =
      ∑ j ∈ t, (s.filter fun i => f i j).card := by
  rw [card_filter,sum_product,sum_comm]
  simp_rw [card_filter]

lemma sum_if_le {α : Type} [DecidableEq α] (S : Finset α) (x : α) (c : ℕ) :
    (∑ i ∈ S, if i = x then c else 0) ≤ c := by
  rw [sum_ite_eq']
  split <;> omega

lemma Stuck.new_hits (h : Stuck N P) (hn : 200 ≤ N) :
    (((range 26) ×ˢ range (N+1)).filter fun t =>
      incidence N P t.1 t.2 ∧ trial N P t.1 t.2 ∉ old P).card ≤ 3*(N+1)+52 := by
  obtain ⟨z,hz,hgood⟩ := h.badCols (i := 0) (by omega)
  let f := fun i q => incidence N P i q ∧ trial N P i q ∉ old P
  rw [relation_sum' (range 26) (range (N+1)) f]
  calc
    _ ≤ ∑ q ∈ range (N+1), (3 + (if q = z then 26 else 0) +
             (if q = N/2 then 26 else 0)) := by
        apply sum_le_sum
        intro q hq
        have c : ((range 26).filter fun i => f i q).card ≤ 26 :=
          (card_filter_le _ _).trans_eq (card_range _)
        have hq' := mem_range.mp hq
        by_cases right : q = z
        · rw [if_pos right]
          omega
        by_cases center : q = N/2
        · rw [if_pos center]
          omega
        have legal := hgood q (by omega) right (by omega)
        have small := h.fresh_at hn legal _ (filter_subset (fun i => f i q) (range 26))
          (fun _ h' => (mem_filter.mp h').2)
        omega
    _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul]
        have hz' := sum_if_le (range (N+1)) z 26
        have hm := sum_if_le (range (N+1)) (N/2) 26
        omega

lemma Stuck.count_hits (h : Stuck N P) (hn : 200 ≤ N) :
    (∑ i ∈ range 26, (shown (N-i) N (target N P i).2).card) ≤ 3*(N+1)+806 := by
  let all := ((range 26) ×ˢ range (N+1)).filter fun t => incidence N P t.1 t.2
  have eq : all.card = ∑ i ∈ range 26, (shown (N-i) N (target N P i).2).card :=
    relation_sum (range 26) (range (N+1)) (incidence N P)
  have hsum := card_filter_add_card_filter_not (s := all) (fun t => trial N P t.1 t.2 ∈ old P)
  rw [eq] at hsum
  dsimp only [all] at hsum
  rw [filter_filter,filter_filter] at hsum
  have a := h.old_hits hn
  have b := h.new_hits hn
  omega

theorem finite_case (h : Stuck N P) (hn : 200 ≤ N) (short : N < 5625) : False := by
  have low (i) (hi : i ∈ range 26) :
      6*N+1694 ≤ 52*(shown (N-i) N (target N P i).2).card + 6*i := by
    have hi' := mem_range.mp hi
    have gg := all_visible (a := N-i) (by omega) (by omega) N (target N P i).2
      (Nat.sub_le _ _) (h.bound _ (h.target_mem i).1).2
    omega
  have hs := sum_le_sum low
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,sum_range_id] at hs
  have := h.count_hits hn
  omega

end

/-! ## Permutation interpretation -/
section
open scoped Classical

section Permutations

variable {n N : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def rook (σ : Perm n) (i : Fin n) : Pt := (i.val,(σ i).val)
def points (σ : Perm n) : Finset Pt := univ.image (rook σ)

def colors (π : Perm n) :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((π p.1 : ℤ) - π p.2)^2)

def Legal (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

def Wins (σ : Perm n) : Prop :=
  ∃ x y : Fin n, Legal x y ∧ 4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

lemma on_board (σ : Perm n) (i : Fin n) : rook σ i ∈ points σ :=
  mem_image_of_mem _ (mem_univ i)

lemma cast_square (a b : ℕ) :
    ((Nat.dist a b * Nat.dist a b : ℕ) : ℤ) = ((a : ℤ) - b)^2 := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_mul,Nat.cast_sub h]; ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_mul,Nat.cast_sub h]; ring

lemma cast_col (σ : Perm n) (i j : Fin n) :
    ((col (rook σ i) (rook σ j) : ℕ) : ℤ) =
      ((i : ℤ)-j)^2 + ((σ i : ℤ)-σ j)^2 := by
  simp only [col,rook,Nat.cast_add,cast_square]

lemma in_colors {σ : Perm n} {c : ℤ} :
    c ∈ colors σ ↔ ∃ i j : Fin n, i ≠ j ∧
      ((col (rook σ i) (rook σ j) : ℕ) : ℤ) = c := by
  constructor
  · intro hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    exact ⟨i,j,ne_of_lt (mem_filter.mp hij).2,cast_col σ i j⟩
  · rintro ⟨i,j,hij,rfl⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,(cast_col σ i j).symm⟩
    · rw [col_symm]
      exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩,(cast_col σ j i).symm⟩

lemma safe_swap {σ : Perm n} {x y : Fin n}
    {T : Finset Pt} (ht : T ⊆ points σ)
    (survives : ∀ p ∈ T, p.1 ≠ x.val ∧ p.2 ≠ (σ y).val) :
    (T.image (col (x.val,(σ y).val)) \ old (points σ)).card ≤
      (colors (σ * Equiv.swap x y) \ colors σ).card := by
  apply card_le_card_of_injOn (fun a : ℕ => (a : ℤ))
  · intro c hc
    obtain ⟨a,b⟩ := mem_sdiff.mp hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    obtain ⟨t,_,rfl⟩ := mem_image.mp (ht hp)
    obtain ⟨htx,hty⟩ := survives _ hp
    have tx : t ≠ x := by intro e; subst t; exact htx rfl
    have ty : t ≠ y := by intro e; subst t; exact hty rfl
    refine mem_sdiff.mpr ⟨in_colors.mpr ⟨x,t,Ne.symm tx,?_⟩,?_⟩
    · change (col (x.val,(σ (Equiv.swap x y x)).val)
         (t.val,(σ (Equiv.swap x y t)).val) : ℤ) = _
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne tx ty]
      rfl
    · intro ho
      obtain ⟨i,j,_,e⟩ := in_colors.mp ho
      exact b (in_old.mpr ⟨_,on_board σ i,_,on_board σ j,Int.ofNat_inj.mp e⟩)
  · exact fun _ _ _ _ h => Int.ofNat_inj.mp h

lemma bad_board (σ : Perm (N+1)) (hr : Fin.revPerm * σ * Fin.revPerm = σ)
    (hw : ¬ Wins σ) : Stuck N (points σ) := by
  have commute (i : Fin (N+1)) : σ i.rev = (σ i).rev := by
    have e := DFunLike.congr_fun hr i.rev
    change (σ i.rev.rev).rev = σ i.rev at e
    rw [Fin.rev_rev] at e
    exact e.symm
  have value (i : Fin (N+1)) : i.rev.val = N-i.val := by rw [Fin.val_rev]; omega
  have swapped (i : Fin (N+1)) : (σ i.rev).val = N-(σ i).val := by rw [commute,value]
  constructor
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ (σ i).isLt⟩
  · intro p hp q hq e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact congrArg (rook σ) (Fin.ext e)
  · intro p hp q hq e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact congrArg (rook σ) (σ.injective (Fin.ext e))
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i.rev,mem_univ _,Prod.ext (value i) (swapped i)⟩
  · intro i hi
    exact ⟨_,on_board σ ⟨i,by omega⟩,rfl⟩
  · intro i hi
    let j : Fin (N+1) := ⟨i,by omega⟩
    exact ⟨_,on_board σ (σ.symm j),congrArg Fin.val (σ.apply_symm_apply j)⟩
  · rintro ⟨i,j⟩ ⟨⟨hi,hj⟩,hne,hne',hmiss⟩ T ht survive
    dsimp only at hi hj hne hne' hmiss survive
    let x : Fin (N+1) := ⟨i,by omega⟩
    let y := σ.symm (⟨j,by omega⟩ : Fin (N+1))
    have hx : x.val = i := rfl
    have hy : (σ y).val = j := congrArg Fin.val (σ.apply_symm_apply _)
    by_cases same : x = y
    · have hmem : (i,j) ∈ points σ := by
        have e : rook σ x = (i,j) := Prod.ext hx (by change (σ x).val = j; rw [same,hy])
        exact e ▸ on_board σ x
      have sub : T.image (col (i,j)) ⊆ old (points σ) := by
        intro c hc
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
        exact in_old.mpr ⟨_,hmem,p,ht hp,rfl⟩
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]
      omega
    have sep : y.rev ≠ x := by
      intro e
      apply hmiss
      have e' : rook σ y.rev = (i,N-j) :=
        Prod.ext (congrArg Fin.val e) (by change (σ y.rev).val = _; rw [swapped,hy])
      exact e' ▸ on_board σ y.rev
    have legal : Legal x y := by
      refine ⟨same,?_⟩
      rintro t (rfl|rfl) (e|e)
      · have := value x
        rw [e] at this
        omega
      · exact sep (by rw [← e,Fin.rev_rev])
      · exact sep e
      · have := swapped y
        rw [e] at this
        omega
    have lim : (colors (σ * Equiv.swap x y) \ colors σ).card ≤ 3 :=
      Nat.le_of_not_gt (fun e => hw ⟨x,y,legal,e⟩)
    have a := safe_swap (σ := σ) (x := x) (y := y) ht (by rw [hx,hy];exact survive)
    rw [hx,hy] at a
    exact a.trans lim

end Permutations

end

/-! ## Changing the orientation -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

def mirror (N : ℕ) (p : Pt) : Pt := (p.1,N-p.2)
lemma mirror_twice {p : Pt} (hp : InBox N p) : mirror N (mirror N p) = p := by
  simp only [mirror,Nat.sub_sub_self hp.2]
lemma mirror_inj {p q : Pt} (hp : InBox N p) (hq : InBox N q)
    (e : mirror N p = mirror N q) : p = q := by
  rw [← mirror_twice hp,← mirror_twice hq,e]

lemma mirror_col {p q : Pt} (hp : InBox N p) (hq : InBox N q) :
    col (mirror N p) (mirror N q) = col p q := by
  simp only [mirror,col,reverse_dist hp.2 hq.2]

lemma Stuck.reflect (h : Stuck N P) : Stuck N (P.image (mirror N)) := by
  constructor
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact ⟨(h.bound _ hu).1,Nat.sub_le _ _⟩
  · intro p hp q hq e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact congrArg (mirror N) (h.row _ hu _ hv e)
  · intro p hp q hq e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    have hu' := (h.bound _ hu).2
    have hv' := (h.bound _ hv).2
    change N-u.2 = N-v.2 at e
    exact congrArg (mirror N) (h.column _ hu _ hv (by omega))
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨rev N u,h.symmetry _ hu,rfl⟩
  · intro i hi
    obtain ⟨p,hp,he⟩ := h.rows i hi
    exact ⟨_,mem_image_of_mem _ hp,he⟩
  · intro i hi
    obtain ⟨p,hp,he⟩ := h.cols (N-i) (Nat.sub_le _ _)
    exact ⟨_,mem_image_of_mem _ hp,show N-p.2 = i by omega⟩
  · intro s hs T ht survive
    have ts (p) (hp : p ∈ T) : InBox N p ∧ mirror N p ∈ P := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (ht hp)
      have ubox := h.bound _ hu
      exact ⟨⟨ubox.1,Nat.sub_le _ _⟩,by rwa [mirror_twice ubox]⟩
    have go : Allowed N P (mirror N s) := by
      have hs' := hs.1.2
      have hn := hs.2.2.1
      refine ⟨⟨hs.1.1,Nat.sub_le _ _⟩,hs.2.1,show 2*(N-s.2)≠N by omega,?_⟩
      intro inside
      apply hs.2.2.2
      refine mem_image.mpr ⟨_,inside,?_⟩
      simp only [mirror,Nat.sub_sub_self hs']
    have sub : T.image (mirror N) ⊆ P := by
      intro p hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      exact (ts u hu).2
    have avoid (p) (hp : p ∈ T.image (mirror N)) :
        p.1 ≠ (mirror N s).1 ∧ p.2 ≠ (mirror N s).2 := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      have hb := (ts u hu).1.2
      have ha := hs.1.2
      have ne := (survive _ hu).2
      exact ⟨(survive _ hu).1,show N-u.2 ≠ N-s.2 by omega⟩
    refine (card_le_card ?_).trans (h.cap _ go _ sub avoid)
    intro c hc
    obtain ⟨a,b⟩ := mem_sdiff.mp hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_image_of_mem _ hu,
      mirror_col hs.1 (ts u hu).1⟩,?_⟩
    intro ho
    obtain ⟨p,hp,q,hq,e⟩ := in_old.mp ho
    exact b (in_old.mpr ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,
      (mirror_col (h.bound _ hp) (h.bound _ hq)).trans e⟩)

end

/-! ## Six ranked targets -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

def depth (N x : ℕ) : ℕ := min x (N-x)
def fee (N x : ℕ) : ℕ := x * (2*N-x)
def weight (N : ℕ) (p : Pt) : ℕ :=
  fee N (depth N p.1) + fee N (depth N p.2)
def side (N : ℕ) (p : Pt) : Bool := decide (N < 2*p.2)
def upper (N : ℕ) (P : Finset Pt) := P.filter fun p => N < 2*p.1
def group (N : ℕ) (P : Finset Pt) (R : ℕ) (b : Bool) :=
  (upper N P).filter fun p => side N p = b ∧ weight N p ≤ R
def low (N : ℕ) (P : Finset Pt) (R : ℕ) (b : Bool) :=
  (upper N P).filter fun p => side N p = b ∧ weight N p < R

lemma depth_half (N a : ℕ) : 2*depth N a ≤ N := by unfold depth;omega
lemma depth_flip {a : ℕ} (ha : a ≤ N) : depth N (N-a) = depth N a := by
  unfold depth;omega

lemma weight_rev {p : Pt} (hp : InBox N p) : weight N (rev N p) = weight N p := by
  simp only [weight,rev,depth_flip hp.1,depth_flip hp.2]
lemma weight_mirror {p : Pt} (hp : InBox N p) :
    weight N (mirror N p) = weight N p := by
  simp only [weight,mirror,depth_flip hp.2]

lemma Stuck.flip_side (h : Stuck N P) {p : Pt} (hp : p ∈ upper N P) :
    side N (mirror N p) = !(side N p) := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have ne := h.no_center hp
  have le := (h.bound _ hp).2
  unfold side mirror
  simp only [Bool.eq_not_iff,ne_eq,decide_eq_decide]
  omega

lemma Stuck.flip_set (h : Stuck N P) (b : Bool) (F : ℕ → Prop) [DecidablePred F] :
    ((upper N (P.image (mirror N))).filter fun p => side N p = !b ∧ F (weight N p)) =
    ((upper N P).filter fun p => side N p = b ∧ F (weight N p)).image (mirror N) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hb,hf⟩ := mem_filter.mp hp
    obtain ⟨hp,hi⟩ := mem_filter.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    have he : u ∈ upper N P := mem_filter.mpr ⟨hu,hi⟩
    rw [h.flip_side he] at hb
    rw [weight_mirror (h.bound _ hu)] at hf
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨he,by simpa using hb,hf⟩,rfl⟩
  · intro hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨he,hb,hf⟩ := mem_filter.mp hu
    obtain ⟨hu,hi⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hu,hi⟩,by rw [h.flip_side he,hb],
      by rwa [weight_mirror (h.bound _ hu)]⟩

lemma Stuck.flip_count (h : Stuck N P) (b : Bool) (F : ℕ → Prop) [DecidablePred F] :
    ((upper N (P.image (mirror N))).filter fun p => side N p = !b ∧ F (weight N p)).card =
    ((upper N P).filter fun p => side N p = b ∧ F (weight N p)).card := by
  rw [h.flip_set b F]
  apply card_image_of_injOn
  intro p hp q hq e
  exact mirror_inj (h.bound p (mem_filter.mp (mem_filter.mp hp).1).1)
    (h.bound q (mem_filter.mp (mem_filter.mp hq).1).1) e

lemma fee_bound (N a : ℕ) : 4*fee N (depth N a) ≤ 3*N*N := by
  have d := depth_half N a
  rw [fee,Nat.mul_sub_left_distrib]
  have p : depth N a * depth N a ≤ depth N a * (2*N) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 4*(depth N a*(2*N)) ≤ 3*N*N+4*(depth N a*depth N a) := by
    nlinarith only [Nat.mul_le_mul_right N d,
      sq_nonneg ((N : ℤ)-2*(depth N a : ℤ))]
  omega

lemma Stuck.start (h : Stuck N P) (hn : 5625 ≤ N) :
    ∃ R, 4*R ≤ 3*N*N + 80*N ∧ ∃ b, 6 ≤ (group N P R b).card := by
  let U := 3*N*N/4+20*N
  refine ⟨U,by unfold U; omega,?_⟩
  let T := group N P U true ∪ group N P U false
  have lb : (range 11).card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => pick P true (N-i))
    · intro i hi
      have hi' := mem_range.mp hi
      let p := pick P true (N-i)
      obtain ⟨hp,hx⟩ := h.pick_spec true (Nat.sub_le N i)
      change p.1 = N-i at hx
      have hup : p ∈ upper N P := mem_filter.mpr ⟨hp,by omega⟩
      have hx' : depth N p.1 ≤ 10 := by unfold depth;omega
      have f : fee N (depth N p.1) ≤ 20*N := by
        apply (Nat.mul_le_mul hx' (Nat.sub_le (2*N) (depth N p.1))).trans
        omega
      have he : weight N p ≤ U := by
        have := fee_bound N p.2
        unfold U weight
        omega
      have hv : p ∈ group N P U (side N p) := mem_filter.mpr ⟨hup,rfl,he⟩
      cases eq : side N p <;> rw [eq] at hv
      · exact mem_union.mpr (Or.inr hv)
      · exact mem_union.mpr (Or.inl hv)
    · intro i hi j hj e
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have a := (h.pick_spec true (Nat.sub_le N i)).2
      have b := (h.pick_spec true (Nat.sub_le N j)).2
      dsimp only at e
      rw [e] at a
      omega
  rw [card_range] at lb
  have total := lb.trans (card_union_le _ _)
  by_cases ht : 6 ≤ (group N P U true).card
  · exact ⟨true,ht⟩
  · exact ⟨false,by omega⟩

structure Ranked (N : ℕ) (P : Finset Pt) (R : ℕ) (T : Finset Pt) : Prop where
  h : Stuck N P
  bound : 4*R ≤ 3*N*N+80*N
  few : ∀ b, (low N P R b).card ≤ 5
  sub : T ⊆ group N P R true
  count : T.card = 6

lemma Stuck.select_six (h : Stuck N P) (hn : 5625 ≤ N) :
    ∃ Q R T, Ranked N Q R T := by
  classical
  obtain ⟨U,hU,hex⟩ := h.start hn
  have ex : ∃ R, ∃ b, 6 ≤ (group N P R b).card := ⟨U,hex⟩
  let R := Nat.find ex
  have bound : 4*R ≤ 3*N*N+80*N := by
    have hr : R ≤ U := Nat.find_min' ex hex
    omega
  have few (b : Bool) : (low N P R b).card ≤ 5 := by
    by_contra! many
    have e : 0 < R := by
      obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (low N P R b).card)
      exact Nat.zero_lt_of_lt (mem_filter.mp hp).2.2
    have sub : low N P R b ⊆ group N P (R-1) b := by
      intro p hp
      obtain ⟨hp,hb,hw⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,hb,by omega⟩
    have le : R ≤ R-1 := Nat.find_min' ex ⟨b,many.trans_le (card_le_card sub)⟩
    omega
  obtain ⟨b,hb⟩ := Nat.find_spec ex
  change 6 ≤ (group N P R b).card at hb
  cases b
  · have flip : (group N (P.image (mirror N)) R true).card =
        (group N P R false).card := h.flip_count false (fun x => x ≤ R)
    obtain ⟨T,hT,c⟩ := exists_subset_card_eq (hb.trans_eq flip.symm)
    refine ⟨_,R,T,h.reflect,bound,?_,hT,c⟩
    intro b
    have e := h.flip_count (!b) (fun x => x < R)
    rw [Bool.not_not] at e
    exact e.le.trans (few (!b))
  · obtain ⟨T,hT,c⟩ := exists_subset_card_eq hb
    exact ⟨_,R,T,h,bound,few,hT,c⟩

variable {T : Finset Pt} {R : ℕ}
lemma Ranked.inP (r : Ranked N P R T) : T ⊆ P := by
  intro p hp
  exact (mem_filter.mp (mem_filter.mp (r.sub hp)).1).1

lemma Ranked.corner (r : Ranked N P R T) {p} (hp : p ∈ T) :
    N < 2*p.1 ∧ N < 2*p.2 ∧ weight N p ≤ R := by
  obtain ⟨ht,hs,hw⟩ := mem_filter.mp (r.sub hp)
  exact ⟨(mem_filter.mp ht).2,of_decide_eq_true hs,hw⟩

end

/-! ## Equal values -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

/-- One representative per color, and every repetition can be charged to
a pair with equal value and strictly increasing first coordinate. -/
def ties (S : Finset Pt) (f : Pt → ℕ) :=
  (S ×ˢ S).filter fun t => t.1.1 < t.2.1 ∧ f t.1 = f t.2

lemma charge_pairs (S : Finset Pt) (f : Pt → ℕ)
    (inj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → f p = f q → p = q) :
    S.card ≤ (S.image f).card + (ties S f).card := by
  classical
  let rep := S.filter fun p => ∀ q ∈ S, f p = f q → p.1 ≤ q.1
  have small : rep.card ≤ (S.image f).card := by
    apply card_le_card_of_injOn f
    · exact fun p hp => mem_image_of_mem f (mem_filter.mp hp).1
    · intro p hp q hq e
      obtain ⟨hp,mp⟩ := mem_filter.mp hp
      obtain ⟨hq,mq⟩ := mem_filter.mp hq
      exact inj p hp q hq (le_antisymm (mp _ hq e) (mq _ hp e.symm)) e
  have sub : S ⊆ rep ∪ (ties S f).image Prod.snd := by
    intro p hp
    by_cases m : ∀ q ∈ S, f p = f q → p.1 ≤ q.1
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp,m⟩))
    push Not at m
    obtain ⟨q,hq,e,l⟩ := m
    exact mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,l,e.symm⟩,rfl⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add small card_image_le))

lemma tie_stock (T : Finset Pt) (ht : T.card = 6) :
    ((T ×ˢ T).filter fun t => t.1.1 < t.2.1).card ≤ 15 := by
  let s := (T ×ˢ T).filter fun t => t.1.1 < t.2.1
  let u := s.image Prod.swap
  let d := T.image fun p => (p,p)
  have hu : u.card = s.card := card_image_of_injective _ Prod.swap_injective
  have hd : d.card = T.card :=
    card_image_of_injective _ (by intro x y he;exact congrArg Prod.fst he)
  have hsu : Disjoint s u := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q,hs',rfl⟩ := mem_image.mp hq
    exact Nat.lt_asymm (mem_filter.mp hs').2 (mem_filter.mp hp).2
  have hdu : Disjoint (s ∪ u) d := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hq
    rcases mem_union.mp hp with hp|hp
    · exact lt_irrefl q.1 (mem_filter.mp hp).2
    · obtain ⟨⟨a,b⟩,hb,e⟩ := mem_image.mp hp
      change (b,a) = (q,q) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact lt_irrefl _ (mem_filter.mp hb).2
  have sub : s ∪ u ∪ d ⊆ T ×ˢ T := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact (mem_filter.mp hp).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        exact mem_product.mpr (mem_product.mp (mem_filter.mp hq).1).symm
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨hq,hq⟩
  have lim := card_le_card sub
  rw [card_union_of_disjoint hdu,card_union_of_disjoint hsu,hu,hd,card_product,ht] at lim
  change s.card ≤ 15
  omega

lemma cast_pt (s p : Pt) : (col s p : ℤ) =
    ((s.1:ℤ)-p.1)^2 + ((s.2:ℤ)-p.2)^2 := by
  simp only [col,Nat.cast_add,cast_square]

lemma bisector {s t a b : Pt} (hr : s.1 = t.1) (ne : a.2 ≠ b.2)
    (e : col s a = col s b) (e' : col t a = col t b) : s = t := by
  have u := congrArg (fun i : ℕ => (i : ℤ)) e
  have v := congrArg (fun i : ℕ => (i : ℤ)) e'
  simp only [cast_pt,hr] at u v
  have he : ((s.2 : ℤ)-t.2)*((a.2:ℤ)-b.2) = 0 := by
    nlinarith only [u,v]
  rcases mul_eq_zero.mp he with he|he
  · exact Prod.ext hr (by omega)
  · omega

lemma tie_total {S T : Finset Pt} {w : ℕ} (h : Stuck N P) (ts : T ⊆ P)
    (ht : T.card = 6) (hw : ∀ s ∈ S, s.1 < w) :
    (∑ s ∈ S, (ties T (col s)).card) ≤ 15*w := by
  let D := (T ×ˢ T).filter fun t => t.1.1 < t.2.1
  let f := fun (s : Pt) (t : Pt × Pt) => col s t.1 = col s t.2
  have count (s) : ties T (col s) = D.filter (f s) := by
    unfold ties D f
    rw [filter_filter]
  simp_rw [count]
  rw [← relation_sum S D f,relation_sum' S D f]
  calc
    _ ≤ ∑ _t ∈ D, w := by
      apply sum_le_sum
      intro t ht'
      obtain ⟨hm,hl⟩ := mem_filter.mp ht'
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      have ne : t.1.2 ≠ t.2.2 := by
        intro e
        exact hl.ne (congrArg Prod.fst (h.column _ (ts ha) _ (ts hb) e))
      refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans_eq (card_range w)
      · exact fun s hs => mem_range.mpr (hw _ (mem_filter.mp hs).1)
      · intro s hs u hu eq
        exact bisector eq ne (mem_filter.mp hs).2 (mem_filter.mp hu).2
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (tie_stock T ht)

end

/-! ## Counting all sites -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {T : Finset Pt} {R w L : ℕ}

noncomputable def cells (N : ℕ) (P : Finset Pt) (w L : ℕ) :=
  ((range w) ×ˢ range L).filter fun s => s.1+s.2 < L ∧ Allowed N P s

lemma cells_iff {p : Pt} :
    p ∈ cells N P w L ↔ p.1 < w ∧ p.1+p.2 < L ∧ Allowed N P p := by
  simp only [cells,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by have := h.2.1; omega⟩,h.2⟩⟩

lemma Stuck.cells_bound (h : Stuck N P) (half : 2*L ≤ N) (w : ℕ) :
    w*L ≤ (cells N P w L).card + w*(w-1)/2 + w := by
  let f := fun i j => i+j < L ∧ Allowed N P (i,j)
  have eq : (cells N P w L).card =
      ∑ i ∈ range w, ((range L).filter (fun j => f i j)).card :=
    relation_sum (range w) (range L) f
  have line (i : ℕ) : L ≤ ((range L).filter (fun j => f i j)).card + i + 1 := by
    by_cases hi : L ≤ i
    · omega
    obtain ⟨z,hz,ha⟩ := h.badCols (i := i) (by omega)
    have sub : range (L-i) ⊆ ((range L).filter (fun j => f i j)) ∪ {z} := by
      intro j hj
      have hj' := mem_range.mp hj
      by_cases he : j=z
      · exact mem_union.mpr (Or.inr (mem_singleton.mpr he))
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),
        by dsimp only [f]; exact ⟨by omega,ha j (by omega) he (by omega)⟩⟩))
    have lim := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range,card_singleton] at lim
    omega
  have total := sum_le_sum (s := range w) (fun i _ => line i)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_range_id,
    sum_const,card_range,smul_eq_mul,mul_one,← eq] at total
  exact total

def misses (P S : Finset Pt) (p : Pt) :=
  S.filter fun s => col s p ∈ old P

lemma Ranked.total (r : Ranked N P R T) {S : Finset Pt}
    (allowed : ∀ s ∈ S, Allowed N P s)
    (hw : ∀ s ∈ S, s.1 < w)
    (survive : ∀ s ∈ S, ∀ p ∈ T, p.1 ≠ s.1 ∧ p.2 ≠ s.2) :
    3*S.card ≤ (∑ p ∈ T, (misses P S p).card) + 15*w := by
  let g := fun s => T.filter (fun p => col s p ∈ old P)
  have single (s) (hs : s ∈ S) :
      3 ≤ (g s).card + (ties T (col s)).card := by
    have hinj : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → col s p = col s q → p = q :=
      fun p hp q hq e _ => r.h.row p (r.inP hp) q (r.inP hq) e
    have hc := charge_pairs T (col s) hinj
    rw [r.count] at hc
    have inc : (T.image (col s)) ∩ old P ⊆ (g s).image (col s) := by
      intro c h
      obtain ⟨hc,hold⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,hold⟩)
    have hlim := (card_le_card inc).trans card_image_le
    have he := card_sdiff_add_card_inter (T.image (col s)) (old P)
    have hs' := r.h.cap s (allowed s hs) T r.inP (survive s hs)
    omega
  have he : ∑ s ∈ S, (g s).card = ∑ p ∈ T, (misses P S p).card := by
    unfold g misses
    simp_rw [card_filter]
    rw [sum_comm]
  have total := sum_le_sum single
  rw [sum_const,smul_eq_mul,mul_comm _ 3,sum_add_distrib,he] at total
  exact total.trans (Nat.add_le_add_left (tie_total r.h r.inP r.count hw) _)

lemma Ranked.budget (r : Ranked N P R T) (half : 2*L ≤ N) (w : ℕ) :
    3*(cells N P w L).card ≤
      (∑ p ∈ T, (misses P (cells N P w L) p).card) + 15*w := by
  apply r.total (fun _ hs => (cells_iff.mp hs).2.2) (fun _ hs => (cells_iff.mp hs).1)
  intro s hs p hp
  have := (cells_iff.mp hs).2.1
  have hh := r.corner hp
  omega

lemma Ranked.budget_uniform (r : Ranked N P R T) (half : 2*L ≤ N) {C : ℕ}
    (cap : ∀ p ∈ T, (misses P (cells N P w L) p).card ≤ C) :
    w*L ≤ 2*C + 6*w + w*(w-1)/2 := by
  have sum := sum_le_sum cap
  rw [sum_const,smul_eq_mul,r.count] at sum
  have := r.budget half w
  have := r.h.cells_bound half w
  omega

end

/-! ## Lines of repeated colors -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {w L : ℕ} {p : Pt}

lemma col_of_le {s : Pt} (x : s.1 ≤ p.1) (y : s.2 ≤ p.2) :
    col s p = (p.1-s.1)^2 + (p.2-s.2)^2 := by
  simp only [col,Nat.dist_eq_sub_of_le x,Nat.dist_eq_sub_of_le y,pow_two]

lemma equal_column {a b : Pt} (ax : a.1 ≤ p.1) (ay : a.2 ≤ p.2)
    (bx : b.1 ≤ p.1) (by' : b.2 ≤ p.2) (same : a.1 = b.1) (eq : col a p = col b p) : a = b := by
  rw [col_of_le ax ay,col_of_le bx by',same] at eq
  have := Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_left_cancel eq)
  exact Prod.ext same (by omega)

lemma fall {a b : Pt} (ax : a.1 ≤ p.1) (ay : a.2 ≤ p.2)
    (bx : b.1 ≤ p.1) (by' : b.2 ≤ p.2) (sm : a.1 < b.1) (eq : col a p = col b p) :
    b.2 < a.2 := by
  rw [col_of_le ax ay,col_of_le bx by'] at eq
  by_contra! le
  have l := Nat.pow_lt_pow_left (by omega : p.1-b.1 < p.1-a.1) (by decide : 2 ≠ 0)
  have r := Nat.pow_le_pow_left (by omega : p.2-b.2 ≤ p.2-a.2) 2
  omega

def delta (x : Pt × Pt) : Pt := (x.2.1-x.1.1,x.1.2-x.2.2)

/-- All pairs with the same coordinate differences lie on a line. -/
structure Line (p : Pt) (w L e d : ℕ) (x : Pt × Pt) : Prop where
  gx : 0 < e
  gy : 0 < d
  left : x.1.1+e = x.2.1
  down : x.2.2+d = x.1.2
  width : x.2.1 < w
  height : x.1.2 < L
  balance : e*(2*p.1) + d*(x.1.2+x.2.2) = d*(2*p.2) + e*(x.1.1+x.2.1)

lemma get_line {x : Pt × Pt} (px : L ≤ p.1) (py : L ≤ p.2)
    (h : x ∈ ties (cells N P w L) (fun s => col s p)) :
    Line p w L (delta x).1 (delta x).2 x := by
  obtain ⟨h,sm,eq⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨_,u,_⟩ := cells_iff.mp hx
  obtain ⟨v,z,_⟩ := cells_iff.mp hy
  have lt := fall (p := p) (by omega) (by omega) (by omega) (by omega) sm eq
  refine ⟨by simp only [delta]; omega,by simp only [delta]; omega,
    by simp only [delta]; omega,by simp only [delta]; omega,v,by omega,?_⟩
  have e := congrArg (fun i : ℕ => (i : ℤ)) eq
  simp only [cast_pt] at e
  simp only [delta]
  zify [sm.le,lt.le]
  linarith only [e]

variable {e d : ℕ} {x y : Pt × Pt}
lemma Line.parity (z : Line p w L e d x) : e % 2 = d % 2 := by
  have a := z.balance
  rw [← z.left,← z.down] at a
  have hi := congrArg (fun i : ℕ => i % 2) a
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] at hi
  have even (t : ℕ) : (t%2+t%2)%2 = 0 := by omega
  have he : e%2 = 0 ∨ e%2 = 1 := by omega
  have hd : d%2 = 0 ∨ d%2 = 1 := by omega
  have hp : x.1.1%2 = 0 ∨ x.1.1%2 = 1 := by omega
  have hq : x.2.2%2 = 0 ∨ x.2.2%2 = 1 := by omega
  rcases he with he|he <;> rcases hd with hd|hd <;> first |omega|
    rcases hp with hp|hp <;> rcases hq with hq|hq <;> simp [he,hd,hp,hq] at hi

lemma Line.slope (z : Line p w L e d x) :
    e*p.1 < d*p.2+e*w ∧ d*p.2 < e*p.1+d*L := by
  have a := z.left
  have b := z.down
  have hh := z.width
  have ht := z.height
  have u := Nat.mul_lt_mul_of_pos_left (show x.1.1+x.2.1 < 2*w by omega) z.gx
  have v := Nat.mul_lt_mul_of_pos_left (show x.1.2+x.2.2 < 2*L by omega) z.gy
  constructor <;> nlinarith only [u,v,z.balance,Nat.zero_le (d*(x.1.2+x.2.2)),
    Nat.zero_le (e*(x.1.1+x.2.1))]

lemma Line.diff (u : Line p w L e d x) (v : Line p w L e d y) :
    e*x.1.1 + d*y.1.2 = e*y.1.1 + d*x.1.2 := by
  have hu := u.balance
  have hv := v.balance
  rw [← u.left,← u.down] at hu
  rw [← v.left,← v.down] at hv
  rw [← u.down,← v.down]
  linarith only [hu,hv]

end

/-! ## Spacing on each line -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {p : Pt} {w L e d : ℕ} {x y : Pt × Pt}

def bin (e d : ℕ) (x : Pt × Pt) := x.1.1 * e.gcd d / d

lemma Line.bin_strict (u : Line p w L e d x) (v : Line p w L e d y)
    (lt : x.1.1 < y.1.1) : bin e d x < bin e d y := by
  have z := u.diff v
  have eq : (y.1.1-x.1.1)*e = d*y.1.2 - d*x.1.2 := by
    rw [Nat.sub_mul, mul_comm _ e, mul_comm _ e]
    omega
  have dv : d ∣ (y.1.1-x.1.1)*e.gcd d := by
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [eq]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  have gap := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt lt) (Nat.gcd_pos_of_pos_left d u.gx)) dv
  rw [Nat.sub_mul] at gap
  have t := Nat.div_mul_le_self (x.1.1 * e.gcd d) d
  apply (Nat.le_div_iff_mul_le u.gy).mpr
  rw [Nat.succ_mul,bin]
  have := u.gy
  omega

lemma Line.bin_inj (u : Line p w L e d x) (v : Line p w L e d y)
    (same : bin e d x = bin e d y) : x = y := by
  have z : x.1.1 = y.1.1 := by
    rcases lt_trichotomy x.1.1 y.1.1 with lt | eq | gt
    · exact ((u.bin_strict v lt).ne same).elim
    · exact eq
    · exact ((v.bin_strict u gt).ne same.symm).elim
  have h := u.diff v
  rw [z] at h
  have j := Nat.eq_of_mul_eq_mul_left u.gy (Nat.add_left_cancel h)
  have a := u.left
  have b := v.left
  have c := u.down
  have g := v.down
  exact Prod.ext (Prod.ext z j.symm) (Prod.ext (by omega) (by omega))

def quota (w e d : ℕ) := (w-1-e)*e.gcd d/d+1

lemma line_card (U : Finset (Pt × Pt)) (h : ∀ x ∈ U, Line p w L e d x) :
    #U ≤ quota w e d := by
  rw [← card_range (quota w e d)]
  refine card_le_card_of_injOn (bin e d) ?_ ?_
  · intro x hx
    have a := (h x hx).left
    have b := (h x hx).width
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right _
      (show x.1.1 ≤ w-1-e by omega))))
  · intro x hx y hy eq
    exact (h x hx).bin_inj (h y hy) eq

end

/-! ## Corner defects -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R u v a b : ℕ} {p q s : Pt} {T : Finset Pt}

def levy (N u : ℕ) := 2*u*(N-u)
def tax (N : ℕ) (p : Pt) := levy N (depth N p.1) + levy N (depth N p.2)

lemma fee_id (hu : u ≤ N) : fee N u + u*u = 2*N*u := by
  unfold fee
  rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : u ≤ 2*N),mul_comm]

lemma levy_id (hu : u ≤ N) : levy N u + 2*u*u = 2*N*u := by
  unfold levy
  rw [← Nat.mul_add, Nat.sub_add_cancel hu]
  ring

lemma fee_sum (hu : u + v ≤ N) : fee N (u+v) ≤ fee N u + fee N v := by
  nlinarith only [fee_id hu,fee_id (show u ≤ N by omega),fee_id (show v ≤ N by omega),
    Nat.zero_le (u*v)]

lemma fee_mono (hu : u ≤ v) (hv : v ≤ N) : fee N u ≤ fee N v := by
  unfold fee
  zify [show u ≤ 2*N by omega,show v ≤ 2*N by omega] at *
  nlinarith only [show 0 ≤ ((v:ℤ)-u)*(2*(N:ℤ)-u-v) by exact mul_nonneg (by omega) (by omega)]

lemma gap_depth (ha : a ≤ N) (hb : b ≤ N) :
    Nat.dist a b + depth N a + depth N b ≤ N := by
  unfold Nat.dist depth
  omega

lemma gap_levy (ha : a ≤ N) (hb : b ≤ N) :
    Nat.dist a b * Nat.dist a b + levy N (depth N a) + levy N (depth N b) ≤ N*N := by
  have bound := gap_depth ha hb
  generalize Nat.dist a b = c, depth N a = x, depth N b = y at *
  have hs : 2*x*y ≤ x*x + y*y := by
    zify
    nlinarith only [sq_nonneg ((x:ℤ)-(y:ℤ))]
  have h₃ : c*c ≤ (N-(x+y))*(N-(x+y)) := Nat.mul_le_mul (by omega) (by omega)
  have e : (N-(x+y))+(x+y) = N := by omega
  have f := congrArg (fun z : ℕ => z*z) e
  have g := congrArg (fun z : ℕ => z*(x+y)) e
  nlinarith only [hs,h₃,f,g,levy_id (show x ≤ N by omega),levy_id (show y ≤ N by omega)]

lemma gap_fee (ha : a ≤ N) (hb : b ≤ N) :
    Nat.dist a b * Nat.dist a b + fee N (depth N a) ≤ N*N := by
  have bound := gap_depth ha hb
  have h : Nat.dist a b ≤ N-depth N a := by omega
  have e : N-depth N a + depth N a = N := by omega
  have f := congrArg (fun z : ℕ => z*z) e
  have g := congrArg (fun z : ℕ => z*depth N a) e
  nlinarith only [f,g,Nat.mul_le_mul h h,fee_id (show depth N a ≤ N by omega)]

lemma col_tax (hp : InBox N p) (hq : InBox N q) :
    col p q + tax N p + tax N q ≤ 2*N*N := by
  unfold col tax
  linarith only [gap_levy hp.1 hq.1,gap_levy hp.2 hq.2]

lemma col_weight (hp : InBox N p) (hq : InBox N q) :
    col p q + weight N p ≤ 2*N*N := by
  unfold col weight
  linarith only [gap_fee hp.1 hq.1,gap_fee hp.2 hq.2]

lemma target_lower (ha : a ≤ N) (hi : N < 2*a) (lo : b ≤ a) :
    N*N ≤ (a-b)^2 + fee N (depth N a) + 2*N*b := by
  rw [show depth N a = N-a by unfold depth; omega]
  unfold fee
  zify [lo,ha,show N-a ≤ 2*N by omega]
  nlinarith only [sq_nonneg (b:ℤ),show (0:ℤ) ≤ ((N:ℤ)-a)*b by exact mul_nonneg (by omega) (by omega)]

lemma Ranked.target (z : Ranked N P R T) (hp : p ∈ T) (hx : s.1 ≤ p.1) (hy : s.2 ≤ p.2) :
    2*N*N ≤ col s p + R + 2*N*(s.1+s.2) := by
  obtain ⟨a,b,f⟩ := z.corner hp
  obtain ⟨u,v⟩ := z.h.bound p (z.inP hp)
  rw [col_of_le hx hy]
  unfold weight at f
  linarith only [target_lower u a hx,target_lower v b hy,f]

end

/-! ## Three ranges of depth -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R u v a m t : ℕ} {p : Pt} {T : Finset Pt}

/-- Integer constants for the three ranges of small relative depth.
a and m are in thousandths, with R/(2N) ≤ t*N/1000. -/
structure Zone (a m t : ℕ) : Prop where
  cut : 2000*t+a*a < 2000*a
  unit : 2000*m+3000*a ≤ 2000000+m*a
  high : (1000+m)*t+2*a*a ≤ 2000*a
  mm : m ≤ 1000
  km : 2100*1000 ≥ 1000*(1000+m)+2205*t
  tt : t ≤ 170

lemma zone₁ : Zone 45 950 40 := by constructor <;> decide
lemma zone₂ : Zone 100 880 80 := by constructor <;> decide
lemma zone₃ : Zone 200 700 170 := by constructor <;> decide

lemma fee_scale (k N u : ℕ) : fee (k*N) (k*u) = k*k*fee N u := by
  unfold fee
  rw [show 2*(k*N) = k*(2*N) by ring,← Nat.mul_sub_left_distrib]
  ring

lemma levy_scale (k N u : ℕ) : levy (k*N) (k*u) = k*k*levy N u := by
  unfold levy
  rw [← Nat.mul_sub_left_distrib]
  ring

lemma levy_mono (hu : u ≤ v) (hv : 2*v ≤ N) : levy N u ≤ levy N v := by
  unfold levy
  zify [show u ≤ N by omega,show v ≤ N by omega] at *
  nlinarith only [show 0 ≤ ((v:ℤ)-u)*((N:ℤ)-u-v) by exact mul_nonneg (by omega) (by omega)]

lemma Zone.shallow (z : Zone a m t) (hn : 0 < N) (up : 1000*R ≤ 2*t*N*N)
    (hu : 2*u ≤ N) (hw : fee N u ≤ R) : 1000*u < a*N := by
  by_contra! low
  have h := fee_mono low (show 1000*u ≤ 1000*N by omega)
  rw [fee_scale] at h
  have s := fee_id (show a*N ≤ 1000*N by omega)
  have f := Nat.mul_lt_mul_of_pos_right z.cut (Nat.mul_pos hn hn)
  nlinarith only [s,h,f,hw,up]

lemma Zone.low_levy (z : Zone a m t) (hu : 2*u ≤ N) (lo : 1000*u < a*N) :
    (1000+m)*fee N u ≤ 2000*levy N u := by
  have s := fee_id (show u ≤ N by omega)
  have g := levy_id (show u ≤ N by omega)
  have f := Nat.mul_le_mul_right (N*u) z.unit
  have h := Nat.mul_le_mul_right u lo.le
  have b := Nat.mul_le_mul_left (3000-m) h
  rw [Nat.sub_mul,Nat.sub_mul] at b
  have lm := z.mm
  have b₁ : m*(1000*u*u) ≤ 3000*(1000*u*u) := Nat.mul_le_mul_right _ (by omega)
  have b₂ : m*(a*N*u) ≤ 3000*(a*N*u) := Nat.mul_le_mul_right _ (by omega)
  have b' : 3000*(1000*u*u) + m*(a*N*u) ≤ 3000*(a*N*u) + m*(1000*u*u) := by omega
  linarith only [b',f,congrArg (fun j => m*j) s,s,g]

lemma Zone.high_levy (z : Zone a m t) (up : 1000*R ≤ 2*t*N*N)
    (hu : 2*u ≤ N) (lo : a*N ≤ 1000*u) : (1000+m)*R ≤ 2000*levy N u := by
  have h := levy_mono lo (show 2*(1000*u) ≤ 1000*N by omega)
  rw [levy_scale] at h
  have s := levy_id (show a*N ≤ 1000*N by omega)
  have f := Nat.mul_le_mul_right (N*N) z.high
  have c := Nat.mul_le_mul_left (1000+m) up
  linarith only [c,s,h,f]

lemma Zone.tax_bound (z : Zone a m t) (up : 1000*R ≤ 2*t*N*N) (hw : R ≤ weight N p) :
    (1000+m)*R ≤ 2000*tax N p := by
  unfold tax
  by_cases h : a*N ≤ 1000*depth N p.1
  · exact (z.high_levy up (depth_half _ _) h).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  by_cases k : a*N ≤ 1000*depth N p.2
  · exact (z.high_levy up (depth_half _ _) k).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have f := Nat.mul_le_mul_left (1000+m) hw
  unfold weight at f
  linarith only [f,z.low_levy (depth_half _ _) (lt_of_not_ge h),
    z.low_levy (depth_half _ _) (lt_of_not_ge k)]

end

/-! ## Bounds for old endpoints -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R u v a m t : ℕ} {p : Pt} {T : Finset Pt}

lemma Zone.partner (z : Zone a m t) (hn : 0 < N) (up : 1000*R ≤ 2*t*N*N)
    (hu : 2*u ≤ N) (f : 1000*fee N u < (1000+m)*R) : 20*N*u < 21*R := by
  by_contra! h
  have n : 20*N*u ≤ 20*N*N := Nat.mul_le_mul_left _ (by omega)
  have a₁ := fee_mono h n
  rw [fee_scale] at a₁
  have a₂ := fee_id (h.trans n)
  have a₃ := Nat.mul_le_mul_right R up
  have a₄ := Nat.mul_le_mul_right (N*N*R) z.km
  have a₅ := Nat.mul_lt_mul_of_pos_left f (Nat.mul_pos hn hn)
  linarith only [a₁,a₂,a₃,a₄,a₅]

lemma levy_nonneg (hu : 2*u ≤ N) : fee N u ≤ 2*levy N u := by
  nlinarith only [Nat.mul_le_mul_right u hu,levy_id (show u ≤ N by omega),
    fee_id (show u ≤ N by omega), Nat.zero_le (u*u)]

lemma levy_middle (hu : 2*u ≤ N) (hl : N ≤ 6*u) :
    4*fee N u + N*N ≤ 8*levy N u := by
  have g : N*N+12*u*u ≤ 8*N*u := by
    zify
    nlinarith only [show 0 ≤ (6*(u:ℤ)-N)*((N:ℤ)-2*u) by exact mul_nonneg (by omega) (by omega)]
  linarith only [g,levy_id (show u ≤ N by omega),fee_id (show u ≤ N by omega)]

lemma levy_near (hu : 6*u < N) : 7*fee N u ≤ 8*levy N u := by
  nlinarith only [Nat.mul_le_mul_right u hu.le,levy_id (show u ≤ N by omega),
    fee_id (show u ≤ N by omega),Nat.zero_le (u*u)]

lemma far_tax (lo : 340*N*N ≤ 1000*R) (hw : R ≤ weight N p) :
    4*R+N*N ≤ 8*tax N p := by
  have hx := depth_half N p.1
  have hy := depth_half N p.2
  unfold weight at hw
  unfold tax
  by_cases a : N ≤ 6*depth N p.1
  · linarith only [hw,levy_middle hx a,levy_nonneg hy]
  by_cases b : N ≤ 6*depth N p.2
  · linarith only [hw,levy_middle hy b,levy_nonneg hx]
  linarith only [hw,lo,levy_near (lt_of_not_ge a),levy_near (lt_of_not_ge b),Nat.zero_le R]

lemma depth_high (ha : a ≤ N) (hh : N < 2*a) : depth N a = N-a := by
  unfold depth
  omega

lemma Ranked.both_shallow (r : Ranked N P R T) (hp : p ∈ T) (z : Zone a m t)
    (hn : 0 < N) (up : 1000*R ≤ 2*t*N*N) :
    1000*N < 1000*p.1+a*N ∧ 1000*N < 1000*p.2+a*N := by
  obtain ⟨lo,hi,hw⟩ := r.corner hp
  obtain ⟨hx,hy⟩ := r.h.bound _ (r.inP hp)
  unfold weight at hw
  have f := z.shallow hn up (depth_half N p.1) (by omega)
  have g := z.shallow hn up (depth_half N p.2) (by omega)
  rw [depth_high hx lo] at f
  rw [depth_high hy hi] at g
  omega

end

/-! ## Representatives of orbits -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R c : ℕ} {x y : Pt} {T : Finset Pt}

lemma square_gap {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    Nat.dist a b * Nat.dist a b + Nat.dist a (N-b) * Nat.dist a (N-b) ≤ N*N := by
  have h : Nat.dist a b + Nat.dist a (N-b) ≤ N := by unfold Nat.dist; omega
  nlinarith only [Nat.mul_le_mul h h,Nat.zero_le (Nat.dist a b * Nat.dist a (N-b))]

lemma gap_pair (hx : InBox N x) (hy : InBox N y) :
    col x y + col x (rev N y) ≤ 2*N*N := by
  unfold col rev
  dsimp only
  linarith only [square_gap hx.1 hy.1,square_gap hx.2 hy.2]

lemma flip_back (hx : InBox N x) : rev N (rev N x) = x := by
  obtain ⟨u,v⟩ := hx
  exact Prod.ext (by simp only [rev]; omega) (by simp only [rev]; omega)

lemma Stuck.off_axis (h : Stuck N P) (hx : x ∈ P) (hy : y ∈ P)
    (large : N*N < col x y) : 2*y.1 ≠ N := by
  intro e
  have a := (h.no_center hy).mp e
  have v : rev N y = y := Prod.ext (by simp only [rev]; omega) (by simp only [rev]; omega)
  have z := gap_pair (h.bound _ hx) (h.bound _ hy)
  rw [v] at z
  linarith

def poor (N : ℕ) (P : Finset Pt) (R : ℕ) := low N P R true ∪ low N P R false

lemma poor_iff : x ∈ poor N P R ↔ x ∈ upper N P ∧ weight N x < R := by
  cases e : side N x <;> simp [poor,low,e]

lemma Ranked.poor_count (r : Ranked N P R T) : (poor N P R).card ≤ 10 :=
  (card_union_le _ _).trans (Nat.add_le_add (r.few _) (r.few _))

lemma Stuck.orient_pair (h : Stuck N P) (large : N*N < c) (hx : x ∈ P) (hy : y ∈ P)
    (eq : col x y = c) (small : weight N x < R ∨ weight N y < R) :
    ∃ p ∈ poor N P R, ∃ q ∈ P, col p q = c := by
  have aux (p q : Pt) (hp : p ∈ P) (hq : q ∈ P) (ep : col p q = c) (wp : weight N p < R) :
      ∃ p ∈ poor N P R, ∃ q ∈ P, col p q = c := by
    have ne := h.off_axis hq hp (by rwa [col_symm,ep])
    rcases lt_or_gt_of_ne ne with lo|hi
    · refine ⟨rev N p,poor_iff.mpr ⟨mem_filter.mpr ⟨h.symmetry _ hp,?_⟩,?_⟩,
        rev N q,h.symmetry _ hq,?_⟩
      · simp only [rev]; omega
      · rwa [weight_rev (h.bound _ hp)]
      · rwa [reverse_col (h.bound _ hp) (h.bound _ hq)]
    exact ⟨p,poor_iff.mpr ⟨mem_filter.mpr ⟨hp,hi⟩,wp⟩,q,hq,ep⟩
  exact small.elim (aux x y hx hy eq) (aux y x hy hx ((col_symm y x).trans eq))

def highColor (N : ℕ) (p q : Pt) := max (col p q) (col p (rev N q))

def representative (N : ℕ) (q : Pt) := if N < 2*q.1 then q else rev N q

lemma Stuck.partner_info (h : Stuck N P) (hx : x ∈ P) (hy : y ∈ P)
    (large : N*N < col x y) :
    representative N y ∈ upper N P ∧
    depth N (representative N y).1 = depth N y.1 ∧
    highColor N x (representative N y) = col x y := by
  have ne := h.off_axis hx hy large
  have z := gap_pair (h.bound _ hx) (h.bound _ hy)
  have lt : col x (rev N y) ≤ col x y := by linarith
  rw [representative]
  split
  · exact ⟨mem_filter.mpr ⟨hy,by assumption⟩,rfl,max_eq_left lt⟩
  refine ⟨mem_filter.mpr ⟨h.symmetry _ hy,by simp only [rev]; omega⟩,depth_flip (h.bound _ hy).1,?_⟩
  rw [highColor,flip_back (h.bound _ hy),max_eq_right lt]

lemma big_gaps (hx : InBox N x) (hy : InBox N y) (large : 5*N*N < 4*col x y) :
    N < 2*Nat.dist x.1 y.1 ∧ N < 2*Nat.dist x.2 y.2 := by
  unfold col at large
  have f : Nat.dist x.1 y.1 ≤ N := by have := gap_depth hx.1 hy.1; omega
  have g : Nat.dist x.2 y.2 ≤ N := by have := gap_depth hx.2 hy.2; omega
  constructor
  · by_contra! bad
    nlinarith only [large,Nat.mul_le_mul bad bad,Nat.mul_le_mul g g]
  · by_contra! bad
    nlinarith only [large,Nat.mul_le_mul bad bad,Nat.mul_le_mul f f]

lemma same_side (hx : InBox N x) (hy : InBox N y) (top : N < 2*x.1)
    (large : 5*N*N < 4*col x y) : side N x = side N (representative N y) := by
  obtain ⟨a,b⟩ := big_gaps hx hy large
  obtain ⟨u,v⟩ := hx
  obtain ⟨e,f⟩ := hy
  unfold Nat.dist at a b
  simp only [side,representative,if_neg (show ¬N < 2*y.1 by omega),rev]
  apply decide_eq_decide.mpr
  omega

end

/-! ## Counting old colors -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R K c : ℕ} {T : Finset Pt} {p q : Pt}

def shallow (N : ℕ) (P : Finset Pt) (K : ℕ) :=
  (upper N P).filter fun y => depth N y.1 ≤ K

lemma Stuck.shallow_count (h : Stuck N P) (K : ℕ) : (shallow N P K).card ≤ K+1 := by
  rw [← card_range (K+1)]
  refine card_le_card_of_injOn (fun y => depth N y.1)
    (fun y hy => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2)) ?_
  intro x hx y hy eq
  obtain ⟨px,hi⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨py,hj⟩ := mem_filter.mp (mem_filter.mp hy).1
  change depth N x.1 = depth N y.1 at eq
  have u := (h.bound _ px).1
  have v := (h.bound _ py).1
  rw [depth_high u hi,depth_high v hj] at eq
  exact h.row _ px _ py (by omega)

def reserve (N : ℕ) (P : Finset Pt) (R K : ℕ) (narrow : Bool) :=
  (shallow N P K).biUnion fun y =>
    (if narrow then low N P R (side N y) else poor N P R).image (fun x => highColor N x y)

lemma Ranked.reserve_count (r : Ranked N P R T) (K : ℕ) (narrow : Bool) :
    (reserve N P R K narrow).card ≤ (K+1) * (if narrow then 5 else 10) := by
  let B := fun y => if narrow then low N P R (side N y) else poor N P R
  have h (y : Pt) : ((B y).image (fun x => highColor N x y)).card ≤ (if narrow then 5 else 10) := by
    apply card_image_le.trans
    unfold B
    cases narrow
    · exact r.poor_count
    · exact r.few _
  unfold reserve
  apply card_biUnion_le.trans
  have s := sum_le_sum (s := shallow N P K) (fun y _ => h y)
  rw [sum_const,smul_eq_mul] at s
  exact s.trans (Nat.mul_le_mul_right _ (r.h.shallow_count K))

lemma Stuck.save_value (h : Stuck N P) (narrow : Bool)
    (hp : p ∈ poor N P R) (hq : q ∈ P) (large : N*N < col p q)
    (wide : narrow = true → 5*N*N < 4*col p q) (limit : depth N q.1 ≤ K) :
    col p q ∈ reserve N P R K narrow := by
  obtain ⟨ph,w⟩ := poor_iff.mp hp
  obtain ⟨pu,top⟩ := mem_filter.mp ph
  obtain ⟨ha,hb,hc⟩ := h.partner_info pu hq large
  apply mem_biUnion.mpr
  refine ⟨representative N q,mem_filter.mpr ⟨ha,by rwa [hb]⟩,mem_image.mpr ⟨p,?_,hc⟩⟩
  split
  · exact mem_filter.mpr ⟨ph,same_side (h.bound _ pu) (h.bound _ hq) top (wide (by assumption)),w⟩
  exact hp

/-- A near-corner color must use a low representative. -/
lemma Stuck.near_pair (h : Stuck N P) {a m t : ℕ} (z : Zone a m t)
    (up : 1000*R ≤ 2*t*N*N) (hold : c ∈ old P)
    (big : 2000*N*N < 1000*c+(1000+m)*R) :
    5*N*N < 4*c ∧ ∃ x ∈ poor N P R, ∃ y ∈ P, col x y = c := by
  have ub := Nat.mul_le_mul_right (N*N) z.tt
  have mx := Nat.mul_le_mul_right R z.mm
  have large : 5*N*N < 4*c := by linarith only [big,up,ub,mx,Nat.zero_le (N*N)]
  refine ⟨large,?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := in_old.mp hold
  apply h.orient_pair (by linarith) hx hy he
  by_contra! small
  have p := col_tax (h.bound x hx) (h.bound y hy)
  linarith only [big,he,p,z.tax_bound up small.1,z.tax_bound up small.2]

lemma Stuck.near_value (h : Stuck N P) {a m t : ℕ} (z : Zone a m t)
    (hn : 0 < N) (up : 1000*R ≤ 2*t*N*N) (hold : c ∈ old P)
    (big : 2000*N*N < 1000*c+(1000+m)*R) :
    c ∈ reserve N P R (21*R/(20*N)) true := by
  obtain ⟨hi,x,hx,y,hy,rfl⟩ := h.near_pair z up hold big
  refine h.save_value true hx hy (by linarith) (fun _ => hi) ?_
  have px := (mem_filter.mp (poor_iff.mp hx).1).1
  have f := col_weight (h.bound y hy) (h.bound x px)
  rw [col_symm,weight] at f
  have g : 1000*fee N (depth N y.1) < (1000+m)*R := by
    linarith only [f,big,Nat.zero_le (fee N (depth N y.2))]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 20*N)).mpr
  rw [mul_comm]
  exact (z.partner hn up (depth_half _ _) g).le

lemma Stuck.far_value (h : Stuck N P)
    (lo : 340*N*N ≤ 1000*R) (hold : c ∈ old P)
    (large : N*N < c) (big : 8*N*N < 4*c+4*R+N*N) :
    c ∈ reserve N P R (N/2) false := by
  obtain ⟨x,hx,y,hy,he⟩ := in_old.mp hold
  have small : weight N x < R ∨ weight N y < R := by
    by_contra! hg
    have f := col_tax (h.bound x hx) (h.bound y hy)
    linarith only [he,big,f,far_tax lo hg.1,far_tax lo hg.2]
  obtain ⟨x,hx,y,hy,rfl⟩ := h.orient_pair large hx hy he small
  exact h.save_value false hx hy large (by simp) (by have := depth_half N y.1; omega)

end

/-! ## Clipped sets of sites -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R L w c K J D : ℕ} {T : Finset Pt} {p s : Pt}

def Clip (N D L : ℕ) := D ≤ 2000*N*L ∧ 2000*N*L < D+2000*N

lemma get_clip (hn : 0 < N) (D : ℕ) : ∃ L, Clip N D L := by
  let k := 2000*N
  have hk : 0 < k := by unfold k; omega
  refine ⟨(D+k-1)/k,?_⟩
  change D ≤ k*((D+k-1)/k) ∧ k*((D+k-1)/k) < D+k
  have := Nat.mod_add_div (D+k-1) k
  have := Nat.mod_lt (D+k-1) hk
  omega

lemma Clip.inside (u : Clip N D L) (hs : s ∈ cells N P w L) :
    2000*N*(s.1+s.2) < D := by
  have z := Nat.mul_le_mul_left (2000*N) (Nat.succ_le_of_lt (cells_iff.mp hs).2.1)
  rw [Nat.mul_succ] at z
  have a := u.2
  omega

lemma Clip.height {k : ℕ} (u : Clip N D L) (hn : 5625 ≤ N)
    (bound : 1000*D + 2000000*N ≤ 2000*k*N*N) : 1000*L ≤ k*N := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2000*N by omega)
  linarith only [u.2,bound]

lemma Ranked.cell_pos (r : Ranked N P R T) (hp : p ∈ T) (half : 2*L ≤ N)
    (hs : s ∈ cells N P w L) : s.1 ≤ p.1 ∧ s.2 ≤ p.2 := by
  have hh := r.corner hp
  have := (cells_iff.mp hs).2.1
  omega

lemma Ranked.clip_value (r : Ranked N P R T) (hp : p ∈ T)
    (half : 2*L ≤ N) (u : Clip N D L) (hs : s ∈ cells N P w L) :
    2000*N*N < 1000*col s p + 1000*R + D := by
  obtain ⟨a,b⟩ := r.cell_pos hp half hs
  linarith only [r.target hp a b,u.inside hs]

lemma Ranked.miss_cap (r : Ranked N P R T) (hp : p ∈ T)
    (half : 2*L ≤ N) (V : Finset ℕ) (hv : V.card ≤ K)
    (save : ∀ s ∈ cells N P w L, col s p ∈ old P → col s p ∈ V)
    (ties_le : (ties (cells N P w L) (fun s => col s p)).card ≤ J) :
    (misses P (cells N P w L) p).card ≤ K+J := by
  let U := misses P (cells N P w L) p
  let f := fun s => col s p
  have sub : U ⊆ cells N P w L := filter_subset _ _
  have inj (s) (hs : s ∈ U) (t) (ht : t ∈ U) (x : s.1 = t.1) (e : f s = f t) : s=t := by
    obtain ⟨a,b⟩ := r.cell_pos hp half (sub hs)
    obtain ⟨c,d⟩ := r.cell_pos hp half (sub ht)
    exact equal_column a b c d x e
  have im : U.image f ⊆ V := by
    intro c hc
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
    exact save s (sub hs) (mem_filter.mp hs).2
  have ti : ties U f ⊆ ties (cells N P w L) f := by
    intro z hz
    obtain ⟨h,b⟩ := mem_filter.mp hz
    obtain ⟨t,v⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub t,sub v⟩,b⟩
  exact (charge_pairs U f inj).trans (Nat.add_le_add ((card_le_card im).trans hv)
    ((card_le_card ti).trans ties_le))

lemma Ranked.near_budget (r : Ranked N P R T) {a m t : ℕ} (z : Zone a m t)
    (hn : 0 < N) (up : 1000*R ≤ 2*t*N*N) (half : 2*L ≤ N) (u : Clip N (m*R) L)
    (jt : ∀ p ∈ T, (ties (cells N P w L) (fun s => col s p)).card ≤ J) :
    w*(m*R) ≤ 21000*R + 2000*N*(10+2*J+6*w+w*(w-1)/2) := by
  let k := 21*R/(20*N)
  have cap (p) (hp : p ∈ T) : (misses P (cells N P w L) p).card ≤ (k+1)*5+J := by
    refine r.miss_cap hp half _ (r.reserve_count k true) ?_ (jt p hp)
    intro s hs ho
    exact r.h.near_value z hn up ho (by linarith only [r.clip_value hp half u hs])
  have B := Nat.mul_le_mul_left (2000*N) (r.budget_uniform half cap)
  have low := Nat.mul_le_mul_left w u.1
  have high : 20*N*k ≤ 21*R := Nat.mul_div_le _ _
  linarith only [low,high,B]

lemma Ranked.far_budget (r : Ranked N P R T) (hn : 5625 ≤ N)
    (lo : 340*N*N ≤ 1000*R) (half : 2*L ≤ N) (u : Clip N (246*N*N) L)
    (jt : ∀ p ∈ T, (ties (cells N P w L) (fun s => col s p)).card ≤ J) :
    w*L ≤ 10*N + 20 + 2*J + 6*w + w*(w-1)/2 := by
  have cap (p) (hp : p ∈ T) : (misses P (cells N P w L) p).card ≤ (N/2+1)*10+J := by
    refine r.miss_cap hp half _ (r.reserve_count (N/2) false) ?_ (jt p hp)
    intro s hs ho
    have g := r.clip_value hp half u hs
    have z := Nat.mul_le_mul_right N hn
    apply r.h.far_value lo ho
    · linarith only [r.bound,z,g,Nat.zero_le N]
    · linarith only [g,Nat.zero_le (N*N)]
  have := r.budget_uniform half cap
  omega

end

/-! ## Counting possible displacements -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

/- Only count d in the open interval l*e/a < d < h*e/b. The shift by
one incorporates the strict lower endpoint. -/
def partSum (w e base : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i sofar =>
    let d := base+1+i
    bif e%2 == d%2 then sofar + quota w e d else sofar

def layer (w l a h b e : ℕ) :=
  let base := l*e/a
  partSum w e base ((h*e-1)/b-base)

def slopeSum (w l a h b : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun e sofar => sofar + layer w l a h b e

def score (w l a h b : ℕ) := slopeSum w l a h b w

lemma part_expand (w e base n : ℕ) :
    partSum w e base n = ∑ i ∈ range n,
      if e%2 = (base+1+i)%2 then quota w e (base+1+i) else 0 := by
  induction n with
  | zero => simp [partSum]
  | succ i ih =>
    change (bif e%2 == (base+1+i)%2 then partSum w e base i + quota w e (base+1+i) else
      partSum w e base i) = _
    rw [sum_range_succ,ih]
    simp only [cond_eq_ite,beq_iff_eq]
    split <;> simp

lemma score_expand (w l a h b : ℕ) :
    score w l a h b = ∑ e ∈ range w, layer w l a h b e := by
  suffices aux : ∀ n, slopeSum w l a h b n = ∑ e ∈ range n, layer w l a h b e from aux w
  intro n
  induction n with
  | zero => simp [slopeSum]
  | succ i ih =>
    rw [sum_range_succ,← ih]
    rfl

lemma layer_bound {w L l a h b e : ℕ} {p : Pt} (ha : 0 < a) (hb : 0 < b)
    (U : Finset (Pt × Pt)) (desc : ∀ x ∈ U,
      Line p w L e (delta x).2 x ∧ l*e < a*(delta x).2 ∧ b*(delta x).2 < h*e) :
    #U ≤ layer w l a h b e := by
  let base := l*e/a
  let n := (h*e-1)/b-base
  let g := fun x => (delta x).2-(base+1)
  have info (x) (hx : x ∈ U) : base+1+g x = (delta x).2 ∧ g x < n := by
    obtain ⟨_,lo,hi⟩ := desc x hx
    have u : base < (delta x).2 := (Nat.div_lt_iff_lt_mul ha).mpr (by rwa [mul_comm (delta x).2])
    have v : (delta x).2 ≤ (h*e-1)/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; omega)
    unfold g n
    omega
  have loc : U.filter (fun x => g x ∈ range n) = U :=
    filter_true_of_mem (fun x hx => mem_range.mpr (info x hx).2)
  have count := sum_card_fiberwise_eq_card_filter U (range n) g
  rw [loc] at count
  change #U ≤ partSum w e base n
  rw [← count,part_expand]
  apply sum_le_sum
  intro i _
  let S := U.filter (fun x => g x = i)
  have ready (x) (hx : x ∈ S) : Line p w L e (base+1+i) x := by
    obtain ⟨j,k⟩ := mem_filter.mp hx
    rw [← k,(info x j).1]
    exact (desc x j).1
  rcases S.eq_empty_or_nonempty with f | ⟨x,hx⟩
  · change #S ≤ _
    simp [f]
  rw [if_pos (ready x hx).parity]
  exact line_card S ready

theorem tie_bound {w L l a h b : ℕ} {p : Pt}
    (px : L ≤ p.1) (py : L ≤ p.2) (ha : 0 < a) (hb : 0 < b)
    (slope : ∀ {e d x}, Line p w L e d x → l*e < a*d ∧ b*d < h*e) :
    #(ties (cells N P w L) (fun s => col s p)) ≤ score w l a h b := by
  let U := ties (cells N P w L) (fun s => col s p)
  let g := fun x => (delta x).1
  have desc {x} (hx : x ∈ U) := get_line px py hx
  have loc : U.filter (fun x => g x ∈ range w) = U := by
    apply filter_true_of_mem
    intro x hx
    have z := desc hx
    have q := z.left
    have t := z.width
    exact mem_range.mpr (show (delta x).1 < w by omega)
  have count := sum_card_fiberwise_eq_card_filter U (range w) g
  rw [loc] at count
  rw [score_expand,← count]
  apply sum_le_sum
  intro e _
  apply layer_bound (p := p) (L := L) ha hb
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  change (delta x).1 = e at v
  rw [← v]
  exact ⟨desc u,slope (desc u)⟩

lemma score₁ : score 46 945 1000 1000 915 = 1074 := by decide +kernel
lemma score₂ : score 54 885 1000 1000 825 = 1722 := by decide +kernel
lemma score₃ : score 70 780 1000 1000 680 = 3973 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma score₄ (j : ℕ) (lo : 8 ≤ j) (hi : j ≤ 32) :
    score 156 (j-1) 16 (j+1) 12 ≤ 18779 := by
  interval_cases j <;> decide +kernel

end

/-! ## Slope inequalities -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R w L e d J l b : ℕ} {T : Finset Pt} {p : Pt} {x : Pt × Pt}

lemma Line.narrow (z : Line p w L e d x) (hp : InBox N p)
    (a : l*N + 1000*w ≤ 1000*p.1) (c : b*N + 1000*L ≤ 1000*p.2) :
    l*e < 1000*d ∧ b*d < 1000*e := by
  have h := Nat.mul_le_mul_left e a
  have k := Nat.mul_le_mul_left d c
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := N)
    linarith only [h,z.slope.1,Nat.mul_le_mul_left d hp.2]
  · apply Nat.lt_of_mul_lt_mul_left (a := N)
    linarith only [k,z.slope.2,Nat.mul_le_mul_left e hp.1]

lemma Ranked.narrow_ties (r : Ranked N P R T) (hp : p ∈ T)
    (half : 2*L ≤ N) (a : l*N + 1000*w ≤ 1000*p.1) (c : b*N + 1000*L ≤ 1000*p.2)
    (hb : 0 < b) (score_ok : score w l 1000 1000 b = J) :
    #(ties (cells N P w L) (fun s => col s p)) ≤ J := by
  have hi := r.corner hp
  rw [← score_ok]
  exact tie_bound (by omega) (by omega) (by decide) hb
    (fun z => z.narrow (r.h.bound p (r.inP hp)) a c)

lemma Line.far {j : ℕ} (z : Line p w L e d x)
    (hw : 16*w ≤ p.2) (hl : 4*L ≤ p.2)
    (hj : 8 ≤ j) (lo : j*p.2 ≤ 16*p.1) (hi : 16*p.1 < (j+1)*p.2) :
    (j-1)*e < 16*d ∧ 12*d < (j+1)*e := by
  have h := Nat.mul_le_mul_left e lo
  have k := Nat.mul_lt_mul_of_pos_left hi z.gx
  have eq := congrArg (fun i => i*p.2*e) (Nat.sub_add_cancel (by omega : 1 ≤ j))
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := p.2)
    linarith only [h,z.slope.1,eq,Nat.mul_le_mul_left e hw]
  · apply Nat.lt_of_mul_lt_mul_left (a := p.2)
    linarith only [k,z.slope.2,Nat.mul_le_mul_left d hl]

lemma Ranked.far_ties (r : Ranked N P R T) (hp : p ∈ T) (hn : 5625 ≤ N) (hl : 1000*L ≤ 124*N) :
    #(ties (cells N P 156 L) (fun s => col s p)) ≤ 18779 := by
  obtain ⟨a,b,_⟩ := r.corner hp
  obtain ⟨u,v⟩ := r.h.bound p (r.inP hp)
  have py : 0 < p.2 := by omega
  let j := 16*p.1 / p.2
  have lo : j*p.2 ≤ 16*p.1 := Nat.div_mul_le_self _ _
  have hi : 16*p.1 < (j+1)*p.2 := (Nat.div_lt_iff_lt_mul py).mp (Nat.lt_succ_self _)
  have j₁ : 8 ≤ j := (Nat.le_div_iff_mul_le py).mpr (by omega)
  have j₂ : j ≤ 32 := Nat.le_of_mul_le_mul_right (show j*p.2 ≤ 32*p.2 by omega) py
  refine le_trans ?_ (score₄ j j₁ j₂)
  exact tie_bound (by omega) (by omega) (by decide) (by decide)
    (fun z => z.far (by omega) (by omega) j₁ lo hi)

end

/-! ## The four strip estimates -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R : ℕ} {T : Finset Pt}

/-- Each of the four ranges forces more new incidences than permitted by
the assumption that no swap succeeds. -/
lemma Ranked.deep_impossible (r : Ranked N P R T) (hn : 5625 ≤ N)
    (deep : 316*N ≤ R) : False := by
  have hn' : 0 < N := by omega
  have sq := Nat.mul_le_mul_right N hn
  by_cases q₁ : 1000*R ≤ 2*40*N*N
  · obtain ⟨L,u⟩ := get_clip hn' (950*R)
    have hl : 1000*L ≤ 40*N := u.height hn (by linarith only [sq,q₁,Nat.zero_le N])
    have ha : 2*L ≤ N := by omega
    have v := r.near_budget (w := 46) (J := 1074) zone₁ hn' q₁ ha u (by
      intro p hp
      obtain ⟨a,b⟩ := r.both_shallow hp zone₁ hn' q₁
      exact r.narrow_ties hp ha (by omega) (by omega) (by decide) score₁)
    norm_num at v
    linarith only [v,deep,hn]
  by_cases q₂ : 1000*R ≤ 2*80*N*N
  · obtain ⟨L,u⟩ := get_clip hn' (880*R)
    have hl : 1000*L ≤ 75*N := u.height hn (by linarith only [sq,q₂,Nat.zero_le N])
    have ha : 2*L ≤ N := by omega
    have v := r.near_budget (w := 54) (J := 1722) zone₂ hn' q₂ ha u (by
      intro p hp
      obtain ⟨a,b⟩ := r.both_shallow hp zone₂ hn' q₂
      exact r.narrow_ties hp ha (by omega) (by omega) (by decide) score₂)
    norm_num at v
    linarith only [v,q₁,sq,hn]
  by_cases q₃ : 1000*R ≤ 2*170*N*N
  · obtain ⟨L,u⟩ := get_clip hn' (700*R)
    have hl : 1000*L ≤ 120*N := u.height hn (by linarith only [sq,q₃,Nat.zero_le N])
    have ha : 2*L ≤ N := by omega
    have v := r.near_budget (w := 70) (J := 3973) zone₃ hn' q₃ ha u (by
      intro p hp
      obtain ⟨a,b⟩ := r.both_shallow hp zone₃ hn' q₃
      exact r.narrow_ties hp ha (by omega) (by omega) (by decide) score₃)
    norm_num at v
    linarith only [v,q₂,sq,hn]
  obtain ⟨L,u⟩ := get_clip hn' (246*N*N)
  have hl : 1000*L ≤ 124*N := u.height hn (by linarith only [sq,Nat.zero_le N])
  have low : 123*N ≤ 1000*L := Nat.le_of_mul_le_mul_left
    (show N*(123*N) ≤ N*(1000*L) by linarith only [u.1]) hn'
  have v := r.far_budget hn (by linarith only [q₃]) (by omega : 2*L ≤ N) u
    (fun p hp => r.far_ties hp hn hl)
  norm_num at v
  omega

end

/-! ## Recovering the gaps -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {x y a b k : ℕ}

/-- An upper bound when the sum of the two gaps is at most N+k. -/
lemma max_square_sum (hx : x ≤ N) (hy : y ≤ N) (h : x+y ≤ N+k) :
    x*x+y*y ≤ N*N+k*k := by
  by_cases sm : x+y ≤ N
  · nlinarith only [Nat.mul_le_mul sm sm,Nat.zero_le (x*y),Nat.zero_le (k*k)]
  zify at *
  have p : 0 ≤ ((N:ℤ)-x)*((N:ℤ)-y) := mul_nonneg (by omega) (by omega)
  have q : 0 ≤ ((N:ℤ)+k-x-y)*((k:ℤ)+x+y-N) := mul_nonneg (by omega) (by omega)
  linarith only [p,q]

lemma strict_square_sum (hn : 5625 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hx : x ≤ N) (hy : y ≤ N) (short : 2*N ≤ a+b+208) (small : x+y+2 ≤ a+b) :
    x*x+y*y < a*a+b*b := by
  let k := a+b-2-N
  have eq : a+b = N+k+2 := by unfold k; omega
  have big := max_square_sum hx hy (show x+y ≤ N+k by omega)
  have sq : (N-k)*(N-k) ≤ 210*210 := Nat.mul_le_mul (by omega) (by omega)
  have kn : k ≤ N := by omega
  zify [kn] at *
  have e := congrArg (fun j : ℤ => j*j) eq
  nlinarith only [e,big,sq,hn,short,eq,sq_nonneg ((a:ℤ)-b)]

lemma square_parity (x : ℕ) : (x*x)%2 = x%2 := by
  rw [Nat.mul_mod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> simp [h]

/-- Within total deficit 208, the squared distance determines the gaps
up to exchanging axes. Their sum is determined first, using its parity. -/
lemma recover_gap (hn : 5625 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hx : x ≤ N) (hy : y ≤ N) (short : 2*N ≤ a+b+208)
    (same : a*a+b*b = x*x+y*y) : x = a ∨ y = a := by
  have par := congrArg (fun j : ℕ => j%2) same
  change (a*a+b*b)%2 = (x*x+y*y)%2 at par
  rw [Nat.add_mod (a*a) (b*b),Nat.add_mod (x*x) (y*y),square_parity,square_parity,
    square_parity,square_parity] at par
  have eq : a+b = x+y := by
    rcases lt_trichotomy (a+b) (x+y) with lo |eq|hi
    · exact ((strict_square_sum hn hx hy ha hb (by omega) (by omega)).ne same).elim
    · exact eq
    · exact ((strict_square_sum hn ha hb hx hy short (by omega)).ne same.symm).elim
  zify at same eq
  have z : ((x:ℤ)-a)*((y:ℤ)-a) = 0 := by
    have w := congrArg (fun j : ℤ => j*j) eq
    have f := congrArg (fun j : ℤ => j*a) eq
    linarith only [same,w,f]
  rcases mul_eq_zero.mp z with z|z <;> omega

end

/-! ## Old colors with a prescribed gap -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {a R L : ℕ} {p q x y s : Pt} {T : Finset Pt}

/-- With a gap over half the board width and one endpoint fixed,
there is at most one partner on the specified axis. -/
noncomputable def fixedColor (P : Finset Pt) (a : ℕ) (x : Pt) (k : Bool) :=
  let i := ax k x
  col x (pick P k (if i < a then i+a else i-a))

noncomputable def fixedStock (N : ℕ) (P : Finset Pt) (R a : ℕ) :=
  (poor N P R).biUnion (fun x => {fixedColor P a x true,fixedColor P a x false})

lemma Stuck.fixed_color (h : Stuck N P) (hx : x ∈ P) (hy : y ∈ P) (ha : N < 2*a)
    (k : Bool) (gap : Nat.dist (ax k x) (ax k y) = a) : fixedColor P a x k = col x y := by
  have b := ax_le (h.bound _ hx) k
  have c := ax_le (h.bound _ hy) k
  unfold Nat.dist at gap
  have e : (if ax k x < a then ax k x+a else ax k x-a) = ax k y := by split <;> omega
  simp only [fixedColor,e,h.pick_eq k hy]

lemma Stuck.fixed_mem (h : Stuck N P) (hx : x ∈ poor N P R) (hy : y ∈ P) (ha : N < 2*a)
    (gap : Nat.dist x.1 y.1 = a ∨ Nat.dist x.2 y.2 = a) :
    col x y ∈ fixedStock N P R a := by
  have px := (mem_filter.mp (poor_iff.mp hx).1).1
  apply mem_biUnion.mpr
  refine ⟨x,hx,?_⟩
  rcases gap with e|e
  · exact mem_insert.mpr (.inl (h.fixed_color px hy ha true e).symm)
  · exact mem_insert.mpr (.inr (mem_singleton.mpr (h.fixed_color px hy ha false e).symm))

lemma Ranked.fixed_count (r : Ranked N P R T) (a : ℕ) : (fixedStock N P R a).card ≤ 20 := by
  have hc (x : Pt) : (#{fixedColor P a x true,fixedColor P a x false} : ℕ) ≤ 2 := by
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  apply card_biUnion_le.trans
  have t := sum_le_sum (s := poor N P R) (fun x _ => hc x)
  rw [sum_const,smul_eq_mul] at t
  exact t.trans (Nat.mul_le_mul_right 2 r.poor_count)

lemma Ranked.corner_sum (r : Ranked N P R T) (hp : p ∈ T) (large : R < fee N a) :
    N-p.1 + (N-p.2) < a := by
  obtain ⟨lo,hi,hw⟩ := r.corner hp
  obtain ⟨hx,hy⟩ := r.h.bound _ (r.inP hp)
  unfold weight at hw
  rw [depth_high hx lo,depth_high hy hi] at hw
  by_contra! bad
  have sm : N-p.1+(N-p.2) ≤ N := by omega
  exact large.not_ge ((fee_mono bad sm).trans ((fee_sum sm).trans hw))

lemma Ranked.row_gap (r : Ranked N P R T) (hp : p ∈ T) (hn : 5625 ≤ N)
    (half : 2*L ≤ N) (hs : s ∈ cells N P 1 L)
    (short : N-p.1 + (N-p.2) + s.2 ≤ 208)
    (hx : x ∈ P) (hy : y ∈ P) (same : col x y = col s p) :
    Nat.dist x.1 y.1 = p.1 ∨ Nat.dist x.2 y.2 = p.1 := by
  obtain ⟨u,v⟩ := r.h.bound _ (r.inP hp)
  have hr := (cells_iff.mp hs).1
  obtain ⟨ha,hb⟩ := r.cell_pos hp half hs
  rw [col_of_le ha hb, show s.1 = 0 by omega,Nat.sub_zero,pow_two,pow_two] at same
  obtain ⟨u₁,v₁⟩ := r.h.bound _ hx
  obtain ⟨u₂,v₂⟩ := r.h.bound _ hy
  have h₁ := gap_depth u₁ u₂
  have h₂ := gap_depth v₁ v₂
  exact recover_gap hn u (Nat.sub_le _ _ |>.trans v) (by omega) (by omega) (by omega) same.symm

lemma no_row_ties (N L : ℕ) (P : Finset Pt) (p : Pt) :
    #(ties (cells N P 1 L) (fun s => col s p)) ≤ 0 := by
  suffices h : ties (cells N P 1 L) (fun s => col s p) = ∅ by simp [h]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨f,sm,_⟩ := mem_filter.mp hx
  have := (cells_iff.mp (mem_product.mp f).2).1
  omega

end

/-! ## Final cases -/
section
open scoped Classical
variable {N : ℕ} {P : Finset Pt}

variable {R : ℕ} {T : Finset Pt}

lemma Ranked.outer_impossible (r : Ranked N P R T) (hn : 5625 ≤ N)
    (lo : R ≤ 110*N) : False := by
  have cost : R < fee N 57 := by
    have e := fee_id (show 57 ≤ N by omega)
    omega
  have half : 2*126 ≤ N := by omega
  have cap (p) (hp : p ∈ T) : (misses P (cells N P 1 126) p).card ≤ 58 := by
    have slim := r.corner_sum hp cost
    have high : (stock N P p.1).card ≤ 58 := (stock_le _ _ _).trans (by omega)
    refine r.miss_cap hp half _ high ?_ (no_row_ties _ _ _ _)
    intro s hs ho
    obtain ⟨x,hx,y,hy,eq⟩ := in_old.mp ho
    have q := (cells_iff.mp hs).2.1
    have g := r.row_gap hp hn half hs (by omega) hx hy eq
    rw [← eq]
    exact r.h.stock_mem hx hy g
  have := r.budget_uniform half cap
  norm_num at this

lemma Ranked.middle_impossible (r : Ranked N P R T) (hn : 5625 ≤ N)
    (mid : 110*N < R) (up : R < 316*N) : False := by
  have cost : R < fee N 162 := by
    have e := fee_id (show 162 ≤ N by omega)
    omega
  have limit : 1000*R ≤ 2*40*N*N := by linarith only [up,hn,Nat.mul_le_mul_right N hn]
  have half : 2*48 ≤ N := by omega
  have cap (p) (hp : p ∈ T) : (misses P (cells N P 1 48) p).card ≤ 20 := by
    refine r.miss_cap hp half _ (r.fixed_count p.1) ?_ (no_row_ties _ _ _ _)
    intro s hs ho
    have q := (cells_iff.mp hs).2.1
    obtain ⟨a,b⟩ := r.cell_pos hp half hs
    have g : 2000*N*N < 1000*col s p + (1000+950)*R := by
      have f := Nat.mul_le_mul_left (2*N) (show s.1+s.2 ≤ 47 by omega)
      linarith only [r.target hp a b,f,mid,Nat.zero_le N]
    obtain ⟨_,x,hx,y,hy,eq⟩ := r.h.near_pair zone₁ limit ho g
    have slim := r.corner_sum hp cost
    have px := (mem_filter.mp (poor_iff.mp hx).1).1
    have gap := r.row_gap hp hn half hs (by omega) px hy eq
    rw [← eq]
    exact r.h.fixed_mem hx hy (r.corner hp).1 gap
  have := r.budget_uniform half cap
  norm_num at this

lemma large_case (h : Stuck N P) (hn : 5625 ≤ N) : False := by
  obtain ⟨Q,R,T,r⟩ := h.select_six hn
  by_cases small : R ≤ 110*N
  · exact r.outer_impossible hn small
  by_cases deep : 316*N ≤ R
  · exact r.deep_impossible hn deep
  exact r.middle_impossible hn (by omega) (by omega)

/-- The new distances can all be witnessed by one legal swap. -/
theorem swap_gain {n : ℕ} (hn : 201 ≤ n) (σ : Perm n) (hr : Fin.revPerm * σ * Fin.revPerm = σ) :
    Wins σ := by
  cases n with
  | zero => omega
  | succ N =>
    by_contra no
    have h := bad_board σ hr no
    rcases lt_or_ge N 5625 with short|large
    · exact finite_case h (by omega) short
    exact large_case h large

end

end RookRotation

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R2.H2 := by
  intro n hn σ hr
  obtain ⟨x,y,legal,gain⟩ := RookRotation.swap_gain hn σ hr
  refine ⟨x,{y},?_,?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact legal
  · rw [Finset.card_singleton,Finset.sum_singleton]
    exact gain


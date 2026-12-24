import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
No extension of the listed partial boards avoids both progressions.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at three more binary choices.
A frequency table shortens common branches. Each board uses 480 bits
in the parallel checker, with a gap for shifts between boards.
Only the search uses heuristics. The proof checks both colors of every cell
it branches on and derives a clash in each remaining case.

The search, encoding and certificates here are new. The lane checker,
its soundness lemmas and the conversion of fixed cells into bit masks
are adapted from @bigdegenenergy's proof for a sibling, based in turn
on Michael Siebert's work on W(3,15).
Source https://github.com/lefttosolve2/open-math-agents/blob/447c1230348e167c34a4d588c1a9bc79c8c933a1/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean
-/

namespace OMA.Board238

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xedecebeae9e8e6e5e3dc84807f7e7c7b7a7872706f6e370b0706050403020100e40c080d11e20e1f0fe0ddd1d309e714df16db0ade10dad61de115b41712d7d5131bd92118d81927cdcec923d2d0c5cbcf1e1ac1d41cc3b7cc2c20c8282d2b26bb2f22adbdb3248632339e3dca35c725b5c691c2be2e392a2931bf43bab6c456c082bc36b1b830b93b343aa5b2aaae9f4ba94576414ab03fab38af44469b3c40973e634e4771a4a753888ca66150938185996c8f59a35142ac75495596a16469a84d66a24873984f7d62794c609d7489838b87528d686d9a5d905e8e955a5f57a0678a94776b545c5b9265589c6a

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 4 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch0 : ClosedState 0 238 (0x200000000000000000000000004008604000000000000000000000000001, 0x15d5048000000000000000000000000000) :=
(br 108
(br 80
(k 6 9 0x4210d480ed371c2c240a858393789afe1612ba025ccc4278b2ca0245575b40553c2cba421b53411a69c8da2125135edcc2689abada0931430745d670ba62720b07)
(br 171
(k 9 15 0x30076247a1c84141d554390903430242a8731caa0903310121e7b0761e2d23c24540d03c38650909a1b8e849381c0687531c63b23128771e2a80e5a060a024dce31d918720e44e12d616828185b0e63b60142c0539872620e0e44a871e10c8454330580a0b07871b4a3769dbde18afdb50c6ff68636e129db6e9fb2a9681e88232d1340e93a98f66212038727b098f1042d090b4e40c39872549501968161203a748654a776d7e422b5e145844b6ba14f6ce289e96e14f8c438e0594c3b32e60f8461f2a9bf40d1bf40d138270937eaa80947c81239ac4126fde35302409ed025c65537ea1abf43b04813da12cb411968278c0d13aaed893269423fc612aa9bf6dfbc518a8a6ed28c9612bb6dd3f65a1bc968a1206b604a4229828386d21028f8048185868029c83d88860b1941772059c8230d517303e164302d0a15389448c729a28846ce2882843394d314f)
(br 184
(k 8 12 0x8c58939485a028f8aa2d311d412a684ea2872596b78194e4508a0a9a73018e64d1ce146d26908a9551082ae8268dc8ea426aa9493858aa4f2fc543daa948168f154a40164672e6314f850dc3849e3ee29a2a89a9e160aa9a52f6c22bf40fe29cc9418d1856a6d1f684d165947f24108c2db5540e995d472c509c31a3372d0343052257bcda1681b9a18a9ef1c36208aa9485117eccaa62d16e0bad3aaa8193814c0cb474393db998999464b00b26ce03a5a5d310161ce42307e8ce7730b07)
(br 41
(k 8 13 0x1bc6896370fb080f1d095823ef20147d741b9983be71e8cc03371d0ec444b1d81c07114167014de07c444a12a083ee212006ea1643fa3a4e66018e64a86ca3884a76114065dbd23152b6293705212210f00c4a3381567ad236e48c0d12ae4ddcc0484537a95b047324c8a83723154240d0c03118e26e524e162da3c0b024b3c50f213423ee210c45379d8f928ca22938cc1f3b117b0e6de0b08a0606848f8036f08c55290b006a637ad84637290903a061b9499938551d5bc0c3db988a6f2709104051d333151)
(br 197
(k 8 14 0x887403dd803071d0c4865d0741c3fa05a865dad0eb39c873ad1cc7dec1f1525507f1cb4c42308ca405f2e23efe3f9d40dbc2e9ecc41a1748a727b27090722903054723dac86e39230f64f94598b982143e5722a165cc9c479545f20fe9cae8da21084547d0c711ec7b7977806de3e3780a3e27113b4d04a0a6f03425a69bc9c24251384a1f731cd4a3d9fd642a8b40c7d350d9413d68dc593997534033983e3727084230d0e6594d1b93d4ad8464d03e9a4200d54121a9e3983e305545ae62f903e5a214d050068a39214590fbc8a81c8195f21b83fc5f22e5b535cc4c89aaa0642a64549d0c2c3fa6839918680a26a7b0858593da28161a135847f6f1e89a3773270901e3a0b3351)
(br 210
(k 9 17 0x2886aa2104e31f109c2407f7b42fb35f140b7f4357e812e3037b41688fc42709db0c40b776ebf01aa6436f8a30d0121aa63282c4e865fb04e8792218aa122d10c62218c5540f096d58a28a3550945a2fb38ec4140c2fd807672685fb0e50c2f24852190a060a9e07c1632a1f180b2700c3d7f00fbc6526b6a1aa9c7620190c0b288b2e241045ec9c24a4250edec2117ec4f3ff4c2816ca398708a27e108a27859912818868185ff43c10b60fb03ebcb46d2188a5fd2116c5b086160fbc10f24fb0f4f21fd1e536bc245443215764357e8869e0389c1bff5afe865213932a3430322c0fd1a189e27a1ca9682bf150c5428c548286061fd81367c9e30ab4a50dfc309fc097146617de0581666ad2943035503081d4c0d0c7f1fd96f689e018460343550cc4e21bb4035557e8c23fb2d17d92a652542c3cebe657601a99384e09b324eaa951ff8ca0bed055450b1549c5f612148063b1f104720f620397e0f9d09c05078502c0f525885514308ed7e4f09abf5b157f432197d87f43048620f50dfd54425882409bb10c12fe109bec2d0deec37c8aa5fd068a262ffbeafd5f95e0e566da1b62c9c591b42dcd0c091cce44551310451dbcd4c9cb10503eda2704a16e6861c88aa262afd2c4da0e6aada877e188781827034e8215fcead80637d82ff928356ce1af430b4123928988a8ca0a9ecec0e0b870428e50d341c9cd0c2f242a1cd0c153c12a184e26b844a87c602c9c01b29da6d4d4355589326d0ca4d6d4310c1ef25346e164e12527f9)
(k 9 16 0x9ca42c284dfab66662aecec294a49c1d310309d42bf4ae181e331d83b32aec9c411f0e41f8c1f0e41f0ec41290a394d053324e160f82cec67128df201a845f20fab4b60ee9d8a169a8609c2c188689cec12f791f8a2f4534f92bf5fc4d0343ed15e8a1381846034317daa806088664a428738a02c381f18270b0078a86aa07c4637430441e54b40fcc8441fc7086e6aa1ccc51e159508a62378ec34453d8f6a23e2bfd0d34c70fe872aca0690c118698a8ae61487859323da981101cc9ffc5db15c4221481e3826cc8ffc0b399ec455117daa93848c2185350c0e08d0c0f7e03e783ca69ddd86e330f034aa199695245154b70a0a42a78611da6a1bf9081d4b114290537025bc9d45f20ab0a18ec08e141f030b4550c853bb903b95148f85b3b11714d0820f915c42413935c4550489c0d0c030899b2962bb074ba078510c23079502a863303b99c8123b07ab20f542123b1f710763e4a5084e663c9d88bd8184a49c1f32c983e1ffcfe628a12309943d1d33510a421051b40e5b40c6e7fd569150c07c24a43c43164a49c1f0a2124604928126ee6167f9)))))))
(br 104
(br 144
(k 8 15 0x6a2080f41f31fcbb0a068706b0e1a8dbe2060e89c272f07c4ea2e203e140713b8a3813b8a8bd80f171458e03a3b6847a5277fc81351c0c9cff3be08f8c06019a82f09d45c42f28a08a2f63dc9806a5104f61ede1228d041391a88390222c3a82429065c3c040f0130200879586a3e4f93a3b59aa439461e563529426a181aa8561383e276ba50d4ba063a9346a1e12078064e2e218474bb58d43c046c018bec950ea8e23ed879a80643838b8d62c984fe0609fbaa350f01052fd0a19d77c3321850a5ff6b00c0e3a80e3e8e6a1380c0e2e1b52e1e430464d97350115)
(br 138
(k 8 14 0x4551bc3b3e53450bc8213bd869ae1054c3c0e89c24346c00a3a021a9e548ec270e9781d335100f5117ba8138e978b60f51331b01f95c9c5345fd9784ea25a07c3a0ff097d23f913c6772970bf2a9673545d8b0e9781ea2821cccc0d1c52c4699d3ac897a93987807339cd2cb4ba72060bcd1f303076b94d014bc3303a8968a2f70e00e079d8dbbe1b43c0c36878097fddbc25586cb607e40c288385e4d3b3fd80ff10fd8021c41e06da81e1990125ff006053c1d8059c0111402af913f474cf270d15)
(k 9 15 0x6bb61a4f14453d19fcec591b5751c541a8a9ec47618d6239a8ab3fc1a99cc50747288fee1c87708973b23845719d91cbfed61052e1d47d1c54231b8151f339d51e1cd433846a32e158a2358d5b65c54043c1587a07271da04ea9589e7dac0255f2e627450f5357315c398e04ede45510935cc33f825ac04356ca52794a11f6c344706a7caaa83a04abe4511c9325533278298e4bbb5541ca684856028e808684726f69da5a09134565d552700e3a238244d551f1644bc5d1b988722954238a97425cc1d39cb8e25fc8091547e8a32e3e6a3b5ac22f5cc96e3793fdde6a2c9fc565d55154713f974d4249db4071ff6a543b685107239a946039cc9c7183e3968c22d1759a82390903a2b52b68083a070351c2768a95b43fa08a2738239b8ced0964ff2971f8c3f25a1cd446a0e9449c2881ff52734d09104472fca144736d080b58971d025cc6a0743404082d6a21205ffa3e3c71aabe425a2e5c1cd1b9b686a4e8a185d4276399b5425f69680383474cc042d2e8e65df31065c246d4c388a87997399c91c1f12e5d041c9065c118ee5e142388f826aab736702a394d07c4ff26a392eda10a832e736775114122683e8a096d012da6a3887266023a0972e8a1996833851cb04d41d215432e02a21e063f827239edae2fb00a28ce1d0d0020bfa02b617f586aa1a3611d54090086a78a30105e97012ff812204bc06e28ac74056c5401518028a054059ce305f6a60e81c255f26886c2f268484d0d0127e8827f0e28b3225d154c39208730fd579c5542f13574fe12134ac3a02da45839991b54c742c9cd4c5d554d270343)))
(br 96
(br 144
(k 8 15 0x790a2a0cbe3c33203fd471b2502385238df21e1fd348f1e46904417f0310a46389040c41479900647dfe104707075040c978c15a382c8dc9db41b999726d47d7a50943ddf8f6568f1e27e8c4ce48664f9f050feca2f1ce7fd54d1941fd27d189fb48500fba71b17d84d4714e8e7fb134a50cd5feca3f920873a7309b86623139042db40d54073d90438b2906942f0d8363fb8a68714d1586dee3c850df2da1ecff66d4e83dc69fec6e643c7f0d8ca2f05a0818482fa7428034f0e85e0b87c81fd2fda081e209d43a06ca920dc8b0ea3e4897030571e1fb991c48e5fa154605034f07b5e2311c9a1d592501)
(br 156
(br 106
(k 8 12 0xad3ac58ff2632a2cac7799eac19db54b16338bf2498de6e0ff6ba5a08581cc98bed5e6b9263ff50c68de11d5fa2b0d591d08d562c8e84aea22cd759ab14c4aeada0391d590d01fe4b1e9a1343a5ff28492a30d0749202d2db5424a1e1d48a5357e84a1e3ff8758507e84f2fca868c36c784f902e4d052e5c2091846868a8e64c06c78723ab2248346526a5ecc5306c980fb0d94c1b1a23752f)
(k 9 17 0x10a4101c657120bf94ee73f81da341750ba5f92e5cc66ae8baffb53393cc673455eaff1fc8ba1d0b0165f954a09280bd551859279909f840e978e426e489cff613f08394d0e4749fe26c9a9816991cc3a0a93f473c9a30dc1067990d1273202d3e7c140153fa24fda327cb219e643405b28bc8f1ff553694651cc364fd137268fb4199c80fb4109a0a13a2c28593ad38d8bec0fa689a2f29cba8e7fb03eca5999c395d4d0721b07c564ff4ba6833a712d34ea3f8fb2abfc1ca693e47f20fa2d0433b984f163a84b8a394d370cc4a118e6acb93f938278b410b6d5518bc608bc7c332550af91f11546764a04aaf9a31ff88fb0e5c43b0d83a6e662fb0ec6507fd5254d08c4d3b2fa514af157c8374dc91cc9d4c0a86c1d3757c8e79347da5a0e83c3fb6a283a4e0dc763a274d1d42576e68ea660b4744ee22ea0b28790edc474613c9bc6d0f0341d4b97411cc3f93ec363fdcc836aa4e16599cc26bb7349eba7234436aa20a782ba3251d43a0ed18697848163c9c83a0e858aa68a782a382ffb69d49e0d650720ea3828ea1d650f11e7565014ca53859c946014e44a4fd2b41f60f82ef4568ee6114e412d192d9412b99043a172e1b8656d8f11a3b934125c8d208ca363993752f49))
(k 8 12 0x663d3b7842691de441230d0666191b3866091d5b314d7050ea04ebe28ac41125d4bfa1aaa168244fd1d30a1ea3aa8f6158028e7204ad8392b23aac791e248b223012fe80233cead88e2388eb223671fc421ce4c0aa86a781606d19b41da687c1f134ecffa64c69083b410342c6d8101082f206e0817d983fa9a105965c9e20534df0b0d012ff81a2701b8a01dc44afe20437d4128355fa81c12113cb4c50f83d0fc9582b716509f71076e29a3a270b0ad7306e2902272b2f0922c25672858a2b1d28c3a27c8547029a08c993b670e93221812f015b15)))
(br 140
(k 9 15 0x3884129441d5f29d01c1283ce86a0a9080c97108be7d78252383817c58a2e692063d81c5d4c079472507210a6a292b619ceaa61ec461a88456bc1976cd786558ad866a3290ace23ba8ebea42491bbf023e4dc895cc12aad9ea4649143f214524cd4c0946acf65491b0325c0cd9c531d2d19c76239b8ad788e5307fb25d4d94171a6b1b170360607d442c0186cf72e0459524cc3a8fa39487876109740349470773e1ecec440b5d67027bc8dd1c7c651c82e734cc0d1d2474128dd1c05c851d74251c852032f17e42214cc0d1d25d408c2c7c229982d25442556e3625e71744afe1080ce40cd4c0c0185d4c290bca918ad44730215b14c28521767ee7942232dc6c21251cf3a3838280506c3c0f0335051650f0ca1e5303490ce2146dd6fc2386c9a3ab64201854f60f82a7b1147170d)
(br 144
(br 88
(k 8 12 0x11c0ba3e48aa17478a3588bfcb1c94f0311a1f03ef14700e4c78163323d283e58e4a94a352b7801511d00441238bfcac0f540705d1c28b241e3e542e8582315a88397651ac806461f47214062fb11d5285019a8512f00607e9b8bf682274904e0708d1f7c17a081f37710317017d929026a27edbf20f916c062edaea40fdc7ea91e2e033e198ce1d4701d1f47e3003471f35134160307401cc93a38b8351299a48ba358d5d71a5935c496ba916425498f010f)
(k 9 14 0x1d0263463f79185da0858824707c912694248e85f1a23918cb4ada02f470b5d1041e54008161a95f2a201410aded840702c3b8e271a2a28228bd8484600dc856276f479f6b0f6120107b0947009fe42393e48925d326bc018d528017f3d8024ab33a038c70900cfa5432a481db5ae3c0b8581602fd4d42e0e05c1d1c368236d2f0b011507c274d09c82f6134412b1f5104b462707ec4715f9a80fc9c6640f97fdac5c3ab2a481806309584e9a208f23d71650ca9a07c3fa36f60d82b65410ac36f7260d8cae207d95041047c4e36f6de120884a9304bd6230360fde7518a296db2e07f57e1a8a2064e088364a12eb836f08d81b2a4998121ba35b4151180d4451118a2e604ae3791d185452e5cbb3381302ba1ed0a0fd9a824031712d161f15812853747d87a1b8f83ec9c2c3386e090bc0ae89fb0751fe2e447ac8516422060fd9a84cc7836063fd38c3dcdaf38c596d6b09006209fec1fb9908c2316446da0f901b58b939465082ff05d6816e7c6074ca0be3b12bc715f818271051fb5e1fb1b7d4d41d01641a70744f73326a8ffe17ece6dad62e09c0bd51b4adac247d1c3acde3437499d667813d054118ab58962c02cdd040a91a3c114167065b32cb88e84d0eaca89587b0d59c3df3a8db4033bc8d46fc590a24766e20db5c11164d44a06672e3d8829d36cd54415b58d41d256549010f))
(k 9 14 0x390c2aa842008b842179f6b05b012111cf1df13a42022f1e2e85f61c80eac88edc5e8e9209fb3e039728547c904bb124e480a98ba9f2989f3937d85b64f9957545c0c358972e764700da08f8c11b973b0cf5e8e6a4280d9ab7e4ec1b088df935aea390802d05b49705b3d482b6d06d9779e12a45ff2a59cd46c02f24860404273984e38407ce09a8ba139a25d826b7e13b8d497e239c4243538808d8192a5cb983d013389ea53a3582135e4ae84203022747c4e57b17d441f31b171511cfe33248040179e08d612104ac3a2e1943ab2bbfd24db0109c47610908ecf1d13893413ac9cc1678e99802a3134bfd610cc475fe9943dd45c6c059aade1d3304e1789c74cc5c144c938117511cde4e2e047a31b110c25fd8b93f683b22cb8591d05cec731bc751c9f1c25c9cbc750e86f1d274704e8aa2921190a6628dac45eaa65156c0a0bcde3a51db01531441217b7806163880c7f210bc5c0433074f51c1c998a2de0b2542e8e2880c420ea745c0400a888e0eb3ec47a73311caa20818486f238883a9d0117eb8d0a217010a20bb880958517102c0272060051d034900cd50754c5c051d642a85c92161068c928e1089a2e02460282e0620a542e123e9e1a836083526a514080878df903d1c810121003b600c085e42914ec81470471d97c080fa88131d4407056c671380427e89f0437a88481630848046c0c3b1b99c3b2702c8eaf909a0b1d93ef81d13ada29aa3ccec6c0c4140847611ebaab60b1d0bd3e0f27090dcce1d07ace1d1b0123a4d084bd3c0f810117150d))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch18 : ClosedState 0 238 (0x200000000000000000000000004008404800000000000000000000000001, 0x15d5248000000000000000000000000000) :=
(br 116
(br 121
(k 9 14 0x370d82362e8a8da5d854d61c06b381aea1e10fce074268c1c1ab62749ca63381c038c964b919c35ec6e54052547d75542d2981443d48daa9328046c64ba81c16fc3a81c6d52938daa8ba010047443f38380beccd0fce118cd0f724eb642068015f5307db40057d4c74055d01aa60b4de12011b09c143c0c731094a0faf05455d107ebe740e86ad8010706806bea61d4b603414d8c12347a1dec145c2ee6d640183fb2091a6c9c3c0f26c85ecba1384227a91e736b21be424e1e1d47c652690aee69ce1fe8b25d9b03e1e0faeba837cde904f441134e736f74e0643c4e8f97c4eaa0c9321e0e83c9c24651c24fb295549c84ed4c894046c07017d88ea4856c272943f4e1e0387d768464837b6424d9e4066a0b80f272104e17f89f25ba935e105c27213d49b2135d38729)
(br 133
(k 8 16 0xcb2aaa138b5dc651704e67caaa85c09f3d55de7403bb85d4c03bf58689e34791f090aa2e25d157ce9360b87709db1df46343b9089475bb8485c7c0fe456fe173b058f0ba0995a986703828345c8f20846333f939260e421cc552145084b93f93836a4a6118cc1f068484e4d7f05775b07cca19cd43c107d5b40e4201c8c5bc984ccd6c272dc1f65950ca82072e49c85546c1a8786ab61e4f5b92716c1c84232ac0e5a2e16db4052d90842e32d778708c272fc430b362e85f9e91bf536134106517da084f56748ba8fd104d66c10f4936e60f4e2a84e1203807f52109c279c1f2adc8d8422303f6210bcd8cae301cd42721798729)
(br 103
(k 8 13 0x12614876543f9dd9837b709b3867b96f0defe0e1dc124d9bac9941b0b253620a6c4744e66abd0ee60ef203c6f771f21d7c0ca37ab0f67138b62dd089bd33743bbb9855328e66ada4381a2f909f23e43b0eed9c17caec9cac2d8b6c4352b1390ee60e461b829078d976379b2700f291d035dd9407ba6e4abef0a474d3076e49cac9b03bd3a6790708d56413b81c1b148eb782935255541d091dcb42cd5cd80f293b92b99985a04d545b3a0b9dc540d49cac23170344e13836a5dd6c2718746559519c3c6c4a9a81e13af01e3a27a503ca17f23293d)
(k 9 15 0xdc7a16876388fbf8199bdc95e7a26563fabc1c04cac3e6a0f82ae85c9583b83fc9dcccc0e3a4d45cc290415766cc507c1f154dcac8c1a8147d742d054772df508c530a7a0b4ec02df852e10f01fd2909fe4a266e03c34149397c7414a4c4c0994c280ffab2b3d046ea0e3a82fd86c3e5c49acc466e561a8147d750443964dc07a1cdc8c668988cac1193e4820e21f546a882261f2e01d0437232b5d9b670ee5a0fc3a6cc5052be1493dc81a5f6f013af11dcb99e87a3b87c8c971d4ee423bf4c280fcff7241f350a4845575343d0f46636150f412ea0483b27f918f827f8ee5a3b9299866753d1304e1ceacdeee463a9ea68ba25c743baac247de42709b6eea01cb474155e8291b04ba899ed3807d8253ac1f69b563b0beea0eedc7d3fa268763fd24601f2613273a806291d074264a0070e5b132d3302a1fe8530a3f901b290f16db84ff08c34771684c9d6cf47708cac118bf6f507bb90aedc825c75e41c4d0ecde3e461dcbb37b9d1bd32615856024c938521e07cb8e99813ad94a1f264d02e5a14878e8148a8e89cee267ae25e97a8d1dc992e03d3962b74605e841d0fe29683e2d04f260140c523a0dba8b4cc0d0a49cf42903a660d94f08b4ac3c1dc864c854b8460eeaba4692e10c99d57407f4ac29931dc5f291d3d0569374dc92e2d8e9dcd71fc92e3575b30a556753d33134165))))
(br 108
(k 9 15 0x3e0a85a6d2505b72168c91b99620acb81e1d194b094095e79c3c2091d896382119745f4b2d6f09cce07884af01fd6524eba032f2b21b87b079394b3829275d4b00c2a168548cf609ebc0a968a0c88ceb09ae8042fe7fd4d0d01e9abe96df3625c3eca04dcc644b87d94321e4e882060c9c41644d2ded6c3d1ce641920882f7b6398f554a49c131364eba6b823f4ffa4e04c9c5f75e26c9c7919594b07cca0f828794b1d61379194baafd8f164c92ca59493bdc98118352d341f06b281e32de26826a5adbd85529d7cb8aa9d094f6329ee756c17d828f932551544ab6328a121cc43b99b84e97361fe4c87750b5726ba08981ad12f86fb068a41689c397efd475208be497588b4051284a1ce1129487b283c93ac8629387f48ae602f96ddb28438bcc3c990e068525fbf50789b2bd84e66b785acd096842d095b43d45377310427f928521497efd42f921c25290f651736e591147401b88b5952c64cc19084670519c3407c26d5faf24eb21202bfc78b6674dc3bd84216e4d233fc287b42cc848680a02bf84e3c9fe47b4c9a61e09e641bcfd6ab098f17c090d0c81869a684e79190913a9a078c908aa59d896750e8055d9b0e6939b672c44138ac64c3a11a1dd5945f024651ff85f611d882976650dfb624257a1d5a73cdb9bd8955505f267b12c4742d2290f2ae626d546fb704f57d8be42d37ed8812d4ad8b4958773211907)
(br 100
(k 9 13 0x45c70143642a7d8811b38d91e754902ace021e2480e9e238b727a3b380a0f2aaa08e929e248d5011d0511c016708e5f933ba8ca0e0388e13f43fa6f2d04fd4701f2efb4901c3347011d096032ea611e640ca384b3b67b119496648ebc213fd4d1d24331d623674b066a68e021e0616854478704b4d0096a1d4c154390e21d1c03b6559d104012d11c070ea7a27880dd5010cc0c00c37552b0e0a17a734775066478726dedbfe252a1c76769ae875321c355f21566c3d03d1dd77ea4439981e965e9cd1c0c519685aa60d011b007873d80fbfe26482343846de8ece08d0ede0f522088f4e29c38181d1f0683a0d02ea8fe01c688d4c053c5c4b04ef60e8992427933305c4b494d83a66de11a5423b11ed0e2e58a4838957b1ec7b07f1d881b06e55ed54327843c9b11c392a0f7b174727c238f894479f11cdeb14f050f647a3963b7923af5516b1250f0129)
(br 92
(k 8 13 0x1d42895be170ec2484f8f6c27006140bb39724e9f92fd81d01455309c012ff892012fe8005bf26a0f9124037e1e2396c2603a8f465ff0ecbfa2e36124e25e05c4d9c471984dd42f0bccc1780898e8ca0999c3a5e560a074cc1d33b780668cf59d1c2127423cede93414c768cb65e2e02208de011d1bc176705c420501eb8d11d92007467b257ad1c17016723024338745c041d3da38fa789e0ec6c17fcd4043c75212d85feb38ce561d024023606082b625ef9d8de41471bccf11c3c6c0c5b0919c3a33c1ece1d1b27808b8a82305cbdbc2f228172f6f9b0e22297864740bb28bc8a4e661d4051d0c999ec031d4847b172f3b12a0f3500c030f4901bbf750e9089be318f36273ad488d1b00b32279b03174787)
(br 88
(k 9 13 0x241d5447950b20e420050a25210077b091751c5e3c3507c249213f44901d7724670d41c933ea628cba82799566c5c0c27ea9c1d26c1fa48d0f8ce131797ec3304f4a087797838024d1f470428e1991f5e943d80634471f0935907012b2048fa38420392004bc8e048040900f5c694e124ff70a03a3ac81280a38fcf82147a58f1bcefb05d631e0565e6a2ed8a783a2bd50592f0709c8ed5164262e3a1044cac475d9f0312c653d848f6666f0d48f2501174090764c7c2111f322e4e8e1e52125bc2f379144527c85d6708a4e5e6f3624c923a2988424bd842ca0b94cbe4c8a4e6604fd2663389dec272f3b066ca0e979ec491485c490babffcc08d9e6c177b0a42e1d11484bc9f207594e77b0d4921d2b43a425eb60e00c1c2983a1e0692053722f791d48c8411bd8b89217007f54c1e06921757ff98210b8f842921c45c17b3f73c9b17f38393e45d12474a1115e421b9271d22fe7075b4787)
(k 9 14 0xd435af1256c0ccb6bc2d5300f5f7e2154cb93d9a80fc6b65f9d4474bb689c5f22751c7c840a72eda6a1bd4d240c670d8567647036ea423386a36021384e13b7ef4c1d7302edf9ab389ea40ad9efc12011b030046712f5295c9e109e641e938d8b89d8f11ccaea124da67af05ff350cf92339ae9843c2377e1a8471d490b6a457a14d492a60a6da92360618b360623b0c234d05303f31bcd9eebc3788e32469fee647b23a98d8bc386f926c652ffcc81b3df389619abdb0dff734d9a83a84e5c1a8d8945ff1d6507a73351949464cc673d8672715a5897670877be7275d26409dec6c7d9e1046c7424124740d836f7ce1d276509c64ce4c208259473894133306a4d1b09650826a19928cb682ecdcbb3b78ce3d898cd921e9ed1a591248cd4275075c1d150f41307464cc6c064d9ee3c94043a8da75012123c6d212ec74643a9ec5fe0ca085da70f5eba71b091f195be50c7932062c80646f6db72411f3a7ffe336cc849c25be4908360fd8368f03e47103164827fb23c3f7322e21c6d3fdc28da0903352747290f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch27 : ClosedState 0 238 (0x200000000000000000000000024008404000000000000000000000000001, 0x15d5248800000000000000000000000000) :=
(br 116
(br 144
(k 9 16 0x10efc5f1bc281e0fd802098ca0847270736f098c82d7fb76c2ed886fd0d8497e2e1cc177e05c287ec5f1382e010bdbc901e32e3294a1e3b1104435b578bf080d8cb9832162b4087685caaf847e7016377286059ec7b47f88fc64eaa2084d4303c046c5f02d0d54945d126ca0e03cb96527f9aab30bedc43d93fc71cd3edd847579ff42fb4d2b08dc60101c5c275b42812011b007528a2477617158fffce2f6ec568d0dc8ee47b42bfaa85cc8467f3d894373f94e517b11c32a7288ab084af2184ee011fc9c2c0113958564707023d38386e4e0ff288cb88e249b3f40121d18a2476f02b3683f6c242b071cc4ea23236b25d8e6a23702d1c1b858713d93fd34ac146b42c0b2b010168205ba882faba1580b17d8ffea3470703c560701e274fe8020fb1410e6da9507a881e2b0ac0ff0702cb32b4127d2a0f519fe8134081c4e561380e56da03ca8ffc64d40b09832a7613c8130109403ea11da25f0104c947fa822c5a28208e862e2a20855c332409aad9c60fee29a0aa3908b6130a21613413ce68351508e9509613cd38273a9458400f783c56826f0a0950c6a23bd4840ca68190f2b03c4e8e122c8d44a5f011b1d)
(br 148
(k 7 13 0x1658203982af9d3046cd40346d0202204d574159a8a20e5d5b2102b27e59c670bc12ac0e0d213044299084121ab6860c821af4087ec2b2d8b702d60ea043443158321b3a2c96c0d9d0bab611974033e174adb44302558750d3451204472fd581d845aa1730b48106e03fd350c75c44c5c13019af7302f041371b30e64f9236b432462502c320121a161959284f2e65d3777)
(k 9 15 0x25274860c84f867b5514c0cc0ae8aa864af20aa86160c83c2521858feccf0cb7c0b094647f6ba0563785c697ae782f6462185c07530e96f1bf45c7427c12d0be2e16a544eee0ef2a27235906d55953508c5a1fd755408c27e96e8af8e25107170121a2283bba9842032bae61cc64ac3faea98ca6d104ca1909951fc7f5d1390aa81923168736d25026730b0ffcda12ee1048e461ec8d5400a5504237b090df910dd84cb45e041a9086a2d071233f839ce7f5d950ba463d94dfc855423918822e919fd54131ed740e12176ec265a2e11823552d0b4942339cfe12edaa84bb82b58769a8390c7a829ec0728bf88a1381ca3ea2a5378c8c840cb0d0409eecfb0af211ca221b8f381637b910cee1a192300ecd513ebfaa8a2288ff55e1754c2b7f8d0fb321451b5a4d53232d1ec7d158ca119a8e20a0ea617ec7b08dc4aba205f6a655054300a261454cb47114e347f06ac88deddc246f158ca2b238e8a2422c95a461454c3adfb1051fa0a07e4b21b8e8561b8e868c93211a0932f6ba11d3403bd91dcc3ec3e44d0c5d6c0bfcd4059348ceaba1e70c6439cd4233ce18c8196703544043c379a80f355d05fc8bfc510f35068090823609a86a0a0d5b1749d2b0ac9c02858731ffc2c7bcf0700ecaba39aec331423fb23bf174ac6654158ffeb9350690aa80bc1108e19928c356c026178a2b02d767ff99047750b314232b99b912a162b0d55431b)))
(br 108
(k 9 15 0x3148c945f16b0858fe509195ea657bb57c11af8be3a3daec3aa65a3a87c11b9d592838e214e54b47d1bbb4416d07219616098a472bb657956fa0e64b023106217660692d4f178c23017022898926118582d980a03bd84b2739a8a983e0d0c92aa849c6118dbc7464308d04071becfe0391bd85357838aa1d01ca2a6665a1cd0c1f00bb60fb69f6ac1c0b2181c2a44ce7c632664a30cbb3f828586401beabff651ad846ea2358d63a259454cb41f10c3a7ff1c54ede0d08a7ff378342ca2074376b81068c92847ed944f8a0fd380e134b0a64e08c9c340d1f517b095b0a266308cea40c74584660f82c42af96d0c2161b6be8266258a64aac57f0c2ad392dec1ebc5f0c2f65592ce7443142cccb40b0290a18720fb28643d815954c0b07c14193147c4c0b0298b88e70beedc0ee287f20c89ac81a051f25094f1445109c64311fc9c261604c2c09058cd98dd6471d8886420dc141bb5a8848e816288f8aaaf21af8166e04612aa1beb8be5cd7825ae64371ad7c75042324c16be02d66e22302c0ebf3205816460f82ecd65ec0f2f90ca11547c65ab071b4424f01c16195533252905f1f670c85925efa895e21304c1b917d45842c25b7c3fa058dcbf723142c0b21ab0415b14d997d850c2117c63b8ef87f430874b68c750faac941c06e33320dc6565be1fd03e6f06826730b0cad92819db6094e27eea4a7735b510915)
(br 144
(br 87
(k 9 14 0x105842c41092cc16091051c642b0705c9f6d0b38e2521016b06e8e0704d5e022a0488e9e4a8841f0128247d716604474f9f6b1244f4a0a1048e9e0fa42171b08e37af4a2091d322591c940b1b93412b6aed1c841330841474cad86c5c130115430e20b8d833af4a004b6416d02cd40795071df28848067c37848e2370ba56b10c0b039a80bab13421f0ad86d845c1c5b4d40454c4c904b431a82603ea4c9845c540acd42ec23f904240c5443f8a994ac32e220994654913011051dac1311cd68279192e23e854f205b8a691e9c6b0a9566b413785194a269b88967110c03a69a368b321b6999280232aadc4048fed56822c8c464aca321864358f864242e01471b0f08e0bfe55ac0c45ff2b0a2346c61e3294a5e3854901605b094a8fe207d3d0c5c1f0d93c0a51abc6257c98795e2893d5fd63181015f)
(br 82
(k 8 12 0x1c02ba54824ac06424adb401216b1855e0118402cff0560e47084053fe2a0240392048847d02c8123b7205367dac05ae8869414010ce36fa0646d0aa224e141b358cc8f7e549093f44702d7447190ba16039211c47f56f0acca7d28f388e131948e5ff4e87f41b12945ce320deadb30b164ac05b40b0480cacc29b816562bdbf0a6b47270f29d66008f811eac2c04ca9ea096d1f6f2ed2813f6fc7c059be40107e95bdb4bf0fca8a81991efc9fa3a44ff1e4ea51e707f42c0591fd4e9711f6d0f31)
(br 77
(k 8 13 0x2c0b95004840a53adc07e923816473da18f6621342c1923958513d8480fd2598929f0a37a38282b8109fa07c8298b5cf842108284e6212db4138590a18123109aca4743d7124196d092e2122490a420a02db4c5ae9423a844d6117084044d0946e160586fb4da7102270b7101d1d0c430080b17a531151841f0cb88c97b05c8e64808adf8190123a840f865c585ac005348f4e309bc288e67e88e516f1452c51191b0f)
(k 9 15 0xb371580e0125023094903805ec2b476b02d92011506e2b41238ba5cca81fb71383e9b3ed62e8933f4a0a3d83e8e08f5a2e23ebd284a11c1fbc9137845c022a8608faf4a07e541f2140e02a3aa81623a0816f612019f0130f976d2b588610f845c022a6237c6c470c856022a0cc8f62218368e0def88e0ca095e2e2a5ffe12c44ac290a360f8df2da120d8b8119ee16f46d4285c6f7c1bc688e3fae57b84022b92047651442f552a0643f232832177eda9fd0f6121bdea8418957be490ac07d4058168fbe011711c75f5091be73541b08e0f908eda6f9bf0997fc04804dc8f921fd6b16201410dd42d6218ccab470cd24b15984c046c943c9510a02f55ad05bc42998328e3d8df685e3b12bc865189d2a106ed0fb5540b039ec8e6ff883d89c1d048fc61ed4a815511d3d0c5cd507bf53fd8d840a0b783c0755e31bc559f07c2a48a24d0a343810b0c49eb11589e863e02be2542312cfa95ac2a4a855090085489ed952170083e44ad73ea50501411c4a16da238bb5e9465128e15b11c4e362e0115430471f15427170b0168faf4a0daaa011be67c3685d2b5870ad86c5c022a623f91c14ed61663e205a141889c2c0b0fa3b5f183f623a8364e03fb637ae3e9b4ba276b0904fbe1503e407c8d88e05825743ff8df2059c5b44e3ed62e1e4a8df046af95850b2151dc76257881df430168e02dae5487daaa1943e0b43015f99))))
(br 148
(k 9 15 0x1f35239885129d64fe02421ccc4189be614591563a9b989a8361921470d435b6a8c0d8c5b4d42c3533958a25088604621a021e23ad841c1384814f01304033e04616f209aba03021084d0b1580d581d6405a388433a042c04342383932476084a238e83484035c4bff0740e4aca0b09cd13fe51928da420adc409a8db456ca0b09ab097320ee08845a82b6860eb0467026c16b264ac9ea53a0086b609197f46d35816590ee48cd1999af810d84707c81627fa9c8b5601d03c228c9fa814f6f01f565b1bf2364087ec73e100ee6134f9902caba704e9ae25581d1d647309896559bc4d34368bf37256106ac126e5c93427d581dcd1c750c13d4e17560fb081f07f90372234703c1607eac4b6f6101f7273471d5f1443097fdda145c4c2b25580ec23bc22d81913958d8388ef887ec5116db40181e1990125ff0240e0c9582c269056c76041d204ff217fa1a7988376f07914650dc2c1fca6a1825b79142c2b20a1b08138fb281d1b06f14b616568dc642405d580f190993dac20b38746c041f0caacc94e8861e82008869a209b80233020480473431d470d17)
(k 9 16 0xeabf550b45c0b0287505c514c3291dd7c45f5cc92ad322e1e0e93fec53e86b85e288256aa208fa1275170263a25118fa123a8245ddfa0f8b21f1bede4465fd0d05ac942ca84e4114dd42d25b5f14272b4329d1aa1086018d0f968a21d02c35d45d7c2ac280b02aa8b4cc20a18b84d27174d42693cf82b0e838fe1384cfa9b588539858d428b9a986628838e19929b7932531d171ec55df00efe3d8beba1a2847288490c091bc9cfa4102dec5c34519ac6bc32c84dab35056259a858163c8cb3944043c51848121ab60485d27a51744d2b5301c5f06a3caaa81d4bfaed27e8b612010d4310c43d70aca61e02c6fb04e17be121a1d6a5be1665ff6ba9834057c5c6cc4026641c922e8bec155c4f60eb21f02c8e238bec8523ac87b208489a8e3e860a62b0721c285153064accc2d19c27f83aaa3988592101c022e214d4420c35909d510ad8070f848bcf82b012573eb662d636de6120582321192899816334081b171d471545582d02aa862385b712ac6c741938be8bef8fe49a482ca211c5c4232008471d0ca7f4719303a02263d8ac4a4747e8430b28867356432a182e021f45c1b43091351c7c430098eb8853510812b6238123e14c749a1301176b0d09a56490bfe01cb616540b03fdb568107c1d0ca73f89a192310416208343ac2038343a8e3e0cdaedff103ad7530131175f4f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch37 : ClosedState 0 238 (0x200000000000000000000000004008404000000000000000000000000001, 0x215d5248800000000000000000000000000) :=
(br 92
(br 142
(k 8 15 0x9025a8abe754050e082e1330111cbb0a981234fd87640a7ef84ab23e0808aa1c8460808241f63e753c23e08241d26932812f0115435b1d42391904ea5fd2f81b433f55124510933c048b0d4925e6a8e8122c8095828de1583e4970568e3e124b8df907ca4a7855490263a990102492af9005474927ea986a4900878e31f56c0b993547d1fff8e8c24238f84b07f8583e0b3ecc80855a349430307f0239a187b07d950e8c02c7d3d9dadf1e383b05ad93c468cc152d91b986f1fa687216f63bc769a197d99090ec7b432177)
(br 147
(k 9 14 0x2b4ea1dce4823e3b8c8770b00c054429a886402c7546cc0c832a3d2c25d8ef660756572a2de1384c508644c5b02a881826230285123394f0321328c2c3b299831770ca6f775b278aa2aa699282270e265378484d6f3f771f04205bbb29bd45ec10f244d004822b021350c06105bc5c7415270b1bcb337858773308405661340409776f65514b00641652844f10ddc4301134fdec7c410661880b8db994644507cfc034d87d64308187dbc03012deeecaa2fa07fa417650c46406424de434f10c547b05c64fe04008fc3fbd524c86a63a2ca6c4d20bd84103650ec0204c77379a32fa0069e3e12c42b62981808b32305433195906141051f3f512b2141d17219664b7584d4302ea60246b8ac81080a89182e7d2898a784f2103b4d2100a184d0e944041d435b1043a2717150ea420ec55362f0e008fa012b00582092797e209ac4fdd5050240262de00aa3355140474c113524165475405bd4c41194dec975026023a7d43032f)
(br 152
(br 96
(k 8 14 0x28d021360484338180808c8e3ff062f602cf3205e8e8f9fa31702d022109f679927e8c5dff21ff3467f911c4b8bd541d177fc83923bad640c1fd82e01030732e2f2302ee62f476705c17a7428234b391242f17474d16682389320623e9092063b9bec4b0085f7ce400e8d242e8e179200954612a8f6b62e7d1ec473319c5e1f410422efbae11cce25aa9c8722c8fa3ec2090fa3e8e2f1f3a30c0b335514d46a7208b21f4714d8647cabbf4611948eb23d8f97f45c6c156c59fbf2f048045b12ca34d00c7870b082e644bd9d1b7e409bc3932a276ad2f46efd03b462105e420f99f1715)
(k 9 14 0xc45c17aca1ea4558505e2e06288513bc2a987d2ca1ea41d852b05d7c3baa92441170333081065f6555439105b6a6063e96c259c8fa320743f259074c4bd846b1f46d42f62e0f63e0a16cf6650cf68155b07ce387b4d0ccabb8482f429a90a420490a42b64b87c12490fa2f49530310a423281425dc19e5c972f09aa7973352e5f364b8bccea49b05ec28206204faf61596495312f09176f1bc970472ea21d2f0252c40aaca8951065c6f4bafd484b71091052e258e818b89528c0d54333d84bb85831091f554032cf0a6a2dc170a26c25f55654491247409249587d1cc75254c0c870071a8b2043a1624ea41d03735f05f36398744ab995d5846be95aa8c8360e818413dbe848f8ba38a26b9988c289587439db030bc9a2c944ac460b25e2b150548c8529a7ed6c84143165622e6c3edec9412b4ab2b07cb6de0f8f62f6fcf1342b2f5313a2f2747ffa67b216706604611880b310999829b0ac8a6625e0bc663959471d1701))
(br 157
(br 148
(k 8 13 0x708797c1303c3e1337118970f28d6cb326f3436c2133b05c460784ced94090671703049d8c2133f03c0464309f81e02a25603c18878182daffd8a0286005bd2e00846766e2e1630a8c16048ec3bb90ee06c36e2280c37016701612109db28c92e773284ff81b7a8a5862009d944322180c930e8b8061700c19174fe8970c8be7d4b081d8d83a622e0057fe25e28750c2c950050c4cbc084641dadc768d6cab00c1d17d505c19a9216103a760b8d47c1d8080c2e321e0ea3a86c71a8241b10c3c1b2f170b47)
(k 9 15 0x12cf70a3e80bc507646fbc63d82d54249725c5c2304ed8ea230a247b602ddc24d5078bc080fcaaa9aa2e0fbb612ee0a7e10cd6771545fbe8b9f91850b5e15dc173f335b05c0f0e412960051fb3097b770930ca3c680f7530456473041486123e0b9d4ecfe3c1d5ac0b0117005bd8b84855330045f5c0900b59885ff97f407a541dcdd18b85fd49c30162e3a0a782011d315544707667661583e8f3207a5447c528c75dfa11dd4bfa2fae05e8e09178f430d47b5507c51010f0f72a353290809b2aaa19f8d865cf04c74010043cc2460768c7709cd9d8ca13fee447a306f276124a88c21303cc2134fc97ec51013012f751248dac23d1826020e9bd457f6c1dd7fecf232148d1da7e4098085d14cd6c54b0924516511c6f11d241346809982474136b8275202da603aa19e6a9201bf0f0ec0f05896c2120ecbdd45b24d84ea0cb4d4e76662e362fca6928b28892170b05e0b330a602263a0997fa712985cac2882c25dc14008584c454912e2e05a48161b015ff8166711e2c1f65c528c0b1462e0167c902f460eccc3b172fe8127e364c8028fd0064d147485013f39905766929f907cbfa72860b8ac322f8e4972fd396e8c010743fa619af851970cd4815c5afd1b0801a32fcd43c458089fd0b87445432f06f3621facff234b0121e43470b3103))
(br 162
(k 8 13 0x3e92af6120720a4c98b980af616259f4ec3b91b6c0c9ec8c23db8111c137b0a677232fe87b0908f2a7723db053f0242e431ed0aed1d8ca86119f4cc0b134640b27097710a145643ef6123290c8e144e647bb144ae1423d08eea2f6467eb62383d848ec39434d770b28e056b219ec382c51f097b3f8f0cc161f50b2a3a8ba38270907da73b23ca936065f4245cc405cd8c3472326c6523b0c8cbfa08d940b47046ca0c42d1cbfaea8612f4efa510ac66511908cea0fbea386a4230c8c4775433f1b28cc2130c40991f6d4c13177d2886b17115b692248260b171b02c12530b98cb81209c24143b132e61662ee23b7c6105839df14c562394cca5fd558dd1b388a119c926ca1c8651b1cd181b93492f0bc6e0d8e42d1dd4a3774303)
(br 167
(k 9 15 0x9173b82e778f07e420f11c1e2e0fefddc540092426061fa1cc109818b91e0377050fa1d00614004bc9f22159fe490b9b19c530b802b23f1d3b9c818ee5188e2f0b0482f750103006059da583a8e2e2a86049e50e3b85c548700133a72487d21c87331db94714552009944f267206a60f6ee12049e63c3f0089639a38b9dc5604048b846ee049e63c1d428e439133b8182ed827df0bca227090b80e8ac4e8e1233119f83309771e4238b81c383b4b2757a73471cc43813b81740a19df1439a18ed182607484934086e3a865e020bc0419cbc047e4225bba88a847e304723170faa21721849f80f9384bbbdad800874a24211c1204998e846097d435b09728e3b78240ea3a48ea05ede3a66020d41f202d4203aa1e195d4017d1463a0977e8127e86061d42ca76506089ed81938063204e6c1f09b280f79818cbe81d6081809c2c32c2762a960573686097b02c0f82ddfa860a808398ea9b5c756b04e767df321fa5fee08181d5337854251c5c6c0cce41727ec5601590d4016b1826a1a80f0878e239025ad84238e64787eb3fc7708c4e8ff6a8077c39025ad842c0c07ba94401388d70143033b85c54019a85e1c09003c642a38ee23c3f43b8ffac2bfd002bea6720687db37d0e179bf3ff11c272f6fd848322e219dc54219dc2411938bbdad8470102402354043c0c15239dfa04804efd034326c4b0b12c1584805f464277b171b31)
(k 8 16 0xa6d989a8474298924470a8a262021e23892012311c7d511f84ad811e04056c29a3c38230106c7cfc84a90bc131d004ac14a313b1daa1c8488e2b0e809884675355b6021265c18cdbaf183e93b78fc04e6dbf1c03821948faa710c5827212a60076c60ba8246c090fb4602621e0611811dce9c273611ce76cb6a608ea6fa11c7d53c19b11d82ea360d84c141d94cea360d8140d7c06c0a5e0d85e0a8f362388eea23b7c9c8e1c4dbe82c87d8424591dcda38b6053a88efa238045b1981233f04f521bf232239f8194b2380c08a8b806019883b059360646378f617838e4090830ede386209eecfab7ea00b7b3e98e3f68514b4d89aa7016638ef7c60142c05e2bd8057b7d950977)))))))
(br 87
(br 142
(k 9 18 0x870075314d6c450587211aae33546c3c9e0ecde07248c9af4680af8870708e561a83808af4680af9fa99425f0085f63502402f1004af545f16401d52b0cc591261d3c1d4c330fa02261e0a0608120704840fbc8485e022ab61cf446536848da02699cc06e77d7325a368487d590f80f484b00b6cf8e6039979c24a39952f4604872929625f444be99e4fa1206db5247d238093f4731e7b47d0fc8665a3e8720e120f80f4851a38f91e25b6cbcfa3f44b12c2cb60115001051ab5e1f56248920f90929e3fab53077aa092481fb901372b0343124b124f8811e940fc6d611fd455b4471b48d2c90c788e2a0214e13652486e7306d2c65b42c4652c2c1f4704d5e75c69640401cf1adc6b1248137d2380c087892e31240c2f6886607a703d1e4687c0d04ca1641c3e8e020a28a1f26514ae1031904d5e5987d13eb8d3547c057c388a8a50f0a8d8e923f40f8c8f15e590965f4be63ff08a908ca924585e650a91d64471f014319ada3f838008186c1de409a086a011b0b21301033303f9a03ce63207008ff51cfca41900d14860becfc1142d8173190869e2997330e402f36ccde820c99832e60ec0ca343970777)
(br 147
(k 9 15 0x2f81403310fef540b9f81f90981f206a6098511f09e681361a1291dc1ca85454c38f494d84109dc2c3151b3144031c8989313288760197c4fa6e409a197ecd94030be2fea8187e2e0b801052f8183e54cac218c6cc4f5f0ec64265b8b641066e58545bccc1c47c768219a5282163880314afa0b283f81148c85f1f8b80c1f8b8be06c23040de4e4014fc3f61e90c3d21fa085833e90ed04641cb880a770365b102c326f10e5b2102f9c8283e40c412961b71e40502e77050087767f8fa6d87a4050afb17d85d8457e85f6f21661873360d40c0464c41c1300534560b60ea70e0660f0e2ca68ac14330074a1f90ac2b810a4074a26071820604de535650c790062951610ae2c10c3f29a07e51606ea0054cc70054c0c1cc4bc1313c2c3351104721ca8e98410b01c218987f416720c40cbc2f510625e5110a53361785ea22a17a0f58160a9354428988a31a1339b36109e295f0fec152bf47f20a97d4e2ccda6899414dac4620e00e944c4f09886bfd0068631eb2f7905a150769b36410b098ee269884d27eafa88314d0c53c265ede96305e4bf910cfc289880e7e328c44d3f435b0c4b66d0661341169b54c310785f414da983e414f243ff3061542863f1880ea50c6cd7de40c2f80e9c962596d4409ac80381b2e6a9c930b2023f6151711428fda4cde47e8e3eb4a01f961511f1424b513141056b2165458419070f30a28d398e276b4b9b297d)
(br 152
(k 9 16 0x2e51bcc251a038072409026340ccdaccf99204b58131a00724c99b598f0250e210848271268824293601fa504267d0e561a826e7d641c3e1201472908f3e03c380e07ce4af7c186b20e1f9f007399f8f09008b8411c8488e9211c7c93aa008020e288e48e92a60ad048e008b751a084ea948012b11c7c185f53639593553e3e87071703050720a239dfe3943a988d4299808059f009491a1f5682d0e27c177c8d4f8ca30c6a1c731bcc31a87c753135aa0a064981c474bc6852051f01175f10e530da6a05090615f5301030650e0fd93615be83095cd9f67c05030900583b68140cbe025201a1c6d1b18e061581c057c0571db4132a1852c0b00afc08411c873b73e871be039f4aaf828b9884711c4727e8299a3c004ae84f22a028534fb27cc5cb6c29c85e4742826cd1bd05c209c2826f21051fa3197330109fd11ab3e0a821dfa34602a59c84818164d057361219a6c042b0ae3c133e8197c028485f2b01e94106f9032fb291ca453cd9042f4701b6109b6a04712691f24179c91e7e3c5684cdf214cf9ce04fcee74426a3f527927088239f31643913d153192a66f164a4c9970b2479b07d0784d109a3023cf94be8b29a2f05030394b4d082da2fc9591c5400b088f463982ffd1cbc687da31f5f1743084124b88610f174d4c0621cb57ccc5321c6621ccf6cb65a38908655300a62e2030907144ca390c8bf260c545bc0489a195e31074b77)
(br 157
(br 108
(k 6 9 0xef02c5fed14451cf15e99b9efe3031d4530e40cbe26ca00ce4de2d0be320140ec44397a30642c1c510c41c1c838336214cbd18121e048726543134b)
(br 144
(k 9 14 0xfa07dc48b332b03803f34e3efa2b67102560097cde0f95bea88565e0dc7c49cde691ee28e0fc0c7525cd82e5f11cffb4432f91e8f76330245f0108e23f984c79c2360d4fc651b91d0c0111c5d7c0e9c719f88ebe178ce8e2388ebe3fedcd23c2b03814010645d7dadc40fc5f68d638640ccd840746814861b83e8e7eb746509269b7d1d51c330d60647e308f2a23f1d8976509d4ccd4474781f90317e112c661d47d1e9c0fc91e377100c1b3f330320fd0a366e2337d2587d7147610f11c03330ac795c978d62f23b0c98372f166865f47753342fa9ebc3531190731d661917261b32dd9c176f3700c0fc8bafa58582b5bb586a37051c32e861d40c0cd440df4434b194ac3cbb5981f722e52ddf607cac0e31c3f2976e00beafa481e2368da60603c8575cf5f06a3e6503c865f33184ce07ed46166e565786c5fbb0ae842cc3ebe020d85f33a70f9fb39469308d1b0fe9ecccd95f4010ad0cbc1b97c2c2f0a8065f65434b13)
(k 9 16 0x698022636408b88f078b84b1304c962d027ea02609fec2f09f0cc86e2b0bd1c5c540f29c2c9203fa96499789826a304d2c0980b8c124fd04d6c6f3ca5df4970789627ea9cb6160ae8c094b133fdcc824d287e8c9601cbc26b619bef0859d1b086e5a4ba49266fd85e4b2fc89892a5126bc1265f8c130927e8010b99ad8130925ccdf5ff6248dfb124125f9133fd9464b2d86f4b99bef0a981a1802926920d814043c77d809d78ecccb404ebccc13c100733af04e94b71c4728a495e46abd1f67d015314c530dd5f25a518fbc2530143030e1432d0a6860f808d8d605219aea55303204e14315175f02f171512fa600200eda999af818018082ebe1fd14c9c05f611d99a986e5fda5c5c0fa4b422c040c0c818b82e0492e6606fa02d190fc8182a2e961e2640942802bed61ab685f4b0f030031b114062b32866d8961ff8bf215ebcc8b859886611e3d0c4310c5a66b62d84b848059e1e364b8020e1695e6d8269fb8d015f53146662f898131f0087828a3168254c29e081613093fd813c10ccb7850c0c4b81897036503f721bf49592e05f7479a1f07005620f02d620f07f99a33b9471725610c7dbc4217c0c0343977d173f)))
(k 9 16 0xa3679b0b20607f57c64428180671650a40f2ed9c9e6c1889cdce41646c5971650e7421d5cd0a27679b00ce65c01f236060520604e998f7236ca00b9e1fd182e1fb98aee40ce44ccd3c83639db1a8560874a06cb463c8863b098184984cdc0c5257720d813030a46ee437990c4d5bc2c313b862062b0c44dd09582ebee603606ca3ca5e84ec64cc2b00ccc39d0873330cf159c0cdce84ce57360be3eea2c81f848d899983e2cccc4ee424e84a49733716507e06048363f18cd8b856a10273f2b9b295109b51158cdcc026ccc4ec65f40c803975300c560b0e014049381201356d0d361439649c6f21ddb9a36b04cdcd4c0cc4191b82a3526c24ac0101226560a139640604804ac6e62520c3c326198a40994cc95852007840cdc0624e39c11ccb40206a6865e2180143031721b8724c246b0adcc432f1500c2e10ed62e37379a29843b98185303008d8b8b61b02ebea67e2d8a62982d7317d59e42d009bd182a17bab78189b0a803535fdb99f45d0fb40865e2ab6164e4370c8ff4532e4dcac21ac97818721fe8a62e40cdcac5dc405e6e1c9b3f124de398c836054c84973535f17c56398c9f81fa99e46f4639b7a18199a3823ed76622e065363604ee4320580f9b90c8d816188ccd81999360599aed3bcd897a52c5dc174308adac11a80b07ca5c5cc4cc0ce4171022ebe40bb83b4c8b9dcc40babcdc0e45cff732328bf850c54191b8b9028197de4175081949331b006f2059b8a832c7158a5495f9b294b)))))
(br 82
(br 144
(br 116
(k 8 14 0x72711da29d1f0ea9a3d8fae88e8113937424089cdcac4e8f9ce4d91cdc2c84dc744b31b2b6d00f662e48c56ca0f89be7074729cce4d86c1c2319a88cca83eb8994270fd83f4333e9368e4f9ffc233880f361b07ef388ff11e9c23de8f881b3159f576e484551ec2700e890867378f81e32bff01d1611a941e07856424e130b19c4ff0ea8f4e791f0da2b270a23e1e13194fe80e8b00c562e9b8581e27f815a88784eccf23e1fd002ba0324766560587d8a08378fa883efa08dd47d1f075135f5ff21fb215d1c45d0304f7637c90366460e0183c5102a9a5ff47f87d7aac8a24609e6a849fe1b4659a87b32b7f0ac19e8808812b5500e06fd4023ede548e6134fe8261fd2b6d0ac06fd4823eda06632011b510f25)
(k 9 17 0x5d002925c91c2c4929409009185ae8460640e47dfa90495802c248c7f2a8267cadb464dd9bf3e0c81db40648cdf22501216b02b6d0da46435e10808b66d00bf84cbd4adb4e12125150dc374b0ac4c59818dc5604e5cb30b2ffc686d59818964984d74dc8f4a5981627c8653fa0ce796605a5c6802a2462389c472481824af018061603e4263403511f105360a80801c9005b49b0083e4017a824df2d6529ad0e1f464026f9850e2125f8081bf847e108e0980b7e41f279b840fb28464b190df1b193323fa8130b25d6405b400b690928789e22cbc940581c6e121b80d380110a96042b7d0bc4a0e0bc9ee20cc0c7d0125d103e0200c09f40f4fd201e7c06a50bb4a03b261dfc074f85564cf81807c9874f8505612010269442809c688c2c3e037e0dd7456075505f3f2a01e140242d62e824008deb807c88ea41313f695ac3c1f2dc158597cf8161f0f034117fe37da847d03d48bb4a6ba947517918008bee9d4a3e820fa1c2ff40c23fd7725033e0483e096b43caa781e278180f9108092a382897034385d1f3f8a811d6e042c010166f97f1500eff0e004547f0fd282f7f876f13c0dd0696bc075187dc65db40f9be54a4297f67f903f4a4f07dfd1fe2383f4a35855049f572a539267f9558510b4b80801517f0f31))
(k 9 16 0x2a6208c563617674262a7e18bf8396b4380f0a03f62a30db61cc53c0ac6cfc0fa3801368ad3a0f911ccf835e608760200a5c3e5ff1b12e96473115005aec398bf878a9af2a4360203c14231b0a9f887057f042cfb58850787054f210fe45310144a769b5fe1c2148256fe7e01c4a05870542b6f04e0e514380e2afe7e42b642807950908e1ff5745d535b0ba7d091fe55605a514d14c4270f8265904d1fe0d9d81c2e46e747c1ac23d15b04c6ea53a599ce0464ac6681cfae62bc364a5604d4a360646e747d747d2ccaf252b2bc2e83f79cfe0ea66183e820648c1ca6048b3db230fe0ea63e81cb7411d5be0fae9ce0e8e0ad61042b192bd7f22ff104b915b2866274ac8c676c6e54330566607ef38b6118ddc8f2fe1d46c1d51d34260a3e26c3e463082f9c13adbf83823be87b07e88f736679232ccda23be86dd420adbfae909faa80704a11ca2aabfddb2b07d5fe80785c9550bd257437959261c14272e84a5619854feb67e4b8277f02c9e7f090ff4a238f8083e0b14ad68ff19fe05d2e888237d464d87eb3fd5e12ba28c160251896163cc38245192cdf2029e388727d19febb464b26c1925b5d2816398c92d15565cc4a516c135203b27398cd4958ca1cd4ba22b1b16c52b28d8480574fdb42ec68aa4624c3866ae939462ab9cb9888b28839fa997e27ed562ba90656d092bc037e360023605bf0ac3eda7e146fc55b68492e02620fc142e92c2c7d1f317f0da120cfb6538b68046c6d870da12013f250f03))
(br 142
(br 77
(k 9 15 0x8efa4901d4c0c4b808a821126945d15802173ed600c784210808a85ea7134a501e880701a7e9328d5b11081f9f1080a38286d1b594921446dc6b1204ca9232660cac4428e56a6c260fd826de28bf86677a48ac64043ca43381ce302ad9083887a481c382b6d01c14050661e07a9814040c0c95adc16368060407f46dc671d88a228cb8087949f847228a3810391e671fc97033e0480514556c1da6dc515956071b478121fb07e9fcfd544b3c89a73518164db3fd2d544b010bc8e1791e8c7939a584b0b12c059eac4b0dd1c01670bca3471c4efd15a5b6c792e25d266c79238132e3e0e4d80153ad825343fb291c7df40c3f01fa4783e7ef74e26d2e9a018ff4425a042d1e0707df69fa456c68fa3e0f924021e51954fd942590846022a518230b284dd541b478dabb152101fa6f014729431363736b98de2887eca461fd94a2fa078144f36a1942233f9d84c848290cfdec7c199f5a206368a43c0b195b45502c0b27eb6d1a1cb897653d8fa979b00a51a1b282c053ea5dec7c1c3c8a817c81e9d94c7084566d740cdcc0b39d4ad86d73810e3296d0f1977)
(k 9 15 0x6b2b0012b04d7414da06016c45f355f4b43cdb46c75029f848780b550567eba0585736196ceb41c2ffb8c07eca5fff171cb8059b4fa07c7621e07d0fe3b10520497ed11faa03c0f8ec57c15ea826af46836467e06f156d0b8101fd52b23c069f5d050129056c68f63f1e02c5e058bd835e1201155b00e3e4fc8f75e1b07b8b9d4b8af415d8bf031e5d8d9faa8ca02dcd9ccd1e43f203b8a28af0b15e16e636cbaa88f450ffc39d1f69683e1b514e4073a8faaf1156c7d940fa09d42c2406e829616238f9f43eb29bc0b4b97010305432f08d87e5b19c0f8c8b5182b5f17c0823ddb381fb440978061623af43ecadaaa1ec5f238b02aca055d9bc7c04a50c0b1cc0947854df3a3e08c1c2d8271cda321191a2e8648dcc261702058a49d090f10214f6aaaf8451faa8fa1f84d390b5d05f20fd98384829165d07eba7b1f116099d7d08cba0e42b1a7791858160303ff0b235ec247dcc1ed15cd166f97437711a06194e63e9ce2c3a99dccebaf5285e769a32896a313d75b48b2580872932e068608b2b01d0cb42bf55c65b62208e524a502609f5d7a976c9745e48081af8c702838ba072d01c0ab64b814be0ba260a03af96807451c8ea0747490387192be01c142301ebd7dac0522c6d07cb81c04b101c057c0c2d00f762b1043f63981f9c32f68bbcedaaa0825b163985dd1556d234240d0cfc194de121762fb053f065738d11a1ae87b730e24687650756573bb0e42343b2c5838119fe880c0ec1206da1e5f146da4f43977753))
(br 77
(br 147
(br 133
(k 7 12 0x12c469b00e0a8f00ed68f9f07ddd3c0525e0e230240e334fd3b301f453b8fd6c51294d85617b8c798601c560a438f3ba7b787e0fbb87f1e048710943025dd3c4b2979007859f1431e862293cc40753944a4118f865ad49a6c651f077709d821f03f4e0e513f7d)
(k 9 16 0x625101c5b2f0ee9ea2a605e869e17bca6b04198c800a6828fd44ac2f288a24382c5e5107fa68612ec38c918fa1889a86f210c49a1b2b6ac4a44310fc45153c11e432bb81feba28beaa80f8703c142f039f50d244f0c41c29b7a882b517d010309a42018283230962467d0777184513308c1cfa7e1934e05a5818de2482402f20382ddc0b3f5b4310e211f5542993f1e122e24a1c852b0305154120bc780e7d03431f40eee9e156141233544960630db42f0e12c3fd048a29fd67818da178797c80fd26443455310c0bc2228f27d775514c193e92dddad6c4f81a1c05774f31028d981f65646064acf221c648c1c4794584510c61c8cbc0717823011fa8be94b8885872784584e17dc9b084d753417155dd1f8221cc43ebba78312f2694b88219793e417b7858ef8e144bd4c7d12c27135d4d031448113a682666288615d4d09a584e5d1852cbb517d2b9b2cc10e997832909dd3582ba057363b8f8586fd0fed440b8a4ac64770ac6574071214d438f08544bd8406577214300a689b820309a864d939782fc75983bc8710b4d8561c47690a697a1c786143148762e4e7709c162b514b150971e3894c43020f8ac3f215100696330460e33cd03fa33d3b307fd10e0e0fb2b05f02179381d0c81478a62b0c8862b4a8f8380e1f05f2422b51e90a31a2541c7c2b19b36102c132f126a60c918930fa1aff465b3077907e13704068600d0db63c3c808865e218847fd4d0cc0800c4d350c9c1f075d39))
(k 9 16 0x8f367b032161266cf6573e09b192b9f8f05c522387ec96108049a7105d1e3ca91990a51a555403f48fa8e521221484b603f70a49057d23ea388f2a12522a70cc340848bb58df170a61423807473fd88e0f92900ef6039c8b84c7cf89203944470e41f17079f2b057362381ce5740c174842f3e1270a0fb3f73cde0e15807176f51870512ca62394c39a3d112f460e4dbe94605eac970207150174d39239364714ce40c171502e5e7d0551c3f6388e48e136f672337a51cff626d1c04b9a64e40c238b8ad19d24d3890a3cc131e72060048c8f17154bc90fa337b4d87b33850cd1c17048a73884bd857361c4a6140ad2d544b05e97a67b17390e4a717478f05c0e7d05e6c2f2592614490ba3877a5e9de7460b8252ce40c08e15377e091345e1788f7e1cc783e447d117159f430ac860511c5efa51043811715066aa4d8b811d2a0ac729096b038d1b6a1814790c20e513909136396d828b81cf80363a544d81828bc3988073c9ec25f4d4ccc0b21ac48525c9a1f6502c9632da47860ca6d434d28c731926d8a0e1eccb464b43231b4199501923679b0c2d3537b33551ec6505b8885498962a869a2e83e9b0721425a68aa191908f6191954c9a25de4974b02c03c299415edc44b030977))
(k 9 16 0x15614550905dac11c9fa92269584907c955740c2f2385f60bc68072151c0739730fa9a0985f20985f2da0bfeda72ca072cadaf137c84d27ecfe88920109afa2fb104fb1a1262c7d4d230503430862e024adac4d0a34129ce62cdf214e73173e2685602d60662124430a1701c92060a2e62b2ec578e2e630e3e944651583856b7470e4af4295a490c511580e45934ad246a998e5c2850103036c3118c5ec5187023e2f0b0c476b231cc470728c391a61918473dc6eb80765145ce1d5f3522884d611461cac33145c2df2e061cc4ff4bd189a4b8fae71a2b6cc8fb50c611444b978d2f5364d2318808baf8b10701c140b526662602534c4189940a12ba2f9b48b2d0483b986f0c41e9c0ccb4aabee63e97d965c6d2147b6535c066627e346239a052ce554029945f65a25473098bec14250ddc1581554209581c5c5d0c41ddc03a184d9f0ab3e4ed645011935b50d7402bd87d5e91b283bb87d0110a9a7b5d1ec1c0283a89fad8626d458de4d270463b4d7d116720150ceeca0e1dd95166687e26154da86ee9aba038fa9a22989787e7709cc5440c4b2881c5d28cd8867717d812030054403431f4a2be778d00c86039457c5d03bb918073580ebe56629e27866288380c7eb62e805076504e075b01978560ad240ceea30a09c1c4584d7534075100c2e5f361240c077739877f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch62 : ClosedState 0 238 (0x20000000000000000000000000400a104000000000000000000000000001, 0x15d5448000000000000000000000000000) :=
(br 141
(br 140
(k 7 12 0x955f168d1030be2ee231cd86c745093e4b63d8b4cfb07f8631559fa0a1a9be435bf7115455108da180f1f0158c0db86ec746429036296d1d0a43c7945a186a290b6e2362d212709c21aa9692a6a4d8baf8880e8d829723d8b47b16b3ec1fe5c9426573a71f69)
(br 133
(k 8 11 0x651606d36b213a4da5cc09194ac0f20ffa759190af36e71a2b82d498dd28350903473698f24ce6371b421681f9d301fd23fc570fce9928e238bcb482134f59862560bc8b61b098d32c6a2d10c7d0d1941383ff2ce6d31e399f46e847c432ca3410b98f83e822b8644da34343f1e41cb13a2dba5149d191b032360c94928421f016d06cd223f043669290374a1e2de4d36398f9095a9b432724c6284a8634a11f7d11)
(br 154
(k 8 15 0xb9272b95427055d7a55f0f4729be90f43d8c451718c2e398c6235e318692bba8445c7e3c571a42700888aeaa3a9eb18d8010f0949c4315d5e298f93f4012fe7eb8049bf4c6f5f5322ebc360da1811d330446beeff0e552378751f79d34fc8a60d4115f53af0d8be87af4a088e45c0c1fe47fb2995c57351102127111aaa8220fa85d5042995e1f200a5f26f519a83eaa0fa0b4886451deae6a1d4351d21273d5b)
(k 9 14 0x6f1710c6ca5028022e060c90c4e10e9494a463002c646819c8017346f1a064a0c71a0fb0ae638d6718c0103711b02537671a835571fe99a658d0d4711add8aeca2336b232c7c7a013963e4a0947ce41d7d094253517c7a0d40dae4a3a00c9da5cc348d2863607c1f791b8e83c8e86c7d043504928732709ce63ed2060747c1f52928367a2194a4e0d6e4e63ed253460966c631f0333a7113ae63915cd219af4fe8732534a3f5163fd0067212ab89c0040c75a401b49bc7d0d1f01d27f72caf2507f84ae6331a0656e31b98d9eacd38461558a466a119e68c09012a6551463f967d02e43cbc30506955172512135d118c7943c3270b21f1d075a40d28f2c5951938880b8886149549c1b58c9f0c11010324361828864e1e4030bc68e80d1a09c2570236e56beb4c69290e6d257f107d926008e843271a4053f23a8641f609cf44369ad019638d1ccf446b21490e8d9c00a887ab918ca2479604635f4cf33b4d422909f642348450c9dc46d6c2519ad2376b84237d34d98e3c01129489502df8996f15c858c0249e640125291b052c3271aa5305018086a8080200f1ed819be524a13a54b7c1618ae2bb07545762144c60a27211a6a10331808df080a34b0c9c7d0d23fe20241f73a069044557670f467dea8e4fae2360d5c6ae024360a06208641ba5292504e3a03a527aa223564293d1901a70f))))
(br 75
(br 117
(k 9 14 0x1743e0f838751f126721f077902a0e6e07c8c8109024dc1b00bc8780a02bc83e07005620087bc8871537bf2122ccb7900d4580b580ecf450901c6a051523a073a8476e54a6808810fe836819927215b027d19d0f64e36026141b45274d40b2a1a8220a09f63ae78d8149c85542a848b40d136040684ce8a80b795b9281521351d51e03a3c247b6d07cd41fe56c75a50a90a2ab8021e8720a04809180707da2c57390b602425a03f3ae2269ece6c2bf03b720e918c29a118ddcd6c09388e46e08c3e1a574e8469a4fb0146fb0bfc373dadb580e7b8a2a2e09db427b1034040728c6c5b2702fb60d010902b6d2709d540d013040d017910a1b4abd62b1b273344602139e0582e35150342e8683e404b9006850ef209f67b0116c3795850901a275528c4e12011b990c115a1006fc233d8481a3a9384fa206ea81a02376e1ec04370f9e4945c83fc4fb158b29)
(br 107
(k 9 15 0xf60546c1bbd75084ae2b8245c07974123fd23deca66c1b21f145dbd084122e38884851ef0424090090e3a36524609cea3dbe9487d0911e294e27c8eab64a97d5c6c0da7fc275b877900f7a7908fa117c9a377a5e8aba8863e89ce22d02ab66a430e26e2c0a828e22d0121170ce4e42854150d086a4d4873daf94f080e21084055b431e442ae0d4b51e5e8aba86a0f2d80a13cca2d0c2d1a90c382a3abd72c4da3fc1b1feac8b616908a61b571f0913716008542401004ff22d21170040c80849820680802f213804273c3523e43537c97c3526c120ff5fd802072189c5f66499c9b5b32005e5431609c5f6009fe40fe9a9094e98859d2148a08d9c097d050b646092707d88a3e8287d5b0493b881dad9d40587c32dc0521853510c8a21938426a5a06c35750b96846931ac38039f4ff64f95b95ded7d541b10ef255430caf20d556dc8aae13b424e99c8c6c0d45ffb6f2524a01c1381ef5435a1d0cb0fea8cb45217ca46dd69c0a88c740e918270c21949381d23077101396232186aa71d4b41e7b570a40a43274d0ce0f156646c5b2aa297a2309193d)
(br 137
(k 8 12 0xb75f034b22dca443b64e108caea3a90c1b290baf846c30dc74152dcca36eaae1ec842143024862105f6a3a529270b02917216eb322b8eaaa2f94db8d93a350f6524e12212b02acc938d80bbd118481715114551b230e246139a0bd99231b0546f23452f40f93797a6e13863206c1a8488d6c84309c4240f308d9482e2c46ca57c55054841516c6c7408dc4ea3616ae05299711b08d146111848ca887240918363917d83611a89080b0fc810a8b8af43a467ff28415af09d641d2306c2acfd09415af03c8f9f3ca71b92a1732de865ad0e86a14b2de8126f2f90a26ecfd14f5a11836521e0b94c45552de7cb02e2a21ad80bb736c6a120743c6a6f92f94d182a156646c151548d140d8a6f4cd23091907)
(k 9 15 0x3546e0087871095b023510f809080a6722c01099d12a0a5f22c4209015fd8024ac054c95458283f4e603202b68a2e4e8578163d84edb5ce816540f70e0e016747e2d4c3e829085b88656148b2dcbfebe520280a360baf85f17c317e145b0ba5f9529350597b1b02cadb68d949386aa8d79d0346c054d80b1e375321c0b07d8a05b1665e41e61cde2d550c509b94a3b1e7a60086d080202f34a33207706dc8c6c0ff63c23f4e9c1f5da18b1820ff09ff17fa04150bdb792925204860a821172d451a91e3a8d8862abe0a97c4e8a8485a05e74542d5f9910862c78747b671f2f417cb0745d316c423505a36be6a8afd5171b85fe568df6c370f9d0840937114be2e2f8bfc08744be10cbfcb739f68aed83c21084d56e04288b88403f8a51172d391146a12a6d658bc4172d16c175316c6c3aad85c425a8a07d14426a016a2460dba85d7d54071d55e36152046b0fe481b3a1206c723abd06d56dc35452557))))
(br 163
(br 90
(k 8 16 0x15c7c290a61f22d0b046b22d8582d8a8692b87ec5a379e3e1523a2a222d8b6360b9683a282201c6ecc1d12a59691f10c8715110fd8690708f9828b20d87a52ce06b3d528a046b4117b01fa28b7ac8280822438a4d418c1c4414088283a148880eabe803ab8d8691ffd9e0e038882d88cf1b1a8076b18c6c140681e4c3d5100959ad01a0fd0a4d64c44043c670591129cf06c8620844a40894984861fb0741f6908f38360227fb992a94e781f0fe81127e4a64ee69433e7811991a83a1137eb686e0883ed3ce126ca2269b9c524c0b372b5b23c1b43aa836c60cf339e358cf338a2b5b0527)
(br 139
(k 6 9 0x194b31a0eab5567a0fec46468686146a18639d03d142d5f1b571f0b23a0d8f836d600a063a7a0e56827ad3d05c592700d0c7401b1a86575910cae7a161b86e1613e401cb1d0769)
(br 146
(k 8 11 0xa6678bf27b8f05cae9d151444ecb0312ff170442f1e0e9840c141740a7c2705e040a060183da9828bf59020acf82e8f5345d101a574528c1408828a21a020e83415bd9a83e009586aaf7e1e9a68c1f0381a690137cb056da4eb62a81e1383cf40c4a91b180f9d1aab63187a2ab8d8513d0380ae541e64d40fd83c510d518d8b26f37c6a1e9a47447f874ae946895ad9386a0d81707e8e93ade2b0d0129)
(k 9 15 0x1363180c640f01828020a92b9e0f9d05606bc630045c012b2bad86921e1414be0445c550c039a93a2a1583422be0dcac04a40bc782e2a16818c6005bf62e0a0b40c870a9bf62e862c8acde6905cbf20bb2a9c1d61822fb0e37af00a02028072c010d40205117d0c6da43275b8d06f63e100c2b550d0aa460649c3a0086949e802004a4745f4e85505b19507888552304e76c62a804a5a415b1854955f570c60a270c35b276d0565256888235f570aec787620149f214858272903f7aa3b2b03fd8293e4b61488c4e1686218cabeaeaa0fb4a86572d00cc8d87d0ed0474550a47c00878c8698a7d00a3e861180c3b11be8e8821e2203e861d4e8a8010d290748da4018c63b411d0a4346506d7d5c0aab838411d0741e1a0a85abeae320292631e1b0457551b18cb42d1508c155889c741e022215c6c460fa7454012969cf0c63a550c63e319da085a1506f5e0e8dafab83615284a41483c9c0f056304eb616d580ac62fbec388813ef0c6c014e8a83652016051f950e95d8da665e4170a8b100b191e87170505403eaf3a2b3e2b8438fc68ba9e884d88d545a155702d7e058463f1a2f5e0355c06abaa84f90755d8c692c55c57630f1b022c6068b8cb53690f246548c53ebc83fdaec618c8c3265808b8e82e0545fcc5a03aca5a1adfe58791d7d575b45))))
(br 64
(br 138
(k 8 13 0x950781042c3f72a1e8823e561ec450c54021e8040c82c3e0cb0d7816865a6d8342bedb586e2d3dc78198115d0ebc56349f07d4d020c63ed23182abd468fabd7a281bc78a4299b36c9b47c69d61f1da08a868a73acd8750ac6a0888526314c025a02d741f7b174dc55a62c07b3fe66465ac148f02bf31a6fdedac043da09472a0f9591ed123d3f02ae2a12174545d6b0b40f969d239c083ffdb29afb5895288f8d1c147c683756a576dac555c16ab8ea235d6939)
(br 144
(k 8 12 0x4c83fb2b0a35c6c340fd99e409174ea024ff63e6780eb85435040b2680209cecbd23591b41f010d1b07c1acf07e65e41daa82ba541305e40f0ed76862c9415008de0949c021e00dfdb8321386564930c86813e7ac8161b6e158860595aa806646c0714e3236529380e1b9580849e90e01dcc0fd8d47e541b3c8f6878b4307b010d2dcd401105e41380c5928788b43068869a6503cfa6aba222dc6dc61389425e3b1194ce5b858346505a1894a527550ac1e09c0fcebfb72557e12aac59a852938d92b0a12539ec9323e2d7411270f627eeb8f6d7cf2b0169)
(k 9 16 0x887fe089a6c42a023b78202213b62b460897c130a0240b025641cf45887ec17c8e6ce048fed8886d8a84b4e48111b0f603c28a84cc8d6186cdb612215a61c0f65d1fc5410add41121c5f28b07153509502849a80a0d05f20dc64ea34839fecd6143602834043c36c872535d733c590522c1a4382aea987a07cbe36221d4af1e838db487a0160e058f8db4e4817f90fb637321582cbe0dd8817f8bfb6d61a42c0b608d2eaba363ff0fd856cf01f6cf6700969db0b016368706c243d43d882822bf0a01d0f0a0f974f617f80b7504847720387f409c5db03efa2b536b35955500f15968950b0133203a987b580f07d81f5e03ff0b951bc6f090f9901c025e8cac8d82b2d153d004858d8ffc2b050efd95154141c0f38aaa159512b8ab1055d1385602d2c6528951e04b4a5b0e0a815955182adb8201666c6fc5f02573e5d7c6859bd03a85ca817befc07d8f7143b1286727e8f82cac6c8706e64da12807df7cce2bc84a0bf620b1e2940a4b0f16aa860f32b62631aea5632d2348a6783f4af24a10f5c2d67af99e0483e4091775d54963c1c92812db99a1a8f8493f75caf0bfc02edcd76c1f4a0b7db555f1d48a5f8f6aa126b2ad610d541204bcc4a55318860f27eeb81260df8f269630242d163def6aa2283d8f5f3c17dac6941f2cec47a8d2c6121d42c995d1745fe3ad68563fd07cd60b1ac190b47c97ef4db36da24fd02c8f99969553bf45f318ba0b02f440b5f5502c243f63ff951b044be1c858394d6d0d3721913f7e8a02d020fddfb04e4d45a4f8598f1a46ed7b602c817b35bf091557)))
(br 174
(br 100
(k 6 10 0x4c9048b0aedc82532a07c05c65068c6f052ed55b70b9515869468702e029ac3843e5ac415ee5458cc90f16862243e41d46c872aaa06f0d2b623557)
(br 82
(k 8 11 0xa80707e95d14573910f2a398a90836ab4567c3d22834845b884541545571b4ae3990d4ad82ead8042d9589aba2ada01a4603575b4562a421ac24b91cc64555e04118476eaa0bfc39d10fba3b6120389bde2b154387fb0487a97f61402061525fd69870f21c6daeae44aae80666dc5173ae4515ce282ffa3fcac5543bea687fb04a1c3c841401c44564254844d2045f7243484e882b5d0387f65468844d2b6025096682738561f0fea691621731529)
(k 9 15 0x7081a0f69010022210dd402d34615d6c0370db487553cc846c16c2a422203b480a28150ba822e1a32cdf2a5905d1f950baf22359ad01e120a8bd1803cc87c98899a24c1e1c55108fb48281a43c5fb1b0c8b681574508b421748604040c6510f193d254345990842ba1080b482837d972c35b12a1e5b1b4501ab62856c6c04064db5d950d03cb79518c0e42d20a0fd6b09ada21834db82218b8d22e8683e67934e70f910c5d21ca8bb023ff0fd8d30a4201fc1c901c3c3943019b71cb6868d80cb987e545d0d1b42e862b462da0410aa6542bbcc84588355f0c3daa886573c2be1ad821570f1b0436e10b98aa284a8b8681b872b22f915839e962210548793458381707166ea9a8b5d690824355588821521e2c5c44140788402cd85634190ecacb74d9f575043419194b221071946e567a0343c4475195740f111741e0e10664ac07c282af642d202ce15e5441171a4b2b35b9084d2187c92a4dc3024430a14807219e9a46c218ba43410d254867a013de179521b48ad18b68116c0f951b12a325715450ea0a848ba0aca8b86846a314e379501c3c64670add50cf408d622167433ad0e1f5d08c6fd8ac11cc9ffc7919c8c1fbcea30769050b)))
(br 53
(br 185
(k 9 14 0x1a0aab8164a32c8d644d038ae323156c5216822b81cf4190d4344e43af888ae2fd782e2fc3a9882b60b82f2a0f02cca08d546e82059282e2aae0fb45027f107d80f412bb38ae555f15cc36d144aec3b10864e02e557d56643493832ce4a83c25570b0172abf6e2b8c36d30ec58c43b3e540b08cea4fb5755451b0cae610d9c169a02c82ae3481c223a98d5c6c07088635b67a055c5514234da1c2ea98a2b60479ca614571b456522a6a26f159e1a46d9e49996e69426944d416144f41f61a59cc50b1b5b272103c4e04f5a2b94c7c94251e82a0f974955fc41f60d84f021967d1f264640f074503c9c1fa17494574513f8b585d530555c15030a2421095c556c10b9e14a4d4190ae6fd6fd837eb4f3851398d8a47c1520494dc5b81fa4fb1358682ea037ce93bd1b81e57753d0b0903e0381e3eba4a084be16073d11e17494be06a63981cbb021281e63452f8dab82ca6ab902e72b8586e930dc2c1c0b5d6939)
(br 196
(k 8 13 0x570b044d2577307fe0b95c85344306c120f9cab9280fb381b090b859490e8c10ad8c65b078d81e321e80b10d7a1c3ed20e3287c632ab38b4440db38b41f05cf8631b0f03ff0bcc83eda1690adaba281f2503efa22078420f07eb583621884750ca7f69c0708b287d9c218ff912cc9e886079f4844437f81e3ed25a0ada434ad9485642778ad0c0910878593854902da1d824ac856c1170d52b6228840cad84c0ab8a22084aab162a8079585090445b270a90949a88b2905c34171590cf4170c636299521888551bb182d1b75575f)
(br 207
(k 9 14 0x570b10c06218b886ae9a6181e07219e8360bf08127a2203479436700eba1f0b69a30321a03b48ea10b18c62e1456c255c110675b0b16c7d5cb410b185c5b40ab80b57b7102ae9a2a1f435f3df4855408908221ec61ec2dcf5501e7fb630240fe88ffc0d6d0b4856d5c6d14290723e191487805ccbc986158b4332cad14c7d942abda682d5c00e2d0c168aaf69a1cb288616af920361e43032c469c129a300b797185a0dbdaaaba292869211c816878180fb3394e7833e643cd2c6045550f0c4310ec4676d1a59e424384355318d8ce108594bbfc3c83ed20604484d2c603ec1f670842ca53f2064f4211107da41f34a0ac862c909e84d431129c75a10847da56c9c2b0f651e7134a256421181d9590ad83e6d1a3425bc3be83b6b2b535502a5640b683c07530308b86a904a033907d14091690a9972cb0cc0ab8425b0510708f3ca8b6024ac5b21d1084b70a4e3ca2c942a526a2992a5215aa83d8d83daa8d8aca47c340aa2832194ae64290d1b1c9e83e6505c7ade21e2d0c440fa3f5ac232ae436512d07aa91b1e50c2c05d68647d1f7b575f)
(br 218
(k 9 14 0x36a05cc1ff81a0b214d0867a06c3c0bb3868f286220221a436701e06172185b4d1817530c6ae210c6ae0fb1a4256c07c630b5b572d204691099e10c0abad8a8212daa8424a87b18da28290f0163282e65e4158b430e412026940c81155701aba4314ca5030aabe481e05a06f2874645252041081686aa549cd8c6c1090c461c36b188b111e5a50c34b381f690b215b02468bc861410856c6d9c04886942ca49c6d9180cae0a38a2b2130d5c04b695c28b985608b29390d4ad87b1f2e8f235edc388707012d61d62cb47d6c39094e6d70b56e2c0c0dc276c21550b47b095b0e40d5d4c158d2ba066581232af0216cda1056c87444a8485613d2a5486144a0ac8454a4d4531492aaa0ea3607b55951b291f0d1d5ea0cb0419a10651fa0b8d7d694467a194c63606deca4530d8a5bc8b43111142d390e40c4315575f)
(k 9 13 0xb07c1f6512ad216197302457218b82e57214d043151f01e0e433d10c440690d9c431692a43150b69a30d2a6191a41c5302c0b413dadab82207c85a41747842329be40bef5b572d0af021080ed20f8176e40a6abad8a89510aa807e58399e3ec6032b61a089081e108bf6cf5b318fab8da28368a949020f8d80e1b290f16fa20d8783302ae328163282e65e4298b430340ac5a181f65195742d33bd82d5f240f0541a0386c3ca40f85b32f28746036f6ae8a4a2a8d24207ca73c69318875543c3021d12919c5a360888652089083e6b5cb4a7e407b6964b90c9e81e10c3888c20b6907cd281a024ac862c909e8c54d3a85231908fb4ad9388a1195c84159080fa2e1ab8096d2b82b2721a95b1740715b6e1c438387d6c390307209db08554390305a42b6aea61b43b2b2102407691a5740cb90af2c32af022d8da21d1011214fc809215b174232b0a3ca2c9445a54429a10b98a949a8a6292a814a08f868f63dfa8197b1446f0b0ca3f4510b8d7d694467a06c1b297b0b50ede1562d0c44190f8a21b21968861608c6c17157b575f)))))
(br 42
(br 185
(k 8 14 0x10e8c02ca498d36e34b78b6b24e0b2b64e15eb48f09cee4c43138fb2f8857251e36e02276b086365b8b2e61715c8410c0c6929c10bd18a88664ab92829cf28c148690c6d6c9c379b8641718ede340d1b33c564202ce0188621818d8720910b6e42218268c54432c55c940ac856c9c2c552b8fa52b1097145301915030555e06347d16dcc00948544a4080714291db7091b4a55300c158157390515bc50ecac408aab811297d213506aea039b846324090c57007a2a60ac0dbc68ae25554033242816c608a543a524aac55edc6c0bb98340b3d016e61f57395f)
(br 196
(k 8 12 0x68aebe2f92a0590b195ea46c1eb1815352fabc0801a52f85f570b4bec7022f8beaa0097d8c6f3c108044e5faf02700d7b1c0cf804ab884d4213a8cf1590b19382e6781a692b21015b094d21386907dc586536938d801004dfb9e7d21671cc4e2084aab1609144557d2135084815b89fbc2e160440fb8b0446d7ca4290582ee60ceae724a1cd186e32cb2aab64e2a8aa36104462c57395f43)
(k 9 14 0x3205e042c0d10db832035b48d0ee602a1a060a8b85b34bc8d272874629816520dd9c0dac6942a750b432044319607255c944306c840694e7885211683ad3c5846420fb0b421c588745e46d0a43499431b5b2709c27f1084a6f16b0fa14db8681b29271458acf15882fa42ce1396808421187cba2e87f450e129afa24587e940d4ca5064e62a2dc1909a5064e62a0702538ae76204a76e120054e2c0d2e4a2d100e28acae42b64288225d10dc548b1f4853f22dfbc0616526a3454d02156541ed0aab2a1d99214c6046543a536e360b42a0e94a090e2221dac528185f4487ae21c441f7161bc2d1d410fbc227fc5fe16a08882aaef218c867a4090d5ce57c2107516210b084ca2b85db8d2090690c095282ff94868296700c2d0c6c408b8066094db8a8e1432da30645d291046e6505a062b0b430e5020e86ee658b28861792ae4a0ec840ec856c7d1ced656a6aa207442a1cb680e2b53030720652aa56c8d1dae45bcb0cc0ab803be8488436c59283a2a526a16ed614829b7370db3868637d32908562103b02530303ada2129350110c211a4ce539e2899c5a46a2c1bc5bc83a8b102438b791ff88744d619eceda148683a8636b64e0532aaa0b402a6430365a0163046722e00236c20b05d5e432d411d00c6dc08e45c05a08023a521a05a06150160ea881dbc682aca87664750edb8d8c614c740ce4f44fbe85c9ff22c9f218c523a95b71106a06af0e75a168e8158d3c8cc08154cbc82a72864aac45a36aebe8fb)))
(br 185
(k 9 16 0x2b81fa4fb1e89a37693a4ba223a8aa463494c28aef55e88c2f869a4a44985baa084639d38d205bd3a8229a0af2cad05839b92857029a92606a6808a817a30acdc2b2ea18b60653f6010dc2a560b262988263128541415431f0ba5f919da45b2bb288902050dc065b4118d0b0e428a32881a0ba902052506a2e865b40c01632055c56de345b2540399cdc025f17532541e0a15d6c15cd6542ea62bc080c8bca83c141f614c5cd18118c2bc08aad817950782c6a2800c98d257f107d8b109db40d01412bb397c5715986da498caab1118f0ec4575501a5203322b85f950bed546b788e6ceda17d5c2ad587a57320459c163b623181a52036e3195c575b0dec61e8a36046b40f43c980a298141fad60ae0d1f07975040d2bcd861ad438d2ba2ace315041d3d00a2ad2570b21c81028a95c255ad4c15a6adc1554d48436e644a3a69014a61772d261a22ab8ba138ac3eea139bb48ba3d0545d255715c39d6b0975a7c41f60681f0205042022da289c038e834141fa03cf40b878e81ed232e055fc5ac531741415570ba2a06108da029095c556cd4e72dc1c691a6647c571947dd42b929b86515c98060f0c839e858487a2b8065ebab4b280bb3baae96e6915c0f2bb4b28ae17261082ebe02a06d286058946a05afabb985f911829878482c1a8782d5d947c27d87427d90e995b8e928930e8782cf4339cc166e5b8e90ebd93690739)
(k 8 14 0x79490c2a8d8688aae3a8ea1e63329740ffc242721008f8884aa306d143ab28080e0a618149da4010280a1e4a8b7525483410d4b48283f5ac0a85d14b12705cd6250106c578128d0cff21382f460fa283f4b46d046722e408a4864210db5624a07d625217a30af520856e051414e7887864e218876210e2c69391703e3a4cb490828e135b180a2e03ec4a5202ce0ffc318a4746314b495ec435b195cef079180a291f090f405078ada4ae420568c8a055a57a4105170b08c156d054ac438fa420aaa02bb61b454196584adc0ab9a817d50441b7b4398c2e2995116228631b3c3943575f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch90 : ClosedState 0 238 (0x20000000000000000000000000400a004100000000000000000000000001, 0x15d5548000000000000000000000000000) :=
(br 117
(br 95
(k 8 14 0x8721dae7478b58b610a1ce8a92a519bdd431dc97e475cb2d10e5a59854873d96ce8730303c568d44530355c2bd2b1c0c5b1198cf70e03867e204ce8610916c7fe63a548737c90f7e4f96b0241e288a24f90d711b1ac0331b0db4030681e0d570915063b94d21c8215f0dd45763cb285460f072d450840375052f65d175d4c65f918c22cae381b17daa8841ce32283c5921510508ac607b0d095310ad8d65226827fadb99bc14b58b5740c9c4556884ae29084ae2b9d6b45418c55b405070b5461c0abd867de8ab5c4d143a682bd996a88f61b95463874d1ed457f2dff1cc154d288212b8a826b68ab3ef44288183b7515ad00c792d8376d631518ca2f70e8fd15c5215c36aeb3ef442bbad68a835b685fec65b0b42a6f0e3ff35)
(br 109
(k 8 14 0xe4f21ab22b3982b71034e6724f90042ba31ccb473871bd75d403ece54233c9ca5436f002de561cb99b876c31660401b7ba8751d40dbd0c00cedbc2359270e4460142b9b020671a0e634dc0c9c4388cc24384fb612fce68050314617f81abfe9c6eeae75a398e639d3d68150b5550f4210942412b3b37bb21c5a411d821b35b8c6871cce49f31a398524f5a0e45b4e16a1e840a868c2671c8062a0abaeb1615d9c01811420ac68dd8c6109ff42eae64399ace05575045d03fcb3aeaa8360587750d09f6610a40555a34395c981a3722c5d4383fc2943f3815810545dc34137e916bfab230c631d3b0812168aa086fb03fdce4676559850e5f8e6da81a708c16a09461595c3584dfe1190442d1886a30d6101ac30f9a5f9186826e4591642435d754d)
(br 105
(k 7 10 0x1160ff2a31b21c54344396854ada343036159d02aea07d1a1a681527da2c16f445475874d0ec1ee1d9e4c51bac5869a876c300e041db3ba8ce0e08ced021dbadd86f232c9d534f103c43c6038b050a42ed4c42b65d94b5829bb0d1bc2c9bc3f35a4d0327)
(br 101
(k 8 12 0x284ada70152639a8de80a4393ec67f85ac6aa118c21202abb5ba8e639370040103052021e02c38033fca746a010aec217f95a290f43828a81e03438288281b882a82c39c835007843c288286a47e80b0a1c559fb9e004142a804159c3382b98f23c8a8bd793a93ec731b9d54473260a8517310adab4210f06a430f76078f23b870dce62f9c510e64c1cd144e360128de8e1271077c27c30520327510ac04df2c16a78a44305ae6051b450e167bf2781aef86e540a521e0a40f16baeb82715a990d6c0f05030e66e0dd3d5f24ae88e75a4315a3)
(k 9 16 0x9bd8c1505404a421f2d64f010f0b4097b0d147fea8a9087b254426a056b046ce2a33964670f16c52f6021a1ac840602804d6524e0dfa9a13fc9b7a5993c462788c6ccc335e94e2fc81f6606725e8dc37055b4c511b3c5839bd02a05656f67415356d0f4c51bff6646ce9b560d414ad08d35562b0210e2a9a1ed0f2a15450f64d2d10e9a2a6a15cd4158c21e74954383d146c15168d445d3aed9e8c614381b6d40d39c643a297e4228d8b4455514dd85a6e9a608ae4a86c576b17daa8d415d453538a42990d6d145b1bc6dbb290d18453c729c8a16b795a4d5321ad8140c9c45d186a3db3868f6169ef2ef40161d17423d21ca3cb1b48b171a11554393de5de93e4e318d148d0dfa8d6116cc742f66280337eb1634e64c875582b7a0190e3fd119c872026541521617b03fd616287bbfab13e9cc51bece4f53435ea90ee7168e78c019c81a0f438d8065b4e0790e7215457518c52019c81e2dbce74056b1503c632ffa9d665a6ea2e63184f9bd1baec338285263019306f96184de4d347503d711c87f4dc185d6ec75374d01e026719c6f765d830f8b59ba697fca126827592ec9a7a6e4ff47f97607352ea0a0dc3fb0f08b376d613d926373180a458a94bffca1459d4bb459ba3fc0754bb2ec142922c0c9c01a53261e10dd942519b83fb160207e45fa0815c7fadffcb1864dd4dfe0becc230d1a1f3475bb184ea10ef45b41152f482612d374d3b2b)))))
(br 102
(k 9 17 0x1ec2304868f85563048580fa29d47d2ab180b40b2dec25acd40d0bd146a52914216b631ac1a2b442d6f6120a10e741f059a91435016c68bae0129b3a049a8099d9f08c3e8a1a914ffe618c6f6294d5441fa0a74212134add72c71918c6eb72d65a0095b6b9d0fa2d1f07c5a04b5879a85b2b46337096b06a1f574350709c30f024d61a0a9e31c123e0243552160794a1cdc858a2cb5c8f9a8676da7833a53501c822e99fb961203cd4550dc243504e896dc41c8dc253dac140f82d144d2e42c514be5723e6a5a06018862118eda092990c0752fc93f4daaa87ae0247fe11f98db8eb61b3a164343cbd83c6393a3cb3b6ac886618256dec347c2dba8b61aa916ca52d295b75c3190c5bc36d168b612f6168a03c0d07b5d48aa2126ceb53be451f5b60d03f6068fff7c228356c1ed6121995451198481828d8371e4790b02c7ff03f5af2f7ce01fb86608ea0b02e1d6afe45fe02414ad350f0761f95db050c9b007f97e4e6164c807791f7b035ad0b00e51ad1366ded7f22ff06bc23381c3ef613b362f1ac980fe9ecd47d773c04828bb07350f0410b4543bf1d402f580b5b261a8f835810241486219fe421344d4df21266a3e3d85a286a0502514ffe0289d2102dd914ad3507e8e656c987b351fcfe700b6d45028ad610f8116b4bada3e6285e19a8da422896dc85d90ce80ff5b6a2845c3091150c356c351686a0509102512db9024340c10f582f591320e1e1aaecd82be71ecf22e9b886e534210b5140859f7a26a3e029a22d4507a03d1350b6315)
(br 137
(br 92
(k 8 14 0xce9a5d9381e048b7198dd38e6ec518ff535d413c123fd25442aa9a06c063fd751ba884137338eb763388247f93fd34ac373a8129f04e36156d29027376d1d46e52de07fa6a1e0bba3671b0aa751b0ab6a18581e078582b8a059b81e210856c06d9db4158d84856025206fea2a2d82ca4c219db4029e146cc2728ac84abe7ac00a094456059edbc2728ac80a272f84209150a2b2028f9165d25105f59bfc5d8ae8c1bad8e49d338dac8b20246ca42d5414d1816aa210a80619d046c050c7c7b0859c0f591580f291080b1b138b210826ed451f206d044e0a6ed47acdfe17621b315a089c1bac842e6a23fd08c9e058d80d99a085f6b0da8948c32a1a90833412b5519)
(br 82
(k 8 13 0x3b88e6a20b3703fa118df455a4a885547c0f30c1c0f2fa88c8f6108586f9031ad423707fac6134140c521e03d8c0f0303ca57cd1001030f638e69b5a2a5ff14c63ce9bc32423183e3721a50429feeb41feb18780f00b1afa783e01cffe6f0c90842108c8e23f4a0ff47bad2b61407010f2541ebe534e028840f56934c607a8b987a948b606569348dbc3da9452d615210a2144a4ddbfe1e164a8a5292b45484641ff8c667de880a878e20bab6d338065187a8d6829951ac85547eccd1105bc6f532852a0f1500b568ab68ad150f0345)
(br 77
(k 8 11 0x84201b3064de28dd8ac051080b580a0adac9c31945bc55318c8d83584884146b2729a5036c60da1a281ffc1c233190a52420a08efcc6032e2d6524f010f004010078c0bb3cd0ccb7420280a0209c2c6b61290020f51330ac25c427149325ff998e20b552f41483945c42402b79846f0c87808d99643159c81810a947d9c19812341bb7859466f1f0020a336601606da008781f01434515)
(k 9 17 0x8c9a28cf65de58dec617e4667b51051bc9c640f03d440f27f4adc528b381f760e19d0c2d17e415059501507d97e8c432d6f0b435848297c3c7c6b33832be0783ec27b064370c87d84197b47f93fc1f1bc6754ac5f0be82851ac267c0909db44f8bfdad602a7b184e028494b784d372b17c0a1ec5403848297dac0de185409052fa78789e26915550c2c2281cda01968780137004fffd52b05426a7dac1e598a82a7ffe70b3151fcf2744e051ffe3dd98a8c9085a07dbc0407b18a45115210a4019b85829bb378f8e632cff2ec228ac7c108d89c65bc5f0ff5033020f4f01e0b370a25a011f14451059b8a20b1f017d215e59cc651fa0a4047fe15aec3a87f4a23e288ce9a3e42b00f0fe9582cdc0f4a817763e0043fbd500fcb05959b9764233d66ff0e26e3a8dc13fdd6ec1bc0dd46ea235914069ae603cdd7613fd34ac158421443f2dfb47e8421becc1f97b15f3a68426e05a0f10a687e46f0537666e6ea160185a1b819986e9e09db44213416de212d63191fe80b6d148056714ca8da22968786dc28289c2fdaca429150121ad0164e2f948e613d84165409e7dac955f02c5f2ff8296b0140c955f27fa3fdaa560d81427d35ac9c85540b68c2c5516c065a15450b68a0df35a2a8581938560074a3389fa2ade3e02873209a519d2d13e4d9d09a5185508090251fe4ff1469e7d4a4ed61ac5ae68a29404b9a2ad88a5f31457a60b72d46ceaa2681e3e002d65f2d17dec9f20f85a01cb0adbd9d8c6c15674b400b1b583c635f4f31c010f0562722b8db412b60780f1f2b610b61f90dd5a6607838ac6f3881e73331f2d0353))))
(br 92
(br 152
(k 8 12 0x159daaa0bc06de6a218af959078080a85d18043c8a96caa6a0f83e6a03cd4641a8790c2eadb44eb680a9b350470a2f8146d54291983e460208d0ef25b1b5545500a1e182995064a3c36d10c0dd1b6aa92a0f3526c860356ce058d403174a4243d8f808563500c2443079ec072c14866546a10c7c0fbf016700b2e96c570c35090297ffea8437b1f0c80b6a09460bf7c14bd8bdacd417824ab2a4f948280a71e578c06befa036daaa214020a5f290168703014be52de1ac0629350596d19010f51)
(br 157
(k 8 13 0x164d0c8cc4317485d450e185e6b0ff22b857519aa8790297c424a8043c216fa1df843c308486ea218024266b61d58a5fa318a86163a8c37507eaeaa8d8162d8eac25662a186a28864043c178d84e05eb15ae8189b67ae99e42048d4192880878df2ffa185106ada510137f98a2288ac101c3435b0cff5d0043cc54303150d50509108046a848842f0c815613d8f80affc27c140fbe8dfd50ad6153aca50aa2d8684015097ebb61754fe90a0102f9b35008ae784af6aa8d428c7c56c27b015f29)
(br 162
(k 8 14 0x713a84614425c5ac02d08b2a12684232460854424cb09d4dd6142eb5835a502c28180609254d4be39e5452b6908125da64133e1779e54142db69749cbed6524a89c0a08a4e9502b0d8a22865c47246d60d6557c0297f21bfd6e84178161f939ba92a21192385872ec45950c34ad196c11d185b38565b134bc035d85baa183aa1d189fb40b4296cc51670c7119dcc17beb0d656c1c7047fb67066de568ca35290c8795450df95b07c5919eb165749db45d058d6332f28cd62e97be80a95510b2ba2ea9938485e6b211b)
(k 9 14 0x150d61c9b2ae1c15010f08a276d10ec3a17506d27c3009183a959ec7d28ea808ba4e12b600435870021e2b7e08d9c0919d750eea1a8f66f07d6405456c84090464feb6ac84feb685812016a584010175564ac05298dd74ab06e32021e06138d40f3d8086a8289c24147ac2ba927d977a60f8a2322f59015ff8fa108b27b6d51028bb6d270f642164f6e2b63567c1404df613842a20489c19017d00afa51145c47dbba10ac3e179380a017d3b02d6e3395861bf2f754fe84e01145c41d959ef4c5d3e8233502a889c0d984c787eb3fc7d7127d88bc70acf6ce23fc2f0135d307e8561b61c17d0be9a86a09050acf6024f9002ea2e8fa13a3ec3f20ac06fce3bb6106a1f9006eef4028d6fc23bba1efe7004019f216557ca40d451010f079a30b4303fb0f2e81686bf9151866a0f2182a1ae6cd4861c051016b097b0121780b78d828a1e74546a1646c3515012100b1ec7c1f216728dd4540cfbe3e2a0286b60480401530ce3600d2851f31a89c029fd0573db4672f8ec02bea1cbcac152986aa302a3fc56ba048d615350b232021e055b48a1c4ce3e2f0143038d))))
(k 9 15 0x6b43843edd3a696ce8332d0780e8c358183c04257b4b4010318602c6be0d8544380d54630ffe1f4ffe4fd63948c62b174e40c2a3e81f56eaa54354a5adf4ffe1e120a0bfc2a1b4ce56137966f03050f015914c6b29a28f2138230b1ac7cdf28ff08a3ea70e1adb4a452b580e1f5f0be0e08e14c52d29b982d0d6da453fd93e46b371f87953454a0304e1f47fc38068700c6b01c38fa981adb61c7e55742eca97627e8916db95b0b4d6b9028161dd38da1b4bdf5aca694051f6ac916d2a4a9952d2544d02d089a0ff64fd0523858721114ba630bc2eb58fa985a48919d4368587c6d6f0cc46334a422442c1f530a5d12707d4d744d9f50fb3fc84663ab17c043c0c00b685b2181084950da5280ad90b3ef440657c3c3b179080c064ec5e42c7362a08451ab40b581e024a80e1f0f5f1844607f4be3fd04356aa07f4befb663abc852854853fa26c573ca35f2f294100c048876b636f10ec6035d0b001036f055747c0df2deda520d70e550ed37cc397dbc031b4070eba3ea60a61c2a8a6157c0702ff8536c3b98ad150d6156d870f75ebe3f2a0548723ab1980e6e08eac66372ff90a029ac24034e146b48587214de6637bd8decc0f8a99c15ab17c7fa07c561de4d714619dfc2824020a062542403b6c795f8182c280a0fdaf804a40507fabe61847ea3fc25ac0501630f4f35)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch105 : ClosedState 0 238 (0x20000000000000000000000000400a004010000000000000000000000001, 0x15d5548100000000000000000000000000) :=
(br 107
(br 83
(k 8 14 0x290a43f60fd05214ede494c63018a59fa0fde78f2331e66d1fe0a42af2330cf07bf0bde66f9c208b80a43030fa2e24b1a78543185c3c8608fb53ed199461e4303041493da6ccc7b23fa3ea0d18345d3c2d3d8af5c694614c3343030a96886318a84379297ba50ea07da347b67d83fc032ed040f153d93ec493bd5fa27ca366c8cc31f5541d0754d2a6a18f4463c34901d233a8b98d67d83fc791bf2eb4e5a05d0c17f110c14546293eca1087435b4e73a864c0f2e50e35ec39d5893491adf875b918c525ef224ee41a6f8d9b87)
(br 76
(k 7 11 0xae2bce892679240c13ed8e1d4c5705aa6c61254da2198a6572f2d030c65a3181dec54092b735cf9500c07e467862d635305403319a9243e1ebc55318c655124c6552ffca85303264ef53630f01f673ebd83a2f2d571b02a1ff96ac41d0143)
(br 153
(k 8 14 0x2d2480153148021e0ea18291d21892010f57f80124878bffcc17f82f7d148ee380fa1803760a248043c631480f4927d8b31fd9f59c0e2f1d4115e4327855ec0d90c7453652d5715c6fb0aa1c630c6a6058714f1815c3f2bf154cd8c6c570f77ec62a079544ae3b1c38153529af0cfe60fa082d41066823e3a2fcd4f11686d243c0c07b180f63150741e063d9480e7843828a4d4020fa53761990c523be60e8d4350080fc28d4ff83edd878523be62ff10e9563074939529c729c0190c74b49521bd8331d0f85a0e1e82018035490cb4af21bd8d8432d155799)
(k 9 15 0x8721c1f5e0826a1e570503d808f82962e686008f72a21c150c24c1cd43ca4630b4050f2185aae062acb4677b1503de617f92b8f0f1a255545a0781f2a079485ff068295c5c490829214c3decc78717f10c7871703d5c0f334418d438b95d5f205b460f28c145c0f57dfa90ae955500797fc0f57ef179683a950781d258ebc4928dda53171cc492fab1245209e942da30690e6316a98b8e8f31714d243c0c19892c6290b4922ede1485e2e3a2987808aec300df43307c87f615ec6032d5319443208f6aece27552c443552915c5553148ae3299caeaa03d8d0a035310b2a0f2987d9fe4570af5a290a4af8f82218f6ae4af6aa88613e58edf900cbfe1f45e4367f98621cafaab96f580a078f81e0fabb2805432c55dccc1168ed58524301991b14a5c8040d0ea62ba740081a1d4f445704fb930cb1802075e21da33a11fe490087aa53b5e13ec3350c987b87a7054477a03e140624ce81f52329e2561cf62e4f66a010f29bf0540f870cc1d1d734660653c3a98ae9d066068753d1066063d8a8320748cc6667b87af24c5749b282ae61998e497d1d0675623194f8d1244963067550d951243c2abd83aef1796ab89555292941d534a8e61d57d101eb18ea98190d952c465490f0e65a7b07abd58c62914c634f0f011bb7))))
(br 102
(br 148
(k 7 10 0x15e4500673ad3d85da546d0c2c02c3a2ff950140f1f04791cc1d2fad24c9e050f0b3b7af22bd9a97a32bc8f26e3ac2ff9d0c79daf456306486065a08dd5810f4f6360bc752a868a103731a55a79021ff81891810da29221f433917)
(br 152
(k 8 13 0x31caa08d235258a1e18d66d94f0c6fe3996b92b4670ec410e540b32d8e1aa8c52a9196c681920d88860670ec554a91872aaa5a36244cc19c2c648c1472c51b9068c632463d99c6952b12c5545a376e1ef0c0f8cc4787623d86c0bb15507dbd3de180b07e483876221817621b5599790c75305127d876ec7fe2e058b416a1ca82378aa8cb7335051961f5310d9c0590d76b17310c7d223ff1747d85a298656b5fc922362e2045c7fe028b6649fa017c56202aa8b42d207b41fc70917305d48ce863ff179d39)
(k 9 14 0x439b0e2c6029147343ad6110d860f90c722e5a30ec42e1e18ebc0503b6ed7523c8cc0bbf02d8d1421b98160d00b79a543bb2bc0b43950bb4aafe45fe014d6dfa9db03eaf9554dfe3e0866a124de5b60ccea0f92bc872b7e7781682559eb180b07e6648a20e588aa919c30a90f21ccadc18eebbf53b63980bc795bfc1b114adfa93bc38bc8e9de1d6b1d62b9537eaca71a299eb1968ea319d4750fd97edb35d0c7f66d90e9c2c052280d05d50ce0b321e87c1b2af609ddf0ffc3f6c30b0861fb61bdd880b95005baa18439910c7ebe547fe218863fd10ef6c4b55401f663f2a24c3fc40283f35226febd48161843a7a7d2d2466c074f43f56536317a166102d0c1d2f754507c519111ae628c8cd91ac60beac56550ae35d4e45c6c1f0e43e2f073821797c872cfdcb0e6e432119e41a8722e3a118cd4823b90cd6b086a5890c0fa4fc4434539170f014550b8d8e40e944aa373309fb4e1b82e46c37222aa40a1a6882e63d48d814642c4314c9fac70741dcb03a363240837cb0ce890ddfe1aebd28863a8d8730ffc8a43cb39172d03)))
(br 137
(k 9 16 0xdc489b87819260781a16ea07f60e2a859b948c6008b54cd505ac63a561a8b43caf4324c2b1d43ece2028583aa36e0795eb90cb190c71078165163b7158d14d5e16a19465b9b83c174307d886cd388b90b2499c69aa03f29daf40b18d6358e8345c55143783c2387d8f80f01ec75e011fa701e3ea2016540bdcb78a4644903e6628ba818de4987fbcc2c62a403ae07818ba99527b0652434610799aed0a3de66c60181a02525399466198494119dca881c0fd1b98b802290b82ee20058c52398ba893f46ab78a464742b3bcb185950023a0f0314c5882aaa182d1d2c52a13fd4cac07c328fdb10f6310c03c7306c42185aa804a66402e1654308e80f90f030ac654a83e64515300ca6298785a49f51d63254610300783625d8ad5402536e16b141680754aa060e9bc1dc5019321d255624900a3f401670f631543a39a4cf51d1cc3303b3e451411f530062a05ba868ba28d8072883e46708b5d55467e8b91d37c8a64a85856f6168043fbd8c1582b1b0728aa8f65caf4ac1b0f634f0f61b16b18a824cfd58c2a62ad8c3a8d892c6a65601d01248bfc01d5ab01492a61e1d4b461b914c0b55a3430339)
(br 92
(k 9 14 0x10e2dc141905a8d250fc62790f860653cd44f49851ac928a428ac922280b85ed2480a22a146e1c0d6159c0cdbbea7caaa86b49158cc0b24a176c45874de929e0dd1645a9cbd248709f9a3012e487ea786d4651491d0c20245aa4de0da1f548ba3492b53030023a4aaa83e4a8ca08c7d507dab6f1bc3a0fa98fa2f952ff9362082dd5ac6d1401a980568fbed6b0300c540ad1f60fc8cc0f6e044682c5ede1d052540a2982f9514e82de2ffe32342f499bc749b51958185e3d8f80a7c5836152a4920b1581819b984e163a1b95c68751b5503e5629802bfb1d07d2a356ac6e3a3ff11a008fd38de2d3ce45c4f0f63b0ec3e0fb8b0c795b731c2f162ff6b12aaa60e392a6f358502e82870178227a4c362e3a4591649d1b0a1cac0c116823e2b06cf23a0b81f174fa3610de3e2b7b0129)
(br 87
(br 152
(k 8 13 0x1006028614f0caf619ab182353008020a11a484611b88de118ca0b1db8c600926dc6c29428fb860f83ccb07b1a48931f078bc04634a8c6293500ccbc882152366cc5209e51a6e288e9613707cb9e90075600dca891883ae2ecbde40f9184133a74d846a31a8fb05f4e39a88437493eca2460dcf2c20705c51b90e62f471a748a31a7923eb29c6bdd8de6f2c9b26c1c0f5114cbe1c9fa0f8461f410824fb104a66f518d2ed8a11a8b2e6df62c175b80ecf92350f1fd004cd10c7c5f7c01c149206708462b19afec1e2e1195623a322ce7731fd0b4020f956462fbe8fb00f350088b5307a48188724e589201b9633342b2b4a7720cd9f3471a298c756462e4fd39)
(k 9 17 0x124e2331c466388cea6bcd50d4cc14b7398e64fd1d4a239f53e87555b8c8c07c92ff4951823b745b7c7f43937e8ed1f6125d50e00492ea24c3f6e680d8bfe5a02a4c3b881f01438029266a6127341fe801d52b71124cc3c814a8d40206a061500c2bb7020a82892011bcd37d2a4fd4857c5a48d743a3ed5e5aa62bca60601a545604532be541cfaa48fa0237da00454030d4930e0a1bcc22f2d00d240f29808db88068714c57a9814d4938614d4e923666c6077fb2c5f4a15055c4b4198669ff1b8f8bc040d0c08c57a2874090e2cd5390571600cacef0a919ca3ec629951465390a3c5329cf6e68234503e5672e221839819c8de631c8ded83e0da489b8b26c6e1d4ccc5c1992453248661e020c3de8fb3b734e22ac621a34373a8ce2c40b5a2c54125bca752298086153451b1700436e306dac0bd1475b78d0920153093aa016f1bcd14c233adb811a88be048611f6a643d7204a74d902a28fb6fc6c595651b780249531b14c7547dbcf683b054de343b797102e16494580f24c68f8162f7533030fa70817dfed03a3078a307808d80e75792941))
(br 82
(k 8 13 0x1795e9222c7292a630ebc0a248bcac2ff8336e0576f5ea60595870ac379524c71070152b7f6e0285e56958b2903e5a015e25e1f09c6524934887d4c2d17916923c62d4cacb71ac5b5e19aa4143c2b0ad8d2a01c0c83d48760b361e2a0bcac0781856023e538bc1d5472c1923bfb71d5e415d192a2b7b8b29410298532df42b5697ca90ac301ea4295480c14910bfd663ed69bea7378d2a41f05790f01cde29c330b2a06babc91445ff0a2481922021e2990a0caa95ec72a1061451010cc0220a4818010524b187c6db82f00d24acaf004012f2b530ac2497d7cac58a642ca8bb070049206630f18c0731ca80e1581d9c00c8b281f9990f27e807b9827ce683e585fb51c6842e580cc61f0e2f9394f)
(k 9 17 0x168046b254b5ff639c7f40190ec6565fb01e3e8215802008285692061582b496b63b7154af630a29363b71b10e370708224c88283c7c9115a460e0d8047e65e40b80c170121e586e158fb180fc9061fa0fa46641c50c98826fd2169ed941705d3624a0818060bce8082e107c78c208b8087ec0f0180665442b0dc1c124debf2c9b1b9360e588065e49a1870cc0e4781f949a11f26e475c7b1ffd72a32e4df0e910662e1240c2e0bb5f44d7367b08601172d19f63dd38fb36019bc7b01517fd8012fe68c3d83fca3725c9be1d231fd67c8a2f118ebc174d8182bcb1ed4404bf60c2020fa4818496b63144231f03e44b347afe428a47a75c5d0634439790f221258d04208fbdbcc582e0e75a478f8ba18011703e2f46490f24c0765a4c7cac2d0085a017fd8518748c7f4009597ec950fccc8490f15db851b94881e0181703012b2fd80e01c380e3e1f98b39)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch118 : ClosedState 0 238 (0x20000000000000000000000010400a004000000000000000000000000001, 0x15d5548110000000000000000000000000) :=
(br 92
(k 9 17 0x7d216f89bf3022424d8be380fe390b583e329e65e220bc4410e38fabe4a5b42496caa5fd154233a84484a6142a96c8f3aa489e2e5fd02f32089094a1853109d251235b08406170671ad20bccc22178427f91a443d605d583ec07d83ef59088f492a1924a897fc1d5e64ca2708ab3a369559c732f1115451231240da4bfa05d4c24a98840fb691adb58da28554f042b64f03eda52d601846421798624d5db8aa01dbc68a2032a8a26e729e0324655846eb7f6e3a8233642530a6a2288a9255156547127a6c5c24db82f5224a5403ec8c5d15ac1c71d322e2495455950ba2892648cc5c0c6c6711f32a4a96fc78e2a8a42feb1caa2995350e4a6930a0a118a48b11452362e1240c228d8b6460d818bc68921a9240c5230c06291b26e2c5c44451d6364586ca5b41b06e0b0cf5db86d1b7914ce575549c06d9ca26dc313cd4350f172da1b210d49d31cd6146d2fe5156c1a59c8a428602c3e5f85f8f1e078bf0db48d2646c1bae87db47b0ca284245436705e6dc7028868a3a2e2a1ecba3c93f0c289ec7d86da1b6745e9207de9791e70d1436c5915250c8f1183a7579215b02b1bb71b8fa3ece9421abaddbc8110fb6836535d007fb6ad90807da2a191aa8124bfe3643cd08ab62a9246c49430fc86a494f0325)
(br 96
(br 117
(k 8 11 0x2480fb15aa98a7911e07c515aa968b62a2a83a5b058154f99790562c01e693ce4059426eaa1592442b73a4a0e9dfa8f29855790183ec0f03de40bc514bc2060199c1637552d29465118ca079a748b6499f0fc8215b06d9f55499d251b4215b15453bc0fb159cf62119085e2489ab6372fc9622167750239a589253c0f01998e845bab98f327d9188b9d0859c0fd999cffe2fc1e460fde70705)
(k 9 15 0xb8af92d056aa170aac91667c916394d0bd74398505c6c0de45c415d885d9ccb073eac82836388cc3fa05c6c170fe9382e0bdc88a212ff99a0ac5dc41733990425ea60a26ac48b1ca48368b174f1d26c9e1233a21a52d0f28a22e18856c2289e9445e3588b40c75939cece02dec5e03f42fe7016e5df33e6284e9fbb53a3411d5a3c7c1f489745e6e0fb048e5ae5d46e4e052b553cd222ec565a276ede40f9d48e4554a5248140c7922c3c9fe5143ca2e18ce79556d116459d17a4972469190ada980e5240c375507ec1fa01b0cc35b016c4268dc1f65095aa8ca2782806721567515272c49139f5bd64450288a3ce1924139790ad82bcd1d23627ed27818e9293215168151f458fa429a1f4842a5e178b98b4d16c1d4fb7316214d09a425f3a4a16d5403ec6c7b254916c5b5526c2a1f5d7d2151b179926c118b8a93a4b167480f3a0bc740e4f9077d9793f44ab6420a2d9e617f8e6748ead8d8555b0b20a338eccbc81fb1ec0fde703fa14dd936e62c0b8bfc5d9346c4a0d896e56c849c211b45b3201a985ba65387e345b2500a139d636b73202836da21530b73a4a0b6646d10a98f24a8fde904a9212f184e250509c551b3cc01f09549f273f501b1cc953fb4e714ff8ed9f21f47c7d508b79c4d0bef0fa41f6248e2aa1570c9c11ad92cf8215b154511))
(br 88
(br 117
(k 8 12 0x42ea27e872c610c280c221d5e44233de428bdc58f2145ee2f8fc42522c3625b9033c4bf074eb76d62885a28f8a745115e42f030a7920363045161f14cbf21ac5e8a03c9750069e42998e8c60b8e88a22abfc0fd5324c8a170187a8a480b670a64f1f5480d8cb345885351122d244d095e4463eeaba3cba41f22dd48ce64e82e9e1c884352d8a4515577d837bf1546c4239cd85155142ac281f231c8aaff98fd942231ce68459fb9e14ac43924c3c0fb7cd0376b0f154790897fd92ce08dac2314aa8590a6b7e38fc4216fd480f67db8164239859d02ee3f15483639854fe707)
(k 9 18 0x53086a5ac531f40e421d4faba1f4647d5d47f8320390d5918722993f4ba070a3182b3a8ed8f3423108920611406b6c60463e19450dc0c5dc40b8bc9c920ddc47c53ac8c998e8ba0f81c5d03f8f1869d89255614490e2730a063d8e42aa2c5c00ee928c5b5bd8e78fc40e4dc67e8a72c1c0b83ae8c61b18ce77ea4124ffe47c8796c2b00e332aaa186dca614490b96e248a2331a39850359154c603caa63396fd48191f576fc4a80cac8394428ac9ffc3efedc1b87954e614490baaa0921f6f7e389cc2819a83961488063e5886339619a8362e0e6f81f6e1b00de464798d50a06923a9e30c9246469c6f29e3e98a7d9d1592376aa0f056533bc3cd407c87d2f530d43d240c0e83a44e301cb655859d21427054756c2b0330a6aab76424a318537e0f81d32f201c58851285ea612878198d243a8eb32368b1702a632745e3752388c6652f4508c2329852100fe94cf10f034922c5c035f8252986a27f88781a481b71f8836062eafff30464222e78520d45e42afd00e67a9085173efd76214d42f4286d240c01c588433a544352031b170526a170bc84108f80692178ffe178d73c2ebce583e98f201c5a78ea7100e430a1080e0fb498daa9fec10a28210fdcc98685531cc212f3505c42f1338d4108c97f093ab9398bf4c24bc807169e9ff0a692291c4362fe64f90e386429a8150ddf9082fea285fd156301ad4c2909480ac5b8fc4150d886a45f1c5480c5cc31485f54094bc7d196f0c66a490b8e806bb3e3c9a21b03125150aa60bc7417f38641c17a28bb2f8527215b11))
(br 84
(k 9 14 0x6c0dd145c36e25494c138b8d998248d8b82eb20745c54190547c192ec6851538c82a0e144070a922e8c603198db715ec64c8abc86b1f248077b790d6c285370188daf35b19c9aa795e0d99aa908f49c90939b5ea605aa692361f906a49c94f032506ce23289e740c8a8364e2e3884f3a923183f7e12aac2799790c75e8a0a909a84a09cdf2bf0842fd60b9c45b563612494360a91464558d8949c25354ff8bfc24b3de42513c58368a2fcd445938b867f88185d255fe065cc9d22a482e4e2fff309f1a468771413c6875c49a0a68464156189f47e4dc8292309f85344a8ff0926353148508cce9144e43d61481c3a87594534ea6a494e1680f5a13a6d08cd5db88892290a45c1b91e578dbfe4a62e5a36884219d00e160859c3603e53e745c5417ec058b4921f91b02c9f92064a1961d1f02d1cc7e5a482d0fe8941ebc24b58f3490302c9207171b450555e1294c0c85293569)
(k 9 12 0x36ad8923dd796d4c5395048aac7d4c8c3ea98dac53e90b1b5805f6af9954eaec7baf532d03fb2548dc4660846c67532706c591db8873a733191d03e1223e6a4e49790a64eaa248740c33c1b4fa4a98d55401fee967315763ef22ede46b1fe91ad9092826d8c741c12b685aa63e036a6aa0198c749c3512a4803d79a986491b053352d24c6d5431cd5535e3e876352d53639509c7f916caa6a2a968e659248362ff1545f65e368644e2f90b4388ddf87d27caa84a1d06c4a4eb63e03b9e29e28aafa5a548ab1908886d0b58c39a4ca236aa03a5b5e1b171b43718d5f3b2a2758d5aa66a0d94c29ceb68bb19b98e908f82a07f2cb40b02d542e363689f6357ca8c6a66a2ee741d7306c4a0a86c1533929ffc1c86c4b3a0fde71542a25cf210712a536316c35288e48c1ace87ba116f142ea6c6d619817af9d0c6179f006c66aa65a3c95407e54c0c9408ba87cb707dcc752f67c80b1bf41ceb2613aa6e60b511b4969)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch125 : ClosedState 0 238 (0x20000000000000000000000000400a004000000000000000000000000001, 0x1015d5548110000000000000000000000000) :=
(br 96
(br 148
(br 138
(k 8 14 0x15c7b7606836ae3e110450b0d18a1611568166e0893c37058681a1ffab8fb3d583286b680fa78687fe9bab8459e3c0d046f40893e66c3b1e9b80d453689e112b8bff6293c359c7d04231e87c0d08c58b9c906908230fa79ca6803a34e83a374e83b46160e84f1b07050823a0df8423993d06f3203fce0e7ff57450749d008684623160dc3406eac6e0f94f13c2ff246b44f3757390f037a36719a3a1b858688f3906ece0b0d037a3671d4f00a3ffae41b1a2349f56059b9cab81d23156ce077b1101f27f84687efecc2c1f2641a168a21ab039eb985991816761a0d83a729e01f61be9816828a4893ce55c08d37c24121112f)
(br 144
(k 7 9 0x1a68c792528c750e8d8060eccbc84a4d05c58a3693251607bc92b6e08b260b38b2671b01a365e508b267074be65e41bb3c5808c20b01fa1d0d00ff26b38c2e2276643a167a1ec0f3a0140d015b2f110744107c6d9c9d00b685e3dce9920a01bb2521)
(k 9 17 0x9d0368cc321674691cd1b689a0ec3f65e01af2ba7b9d2103c48e283fc0f71174bc040f1c80d6960b68c360a65e4349b704e68c2f07eda2992641a0bda41b86da8a0221ee2315e48ace3c974bc04bfe02cc528c02bf94127868c936908047bc53d174017b119f02c5d2f05d1103e1fb69c9082f61e9a42e64849103ce22fc90443d88a0a459c04140b02c5f2a0753c141c9280b0fca280bb94d02c3922dd97b69e239027e85cc8e674670e535861cceb6e081e1782c145d058690b456d00df39d36e0dfab81cdd68f0459338bc04014e814059f52a0416b9d186085f78810b2b6f1b42f010d8d05e0217e1802da36082024f03eda338086df801251b42f010dc50da0dc116ab80e9bd9c042d9d04a6dc11680511012f99792643c8e8f5320d03e0b572683b575c834bf0db4811023ff286e55cb40963c149a204618141f3c3320d2f01450021d2508802d20084401693ff83ff3d82507f89f73a0df045ae60fd0046fd508d26f72168042b3985a0167d83fc690b6f00bc122b6804362c0140bb40ff65e60c7828da36f09766d40b84bc0664bb3da04008eb682f1db9379280fae9ed9c8a074225e021a42b634ae41a11ad28a0ced23a1b4603f28a228e68c94b94083405cc836734602fc42ba6dc90a0b0d0167346db821bcd5a3e1037b945572d1845a3488ac1112648b461183c5e816fe109a2fed250b20f7128c8b0f6703ab25d2f0d0103)))
(br 144
(k 9 17 0xb247cf8281a2e021b5540ea08aaea16d56ac3d2b17154539e8445c0bc5f6aa1e8bd18175c09d2fa570889a704116b8940a020043de99077c445e3c0b20aaa17c90caaa658144e2f4a0609db562058825d938881fb3d170f07a35eed54f3478bce82efb79d545df3904c1019e8bd181dfe4fdd75b0f45c04346c1b0074a4a034064bc61f4740f690943a01f606d3c7620141b1381785a47d25c123c69c900d4ea14f12876166747c20eb97608895f56d9c34041d3278c4eb105e4e17e984e1381785a44b820185fae0351e4fd5b041671f5667c140665e434aa8069e0f222209eda6641baa8aa07a24e32814df00ff558f9d0aa4611a0858a14d2847ca1209b83ec5887833a55881bc929761735c2f3234e489b590fa453c6496c0b3a07d9284db3a78ba4a06105a42b2bc9fa48828671d29c445d3c8f03a07d9063c14943c64b384c877e7ae12ad85e3e7434062c553e982990109c27173e82e08be87ec5d874941f11e70f4051388dc80ade08822046ecfa360baf4a104b94e89e9470be829281f7b05cfaba4c89c02e23c86fa5592f118f1745dd7478f65b250364fd0956c8f7983d671b17010d21)
(br 152
(k 9 15 0x2f8f0787b0a0a0b814047fc804171282e03924a85c1603c5c02251f9d164060ce3c8f42aa85e7c0b016bfc3b123c5c3c163407cb41f7d3d8b97e058577105828b878a35507cae3294e8c5c0f8b80868d80305008920500e281a361783ea31b162491d0f8297e1781809996237d95c1a02d3e922080819298a1b0820a0180998064b32f20f62f1e110cda43382f3f1e05e7c9b6705818aa26d9e3c170fc30519386b1068058d124356cb102d240c9437104d21b8fef2c6523274ce0796a688f9d33846d207c8847f9ce9a67b6747e93f405106741702e3ffd33db38461ee3446ba9177e80a9d06e06d33db38b51fbd23ccf36d9d074b4ac062c5901c3b468105cdf232d222e1d34e485a250ae921670c5c167c052f5a4aa128c39f0557014021baac740557171ff8005649fb86274b4022e1542f3e0b321542f4e0b9bc587a2ad6405a7eda6f43dd3bc8196931f3ab24799c16d37e0151e92ae03e4d3558dc7405571705a2e12858df058ae0b1b17059900f3a79d38de2c3c9f6481fff8ae4bf1567e8c1c527361414058bd249424b883a1ff9780818aa4ea482e0bc780b5514c5e8c6c49250562f01a48e22f17010d39)
(br 156
(br 139
(k 8 16 0xb55c232ab494a491239aea4a4c8922d530a51724969e21b05571e801a500525a40f6359b4a005741d53592012da501f62f49ed04907cc6a44cc942b8b9242d271a404010021e2da50bc66924b2f90f4349380704488155c2700955a4a5668cc963c169e91b3f72c5729c94451a49de20fb3881e92d595a4e17721d5560b1b156eff1d414532aa49e88d2d588143349252a4730e82c141e91a4b4d18922acaa2e491cd146c3346e348d332522c3e19b88ca1d2f010d)
(br 83
(k 7 12 0x8207d8418f173307fb0746e829b990336955d127046690fc8223ab4998661134939681a068ce233608de20fb1745dd367410cced198883ff692d011625500d3801cb069b8a5810b493923a8088113a94b41605a4a3ec00d3801cb37dfed016aa115a6732d5b2040e7d0f28a8fb490fc8160dc1f639d38678d9b8f34d04c57d3325)
(k 9 15 0x5505082594f828084e4880b7c3480e485a2e2ca94170f0504b935e3cc3779b880838d2d1804b409fb4b46f068092adc68b65281997f45c359c730b14aaa52969281d169b56c550740f0ee0955b6943d1cc441583e5563a2e4e2c83317a505c3c14170467d6f1bfc42c9982d28ce1a023609eb407fa691a32a3ec740ea980b9601f637d874440e97b4d1ba811092dad2299381424d190aa60d011d2e47cccd5039d44d7d1949a1f51fa9f1d47d83e751d4373a8ff542eff1255e1fea851f61f9007f93922823a664a1549402d709f913f4bf61b49c1a36b6139b402095b40392368ab462a83aab6d273c4046e940dba9c407e9d5402660b32f20044a23494ff2b61284b621280d75a301a50045707d8552f4e67aea362e1788c55cc85f46ea0585c9c670497507d978080f90056c924b9a16c8c57750b1a3a5552485702caa733d75170174a1e8b93837170ddd43d110ea3679690ef4d2f5940fa6cbe46567ee584669a3c822f72ae5a07faf21fe4571ff9681605d8d28afb03882071b27c1f07dbca49287e42a806d1ba8f5246c1e9361be106b380d752f01bf0f401cf4cb07ee55cb45dc467194b4672739839b1475dfa314751fbd200ab43e0bbbf416ab8951fb3e1b9641f651d5a4f46d04e3fc80ad94e671a41f5b0783eb8b7ac80829225337ab4a73281f23a388365a3e2e0951fe12809b4fa927ff0d2e6ad1cc443705e7c6706ef25a8fd0dc651bb49e8e82492f899c1e80b88e6125ff31fb08968ff582e1d209f4550b9387949253a47a271242ede112daf3345)))
(k 9 15 0x3386a952a17dac4333aa65e44906b7c798f390e4946b87a3c25198e5241425068954786e198762178259d7917f6666b83ed2514990177c2f799b42fc95184dac8d34e7b331a5d41407c44d392325155d263c028c1956d10527241b51654b105992c4af0e5871e92ae1e08a838630d1654420108a3b751bed1e92368724d4911e928aae1b7e128b42da3305b4250108c4a4204fd36cc8052f213315c0115e742d36804be6442ebae3a8f47fb0bfa32cff24937ca984e490091a5a4a168ff616ab808be89cb4024bbe041532bb699976575182dd75d14574c8a50ff25fd6721314257d094925fd076668c4128ccc233d0df7863da94f3f52117b966d49451f5ae21007db3905d44d232fe8086ad8276d1b436bacc9c88420998ae4e8be6442ebae1ec443ae59e8ea7bbf1a42d3dc50df2bb4aac4bf5d828b1a557df03e0fb15c69a305ba88205816aeea7bae8a4c87fb1d42ce4a3250215b24ba8563fd856b60f71504214fcb38825faedd45e83e7a8ada490b17f823a934acbcbfa16c2f3ceb8ffcd71af86da49451241d5b56c73be4aae1aaa02e34110be447405dc9f47c234d75545571f41e8f23c84445e839e968221581f6ce03fd555707fa7a164e822aa2775c420f294553ad5f5d14f4b467255ae8f07f5816563380d1d2f0112416078aa6f0bd703655148f0690a0ba81d2b1c88478d18ac0221d72ac562b9c878913a504742c838ca1d9157450e4422a55c2fe90eb85e0797f41d2a9cd1914d7010d9b17)))))
(br 144
(br 92
(br 106
(k 9 16 0xba4f93e85b5d1a40f2b1785ebac32629c3cf43323c3fed387888126923fc0f1116c208cae8f623d60480c222ec58ff4066366ba70f3d9e835ad81fea09f576840f3d888090f3d9efa85b8d869750951ad812a70f09fea700c41690696f27f9bfdd577372c2ddd849decdae86479690131e0fed4437f82fd6289345e439a07ec51f57b0a271a705ccd099b7d03a8f28849ecf29e179eda584052e819134bedc4a695ff89b61025373a0cdd8a21538fa8325d252f5a53fa00c133626e2c953e842b0742b0ea4fad6e1228909eac84a014956c7528c28612db68d84250e489c19164193aaedf8245d1be59a2ed0bffd7f61788b9b3aae836a11907e810b29f56c8b0e82a8b58511d22c32ba066782f1b1d39c3a17bffd7f63d832bff67833ce668e83f4211641ee2675115230bf22ec1fa5123012417d2b0ce3a1f584ae8c1d046eb6b2747a361212c58da12be934856411378fa420889c2353bee086721517b0eb16029ec247d2123d3c9f109293a671173a3ab3abe467117421bbb0dfede0fd415d1f0c2562ee6d74612e8d8ba0dd755f20dd74320fd0bb4223bf1741d185b41fa376e1754f360eb0a862c2ddf80baa0f1262b7117091746b0bbcf1f3a3d87c458faedd928711d69894a70f23d4ef6220a875155b056141779e3c15428ba377606e3c5d15bfdb1c43a8deb85d1b07436f31e5b8ba36371527d85dbf0baaf91b28424a18b6b693b)
(br 146
(k 8 13 0xdf6028188b610887b6d4eb4c78c2368ac7c0f88c84641597926fa3ebdae82b1f0bd8e2a9aae8593d82c7c1d15adc64b74d845d2cddd93d77540fe08740b8f9764f5d0fd8ea7d0e82e9f8e279aca8284cddf58179741505362e0e8c39222c170ef5accd9ce1d2da8b689b368b8793b5807abf4463202f257415b59b66b750f446a26a2663c61088eabb3e0bad73eaa288bbb62eb5ca828051aaa98ea511f3be65296d36516b6d2785184e7328a2e70b1f03b7b3ab28bc443d8880fbddd83d043cf4c3df43595885446436b28ea161d42d749d058c882692fa31322e0183e5d6b016d7923ccded71faa28b3cd7358eca828f36d1b41e2e5d865714e9a42a5adc45e3ada05d3bf3170feb271b)
(k 9 16 0x254c73783c2e6b270fa27eea8ba424a4a9742e8bc58ebc1029ac9c4a2ff0d427b71080a2706421db0289dac6c056b8aa216b25194108c8eabb36128d410baae9ec4454252dc6c2e8289c5c089425e4a42af9a90aa328b046321f2123c4ec5b5938330bfc7bbb8b03e7d50e0bc8a50f3d9092810a88f8bf353c828f3879ec8464541be745c4e99b05e411104227d08c76aa336e194940fbdce908d9163daa83e420b6aa28c5b59e49c34e383208fcc85ac5f8845e3c0cdbd18c7732887beb34aa8aa39e08e7322e4e364d8761f07cd48428442a23e0fb304c1d730675e4c703e4555b1b251445e147cc17a31902e33361447d94557f21ec4410e38fa8c458f830b4c58b8a82f1122c423e4a1286cd20c23a551b172757c8b69d2e516d60443a05a747e2c1f0c9080fcead93de4978db4694583af20b8280a016fedc0513c5b583d3713cc90299c58da07bd5c26af24a22e8c0b0281167cf0ee08e1ab5f89fdf50239f826a1715064558ed199ec728c17f5b2c0f9276dc10acbaaa09cc11d612e83e8fb083e163382d76645c6c0c078884a82aa8766aba0ec463263a942ab5ad8aa0a4e0648c76ba3a8ea7fd046ac192300aaa355dbfb70324e88db808e3ca84e3d88b6e08bb270df6059526419558aedc2737d80db5546cc10a7e3191ec1e22da34982355d19cda3519cf0ecc11aae85dc11b52a6a2332f22ea3c5d0c8f4750e888a83215e38233a4a2e8da11a0944647511352185)))
(br 88
(br 90
(k 8 12 0x241f2cc5f3e4fd4b585604bed2802a9126334a27f4152f23064023e05f1e1f5ac0115a9610bb23038c858ea08152be6a4332753416529a80e3a244cd6614a10b3767d8f1ac2b3ec7cf9762a2c87809282b1ffd9e0e37cd4641d0913ffb3ea41c1d198503e6f07465ac270640e85350f09164b77b1643c9d00e1e6b520ac0809e802a504a821e2eb04010bec3f7e00c580e2a0ff00e4be62fc24a9164043f611e4e1201024827fb0b2021fb992ab883e0a83c04268a8121f5242d29a81b753c8251501eb56c388391e1501592f11)
(br 84
(k 8 15 0x25598e9a6c40392905220205802a93d0040fdb8889de3a88cb20b8e953927ad61c406b2018e803d3ca9377f0a0880c053c244785f24d5250224f12d8982190f9a92202f20463c4998c04d4164d41c029e139e00cd4031502c4f3585016c1b11835203171b1223485d88410707cb3070b35790ac07850cc74196b2370771208820629c71cd07854f0d436072949cf48f2a51f0a0b9c46c442664690d3c77e1e8d8364a01a944fbf3509cd63500e5d6b4f13fa37139e8483a191f432b234824251b07096c431b58d31e4e1e87ab23b2fd3cd406dc7180ec40e84f8f13b4b58545c1109e3ad6120eda422251ac4a358963c914f07018b)
(k 9 15 0x154694f1282ef102e22120e9a6144b920d8014f790b84f612b0ac6a4582435ad15a7ae86a1aac80737b481f00a78ed383a2b610bd745fe2c402171d1a42f4f5dc90305c250105c4a1793611633517f832690e881355dc91513c250253cac4d84874d21b03a07024ad3c048b2504a320583609592b0ada4330253c740c6b128a8bfc0e8c8d2155d002bf8b174243c824740d3c250c8091f1107da40cab584cf0386564741771822123480aec7e483206474358e8acf4241705df31b0999174336e0fc5d2ea8179a8aa1f009e95842805340b2f3508ae869550fa552b11974d415928f45d69010824f35004f6fedc2e854d42e81f6d22e0bf88174f02ccc0e2c0a83a27ae819a8d240ed9764a07cd44b9e0cc74bb3202f23880cbf30c281f2b2eb58cb0faa5037e630816bbf05e56c69e3587b3b178716b632b26d0a50aa576d6baaa6a2a546c20b01bb886bd39b5948838d63e9e3a083ae75b58f84ede02d040332c4e2ee23a13fc59d516ee23a567a0746a3e1aae80e020bb7f0a5da64063c6f2e818884cf80fd89f462eb3cd42410a6a336e20816ebbb03726fa0f60fdcb0700fd355d24c7d855b8c8490a02c5f65d4080b1f03a781fb1e87d4f1deb1758215c289e7d0164f17d974acd664267dac852a4d41b171595)))
(br 84
(br 142
(k 8 11 0x270041ce74d09a560b37003aa01c05c2e0b6ac66408808150107c832268770403eb85405b6dc6c0f807c60fe0b68662fda96c4270641c0408dd89c0d4775c231507cf03a0e00cd47c0a8380e231f0b9979020a797207c6509e705b4671a42ec44e81f65639e759e4e0316428041ab68b20220aa4039fae0890a5cb68ca0fdb3d64224e1e614df4fdb04d69411214da6a1a82203760bf66a119d1521)
(k 9 15 0xf20547cf21ad0fb3fc8ac266455858aedc0087f5c558adac1985a51e45484d709c02138073401bb004cc6c7500645e4058d8566a1580fd17270d4172ff80848e812104bf95090077e0df2132b0a6a09fa030b8126a561e5ae17070246474053c090ad4a420243f63882e8c6c0ad666e413502f32362115042f6254256f965f8d409194d656149902c179902c768c6c1b1086a7ff0d73c172fedc37462a0e0b86e3596546361b86f3c241f146950a15211904206aeffdf09a5294172109a32208b84b583a166948405bbfc56120749aab15b58b8d9380a86cac1d07b700c2c9583a0fae03832b21d678b848359675c2a6a42027a0850f978eba3d324a9a84267175b603ccce8074cbc9924d9ec1c84d45401bc9828f210480623c9f6430a183322e132831e670242e0b81a3c9f64ef7f58424c8bd58d938120139eca0e012e3924e388591deb8f62a6a42022209db5620107c1607c16374603796d6104751b6b172700fae158b808482e0109de40b93804273c3501c09df9503d0fd8b8c917a31b06a371b4a2163e059821135071506a850305c24090823deb158b8d93cc8350e946160e529ce73882d74a0f90046c77f8493db8076d06e822e0b82e8226bd81d64a0b5938564e881176b27018b69))
(k 8 12 0x8b07cd296c070cb683208c64f4846b0181ac5e7c2404b5909e803d12749a01e8916096b9f01f61ae7c245da49c5ead860cf80c9c5b070ba0620ad83ee2cd1790195b6d212503a211702e439216c124e3e81d3d17219f27cb634a7404b4b58bc78c2090741c790b93818084210afec1bfc84f23a158010dcd41f7160581d2f07791b41eeef04048494b70644d01213d1748b2b0177e79076915))))
(br 92
(br 148
(br 138
(k 8 14 0x315ec762e9b848041def8051a4e8bc9d0ecbe646c17b3c06364687d3c1fda6c220a123791aae4a8bfe05ab8d8162f054513a2f0f47616360df6c1d978d828020902d160797abbd71a234fc941104416b478ca711794601a93051e0f63fb8b419d5b0f71e05d597687e8f63fb4105f261f69064f46c23e747c16558dc6471014f6d234760ee646c5d390ec1e759947c211924c325eda458ae2fc9bcd236050307cae3dad9cc192f45084370f0bb36372f01671a44559002bb0bdc426a42f16d1469390e4ce2fcf0b6e352360486e02048073c1b8c8446fc8bc06a53c4f164450483f5c42fc8642c9a0897828e826ce8d32612452ec450efacdfe20cd88a0304e68593d1d9b8c9160268c3c6d9d5d0e2670f0181)
(k 9 14 0x6a32e15900a124d17a461b1b8c85840a2c2c2405de8dedc9334832f2059b97ae90236800c587633b7021b5d210d42e9b90811099f0240b192eb58213899c04092e8076e04338083e012ff8d952a3186da1bd983e6508bc9a86a1047c2c0b1aae8488554a8d9c37c9a80a78782f1eca2333a1ec651445114cf6e2f012a4199d13433022c8e83201510098128ce8f619452dc5e066dc5e8a4d0147c8368321302519d074a2095ec6514b71796e2f452680f59bfc074ec1d593d808ea3ac9aeb285e178e88ad8753500803d619ece6a011102beddb00401eb5b810a23d5b0a2afd55b88286559004caba0c976a4a322b042f090bc042e80e79823484d48d865399a82c32ae9144dae9a88b5d012f816d28ca3090dae20200c087818cf05f90b5f82ad8d60b06cd634b38b64f0bb708a36812f6d0bc1b0b09b1bc70281e08655b408197b2ece8d35b0654fdadac808c953f6e15b7b45210bb2605fd7b605de80c6c7b0323ff0b2c21fbed1ec7b25210a2b20f931ec4ada07ecda173a144167b09586361b70c8d6d149d174bc8a144ffe16115ec173207ec79c395050957))
(br 152
(br 95
(k 7 10 0x19954122aef81e092d80dac0bf182e12254d43dad86e061214c24098f176b0505c154653d9c8bceb68a2571b40b413e86977ed18718f35828b848d86b61b6859145ee74241a82c240c0963ab9282884b58ba15945ec94063d824cb07e87bcb2fdb6741cac9edc4650d9d27b8b671701)
(br 149
(k 7 10 0x214510d8047fa00df8350d8372aaa1c8bef86a1a8043cb6719b40586c940a39495738c2ec6a2c045dac2482e7362c682e720a248ba49298281e6b0a2fc5d8d411c3578a1ce681e69510103)
(br 77
(k 9 14 0xf25d804e47933ce53fa1a4024e8d73c2436ab804e72c79214ae01399306e720b97637289cc9b083a1ca88b71b1ca7f4bd0a212048e47fae3962f46c5139933d14451031e63e840b82e0fd9b15c2e6b03c1284ab85e3e7404819a82e1903a72ae16003162e1b86c177b00aae3e8bcd849e6670dc74a272c210a0135331e4ae4a1745efa0195d4426841b2f424727a8fd0176d1280befd48ab0a0a2a8daaf6e361740c5d2aca84a35974360aae06cd60a6a808b86e3d0cc7adfb05c6e7d05f36e64f90179d1b26cc20a1e80c980112c09f45751a1eb10a6a4d98e3e8de3c06c20a1792e787a17614fac23ed0db84807c8788512a48040c052e8045c17128120e8ba4c160aae739a254a6aa2a87292060255c091714c5d048bd18d80184b58d60f2a9565103853514e721c85c6f05d4c6e12d633867955519aaa5303850722984ab85c6c14490d417a2c32ba121a82c5e92060670c920dc2e74092482ab92835958483a4a408512fd9ac0aa6061240c3ceb45869713917018d)
(br 167
(k 9 16 0x2e8ba01bf1470c0505c6c5d018fe8820f0587201c28bff0106c7f65b4909ff090c82d7734856186ed6331c8690117b3012325d0721e1b9a45c047fb261f5742ec3f4ca020582e4e87808ff4050a2064a02d04faba0785c06ce2c1d076a417931754e178dc7f40bccedf341764c00c9e784a2c7fa22124145501c282e360935624c58195c95cc338bccc120255c32848b847848bd18d85755248579339806c22b94dac2401a2c53096b0246c5c1404c58da058bc242f49030cee63388ab9286b091ec94b703b6e0e97a98186e24818788b9d03aa30919e2c3c5c07ac0f2e8193306c5fac0047f61e0e57fe048e401171fd812b6925dcd0120203f5c407924acbb3a351fe817db95926ca0256c15c96dc6f678336e12925dcd004326f00c04818795d947fb42072ba0a05e92064a09f2f605f42a6064ea84061e1b9a4ba2e03160155cab2a8c8539d254030f350e4532bc797a4b98011701a81e792bc8676e1ce3c01711a946492f0911cb)
(k 8 13 0xaa170505c0455816140200aacf6dc551255c548287a022e0f554023e833192bb98f45e640f1e87aaa2493adaaf6e36009f426958bc01373ec982f07e5842f5da100b0a0645e2e02ab8d9424ae60814d2b0cce83a010cb88ae167a12129741bce8d4041706c648b2143a513949730d21206e120a0ff4041fa07812af3a0df21e2ac3c0cd424ca812ae5f4205c04049b8c9e87a0badc6c2692bc8de0d87fb1e7d1a9365e122203ccce63d06a2f191edb871214025e920b83cbb320bccc7b6e361ad0ab624d5c6f32e78336e92028325eba518321e14e14360dc0cae4a92e60668c190f3d090350f2b94605170bc0d24573d39cdcb)))))
(br 160
(k 8 13 0x1cc595108866bd930ac4f914a4fb93092caa21bf6ca6f11750041e571f0aeb20f1909c09d32fcbff174d2d5159becbf4fed088a050a617ab27736b144fa2beaaacc714525920a289948a02328f23a50b4aac4901564049c5115402fa39069cd270cd44243e998d327091707eb890a730d34627a928c8a0f93a983d270795f042bac856baaa0899a5d8d1d65b8d1e999562b75170bb9e348b90a1e09d6dae17e433e1d31b6154c059c731744a5593d48274fe8d7a91d2e8b982090b878c7a91b47519d4928155c2c24d1914450887404450249c5d1267f2039e304b649a32949252e08249ea44516c9caa0ae8d24249988ada32f34660efa9380a98c252ba8ea209d424ec5c36925140bea882754905572f)
(k 9 13 0xda49250724ed61c8d6456d0bb389a3708d1f61ce69785fb164924a66178bf63399e5e04c781f92fd8665d24c291a3904b5938826b33872cd2f1245fb3301db06e6975a6424010047900a9c281214e346e664a0b80401850b26657254fc885270249419db8240417824045cafbe5fb05d17271a96e2889426a40487e48d1c4249cdb6389c054dac6d3a82429b5938231c5ad4c040f99d4c0924ab92a2ad8191705c92ae158d2ba2eb69a82e4d6f9144922dde0f91254c1e26d9c5d39858bb5938ba0f1165e8a1797492171e8cad21a8bc2e8be61783a34ae8ffc092fc85d7504e983235174be85ac0424b58ba04e69156c24e581fe8f4bfa3cadac87e48f0bcbfa5b332581072920e52614659ac7ab2044bd24042fe812b6560d554cb3731c6a37a4c28cb0f9b80ae820cda7f4c739570126b610445e9207a3a2b09172b8370084adb8892550aa92a6288e50a49010bfa850ac3ab6124bd4c4957253305))))
(br 148
(br 88
(br 102
(k 8 15 0x145645cc119eb22e720b86e28df86ac7ae0797403f6ece2b3a60d43fa1a82ecdec840f6396c715da342f7903f627abece4d4039ec59731647fecf3917f10bc1b935d85e254bfe177e103a37e33ad98c0f3cefc339a63cdf815b4fd84637389a31e388d91e81bf27d8ec61fb213a40cac83c1b2d97b887a230b64277762e8a06d7219170305cea35a88c2359859fe03a0307cd698aa1791bf89c4ca345e46e5d8c26b1ff8d66bb61af143bd3170fd83f417876ccea0f08cea510b145ec2fc8567885a89ffc2d8ddd417b0822910f1d08c9ea20fde727417e1a782fc31aa4c5d11bf2745148a78730ed69ef9d6c0441f73a03b88590dd1fba65b2f17cf0bc109e72504172e87b232ed08de04178b8112f1b1b8e8ad5908584177b511909)
(k 9 16 0xd21fd859745d0f411b6c9e8fd690bc76089919eaf939a917407c7853509b413501c6e7a110913c4507c8039b9e882751e41c44246739c320e1e53223826a03e5aa35010f0375dd14d9e45d2f214f604858021f1bac8d4f42f0d8ba82750cf590f1783889326501c4403b7ea42efac282f75c6964076c05a28f603a201f24590fc78db49088a0e8b9eb690880819204047400e888101f5696b0bc820e9e8cad21136cad08e68237e006dcad0897b8cf81201a59905e69d10f6b41d03889a80ea9205345e04ce83581164163b764ab615822ba02c612f3510202024bcd56dc40441cd4039ad486ce21e06004d4c1234d65408b3cdfa2b21184160382cbb2a0af7c612e8090e68f248978021723e19b3350642cf410cca4c0167084e60f350b6b25e2260804136a4d65403b7ea41f45234b20242d37e03bdf21a91666a213d01a83b7ea485a6741d0886e164847da4327851417fea5ae023616404089acf86a1a8090adb8b18c3559c8cf39a90a27201ce6a77c0217604a207090562307b899a017924237bb02c2317adb8a085f90720edfa903e6e120780a78e845670990b0f10a88457109ee21e3a134ac1d268f8081671279cc1c468dc2410d488d412884ce846e21b858c9e81b048f9467b318f60487e48e22f1d190bc0f90bce12787d5838ba091c45e02118bc742f0721110ec223d98c22b886e1e3a228421615f2e210859e9cef6a23e1ee2c421f5d06ce24f0ddcc1c3583c0f71338591d2f21084c9a907016917))
(k 9 16 0x27c10b6825ac109a869851a4d5aea4098f3186b090331e09215703ec667114ce35070c135630648a2fbe129142167136c66b9abb0d5ae07c0edfbd301c320bfeae8a03808bb882179a282103b480801076b83707d34a83ef63199c9907c1004d35d0335bf0641600b38194fbd411c135084190bed826a020e0e4139a338320f7e1683207357103132bb1d33c3211005a41c5c03888220304406fd8ea40c8845c4f9a8321f10aba087a0bab87a23e421c157c96318c11358b842aece0b4f24d9b8aed26a114d43d63264250b41fbce39e7ab9083ced7857318ae6336ce908f1393680c5c79038d2420215c3204b7e45c092105cd346016122e01bb05c09579d2fe81900e8cda120f4d20c8255e7484215d80ed8320395c3230c2472df902e745c2ea68d2162b8c8193d3489a39b54655e7484071080d7c08219957946016fc83d07da5b407012ff87aa9608257883ec690b09003c37e12203c2e2062fd1422e1b681fb211c4058c0c8881d03d18d21e8c8443f7322e2ecc75e228ce22a8ce8afbfc1211043a0723c17b612b0c177a128640c24ab266ecaf710643d0b0bec515782486749527664559a41cffe214517571b03e1b9a42d46da4e851e19eda42c245d398077962bd8048125ff6d0c9ce19079916756039bdb83e403d983ef21e41e7c3701c3f660fbce180e126f9352b4671a958093a2ddb63a3c8dc1cd55cf10dcd2126fc9b457788247ff36ce8da02024641901c335603e2f887b1b85e181245eaa646b57f884ccdb98168251f39d07c80e0e439696d04d188b2b08d220e026f9174f))
(br 84
(k 9 16 0x2c4923507292d61b08b1ca4b586c5fe348445d05d88f20c9743f62ee19a8690bee7407289aa496213f41fb1770cd403ce9224103944d524ffe0d4649d20b2ca2922ff852144d9bb5844790472d041bb586f0a0e121440ff8f002a2d617423622c41c059d1f20483e4378dc24114980bbf3506b7e19bc8d672930a3382d7a265e4070ff7839e107c9a835190394e161f42fbe35d091ac5b83e4d52494091c89108e59aed3428e8728b514922c2348e781239073563767ee583855dbac91a79b11901030241b849ab5c5d788a6372e8642407fa389c9b849a8d51d0186a1292d62988fabdf23c530cb5924246c3d0764c39590dc26875ac6a8fd47a486e2ca463c7b67070cb352cdb8c80b19521c943e3c637f0cd47119672d61c8940d24371e78cc62cadc726a0b17e531fd84ce59c9bb58c631e18d8d64104474117d035cea48d5641c94255ce30171a710903d264ddc4240b26e0e0e8fb882ce77c0e4096fde9b8c78f118c0e344d8a6697be301c592a11d483ff8d2f19de713fe4cabe5f18c60672618f6a60f80f5a01e4c3ea63fb379be9b4587146e59c9b84b5847e19c88f711caa77c02e570d1e628a6c6d6123623c04b5bda99aad3030117)
(br 156
(k 8 16 0xe4695d0a2722bd5170720e1ca48cf5183925a428d84247256249960e1a8faea9812390331a05d9fab9390e46e12d6048e4955c2683b8e920ea840440808b86e5c9c8724aae2ff1723a588043d28ea9745c1873d960e08f901711aa4849cf1ae9372d21a81c2f495d53c9016ba02c9fa33f8ab83957177c45f618c56c21c858a93964aa9a8160de8d840b2ea094651b09c4e42451c68bacf390ba82469c848b80bc901ce61c97872ffb67c91a9b0e9a48fd0dd84091ccbfc1c97b3e63fa04a2c71024d72c4fd826dc573497a086a4597aea48635f9c916eff0e7e646c58c6722e14f2cde37a84726e12d615afc2b01cfabaaa17f6e822aaea4c284c8583e42bad82c1fe996aeba120be4d22dc742f5d05f1e5ba0b7e41f25749259f)
(k 9 12 0xae6a2eaa81744aaf9ef3521aef81e9e4d47955958510aaa6180e2ee7953330a4282f5d7d5595104e238e1b1853b8b19cf862d92ab8481a848df62ff03a5d204df62ff0fa37d8bfe54491740149c53ea9b1817fca80149531731cc3549a8c6350d257391700f9318bd4efa141abe8dc0fedf439375711acb575b39cd1cb0ac3baa124f63fb53125bc2bb89bb18a6318c67de71647a57cb1fd863492eb780e5707f7322ccd86371309c9b8b84cfb587be30486ca107dec042f3797422691742269048d82b3939856f6110727307ded45a7545c679c86b39e305c92cf09604255c0e9746fb0ba379e18a9202a6c6044318bc2474bb9e0756492a62f922b954208f8e45c2b9c82c9c8be1efa140769c7b6b6306e0ff58dc45e1b8bf0c6f0ba726ed62e1783763124e7c40de9cbf0c319862e6ed62557099f8f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch158 : ClosedState 0 238 (0x200000000000000000000000004008284000000000000000000000000001, 0x15d7448000000000000000000000000000) :=
(br 108
(k 9 13 0x7314c749c0b6f69ae66218cb4450c53454710fe629a4e3e2b84a3e68a041f3103e63c6da1885f66d55081f16b2b43ee292138711f0c49c3d208978db5821380a29939896b7818e60b5ccdc77dc88d576722c4a15732318c9e13c8454f439c697222b9a48b20a635cc9e1405055c613c2c68463f88d6c2a8a2085414f78b4de2c4d118feb602a784e2a42c20aa4f1a0a8e71a3700b8e2487e8cde7b6e3684aaa1184ab68149452342d09d24de2c0c2c4e859266f0b67b0d6504ce3b985b27fce86858a8ae00c1f4f4937b28329e9cd242c9425675ac32d9894af020ff9a058f714942a94c73cb3f92a480fd99967a4aaeb60f6d60dfac55cc38bd9ce6f2b8a8f98a282a2580d4c7f01854c43d209eca46b0742a552987a0de75cc956c55054b273b09fdacc5143706e1a2a097bc3a7f1ec356c79ac8f4827b290b06b01eda986337d8a77603185fd6c71319fc715b0a81a5303312147b4d296f2709074030ea482c314502c8a5707caa213123c228fa08e70c31850503ec20f9e88b189947dbc4903c3db71f0b2d0240ea9f186f18969efbc048b47dfc1ba285a60a99c5be3c0fdba2c379681f66214cb42472060743ee223104dca49c1ed383da74907a166e0127a4e3a058e2cdb309c1e13bbed962780c210fb76f00c9e293d1f2533)
(br 104
(br 106
(k 8 13 0x5414b582a9faa21f2d64f0f0370f4f19c54843777984149bb79380f03f4ce2a393d8681505d17542913266073e2cc7faad0b89e35290f13ed62798c0917152105b328b1bd649c07e83fcacb880f3d670d1d0de1d148376f0e8bea852039f22c4d630eb5a062b40ca13db191652de08d6474343fba9646f8b270afd6b0dc3af5e8d28821a046b21a361d6b61a9e08e2c5484bc6314966376f2cc1ac99b8789f6b005374f0f34454840660629a75ed68deea5da2c07f82a52de6e4e0e0f6b5ce0f59d8c52228b846a5279562a08d3c5c308a9482a5285c7fa27a944f171ac56b40c3c17278c617152197)
(br 101
(k 8 12 0x28c09e7cb56dac1b450c66b0e0a43c0b95eb5662b82338f467bd0deb731e9d7a0a3793d681b331fc66de4bb08d615638976d533d1f711146a0568c3ab3a29261cba9ab9871150dee28a4b9550e6a3e1d5bc308f55f1c4f0b4cc336307dc6cc14c70e6b6455329c2d1aba81756d08a47dbc9c0c1542ece0a2719ce661bd116c230b9ba841b30545f90565441388d4a5840aac9e8f9180190e6a5a6891455cc1cc38554e74d98522d0ad68de151cc980f738b05114520de0fb1cd382e8a06458de0609152737)
(k 9 14 0xe62f298fe1d3a47dc449979e63bdec0ab6e63fa9441951f4d0d6822d3714a156d154d415138b83517db99c171c855cf341f07c36395310ee36d1a8ce2f171d0aa5e1f570fc81fd0d4aa36178adf8b225c3ca1612e4962e2a0fbfb8817451a86a1a1682e8a0b57f247e9a8f805cf475c49e0a0b82a17cd05c535fd82b6e0badc53be0d82e2b9bda0c23a7a20ba87e43702e367a2c9782e3ee24ede0605e1a36150526a270a406820e60fde709c346c0695c0c5584277f06ad6388689a2af65189a2f15184731fe9662f55359307c108a9783f4642806826a27d6c17030a6b61a10834549dbc1d2847c9d0d6c69a717b08c636102ea6575b1a29a1847dc5ec6c5b05c9c532b8ae2d9ffcde0d611b0300c1a1347c1aae2a8a121b80ca901b78570331a2926750460a3a4a83c8a1e9acbc285345068a40fa08e40c9c610064e1f3d2949e8709c0b8e8281b79680304868460a1e8a68a0d164a13d03270152601ba8463a5e05c17018e803670d4519c7a6b2e21c7fe97028064e00cb923350d4aa2d81ab20f3d71451f1b33)))
(br 140
(k 8 13 0x2d05c079d151282fdc28bf1981b2806726a0661180e646c726a058a868248921e2f033d9bccc078f95c9f2b84611b98fdb815231b80e2c2c11954174f0660623b71b458ce339ffc030ff4479e7f390705046851ec4637610b014575482e24d955c7329a4e68534902d5c3f20575fcfa95526fc6c1fe92818613a943c25503284ea467b330aa750d41666067499c8c0d918a86e1b8ff437233906f9a9d5d8751bb98ff4ab23250745)
(br 144
(k 9 14 0xda8207b3e1201207a21581fd176b4123dec9c0309edc0b05d944e12059251e02c0f9c702c5c59b5a481a09ec04372680fb8b10466964a0031b164b3046b0102c031a01c5d2c0c54150d40ccf0a8360bb8819384617e2b46350304a7a30a5cb8d638818542e4e161174a4a0d84a972e1aa486d1ad28da924e661a85437c90a15bfb70d4c10bcc8936e360a80633258b14635034b071aa4a09c1c1b09c1cca936e093022fda08816b3d8949c2b16021e006363e0b22e4ede01e063e12e7d242c155b81f331b258ce0dca83e1bb3230476e0ac59b81b1f2b0700b1d054ae64b31bcfeb20391db803490dc461e153dc5808284e1ec9f9c3db98f427eb07d90a3893836060dc9dad841ac286a37260186fb3fc83a97c925e4c3508c9c03931b3306a12048541b351f012e203268126e4ede0d8541b270f837273d8062b161261431e54d46c31b59b49c240acb8464d274b0b32c46184ca2b1a0f5979a1d4ac6ff00d96344608d843d0b991b065cbd7019469dd527413a4b5cf848378d0d6c24615bd81661158b010d)
(k 9 15 0x15c3e6f330cd0a07c842bb0a167dac4d1346eae1e1242e820616389041b0f4e564bd0e4dc8c3d19984063e0e0b96e532105c420b8175371c98f1aa2e127254c0c4d118ce15b5df88f531710a8239030f0107c27b05b4420e02d3c04004df29f0a1086c9e61084c20eae279920e0466f94f01170c2170082e12809eb897f0206042a705d14f47c3bd346e7aae1e872229eac8b73d1f11472460e06ede0be4f44f5b211651ac61345e0fbf0f446e207a78b8080e108089eb70a1d7ead675a785e9d1fdc58c459efc48a07576101e022e4364b17164d65b0d80b881828a84e5080801452595c660a07f19ac80a995c3580848024d4b5b0928a119ac9c4525c29b68105ea68b25ad93e17a98280a080235ed9b6ca0bc060433053905ec20b2a85e2b85848a60fe55d242ba48289724879a89255d48de19825c4496097a983c9c090b23a662302c7fa19d64163a97d684967b682f59530cc721eca02360bccc2324858336d18c0b57091b30caa49050bd4b712847a1ee6e59263dc58560b4b024650dd058fac8bcb8d0215b31b887206b21085b210dc297222c746ec2823923014f0bcc6228452f81608180611807838e01b0d82da1608a2f5b210cd57cab56c178d82db40c058d9260b9d042b68aae1245a140f134672f5b2103b020533d02da38943021e0602c8fd59036e20b13806612f8d6301150d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch165 : ClosedState 0 238 (0x200000000000000000000000004008084040000000000000000000000001, 0x15d7648000000000000000000000000000) :=
(br 116
(k 9 15 0x8107e3c04b8805aad991805caed83d3432e799e1a328b37b19952b1b024425288c6e194f4f69b0203f603b46fc2e3ff0563e36848561ffb445f0c0663419092b81072da0f59456121b3a2a4d82c17871056c23072467ff05c6e4116c8f2c537f07344b607eccca8229cdbe82e05c8e1c3b81d846500d59611f7d097b012e23a817a2462fc65712fd83d346c05d990e9a1025b4d1c4dd640be68b60b09653d16646370700b5b02f3b664640a74169af62a8a118f6120fab6fe751145b212301c0c08ded6cb322a9c38cdb30ac9ac20ca56f6fa12d630d4d0e298574a0611a347d090ce2c3d215b2d0430fb6884611a281f550916e1357662c83ef67d4d1549d5b8494a4256366a00edfa90b438193303ef611a2ccd945622d141c1581cb4771581e1c2362cac0ef7dfa60747f1f332741b357b01c3f849181e7f33cd06c330cf5d0317a7660a78a69aa8aa561c839181b29aa43c1ce9969986611e9bdb38812d0d3593dc08a82d3907846750cf9e3a19b30bf69d4d1b3d2502d1b1d02e2a08c2bb6031b0b08c7a02e547c06c542c3902c8c17151f677b074198d8fa2c11aa7a43d91a6d159d6efa2360402c8f447b81b705a0abdc0c592a0333b63327490e7b19b71b2b5f)
(br 101
(k 9 14 0x6b27e3c1bb581803531b87e58128f039cb9f0326c7386078d9a64d8e4ccf6298dcf4ff61847a121ac8461099b03c6c370de4ce7356438dac3c6135819180739a4f9599b013a239370a736169bc59660780d4c3937939105c42058122fb1ec788253c7a49b3f73c17d85dfd641b04a2ce70b232cc6e1bb9e2e4414540d597a26892a983565bd85407d9ed224ab614d24170cecc2a85f3d4d94129ffc2c6c4f0941cd59a8257aa48495317451b0f37d520aa36676e0dc36aa38866362e04766531b49450dc0b854dd142d038b3343715df861934f39058700bf05b48454204845674150541e3e2a8dc373ff8b3230abf81b034b0b452441e164ce1f2e336cca93db08ea373d0b0f401b3ef441c8191554550d8b61c7cd4c30ad45152461dc4934f82e8a064d9042a2288a2a87c7232f41516d7a463893deeb440bfc9d98d60f02cd62d030b61c33f73c0be715370531)
(br 91
(k 9 14 0x3f5ce54868ac8c07e825650d3306e1a0c41a82337501fe43d4a548cbc198db9c1997866f61a0f6d612337f0be4f1d3d841037f19a583b848be56463a9522b232f07c07ec1fa18aac346c1f2533cdb301e77e7068be5608c94cc2319bd801d5a348d2c13ccd2cffa4d81e77e7068ac13c8e6c4a6608e6c08d3e6c5f25334bcd671661d459163e108f662550553f9c6e460748d2ca908cac54919782e014745f2d234b030ac3af79789e97363a8962fd980fd13e59c9f6118ea8fb1d49f7de1947cea820c6cdfc2312d7d3ccee4026cc1b99ac8eaa901a2d7cac5f13f1c46bbc8d1431046629e1dc7e34542f535ac0fd1142f7bc8c54356426ac97cadec1b00c95235ec54492ac3828f600d146c03124ab0e0a08d2a7b09150d10e150c35b154fd97e4ad0fed1ff27eea44d7b312f03c0601868236b2940a066208c0c234f5f4b610145a1681a4aee184129a23097c703d159c2d4b5f1b31ccab90c4345f4b1ecee5f610946e5f33164050d3b84a781a650142d314b0344a7f168ffc0501db34b310347765035b3314b6fd8ee1b934141b16988fff5c770b4c4188d8625a2507f86e1b168975ea40d8b6e41a5280b1a308ea5af818be2c828c46d328ca7b3fff384208d14ca2f721b514345f07d1af6596135cbe065583e65e707c9d650d09153d)
(br 141
(k 8 13 0x25c0d0e0e87d04726a21f1c5e01904726a5a6212c741f6503f1f3a07e9d8e390743eca1e8c92bb84b8e8d80e864b7d40c3bf9e2e1c379106a3a0f458faf83d95eb8c463b5c1f0343989a8974ea784f024064f1f6508465dc95b400d0e411c989a877063be19a96126c72b20c66e1c1c9b84f13f371c17d84bbe1842b3298d8294a91246a41f12e82390732f9b221ab0879fc91875f930aace2f19c945587c039725ecc970fa98d988216718f1f862a80c458fad92bb82e14d2e35f51242fa61186aa6aa370e438fe038103c0bb3644ce0d972450e50bd8f86a171d1b5f45)
(k 9 13 0x67871b0a8721575d58c56107833868d8ee4a15590492577653d0ea054c62d842332dd48724c9e68233109236150d02e3abe1f938c05550370e937e50b8978ce16db4921b2f014c71d4b989020b8daf892530297ddd2c24823668d5546c4b0e0b915171d03e5cc46d2a925dc0d8fafc8877712986200cbe1e0d95584e4657f4b0fa4be106315c12997d8405491942a61872f02f3135314ca2f15084ee21cbd4c1d21cbcdc14975f911dd0e43c58928710fdfa670a1d9d64310951eeefa188beee96059d11b828a80ed6b09fd7c1d2986c1ba485c161c3717f161a0dd3fe171d312f0420a4baf8362482c38be0502ac249d17722c171d05c11f38ecb98c8a2cd83e92856bb07a6ff59159d07c2da95ac910bc6c0cd4c40687ccb3a07df449910c88113d27c4911ac3eb62d8aceb292bb8623f8e4d4488be745417818914b1eb884eac9fd954c17ac925342f370593094961346cbc1ea444df17133c3df3905346e5e12ee27a3d8e2213d652cc5b01b097868a922069781a1f7b1345b6b068d83606814bc0ed4c88181d489222f3fff38032f0d153116c25b89ec1f369254c24c88c27d7b4d00cddac056787a7b191ec829a489b8a81aed6ca9248909225304fb7f9d1f5b25774509)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch170 : ClosedState 0 238 (0x200000000000000000000000004008084000000000000000000000000001, 0x15d7648040000000000000000000000000) :=
(br 137
(br 144
(br 142
(k 8 12 0x142355383fa337a6982032f8660b771f00e826e07c3c0697e14778eedfbe06162f8085f018e8b26e7e078495f06e6f03770b13fe058743c815f010826e7f6f1a6a86f331bc0434038c8757c591bdecd50f3f3543560b68030b008681ebe7a9545905809fcc95637809aa0f5f06aa7ad268060f1d3fb71b03d0a06a6f91b878ca6f0d13a0ba907c164ff93db5dccc0d4df2055c4826e1e0e0780f2cd38321f7b0d012103a29d340f42956063a8216284641c078e93c1a97c74a719a1334b)
(br 133
(k 7 11 0x3094e361a13855dc028c42404814366fb0d3bb8818a7808fc048fe089249858023ee366059240a85b39560b6507c320e0df61a7707c2c9701c711a1f0bb3232940d1f0846a625992408c6c9fcf0a1887d842c3782c14350d5acc49709dbc13b78586848e67185864fd348d0fc3fb71b01d2c009bfcc40f309c60e011fcc818f8838047e6a058041b3f0d5f)
(br 148
(k 8 11 0xd06c97822109782259641e2e060748421188b85b2315782211b850428229d34be96c212d461ac103f91d07e4188fe77c5c0c2c518781f18cc9196e20a1484626e5f0705f09db6df042e1359c161b82c9c84fc0b1fc030bcd2140eafdb81a361f908c7b4211640cac8343d9c975b81e6220964842efc810283fd50fcd74e421842e5c4bd98429ab2217243f87ee645f5b8847f316b1d194c27f0d7101)
(br 157
(k 9 15 0x1461348c6e0fb24c0e0100ade248088c6fe2d61f83e46379d01c0311848de2301cdcc42c0f01edc01c06162e1f43c04c496be2f83e372fd386f1f0dcbe0ec23886c076b2f87891a307dbc37e38969a2587705f501c756f07def8dec2062ad1a3e465881cdc46c881e96be17325186207f249118481e49118dc07c5ac4687d224e3083c9202108c4ff2005ac46b0924240131f17109653988283f4d0fcdc9ca30fd66de01bd4432202160086c173106c008798be8061702ec7f50b4b5f1d17c0205a593a7594a00b0818026e165f6f005e60311b28683f03908c4a51bc971a2a9f4c584019b97c5f64cf862188096db404b58be618595a317c32df819665f3309fe231b97c1c7e6b80e0a021e1bb45625980c46ca0702a98fa81a5858cf091f40f6e4b4935)
(k 9 14 0xc0a1b86e0f0a3fa5c0401808063280b58fe23858d29cc17f04eee4d1bac81e03af9a8020280564038780e0a6b7e03707d858186a0781f6ca2f9180c6db8c2528347f0a01e14143081f69a372701e9e0fd349f4e611ac7efe0242328fc4b80e7f0a6a5280c0b1b88ff11a6b58d60d85050c2ee0368a146d0fc8534028347eaa1658492066e4e0663a0605dac060a32884de1a6b8ded7cf0b9f8084807190461607050b26f2a9f4d42be42c0e0b0a428166f4d00cdc9c033782e16154d41d7cd70161430f980b0a060cb5c270c82b5809880b6d0e2496501649653fcaac3c328686d35068780802d961f6d135124048c21018460d4740cc4429983e12125b41185ed83335119c5f4df612d840c371c0c824340d3f0c4a5068fe544298879a92a03c1a3e666f0741e160a32964050b0fc1a7114e1a3f331d4b81ab70ccc43c06cc010681fd3f064194fcea8620c5bc1a1602c3c7c0fe964669c0d4907fc20480da7010fad3a73f07db29422d9c42c8c0cbd4623ed3b0a852d343f63897620105c35039fec01310f01e0a950b81a950be389c2c1a8390a0793db816074b495f1b)))))
(br 148
(br 92
(k 7 10 0x7e0b018d1c280878b20ff2e26701004fc84388f73a123f5b0bf310117d847ec6258ce0b1b04ede6712c2cc45f08c9617822583f96125c7ab78363998cbb6858484b0b1fc3698858e859988581b4b12cc5c43c040c01938038d1b4c42c09dbc7f97119425592ce4c2d93b7ce8f697138f611b9cc8de1bac9885848726d84eb612213f77)
(br 87
(k 8 13 0x4988fc0900832549384d6f4b86e4e090676b7138604912c938098b685a0b28d6b31010f030fc23ecc47fda18406620d9f87e58c5f0da9e620583cbe13c3cc4042d86c144509a736f4ba5af84b00896dfc262062d8b6e23785837ca798848422282464be08413032e7e2e608c44203fb665f11442310b6116c960c52c165a061bc54adf8b88b41040dbc2c2440cb8b605273f77)
(k 9 14 0x1b838c47e1b827e1b68582f901005b6809be6143c4b0ce05b598b682708ad662db2e35878186d608581e020c534315f6117c45314b83c0c22b7a5cfd8c0be82d6010dc1d142f8082f87a785988d15f1883c310c43f32e064e82c4f31092ad4225ead042285849f8b8254513cc5821892c16c208ad662c112c310b2d0304e3df8b5882619d168310b64e7ffe707dbc2c2473047032e273f77024620282cfc62848ce26858081667d3a14c44084d0b05013f210850a03137c85c2838780589c0b01316d062db2e0625ae21e060420a1098858bec218818361688414fd8c4f0286f2fe45fe1ed143cc4310c5141c210f75a620218a5c1e0602dbc7b05908489712e461621810656f1903829f8b8611fe188497059ec240fe9bc13e6346f1f1b858164b01217228f912c0b9102dbfacdfe0fc847b0584e480b97017b60a4f18406635aef3202ee2061289dbf37070e125711c604174f0102c2db88dc1c0f02ee24d210101e0366058172d90b8a28282590e39340937014011f05d98da0d616716d97002018bb887a2988421fc96e20b6108a273102f040c018ca74612a56dc46f0b09770841b9086eee4e1284e6e0e3b8c6361368cdf032e135cc9d268dc147727193f59)))
(br 152
(k 9 16 0x24c60de148404b185c091242ce114c6e420f3ed627d046502d0496391d0306e0e47c8041a8877c37016301c25b5808cc5c24c287202061e085952e190124b03108083319042ca02198663203c42ca039b96058a6031a8965c12998c8960e908083206494ccde2585806250147e8660b0d65c331900c1d2101cd5902c1d1080918060b0256d1b3301436019284801b7b1884047c340507c3d8087b09356316c8402484167dac850c816820d4810b019702405e7c2c141bc2d0472023a0630db45a0d88261c3428dac6033506e324280c2cad0b4dc1c14558dc4fd12e5eccb21b82c6b63c300617edb77c331b1700cb33505010f0ab59399a8cc356f10a061ab186a1e161bd8c0b0c83263c30f31c840434c407049cd070fea62140a021e620040fcbcd074c52c0ca914e676e0ce1e20a9809880701396302c6f05083aa1e3987d4c0b008e83a00e581e26a9874c52c5d7c5f01842310b04b5197f8cb4e36492998b71880c6e0a0e81a3e408c8e6970b250977)
(br 156
(br 108
(k 8 11 0x13862aa490d131272f998320c8289c24491274404b58285f902c376ba92712c0a03adf6e4bdb15493a2be820c5c63faa925ac1d40af8e618f88146b270909cfce46500a273125b7972091044e6216139f83e2f812311f6f1fa989609c245f4b09cc5bc40848d66216139f8e9680b4907c4e0d114275291426a56c13b8db40fa28256c09378fcb4049985f7345495309237452dc45d12dc68e41905b1c5b45098125)
(k 9 16 0x1078016f0501f0493b7ad86f298487d5b331b002c20f670611b6d4b8de010f350360227012020d938e854b68dcb8014b0f0b0325a07cb46b6e4086d1496124c236050b492059f0d431c686c25411fd2dbc22add2ccc2d2ddbc40db8cdf4054c4922820b796a58b8e8258be883e608d4034ac20d92c330f809693e172e2673c17a9408016dc08926fc9d67def1bcd09436e20f914960d5bd2e36661ebe05864172704e3e1149cdc3519330855b270cbf8a6170641f2d506573660b81a0910a090ba50bb694d146c1d61435a35b07d842f8f8dc4d750b412cc059907d4c29bffc5cb4a50b94a17cd00d0d414046efc6692c0197cbfb890a5307c7d192fe4750f8be328fb6f0045a6e661e0e6da162fdd40087896160586a5a4fd0b73ccf5c20b78be1a2586b525f0b06600967843c5a1997c2ddfe3a86a14c6a1e1a858099ebd28021b14cb45e5c61119044b3908c8239cd0320baf82d17276f01fe5f0b0be162f8be0f9c70b45c07b4209a83084d58c282394512c2fb0a08be0b9396b7809ab18c6e820dc5cb42c3f21adfc05c6b14270dc3fa30a0b786f2212e206101531ae8850b783e435009b93b5c01091841fc85a446138bea085b37c92ec26986a175ba11b05b631d23f9176f004a617d4c5f3ffc5dbd1f6309c65c5b489b96998e988270cc68162d12db8276d1b0cf4fc82865071042c047305c14644e12002d7025b80e720a0c89c0d5b8e4046c3c1b024b61a83c6ea40a0299e050d0149c04990720f9ad06c2d1a84b784a6e32336dc36399caf8e85a0b57f5c6d0480f1b17e0406940917973f))
(br 160
(k 8 12 0xe0b02d16544e8792e22878091a03807149d0fab1bdea73c69da9d1f6103f4e07ba99b185301116ac009692453450b52ccc5c63d09d4332307d1f6f1422d33048e84609012611da5024de1a42b60382495450b66611858697d544502c6d628480fbf6b80b4534358b21a1233232a4354514c1e02bec66b86fb02554335345002a61e14c055614c74cd7c5cc4a101c974d0c9181aa693ad8320689c252e0077b231904d230b5f950ea454ba684d45232155065967a8769405ca816208be634073923314fa955f633f)
(k 9 13 0x2f9ed8cc21608c6e8a16616aa3db18284a2289c13b1cea981905918dc14bfa2a8055985918dc0b1693a0b5525db1fc0a0e8144f2f90f68a0b231b988492a118245c4513bb86312db84e123b9c92a4a8b82e59db3be8ce812214b98c2e0965ddc012dc72bfb63985cefa2a60248425770b45c20b372cb20255401173b9197f400848197725db097230f602122e1165ddf46040586e0e421b86442121967f0711466543f8390aa8023713e4164e9682d23396307165212f97e710718d1a31a2824645c091385a118dc2465dc14fc27069041149c1d4c19968b8710900ed65a0b46104e8a685a6ec6016945345176f10a2d093182d33171d00dc74d77e940c9a86a1d27014048e93cf8370b04d2b58de1a421b68203e4a46da610b08465139ae3e12a284a0d2107d85529874b4c40e9bcb52ccc6b14c230d0460ad6f602bb4d6358e8dea65a0df211f7aa84e530a64e3a5a4a12ee004a982b78a61b837cb53051967f55329a90838a12328d04f616848c8211d038420d48425344137273f5b))))))
(br 92
(br 116
(k 9 15 0x339b4203f35d72c0f3aa2e340f08412fe3e19e6c3b8be477004853409275b072210d8019b291fd8782c12b68b6aa065b46a8a148741d190565c1b5d6d62a257709114ee42025364dc6b083fd01bf9cb98411f0784d417f0151ff58d1b4023aea41f32361fecce60c80a4e80f483a4d41610908ff01212b230422b08d646ca128415e6bae58194d46c3c7d045b2fbf8061b01fcd3c594929980272c04350090ad8325306ada56014245f8f14266091b9510aa87221014270aed96c25dc30ac84a39afc686f45928411fc8b31a611b1f182550ae646c2b11ac2e61200909194bd80618c056c01290b60914c683a650047f5f2b230b61945612bd056b1fc0415828a57c7d043b80c012fec08c62a8ac24018f01828a66c235fe3c01154eed63bad848a5ec2104846c60487108f0c9c4215848566f1080b194e16c05945f27298d0663e5b0cd2e4b93ac8331f7b55234650bf2a4d2b231acbe1a8785f297b1f411b7d)
(br 106
(br 144
(k 8 13 0x190e8845b493f8156dab4d81e1619aeb963a86f171a309fc7c22d850461150246438a49fd56ca3392459275d316c33646560583eca6587cac9e11a644216f4cdf164a662c8be621062c715eacc682beb085660c95ac8426f31611b44e1bc948445b1958f8320f164ca4235994ac8dec931b89b59268f726c226a4e843f98ba830f5c68c262118c56467a78ce2c748d2646c4d09082250ac68ca471656119d433ab584f7161fd34f62359212f0259b59013efac6e341d0c83a199ff9882f23f4c64c17d389d65846526cac65074be4c468dacd08ca26864669b2b08d1961071613d8cf58cecc10b284e3ab2460adead608c6f2b56b08236b591b3d8c721251f7d)
(k 9 14 0x3d95633250de1f7b091bc4d2b4b152d31b6b82f1d1fdbdacc44b0d86f1bb7ec9d12db51f217fa966588cbfa02b0296d66f94f1ae194b310f04bae42837dc2a7e71cd723f1efc30a58465e214966123410d63e3091bd89d67164f6de4ab64084b67164bd3c25b885911a5a687b56c58fe7b0748d644d0489ac2965eb62a13c2b7e02a3e0547d64def64b16415670ddbcbd6cc4843902856531b096c2258968236258e3aa0a2a046f6d66b90423258befad6360da3a212f258a9887b594686b535f12c1bc423e56f7ce258c24204a3ed56e21583ca63d96c848c11958bcdd3d8c7f3a82c6d164962c410d9964a3e1044a3efa117364d0b4b02a128556cab138289bab4b3555627319f0adcf1b4084b15598dcc5b425bf9654cbc0b0ca3e0b2f89c4286dbcc4cc2f9982f8f9669c928fb022b899cc5b4713397d4c1f2fa017d71a30988720a988fae229a7ac8316d13c66a7165e3a194316f3319462fa0c9c46a0b04a6a278de6217ae032cb566f1c419379ab7ef4c388d596852c3c2c8288b26ac836920652c9e1f5603dd44b4d036fa3ede072469e053722c46590947c2f0bf1d0a3fb28e22f06c4f8b5f41eb146d61671c6db475458969a1f6f532b03))
(br 91
(k 9 15 0x1dcb21f1dc77efb33388a8bb92541e3acb82723ffbc31590530a278d254277703e4eaaa0c614ca9f36048ee454ff8520f3be69288b1897f041ba344aee122ae61fd370a08f349e36339283a0f04b16eeca459566214ae47c5f4f3f83bac8ff59a4ade66255540f0c4e6268fb785f31976321413b6a146c0f095b62c5f2683d2e621853446125208c4ae608d346f1f00f915248255b1493f58271f08dce64240509aadc103c8c5473379398bbbd88b6d04eda36b180a52620c709296d006c230ac8b246623a95102521d4c223298d0a46c018da285214d99bc548184e52c2132e5e1bd8c25095b41e5208d732312a54271d294900903150a96d07818d91a59015b3613991a787ac68950425331cc8ca65c4a92b0a37a7c0ca57c0e9bca4559f31c63710743397030a52e338e91b6841350f314b)
(br 81
(k 9 14 0x1f29c59270a46c27af9fc5f29417d01d57cf5a1c398ebf94e18863264e148d82993417d1fd5a87752f06c03f69a5f412913c4d0ea08a83a26874bdfd2c4f0310ad7fa42b62a268b23e0c5340a86d7c7d058c2f2ccbf264381e629a0d41b276d1f297b3040fcc9a86e7f0549e75055fd8475309fd04bc24c9db43ffa9a8be06ad6c2527f41082872721c412935608d8fe4afa1288ada18e52bf8206e4c9a6a960600c316306a5f737f0bed630a34823622c3b1a4a52fa3f8c629872080a5c49d6542fa108fe41630acc15f29612f0d425669d22f7d591cc412f5dbf82f5f18d68ee179897e4c148c4bc6094af8ea5cd8ea1888b311d06c9331a9610018d949a87867f8fbd80a0c6cc5e6a258d57d3c4b04e6a5997c2862befe22c97c6338290183ee2c364b6d0da0625949a8291f275dc8494cc410335b3b93928ee00d049dac12998271f09d85ec4d4b04e617b07eb88521506e524e18decc407d4ce24e3d8a895de744f558b20a4adec6c1eca46e5c7d3d988521ed6d8c9cd4613f9ec290526a372e0335b6d03149382a4aa284ab5d58823580eac6cd4371a8532a0a05f2063727312f09)
(br 76
(k 7 12 0x1f41b189785f1b5510862370bd7d8c5b0a6c6150756cc424254bfe360bd4c2caa8d988f61f48c6c314dbfc39982503e54c590c59c2c93fa625e2984a0f9e36d02c86e9fd6d312f0906717f589356208b2250bcbfee21787d66679e0bcbfb020d8fa4ba50a98b683399b6833672f93f38e49539703)
(k 9 14 0xca96158bc96b60ca5b6b2302d91b2b58bd2d242f7385e4b17c8e23117d581c68c6a56461197e6d98a6713bc8c9d518d4ac0e86b2e778cac801b8954594f192b4b18ab207567a435b32f610942702b460e9383f5ac390d89412bb8ace96625350c227cc684a14958cbd8fe0d49f23b833ea49a1590646a16465ac8d2c0d4c484232b09c74bdcc4a81f2b650ac3db9ca48c65ac231588203118c259185ecacd46c291cc5b775316c5b7714918178e8d81938351781845ce86465275b27bb92be93a25efa1c87270a496278ff931df64856b30c4314f67351fc2594b28bc9e14208929e5fd104a41f1c94e324f2cc7503c7d9504d42cb2a5c2f41271b01f0cac994245b02459a10b2671a8ca58a63e36060859c4b8240cd53c01cc8ce7d210ca17d98cacfa67d8b032ca494b29253300662329cdfc03291dc27531f46319710051d3103c0f6777031cd7d2c5902f931733050e062969ff6317c272c98704a47429468be991b184e65cbc1ca5ce2c21886382e639a940cb087fcd01b9aca58fe1a8ee3bb993e083606fa05215613d9892a0c437296d271d14a4dacb0803277d972f0900b1e1aa7a1c671dc3f22f0c4ce2f57eaac2f35172ca2f271dc3a191782c281fb3248bc0d40d944bb0924bd049e360629e7f4b07487972f5f3393))))))
(br 87
(br 142
(k 7 12 0xfa8b0e116021e2483e02a6be165161f333f030172e01166036e8b06f59056440484488591e66960b76d1b09c6d194b3316516021e2586ade0b07d1602be03c7c4616e3e36667e5219c2c2d049f82d1c824fdcc0907246228fb284216d1425bccc094d84e973325c277f0124e97336f1032e0256c2129270b9177)
(br 147
(k 9 16 0xb1843f092b0b21f01a1c14b60090ede626600a5214938a637ea34c58418965848cbc0524eb20a49e4e3401404a414809f908299f0190a6600d6404c5f40090a1c00878019908c842f118482948932a56c2329277708a010b052773098e5f0a0a018ef0e29ad98e524e632200d2c5f23c060a2682cbfa1ac8496b6ee2f8ac0184885f4fc30b888c11804651fecd50311829ddac24028589cbe96520ef0ab607fa7d6f0bed60f93b818969109a096b2f807ac2fb783e91017d2931410296530be80c4c61394b894d84bc2918806a604958c61594b0beac8b22b06f29612f730a427bb8272f29710c44518e3818ee1dc9c3b93a298a9852092b910c40d614c40c56498de7327e852fabe97361df24225af89e0300722160131006123e9cc84fc330598289cc42e4418b7a5bb96800484293126b085f45732f0ee00b342fc1295b91634290070484058070566178198c885f17818f3a68625e16c20a45abe608b4c40c398bf044336962a0bd643e15dc803e5ad4cee17f4b082f81f2a67733b307e2707c831452f0243124c1fa2b9b4b7339)
(br 152
(k 8 12 0x6b222f2486a2c8dc14c4170a46296be02a622446a2f316124c984843c5af8175f310c46f221882e155f4b00a6205e6c17035f7d6f0eea32d21c0f31350fa4b315f0626ada03c210d989a8354903585031b9882896bf263a5854612e9d0f3617c5c6c29952be2e0dfaa6ef772d6f330b2612f1dc062b910bcdc2f8b38ec29133244b2b70d8842f0843b8871c0515b99131230141713f57c171532a58581c818541427e9643c14c51f5b5afc58395f1f036390500c8b27eaf9195829e4812390e6dc0c390f05104b23387988620e48cb71f2b5f3300a5f8d1841662192420a31590145311af84205d4d7cc62cbc210782b2901e2910bbec216b2300c1e6604924426e0a0541e0a19829b9230b319101)
(br 157
(k 9 15 0x2458c2e5ecd5d82e032db88284b0b0653600e5c2c54018be348b230de43220202b8d270b06a36662dc6d16021e0e2663e3ea48919f2ff432de245242cdb23c5ea924c03910b9924c37db846120590b89a2b938c2e198dbb6b1f43210dd83e666a020a52248660a118c2379f47ccd4c00ea9f4961e0025a1ce8a98660a1508c7d1f1b6307266198d9362a0be95021bcb4939e9f12d0205e11f45e2cc2c2d6f4b6b29c010f096de012d1f49692a6062e0bc043e80db8467d02ede018d8b03c9299126dc6c46b35bc46d980317f50b4b295f017ae14af8eb34cbfa2c206198020a4057c01a917c5f0c86b2752dec20290501b30f7d02c3e84e5fe9611842e4c534f8b62cbc291681e054b5bc0c0f9b0bc97758bd8403148538e1ac0c56cc0a8185dbc2d2c33052d615126520600b35e2019acd46f7108c9a3e9bc9c15212fa961004b425a282901050f0de06388de066603f51a9b2305f92306a1f9034b0b913102c30948be37ef782d31048183eca661ac4b81afa2818819697dbd2c9b04eb371331ac3371451c54600d2cb5bc18b1c0c03330c418d9aee34039b230b91772e41902c7f3661f22c05c5213463e0b47d94cc18c5209b3230b4050f1f17c6a278b2b25c5fa514d171a59918be0a68c532ded0a65a1f907f2a1331f7d3f)
(k 9 14 0x148082c34d9c6564a31f0b75f2c858079497cb3520219c64611f3f2b0120f0240d7617f7ddd14c916dac6a2ac2b75b0a6f7fb45fbb1144eee7ee621dbc02318062b299b00ce66e01662067339cbfda10dde28523961031018b1768ae6465e028062b291c4a6178b38e53033111ea6398df2e06ee0b66262bba28052905e9919c1fbceb9311eb2e2719cc5dc2c40902d6527682b9e33adc672fe702ee4c4048c3b848c2522d046120781e2d31011537911dc3385f18eff682961bb0b231dce4031480617c0c56539a0a57c528540cc7b429bb17cdf4537bbcda58065f23ec01c990ede1ff6e687e27d9182907c852b600c24539a004a4091496f34be14b34ffb4008fca6ed845f05c46df3f0467f765a21dbc02329f82f6f00ac8191582f93b797b1926590fcac910fec5f012f29610a46761184fc8dc43992c0c1703c0cc4630ca062e7e17dbc91011f800e38ac147e008657d3f276831c7056d6b2917185004366b17299b7d)))))
(br 82
(br 152
(k 8 14 0xb6490932e060e41c8393f70ccf0cf3ff83a48970de19be61449128198c854680e7b0f6031b6e0028ddf850059fae42084952ca43c2b4381c8e65223fc9fe066dc97660e560396e32df3e21dbc070095a981648838190110a2d244241e7dac84190dc21047866e7ff070080390c2804a43900e1907cef8f603a980b180e10a0e7292208e464df966c69602061e0a1494c00eb96c84059be40075e9e5c0c0e65db49753870970118d0a4100c649facfd70164fd25e1497011ec970163c30462985018c625a440c0413fc530a5f81cc97f460a1e6212dbc6f124396312ca4ac1c1c8380a011565c411c872bf912f5cac0c1c839420200cb9bd8d4c1892614e12483e431006320f9290733e199860f32244cc5fe1ca14920630e8c06fc5b8c4cc49070c4493901630f5f)
(br 142
(k 7 11 0x3e488394a01cad24074bc080fea49521e360601cc892e8aa60eaa036bf2237be81c380700b5896970300600c6db806960d9c45bb8b7e41f209c6c1f335b92db467eb8160da14ce94843c00bda942b491bc033e0f5f2910e5622cad4c2993f41f45d280793f5041ca51fcac1e6606119ec27078d81e064ae96dc2b8b293f)
(br 147
(k 8 13 0x91331521e9f9051bc22b7a992224695ac840101c31a99fe46f010f033102403a98212fe82aa9020782818556d0ac8aa61580f87e456f6e642b67e07823fdbd156c0f2a8d6c603154c60397c8a629b7ad9880a17d8c06633624803071f828062a80c1cc4e61c0380f664621d84bc15b0846023f7d00e1e2b0620e030ac2437f92e14311fafd98be2b0bc05bc118c8be011f7d4103c07259580e15a5b789617d2f35cc59308bee611fe2b6f4b7d9b14a35878fa630a042d60a105acc42404b9c1c7d233f7b29)
(br 157
(k 9 16 0x1991492428e48a012440e48999fec3c0395a54337b551ae47d87e466229265401244477e330f630ac0a1387c2f0728b0700a4959472ea60cd247531afc91331b0cd520a1e063783ea63785f225385a5f4a420856c52908594a5f0ff4337d7b07fa2657e6c19afb1878d83e198050a160fa9822c285cb922cf246944b118ea4b48808ff40299602df3619be878198897158560feb6885ac6b13e6b4997030aa123d924b60237886946f0025e562112bde2b4feb58160be7cac0c143e87f4850d9ad3611bed280b9703310063289c2c49070062583b2893369fd01c0312cca169ba54a9243fad60cc920603924ff201d581f6103958d80e01cff22b06e0e039fe4072b4fc93fc31b300c07b74985005b300f667d49b70de0e424d9f4c4043c310c4cc7b5513ef60ff10ac03d98782307498527c9218878181be4ad24057ca42b03c1b91958073712a56529f903d17bc7b0523eda34c7c02adc73460e1e22f2c1f5b87b1f8bb906c5209192bb316607750212b0f05642b607d940ccca54a80f6e52a542432959094b784e8b2ccac211ec2437b0a84cc5f291f7d3f)
(k 8 11 0x5b24b58d10b4282b10838c8281f48998492b07122662483ca80a2cc8b490735e5d4c0c0c8852349065ec1ca57c271c80b5b451140c0314af988531b12a360525cc42c4a9e2a63605828320508a36a64994af8a149866141f47e546c5a62662d803ab1b0e4191c95828490e4ad4c48c29236f2abe4b8309ba44e45f199531078709ca609db4a4b70f647df7964247b298da528ff07b196d22d4eccac3e8f80b439ffd960e0a4f60533a12451b1f6503661036570e460dd6ece662f8120d91d99cdec665447f8fb4e4507bcb671edcc1c0461f9735b27213f)))))
(br 142
(k 9 15 0x8410e4e7eda0aaa502e31687818075500b1c03a511a6090808a8279b07c36d293998258ab79cc2c13b6983621390838781e0b03c1c02be0f83e0e2a86c8c37995474e01ec43ccc0af4c8cad0703c7decfca4212f86e378f9387b7302a172e36d557e049702d460cb25b43cbe31c64853c7d04f23364683991c2bd88523910b0dc3e17c9107d93c59166f0f90998fca5dc4ba483c3990e1b2b070b40395a489ecf0de3e2ba5248081af85f1041c0f2f99819f81f4907dbc491b5be4424c887349d10fe75916f9b1240fb29cc9c489ec9dbc0fb3aaad62491a13edfc7d6d1424975391736370413fa2b2816afc58068a1384b78f9991e36e88396d0f21ce63299cb9fbba98058046e00dbc68da2d85404849b015b5c6cd858499b0c99a584e0652c1913f43893d283292da6f3306c0859433ae49332f43e197b070644d99c5884043ca4971243e1c2700d808789ccc0c8d09c1952878d89b8b0d999022704f4a1ef6527e6986d3f67054812284812164682a127ee613a5c22ca49d2e13a5eb66c6e138c8de13bbec2950db89e1f94918132e3e660643e6607dbca11fc7c32e6120c8a6291f3f7b1342956cd8276b26ccc8a9204cb88a1be7424091199ccc7df43705805e898e524ed6cd85b09199b9384e33344b68a0b49917759)
(br 77
(br 147
(k 9 17 0x623b819775b07cc47718c2a289147bb88f3b84a7831a90c61e8b0e228640637832c2910901cfa039f56cfdac05a4817b7af6b5260e3ea458e091dc84c411998cc28280492d231e0311e427e87050427e48a8c5335b0bbad806379de1c770aa4fb85215a64b6b5b3107e4209122c9992443f6558513456d6524e23c530f2100c9a1f63c37da467c4fc79082811a7a442e421e52085ac9e07948e11394dbc0cc45b14bacde7d3f010029e4893d0e62008921e24bb81813bb948774f0c61c011385efa1380644a5c401125dc0f1c0b9dd3c3f47e08024141c029e1398b880e0bf2d26de24bb81a98008282e143f02ca49c148fc049f2192b9b004119941dac5e0c29107058703c0608c1e1cc4191980361073f3907d21850530f6f0103c2588c240e1f48c0414a40fb8884050043d3c0900ad60f8500949886b08d0a0a0470a524e123ea84cddc23182460a1dc161411948b61194c2938de0fbe809fbd8e247f472c24d91a304a66d84bc3130404bd0304277c715cd8719bc517a3b9c66f1c14cd95b0c8816a134c1c8d3f7b0299b271cc6f2f1364216620e24218485349b2b0504d212f31014b15)
(k 8 12 0x1b012ee0c5dc840b83a743c5410c88bc2f310c8a6371086e48b8bb848326602e5e030cecc2f373126cf632de0ddbc561882f376f15cf82b05c56d73e178a9094603f4dea331770b0521bbbc073e12178b8c6550e45c0b8bfc7b184f67ff07f1e7c24ac31e182923199ec5c6b4280d243c0a8b8ac0fe4470a1e4899c370dc54bc42b38bd9fb9e26cbc0de7c232987c2b398e8591cb0dc07eb886e5ede420e0a0588426dbc5c378ae6c38c7bd94806a60461fb23f2c2329a5e4908280438e2ff171531052e20a98c19292b2f5361592d3497148c91823631ed1e2e05e5cc54c028c4973639030f01))
(k 9 14 0x8716ce8e62da300c0dcb87809889203f46de5aee018f6121982524de22e1c0901a1c091f2b056099f2105c391089917f1e3244673ffc2892061e0e05f63d85f31e4203124170e48d220e23e2c0e421e020a0490f734bc88bc6311a31179b0823104d0f414b17036f03c48c580f911f9305c4149cd8dc03f28207e883af16311f6f331cc392b2a41e6f630729206123ae82019892c1ac5a1fc6033917070de4fce39320a22cad246181b39050f35c72317b116392b49632e40e9107ec919d0a137a08fa475c24a0a446f7b8d244b948c59c8d50f310f60a2b29cf64993754411cd187a58b80af83e6f214910925806720e018421e02008170127e41424b58022a99828196e02e1e0e03f228fb0139002060e4cc5d2d3d7c37a293c02a2cd8919b09e0a0e730e127231e0312d6c35a2a4837a7b9af8393309c2409024ff20c60a13d6d62d1f77004eabe873057b00837bd9f504725a3e1344d2309a82ea1f010157cac4505c0423810056c5f18e748f01842b6e23305073f05aee87007850fd1804e30ad5b07a7091016f2f276b26cda3b8497677850eeda3b848047c6f1cc6d097727451cc1e0bc38020f035f317f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch204 : ClosedState 0 238 (0x200000000000000000000000006008006000000000000000000000000001, 0x15d74c8000000000000000000000000000) :=
(br 104
(k 9 15 0xb40110a7dac9d870012b175f03e84b58288611838a8860290c3ac92a0327d85872135002d6451ac175f4f01401cfa120a016b5283200a1a28ad4de08aac8215b26cfac626c1cfa526afe118015b3e9081f9215c4a70cbe94846c505d67f8ee76843971631870e0656cfa4219cfab6861749c0ccd84e191b7d298d10c4e35b19f4272858c5452fe0045c0163024de437d4f0d014e68b0e6663b1162c230b0790bc33e93e63439a98ac8708c562b1608d642e6c2d8a80ee214eb2c20d85704610581dc6cc3522a9816ab33a040ad9838b36d21956171a9b23ad1a2c621cef1c815580ac68a4098cbf902c81319dad8f2ab43154d5721c4f903300e8a1c531c93e6362c4340859712993d68adc10e427fd095c980ad58155184c08dec6c2056ad020acdfe87633b4d69)
(br 100
(k 8 13 0x1981c0735d0e660980b194e8708ce4074b1712c728613ecc6171542e86638968da701ce53dfc012b50c071550d4c942949e3ec39981c0c8395e9f2aaa439fc43b08cd3d8c03aa807554ff882a49096de079f01e56bc9f012935114278088c538706cfe76c612c141dcd936aa36378053c5c1392a2ff6f234462b01290d07f21da4c0e016a807af00cf948e64dc58b8b3192288b162589e290bff8c14e32286ca8661480866339d8688a3e9981b673b27970960a0142b320aa2b9a18890e0d08beb204fb1a9e4b832fb0e1f61d14cc0d62c8b02873b2ad027d4357)
(br 140
(k 9 16 0x3bc84297710f2c207231c4464594f5a0dcd839f55c1384e4953551367d639706a92ae1689c0e4d89c5f214cb42ac642222687622d200a4426fdbbcb331d889a4b10b9de5a088a8d25715c46a44d045a469358543b19f7aba2b18109984276224e135243213cd419572343245498899be8f28b1294e9b0c908c653d68226138cdab838295a13c984f7d4d0524e08d8d842c0446d9c298f05c9c11639b1e46d631384f0a1c54c192b0276d3515d14446ccc2a82a2eda0b88a8dc70de0ac5ce915b415379928a431e1485c9c36958458cec3439274940aa5c161a8a1e4733a45670228a251144a12b48b9053c85a6d4511678f12611050229305e7095bc1c790b89a4a0464c9a0a0b44515f40b568e6029728f731b0540af201555145901fab9bb21112743)
(br 96
(k 8 15 0x2e4b109a44a4e045f75cd7058556b849761566dcccc44ab1549da514d3348122f1e0e5648a2a85d9c3933d5a3c5b0445df43400aaba208d384aa70228fd49e48048882cfacc786700d3868fac313eb31e0d23c0e47bef4c28d23a52792028967d642cc7869ca78028f12c4d804469c0e0446df7a42489f59528282ccf8284a925fb2540105e98f06c28112109410dd80a96231e4e522b89456228685613c222e1ace0ada46284afd5c1b5351423015b8109a095713494bf6904461b32cc6c11a762b384d57134944d6981ab1a426c761fb01f2124201338881a250038ace2284b2501815b03f601290c29a7f1fcce222f1e004446180f957e88cc95a4a12844025212cfe222e4e05c8cfe3f88d5c4b25143ce165e5fc214b110715)
(k 9 16 0x244699825f4850705c077d31846630b28d097d9f6b13ea6009cc44049565419378db5fe48090c692a0380484090841c04fa48407243784864049fec1e7d663c039a8221200802ce008feb269810441c2b4d4b3025d938320eb6421d8ac159db4810acdf88b1823073f84e95024acb32111004273b6917024c60b2ac8a633b03ba7ad08c23360eae2a04826de047ac042bc09f40cc09f7ac73085bc479080e5c68538d0c6673eb09028f3ec6b88024ab218c2c02460c83b9d8f2b59c559bfc01ad810ec08c36e1c084ada282d5c010260f9089db1847ec789c4d0270564575093c8c04b7c021bed04b616b3f85611699d099d8b8a8681508405fc6384232d615350542159054d48f1e45704071da59282502c071c56c793816309d80455a408404079f6b0fa0103b8c78760108c9c1de988c1cfafe0de4d852115a13c10104e760104dbc038bec09e08090ac92804804843f848055215b1c330218c253e7dac2b17604fa559f48694251535124fa008033e4e0a82a0f2a2546c12562ccec1da6d641c8f0a82715bb0121110545d8f0e276c60543b9fad2769050fa6a42e3863351925c9cb3538223625331749608accba4b0919c984e469a5c44282a784c4d1588e6c59d386c4a6618cfa6a13f1c36850508c9c25bc0a8679c0c856ae0423630d3822539c2a464e1623e2c6f211c42415045b4716fa7054321acd2131e128449c6c350644e36156308c222ecea59d84ff4280b84b5a3f1c4e598cc261bd664daec6a7f459976379f041315a136f7122c7d8d1dd98469c050478ed61563010d29)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch209 : ClosedState 0 238 (0x200000000000000000000000006008004400000000000000000000000001, 0x15d74ca000000000000000000000000000) :=
(br 116
(k 8 13 0x5a116ece2fe07f841a2d331c456118380e22995f47c240b2127a696b2bc0709350f00a460d2e1333f82c780b1508c69b38108c1215856596908c78ce118aedc5416fc130dee2039a9725d45add4dfc32958682b8d0ae4c26d202ba7660f84ee41693bc88ad90885cf22c1aa0df84a1d93f63f5c0d5b07c7a0fb88f21063f5c3515250de3ebe0363cfa13b484e47868785b352111a703e0fed39364df98264ad1094be11a7e901e145687f3cb64e09c308f8ee3eec262b8252105fc462d968326aacd042432984cb11a0df96ca43d298411f710de1abe4d84282234e108d234d9b8809908fa997c1ee584cfa238a34996e22d02269333fc780a1315a117)
(br 144
(br 150
(k 7 11 0x44099e8050d69c10343b07d3c440d0ae7da63c690214f8f050237e8f0f2fc1188c5afef8115fd1082613d1e4262b691041a84c3de444542317e3107ec0f9588c2504d431024bd0c989662b2f9aa09e82b07c56da2787c587d2b028573e0f090ac192301f663848f908e24f310d031bd2b696b)
(k 9 17 0xb64ca18c410d993e134b8871c2527884c901367033e0a0327a699f316b094128228fd5905d9f990437a4a760a0ec149e1092a1c78192501425026837fae0148462d66a194ada458a093c7133d044115e829f7fae32c788878fa2093c0bae850b20645c8c847a9e964760fbce3246121f49e56278c98b58ba128568fd59044e2130ac4a5d88a7f409b29779cee3c343288adc4103ed7f16118ede406a098af80e1ad840387a79a8fa5d076ba321a3d11e31068f8632e13c1c070d41a823f66e22b57413868f83e130a83e3cf391fa7d23c93b38672ede95ef20fb06907ddeb58f2e301adf967e83e86e2085ad1e214d4d21e430643e1a6f90548f0a82842192e86e38337d07e2c3b0f9080dd70abcd99286f0d19c674337a081afa12cb86a6f0783af8279f4263c3515164844f01c0420e6be77fae01cd4546de48424a26e353e3c3c09cfafeb23ca2d9d0c3b428e246b3c7868435bc691b164687de57c469cc747827bb25c4c540713e71076b0112e8fe486b12ea8237f3e047a42508e490c796e07cd6258fbb098a828fa07f5d34e53aed0ad62c5644b8ada422771e1a91f764b898a878d2623e8947125c4cf49723c2a1e22be056ac590c23fe3d38547e3c30974234e0ad64df8efa1c4fa4a348883f1e15270dc1))
(br 148
(k 8 13 0x25b3a781633ac9e856d2649920a2fa7888234b8adb418d59269725c45059c4b023b60a25a78c41cd434844d633ac88d3c34b38ce81b710469670d4220e1e0a0d4d2821a83988d234a06dc252706a67b70d0d35619c34d28262b6420444b88e28278788a5b382c6292d9d7c0b02db411047142508a5b38462b31098f507cb84bb25275b4309c4202868222d9897fb4690587a69b301469312b1fd7c352f81446fc0d03c4440cbaf89b184b2b1181fcb7bf82609064c42b2fa58462b9912e5623593d0dab60f3380b02c652c8c31b599cac315f0d3485fd322c96d36712e13c53d1117)
(k 9 15 0x2e431f03894318e40a31958b86805630b8ce4b43110461fe9088a2994a42298ecadadfc1dd2b4821e18c6d63e1931d0a08ecc8b3b410c9586988a6298b81f0707c12c6420258cc4038b8d22c88908a6298b871409bec11db05f6a6439230c2e6f90059d5d22c47244b9d22392b219c5b8a16d08fa1c78cb115f86b53170941105d4c11258d11a08252103242460e088f2535911b18ce8f045042ce19240b7e044df22e860acf40e630fed6431ad8f0c2e05310f01fa8120830d193fca3657118ea736c7866833a128cd9c67b1d040252de6258f06496331bc664a82b6420daff8645a488f01f2579f4a0ceada1818b8d38c2960c82f5c65458c296d635e9c3130a5b384b6b8130cd6198e3426b8d2c9866b3891a396d22d9c7e3c0c9183262a72591a1169eb8711f8f009c51f22c424b236b411702c3119c847c3103262199847f9ce2560f888827105b21df6123630d0234197038418b118882ff07c653162e5c391895a981ff79ebc46299887b181c8fc791612c44150405bf431ac2b124663fae19c7e3420994ac2b14dbc7c342311034e48d119852c0af6c8bd111683aea60d31175f4f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch214 : ClosedState 0 238 (0x200000000000000000000000006008004080000000000000000000000001, 0x15d74ca400000000000000000000000000) :=
(br 107
(br 116
(k 8 13 0x5faf9d1dc142d5cc6865b939db80a139484807fa3dfc652e6cc7a820131ee7360a813d6b99760e0fb00f32453500f2a575f79a705da2050147c0b99257d19d0242e7705151dc6ab74209cef72139dc8ae62b89c9507838aa5d96bbbcc38352b035f507f0de42080703f6fc1f73a03b0cd4066cb7e82075f55950da07350f154271be5de125b9a85baa8d6557ca407efe746a3c9b6acbf2a8566a5f41571b)
(k 9 14 0x1086c130152c8d2c91a96caf212c2d1dd7d95e4870563c168286d8dcd14352781b26cd4a4345b214a44aee0926a52086741e13c6a1e521e8b6f22a0a0d4a43e8dc68a11b1f0d042f19d2fc42a1258262a0a13af2b21e6752c9dde4c272740a4e8b56c2bad8abba2848218f148ca733ec38636539af83e0488595dc350f8bb06f91b35290d285ddb46517c92360ac7c0dce97c63469ffa596e41560b42266596595e47f01a052b1f7d931f45b1ce85dc6318c63731cde72c0f1cc849cfb0e8a661ce54632127411bc9a836c617114fa0dbcc384e27ce8091b10b76421e86d2cd4a43c291cc54452fcfaf30e18c2e2a3cc38b26501bcb934b290f32d0e21cb5948425948462a872b0508a0504579cb2ec8d9654126bd0f1e05cff20bf58ca73ab1b0f5f2c4870133ab20a21e74047322b3a2dbb2106d790f01f92559d2ec4f0f2d12a0f7925afb288502454092d952bc2d5b0845515cddc1c1481cae164a4ac0925bbbbc268a882ff67a606873f581f73a07968f852410a72c0f6d6508d2ee4b301e363e3b838bf0f13a350f290841e578718c0e4507f2410f2bafb281e02b3a1e52148ca1e575f0152fe82be73a5f774b793b))
(br 142
(k 8 12 0xe366a0f00e1e5b0a8770e4380aaa6a2288255350d2101d9e2117c5f01c7f9ef21bc7607839a90d380d0b1bc76070ec563e89db90a552135162cf3f5f1b0f356196826a0e0686ced2ca40aa080b15091f45f4f3321cec578aa758ca67de361ab6d595e1a83ea5551b410aad60e76c5604fd5c130f252ca07194cc2d88504ec1dedb1c8f051e4669e1202fb05093f066f2478669e12155fd7ad65fa70573f2d1b62b020ed75e69f478122a0a1e4cd3e8410c281c763f8777)
(br 100
(k 8 15 0x3901ccc07153f93c65a08de153f93c1c3c0da29960e029faa807a08dbc40ac1d3c4f1bcffe17fca83ec90a9fc074f0faf00f1b413fa2b187618bd5bc0e1892fc449198ec63062824ede1892c1ebc7e521883129273b8d41b2cd8c0c4ad8cef321608c6c08dfc1e2b632f44f557703f91ca08955514def784f63149ad788ab11de646a1c8726a3e6898b08381b071485cfcf42282c1b3fb70fcace3059158c4a8586a7e5232a552e198ec7e562e1a12d94308ee3b93e6353d0e319dc7c1dcab1a1f4f1f61c4c1345330553657e485f964b180527b18aa4a96c3bb858451518c5605873b0764691b2846567307c0de5958db1b17e42fce5b2a0873af508b41715813f57)
(br 93
(k 9 13 0xe2a620620e2e850541e120a0b8a5420c4ffac6fe0c6424b6b26c543b0398d0e03e9f927f9fc4b42a794878fa31843021623fc43ca90e43660e438261f2e9fca4ec1413b8636820f06c4e81f9d1bc3955508c6b0d8db2aaa2094db81e293f81b9555093f3505c524282a120a378176fd131013c68d849f8048b8120a2a258610737f9881e17046826a83828aa4e7f32148050700e0be2d60fd3f2318360faa1fd9ce84617b66071fcb084f1a16b219454048581c0a0f29036aa0ab1a36127e6a7a0c616439d8282e156d1a181150daaa20967872a362a8aa126a7eae0a68c1899e308f948d8ae17159d1369e18c96d61f6ec6ca4d401f298f9d1b1a9981703f5ac2e8b86c0a148c42ada859d0858f9d330bb27d18140fd6b052311b0a87d1b1f02ce84c9815414081303f5ac5d12f4e764c8503f3a351b188612ece827cce84cd455b4ec170122f4236d5c6d291b05c141b46d541b29353f0d)
(br 149
(k 9 14 0x1b1dc24313b862630d8be477c7070144da10f20282d56541e367e0f9761f67ea6c9b1bd842c0506f05873be390a4e81662c3660e148fc35bbd098dfc285dc1c770f8fc75b785d9934f5640aa1c143eb98fa3e620d9f88ff558de8255838781b31104550e421ad42ad3143ad81083c38870dca9faa803825f4c40727c3b182125b585401d86cc7611fed661850b3216b09051fc9e03adc424b37c8769a1e3e843b9ca8fa27b3fcafb21b31f50e3e4b3101627b73f293506cee1f52ebb3511a37d8de781b3cd0a6ad7ce5212ddc30a5a845c541702e2a128a03e744b7702b9e2ece8ba4b776d05514ec25aede4b77300fca5ddae83d650ee12ba6f91cc39a5cb90eee3baee3830a5a0829091dae9decc2c174545c522d82e1e425dc56845501e4e52367e1a1147307d07db585515dc240d8a8b30e168142d57c3bb8583ca2d084b12c15ac2aee76204541aad86b9d2d87ce62b428700b55411b3f57)
(k 9 15 0x1a8686a278c4364c3b8284dbc240a84cee0a0d3b014054c484d41c1505277f5091c9f83d2b8283f0f477f38505076421d8fc120ff0ee07e95ef98ace81a0c455849e3e83b57413f84b58298500e9e308528212d6086040e56988a9ad3809798072135150f4a41f4d63493308f8ec341a8f834de068097d352131254352907d5cfc6c0d2295f2603564ec189483a58fa9b0547d0f09096173e91fe4f90248a3b1f8623b47d87e8ffef1de129e1a014ec2d1a88ff153f1f459a28ee7e2e9f51fe4f906c3f9d0ec17bdac9eae1b58c4e4fec30c0ff15a7790909cfcf41bcc4273f2c9e8121c8ee3ba28f9fabe887a2e9be6c3e949dc8201a5277b318b08480a8a7d42427393f1bc7737d99d87a09cd82c94879dc622c8c4ee8a09cf5bc24770f86d07c5c55143d0987737905847c24fc02e2a8a09593ba70f4139b0a414a3f4411f0507c8a1a1e964c424760826a571f0aeca1a07939f8d9ea53bc9040d3b4bd34d))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch221 : ClosedState 0 238 (0x200000000000000000000000006008004000000000000000000000000001, 0x15d74ca480000000000000000000000000) :=
(br 100
(br 107
(k 9 15 0xf3b89b1fd39c3f24b116e3d32a48daf79670af0e1e58c139a8a8c633abc3d782b98de594e62724c5a55671b4507c0f8ee2772ca0cb6eeee64696e3471c4ee626fa2ec3f72139e23c8a504c63c938780f79776593013fc4c3e361a8b4c70efa18ebddd14cc334f8ed0fd9ce3162c3f73621dde4aa5a24e2c438a60fef683e2d36ac239b6715dda0288aef622a9dcb427177322c9bb10ba5a195620855737faf438b325d7a1c0a5e47307bfd7a1e9eb4293f89fe2febdc43cf3a861e4c4388d9c3acce3fbcb792eca157e8ceef5d93e5ce6c1c5495243991b01f154107f3c9321ccbc8078d9a98cee8a54a34930f81e6314cc8d86367450361e07e5d8c056bc3ca4aef2ca568cb360e1ddfc21bf8b82e363b8eef24b8b8a8174dc786caf0390de4a52cec328fe433e749d1655588d4a47d1702f95bbe81c8a1485c54198d42e3e03faaa291365950b405990b479b9c682e7da50aa5a17878b43194790d8f22a10e1c8a05d0c54cb56ce10c261f6707c1f9529b2a085a1b0aa172d877d573f)
(br 102
(k 9 13 0x21c7d430ab8d813e9f8878b0af8b81439d813411c9340ac090efb168632afd6e209946c81bb16236b74d026c165a08329285dacab158113413b37d8b3f2b0ca824f1de1c6117f6677d1f61d142b3b05403f79c6c61198ce9e15410b42e308cd3cb91e4b42f0efa86255546a1712a2d550ec55c965b2836cb2b1842d3d554551b33674104c0fb05ca722c3b082d53104fe19d044d54cdf4fc7c53898468b6502682738ee3e9e22e9dd2658704c7d8745330542b873b9707aca0f83c868a06c96ca9e1515562173f10cef1ed2896398d0171b45218a8b906ce86c150da19f826db0b42e1e1725aaa0a92a1c3d5813ab30a6c09a5a781361328ac54951e594567e03ce41f06b28269610d94ff24db0789a198fa18660d25a781b4505d0c542aa681a2a8d90c7cb30f899fb3a08261e4f40fca85ee41b3a0502f3a051525caa05871e41f334f6311431a2d7a1c3904cc23bb93f95e2b3a118ec2a870507c1e054f770b)
(br 92
(k 8 13 0x4912e8a338580a5087e3c08d04ac331f1b3f9525c4f0db790e058cd3c621bc95334f17ff183b2b31c6b2f522547d2e4b9a924628ac63782c6f058bfc270a84195551a9f94845394a8e61fd2c278dad0c4e736188823b4b4d6f07e276707d18a28fd9e5418d146c7d0368b2a0d939884e6181b41637d3306c41313b1fb78f818999bc4b3ba9254fcac258c42ffe30e43b4b18d481eb7b881b4133459717)
(br 137
(k 8 15 0x12e29462c6150cb6e0b989484f94985226ee5e97226eb0ee265b84fae34931144e9462c21614896aa0a938732589bb81714a081cb989bbb08aa0d8bd5a19760782c390593e6f4399307134f24300b8dc13c8aab11b2902c5cfc6303c56520a81e52ee0558c1b76e2bb925d79498663e083eed5577610a5c602b5ceeaa2d432ec05d78624f9bd154b1af9305452228865b5e154e5847c1c1b02b1b55290523616836aa1607433f9905cee0aeac2e0b41f61774f430c6724b0cebbbd498ce651f1b0b477c70e6c41f614f070ac860bb59fa983e78abca44f17a9e9307fd30a78fb1831f1579483807950542b95293f35)
(k 9 14 0x10e3977071de9c92ddc4b552a45ec58de3fe2c60e3c8411f630c4962e4582ea9ad0e463261881e1c8b8720fef8f198e6faf1f0721c2e23c962e8206e3c827286c25e872aa154e496ee7190c073938cc45e6c57cb92e263b8f82e1e61c870fe4a058c970fbbc988718cb831173e9dc7dbc0df59170e458e4ce651f03fd173107077c515aa83e391743332bc864d8fa669e0b9f817432788621a791e7e5a6b1f0735e0e67253a5d78663e3c92cee3c173f12c3e3123f62fdb283173394f077f0ed55589480a59d2ce616038e6177a408e64e14cb81eb44f14867a502aa8fa1829e302cab071980ee321f6aabb91a4502682360f8ac1c5b95f16567e07c0f0e4f10f86af5543007db5507c43ed1396925dd4c944b9fe4314bd595e199f9588a029f8a9fc9e079073912ece3c9bc1ccc07154101c4103d4a7878fa3f2c44e0e07dde0e459f958a504c7c9e1f43f70e672e08ace7d33114fa0e35856360ce6414fe55549514c0f0e3bcfb2e0f84cac3b03e41f039fe407ab15ca80707c92e57839fe432a4c1eacbf19958653b130f00f3b650df2e079b154117edefe1fc7945de81f263c8f9263e8fb083849c387f0c1f1b334f630c49ff2783e4f331d819bea0fa81f49998960eaa0cc0eaa12dbc0f3e318c6361fe220a1c970fb1bcc208f928ec331dc9819a0cb8adbc0fca92a490a8bfc1524f883d786f158a8bb4d098fa3e07953f2935)))))
(br 94
(br 116
(k 9 15 0x2d89467e1ce8df91720d1137c8d9862509476365657833c30f40977fd28db483c6905af2220d8118addfe33f2c65628bf6eff37c8dd28044b4bfa3687055513447f959647f02c3e9a06c7c8c4d21c4cacd43f8f81f0907dfd344d2944cada423659724cf08567f5513edc4699fecd350aa968410f77e948a368548a361686c3f87e456a4d4456c8434812231e458d23b5c4448407c82b691c4ce227fb0da5601fae26711e1995b07159251e444d20137911c51587ec119e84ad208534871311b9014b6feaa860550e1b1f07b761a8347c07e62ca509694d1e51aad0f91a2ec1eb48d0d43c7c1fa0fa2c369a4a0d91a120f44ab2109a8364d69bb0118d9ecc87a9b35652b086aa3511e1bad0fe780de0b69544286cd4841b10a1b352177f83890c286d3f34a3c8422aa1b881b21355b1826a211511290124a2688c0911868f4c1438a4942c37e58145234409051492ac8b6118a894347cbb3f88a0bfd07d8a908e4c5218a42534730f80f91b413b62a2925690e63e4d1fc5bc550a2805591cc93eb194ce7d0aab12d7327d83f4f6e19c140a8f96dcd163404da4e62ff11e2d0a8f84c67990ce0a8a3f903e131ffa648ab618a1eca82f247a1c2a3c9f4d21fe595c4328290cb484052183cc2b88b56c329151f2211523c718529091177)
(br 140
(k 8 13 0x3f6cb01d4dc4460b9dc7153017c70b2308ab73b1a6769a268e48d543404e75dc2a91c28052132c0aaa0e5080a15773b2e56227ec840b07ecad29dcaa92e1c88614213b77432500d87948c64910bbbc9c28a07dc4567906359457d0799322dd8e622bed0f48c610828b2ee1fd1dc9b0d9361f796d2e4923baecab0f7993653305c230a4aaf204cb41319bc87ec1fa2db0c5a458b9165626aef389961b693a5d2108d542e9094dca1833bcd3836799324cd3cb9b0711414f5996e44524e34c54d8db38219b5d15e43c30d87716aac7f38a26a6eec2d0c65b1e1b0f793b11)
(br 108
(br 144
(k 7 11 0x54fe1a2f4f2167a3383e16d22ecf52e691a7440d4b9a615c4058f97a9b0fe39183f85868f231076e260c284b4a68660847c7f5d3b0e70a0f9985d8d2141f59213bc1252c46d58a58fa851ce3c243b02704934b304960ff0414b3cc980d0925cdf9ce80f9dbc8799b1db2c2aa18ed352d9c79214243d1e4129ff3f9f43d18e4dbf2cfd013266319cfb824fb0844da7437111)
(k 9 18 0x4e94c65184ba11931c53ade1a03ece30a2d0e23e8d2741f6fc12509026e60370c5a468247904e0928f89309b28c63e226609ae6d2298257404d3813424b1143033255789f9d09c13bcfec61632a140c40fb25c2bf8950c7f09634168f98998a16d0f58c08fa88e141a7bd4cb41330e7c9424ff60582212c630afe25433147f1f46860928e222daf23133096094223ff0b52d3f25fb14c4a8a126fb182630b04d2588aa88c4a860ff1a311f3301a160d2de610d710e2970a2d01f671274161eb88b70494277c2c8b41f16aebf85b4ea989a388091f2ecea9c9833413fb7868761da1876ba4b898a16d14d142ae08bb8a121bcba12763e4a1e5640913182a604a680933ac92b9843731dae8228c6f2c1530f3d66f711299866253b1825a6292848fb48fe31a288a4e9c64cca22b9974710e29d9365399755fa4eabc7331a2b48480987f5cc2cb9d09361326c26da5c8210f7993650caf216b98f99879027adcd4a5d8b609738d1fc38bc95fa690959430d25d09024860dc30ccff0a04929d88c780b049e83be107c1732d22d8b6621a068263b0f827a2098ec0a1d98e0b4a681f0581f6d04a0869421f3d2308405218de0347d6e7424028f81aba7603ef2120f212b782164a108428a086641a09485142447c8840f926409255b430bafe09a97b6f2633b1115))
(br 148
(k 8 11 0x1285925bb01607990255a6a62165b467210413d349582616abf4466422ac84b4fd9093a25858492a181a1e8163b696887a6926c76afb26c774f829a1a87a2605189582145038f21fc3d74ec458c42928af0f408c5340f2b0889b5d26d2c3187aeebced850949b05868c5b7041af098c2b03eae140cfc31e86088072508d3811a74b854fd8da558940a3185c121290789ddd98e260a1e8450c0881b3bc905db1365611934132b3d134132b690b47a04828ff923c1f2862215867431106276d27fb0562105db991bc9b05b689ff30919c259e9a409c10b4d2046226dbc1782048c230a08f42d6c8c3b110d17)
(k 9 13 0x94049282d25df450237258a5822044171452a587325888dfb77be8aaa024f4c90df220e4c7897990f1117084664302cd421b88a70a3d07da443df451343e37b497434431a45cdf45012eb37d812c607da4ba2e1a3662012b73e210935488908282199084d4c4850630a7fb0c44a45884469c171885d11211b09a4a4c99c452d0c37b48941d81f242e889a67c591260771112105056d22b4b2421b25928094d0840fecc99eec675d0e9939d1359d2c450e3c388bb04210487a11a760c28159e9a4225ff0d21208cc8d6946c4b42b04c11b251322e250fe05090244a11a78508405bbfc0a1215844d3e62940a430a37be077328b15b481736887240bce972797199110da4249258f0f08c850d8884a0d8899865b907d9cec5d25d341983613ce232607ccce207d9f8e4606f9d344ade1c782254fe885048df3858de048167c850cc09711b25c1b1d8f9283e674b9a445b4df61289bbb198ca76220ec04f3c286c464c30b883e9a256f8f0d29)))))
(br 91
(br 142
(k 9 15 0x10c219faa8aef2628aef22b836867b560a4f41e8692d5c048fe2c96ba82024293f2c9e8525d3b1150a0dfa122ae6ee0b6ee2910c6c0abcae4770d876516252c507a3f91b0ee470f0a15cbb9221c093a0e3c8e5dcfc19eeee41df1e1487155d3bbd10c399495c730a409153d43ab1e44b15ecc3c88cf5cead9c4304b79ab29810fe5207bbcf41fb387a8aae0e15cb49e2d91bb81506a188667571e4c53d10c4b6757ab01f660a81a15b70490e72e6ef1a03d1b43b2d58b3ab670ec7f020fcf40a8e635cc069a574eddc231d865233d0feca155707bdad0ba860783cc39c8463d1543ab0558e08c9686722b806d5c54f716ad9c3b1f88786148feae0406a587e76259bf60a52c7f22ed7b72761f90ba961e92c7f23bb310cf21faec5a0804e185de7214ef397fec3918416f114437276ee9a2783b874315c4e82a8a5906c3a1b387e1e432ab848a82a7f8a578ba2337e8aa291fc8da08522b9f81e94878fc6ce787071042a68812b6068fc5404ad85414090aa186b094fc50fe1ddc7c0960d12e04a65c5992d9d5eac0255c541e8d92ca40a86d5cfd0410ad8b4094f3450a411e457045b886f47279877713)
(br 93
(k 7 14 0x10e218970207153f8826526c544d83878761766c1c148126c1cfcd43f0fd6e09d5a342443392f49a62188ce070fcb481038ace84315a301c09ea831bd4984ecc7f212d9d0207bf05991660a18d288627e755662a039fac82a039480e7e6a7a048df67038aa1c15054820a86108a9672682988b967038d4fd5c18c3fa2608b4d0fc4d84dfe5f95d87a28d0e4c43136569)
(br 149
(k 9 14 0x13e02c3825b6a18844312e040e2e2a084313782c3bb8f2fe01c0b0e3f0c40aa5c098c6326fbc1ba3074f03931631743e0efe01d841f1343ec3661666356de1343f1fb309b6702ba826a26d3c6387194ab40a08e4771dc775ff93d042e93e477ef39050c70e8ad61561c43a2b3822c391a52db560c4a58214a6d2d047f1b40a528777853544375b384f596310c553f18d3c6339411b0775b14b0af4175582eab67186bb02778d04b2f66c5f0cee9e2ffc4316ddc9b26b04962f8612c5d369e822a1a2180e43652e831218a82e433f8d01418948fe16f4435d8bd812f5057534038f80e52024142aee1df1a20deae9fe08da1490a096d17b0a3f674110a3f3ff83f460e360387384989753420848fb19e8965d1142a5dbd1dec20ab980e60a0aecd83145399747c611725d6b350fc6a43a2968da3f16c638213c1e1c54df20a84f0db048a2a1a0d81b6b0d0071b1f01d7454c4169959cc60c79c3398a783c38af1505a3ec61682a9f0eef8e3b956771501fb4506c6a188b8ade862ab0fc6113ec7b56ce279fc1cee0aaacab673bc688a6519c0e1b1de1c56f6b40aade743b8a98ac416bbb185a1587067208aea90e3fd11b1fb303d153102b675607a725a278f4542beecead9c3099cba6259af43e0fb397454672e9fa0810a5dacc41cb585ac30ec60a85a5982b18054f87774d57)
(br 79
(k 9 15 0x4b8b91fe4f90ee7631812ee63de0541477311745d47f93e4390c3665d47d831b32ea3ffbd5c810e58c24bb80bb393e4123e21412ee621a03e2ace63015dd5d3c4b0558c1f3995dddfc13eb4c433fc6c398ae2d589602e2b8b56ce2af14970233fc15c5114188fe4558462b588a391b09633d1e443b09bfc0ad58055763055dc8101539f7abb1812ef2fb1e4ef4519c43158b2fce284e868158c451cc55dc7c850e67a72bad20ee0fd051de8c430ba587e054134143af10d8a5d3112c1b057150d64f43ba288277050599b610144c431e51455117de820a1fb07e8c26318ddc774f01419c55e43fa3ff9ef38451b21c43b1b0828422e8b86c56e55c085dd841f07c4d04117dec26ff5d8ae43c521c7aba029dc416f2e8f8fe4309bfc3bab90f16ac628247eae0ee278a86438f574e5a7442bce86d61a08da04632e83bf104ab8283e1a4082ac6522b96681068ceae821362ada1ac0bf9880d34a087a0fb4ae80d9aa75055cfc7308214c2828827f150d0ff3a025ac1433a087efe2aae16cb46b3f8a414bb0f83b41b70ec8455a5df043c9bc573d31027a19c87346361a4e4b59c3f810266ff012291bc612967f9ed98093dc5ab04facab828521a417471c7f079595787451cb18c20f4c63e1e87c0d4b314f1767a632915c3e7e82029fc613c87230c282869662d164155c1f165e4ce6f697771)
(k 9 12 0x632e84273070ec6303f8ab8b61a0c6ba0a02a9fd590f97434a47f17434068d8ba2fe45fe0c21b1a038fad8aab988521891fe5b2d38c093b2d8d21a48fd85791d94828ae1f18862048fe62e61347f8260c6bf447f9b7905713693b15771047f6307cf4351046d5c7f1e813f104ab82812570f868635d039483fd0ba6afe36863350f2e868411b0fe21ad15a6a9d1f1557311020fa0ae81c4100e3e1315573f0b40fc8462fe1ff50a09a084882b60f41b8e520a0847c210f1a23e620fdc9260bf73e3f6e1e91a1f9915cc5cc3d2b898abbd9877428e414fe01c259083d7faf231b79a8eebd03f95ebc8f98a18ddc7c4da418a58ee0f83abfc0732f59bc3f0fc6cab3ba283e1305590fcd41fd59dda4f417f8c73e0c6123e1a07c141f0d290356b2107a0e06d159d5cc40718834790399d5e1c18868d66345114a5671e9a4b46f07edc5713164c415df1c03d0e62779306c7c3b01c87209dbc829851f9ede80e430f807189087e3cb1879a87e79308687e06bb9e9c863249a8861aa09dcf4410b48705775713b371)))))
(br 88
(br 85
(br 154
(k 8 14 0x1dd0c870f8381e0fbbbf8420247d0c21ef43e0e3997a3eee0fd543f430663f1f77f108777e32d87e1b4387fa6218fe3d5674771dcfc7717d8841f7103e663f396753250776dad8482609bb8460e7e7a2e82a3b1970e3bbd116a7360eae0269b563310e4a7604b72678f10c3e820fbb9fb487e159cc2b5d00747ef48ad5fb364d82a763f4d0cc31c39d81e413b9f8f83f2b1311)
(br 73
(k 6 11 0x57b30fcac131107e3e21c7ea6775b12a773f412b8bec04c44ac3e0ff1852953150aeeab622e9162fd6c0aa6d155eb5260e4984da48403f48f40777f823261d82a7e3e1317)
(k 9 16 0x5712bcc380eee1260fc76200e221e770915d242b8a82a9e0466c413ea68d8b8078f9dc8a123b0129e1084612ee0e01c843d3487817d84bb9f87dbb05d6f0926c120e9e1d9244c1caa813ec7d4cae12efe2d604504ae0bec1ff9090e2e660902f1e7e0481396078a47e827d24c119b072c41221778535d7e1040e234e0fc729b4104df40fa6361f91ab6038cc7fa60e634e71ea684c7fa4a198247e2583e13a70fd358e2581f5308d3d1a083f1131cd90e7201e1c17df518d72901dbf0f52079465212325040f073ea1843553f1b11e31bc7243f8117082771f038820716ddc4424541fe299260b9de6c4408c98ae9a0ad0c4e64072180fe838bec3244614088384908eb1b170229e08c3a48788623477928281085dda7cc0f8d31f7737848871dd0fa6a614e6c3e4653af43e4a0e0961c03d48252a129a43ca4ec770bec0347c0eee123e9745cfdae741d8f83f1d8fbbf421eccf21fbe87c1ef408c798d027d2b07e0e0264a123f773d01c87450a4247743044fc772280e03d98ee7a121a5dcfdacbf02252039e8481e7d4316c1ffaa9f8d87f0701ecc3bb481de408a081e0e7a7d853fc80f1101e2257870240e577705cfc14ea83e075321d5c03abbb8070f158230e0441caeee0b9fb7e59fa25897661fdc81ef27d27d87e77a30ac2fb1a5244d01c6c5d0fc44b0443f660fc95a3726295c07850fc95e4fa29e141109438112b83bb80883bb9fdf81f15949dc173fa3082771f10f26048f838827769439d71)))
(br 79
(k 9 14 0xfa2195d650e3b8ee860e50cfda41d9882bf5be8e4174b432b0f4711eac815413bb480d57cb440f3be485277553e80a92bba28ee2b0eee27f5943090feb23cba4613cd9b482a82309e469c963057e29321b3869150d3b3091092bb9d873951a50c3fb4908e7966719c0243fa56aa0acd484610bf261b3694103482508b5fdf42d061b73ecca54244cb490bb9f8f8ee4b14c6a121e9a43eabcd85b2d094304a348fc787a2185e740f908de7a69bf4108c23410d5fdf4091283ed2ee7eba21cee8a0f80a8fbba2848ee099de9c33949dd0443be9dd14210b8a87d491f4ee8a3e8b2ee422942682774b850cf1e12d1fa2e91a0837e90bbcd8e73f8f8ba82149141493f5c3d1efa1643e42ee128610e3ce23cbb8430fa65e59c792282098ceef36642d23b82ece490ce8277434b3b08c766599c694124df40a84885dc7c0aaca1c3bb98a6fa123e90a18211f0421fd4da08091087f5f41187c242d21775d3f11)
(br 73
(k 9 15 0x14c3f3d0984627a9853773d0d41a719144f435338c8a4ea1929981a38ee477450853a864a76068943b868ee4b66169764aa67e3e278d44127f4871f9a89ead215313cee8b084574fed6928f20c49f20afae4f979bd21c4ad3ac81e4a1df4c7179062cff5ea9d855eb40f93b3076a6254b0d4350d6cc8ccf0e45d4c4a3e0e1041a7e3b0d276349fe08858701ce55a1f8fa99362cd04074f350ecde1a2b5360eae461d88b07bd0fc57070554e775a10cee7e3e4aba6f87607851f8625d2593e42621806c7a593e42776034d3661ea5c981e8bef90e86209f8f95816aba295a931cc5a2292ec6142591a4e6d0ccb1e61c870368b235d25cd90e279e69eb43d72d2e4c1c1509647362181eb5263c9628a3e763c88d1e0785a58cca18d9360f918ee852296c38ee10efc438b17153f11)
(br 61
(k 9 15 0x15c712983f0aacbf8aa29250e266149d8427ed21cd4f2c2529814998ec213fc9694107a59210b7c969330f2e276c61287a12b9a983f0f47375bf84b59822a098ec7e3f8492ac837e8b44a660a894ec0becb4427ed2ee3e0fc531dc96b5cc3b56a6eec3182569773b09db341166d2ee7e3eba3c9423ea9cd83f93e8317d9bad14d3629896b5cc258b0874f1c862cff3508427ac8794f8753a132c6297260e28b0f2507a9ff1d2e27fd30afd1fc92672f2b2012521e09462b2426a1f93cee1c8129e779332c7917e4ba733aa63e0e2b89f215e866c261da6c27764293c7a699314c091f87f96820d4258c0f0e43f7127a98426a0e3e5617485966307e4209771426626658ba7dbb1cc7d8dad076963d3ec9996630b5041ce371482ee3e3b8f47321cadf44cbb10c52cb3182aee3e1dc54d12ef1ccc153f1367d83fc218a98c1558886260ffa12e6ee2b63426fa007e99d931743bb30fcc7d23e3e89a08261f564e78abb3327d87765a1dcc39be9a6b4749d882773f1f0bb773ea18ee7d3f13a712d964107c96ee2583926158fd983e3195dc80e770ff2d4a1f3d14ecb210fcbf6284372732637d713a42be280f42e61589587735d9b11)
(br 49
(k 9 13 0x93331fe08864a408865777130c404df50eecac2cb887d35274e27d0db3104623980fd5977450ee7a148ada43e9dd64250c63b48d20ff20869c963034250941feb2388544ad2ee765989596068acc96941082127f1186a0d2b7d1d61512ac83438d9895a5dcfc7c531031aa7ad14c47360f6ec7d07ddc5b2d0913caf36860950d96148551f021183f3ac65d8863eee76108e63b0f81a25cb0ee063c12c582f91f410369b0d7d15ae64ddd81a12b48fbb9fae83b1f8f87eba174b242861d81e17109fe58760fb484fc91fae976568243a4c76c60a44c2283c1f8f430904fb8b126134359159983e0987d640d5763e2f95d07c17c9766626567efa0ed2cd25d26cbb132bac816a28250c09bc82fb093f7302a8a50a18ec25274b4fc7ddc4473378e62bbd0a659d3165f44b27ccd85735a98963b1f8a62327cde82a27a98ae2be389ea6473716174cb739b111327a10ea64a29ab8462c08e59425ea6d748c8b8715cc5ceb40e4afb8702f92131b316422388451684d7658c52e4c38d9a2c933d1ace21c5842415d1929467a1e9f5fd643fc8ade20a50fb3fc87d592b091541e0ac2b71b3213f351f07)
(k 9 16 0xc61fa4ddc7d0af76ee265d877265607f736606b08d33b13d856403ccfdeb610ec3361b36924c86129fb98453fcb04f13611587e1c433136169b3411048a38914cc3172584ed8c250fc3406b0ac8530ffad843b0fd7a1361b3690432509094d27ee6ee0fe25774519873532ca194e168351453d98ad04fdf47cad1ce6c3b8b65a122795e6d0c21c2b3ac60fbb9d82a42e59160be47d044d9a835f4bb2edcc53208547ddcfd747d0264fb056fae2669b0e6349f4ce1c0b5cc663eee8a22842290b8a8ba2ee4a08b21302fb07d8b407d8b62a12e6ee0361f26168cc7c93024677626fa864798c109045459779d16457967601317152288b971e2ea085d8fae8150922b9bb94e2e8ee8f2fdc29048afa7e2222c223f90a716739fc45cc0f14c27da2c5843a9c587f03dbcb357e8fe43cd9e5812317d59a7ad0b34e3993e43ef587727b58793ed3b8d98f27da1ad01fe15174964fb09e4b4f177a1cc1b7da10e612960afb8718d992c9f62580f353cde857dd9a85f5c64c3b1f817874f05f90d8e342fa3ebfac8a17d0adcd1624c99a8fa73142fb5a1190ea716ae22d2ce65d119b104209154c53bfac8290f35d30b29e08d646b66c203f8b7f5315fa8b355d0954e16744fe3b92e385a25457d1f07))))))
(br 116
(k 9 15 0x695c348fac499368790c34d9822f2af860d366ae0882fb76d99320d8f2909134691b70c7c67e18a43403b0e541aae2084fd0d435514c77432b8b1575510d1639172d2c40d038e2861203f86da08878690f06948d26d09a521286362196d18f14d0340e2b8f91842221e2d62d4d00e7a0d2308d18ee0791fdb3b84841378f8bca812348ff73286158246d218bad608c78b8682b6d1683ecf068482186848e45d5e74542105442268221ad2ae21c8c49ad926a6124a8da1e2fdb4e909571b0ef3a08b38a8d23b83ff5b1f45c7d99572d1f17a533d1c42d530fa0de98f43fce59e591ab8ee1573877092bcd8883a28a60411f6d0d07948711049b86a55538caa528613adaaa0900ea7ae5e82a83ebd6e785313a7fd1c93f5af0c1350db6da0915570a407e374514115e88a3ef215c7c1af0c55b4e32d3915416e2c78db9d150977251a442104856c412926c1ee58330dd98f5044cac7d01e221a2115ae8348d954b6da0ac6c368d8796c2546cad54198de12365282298de46378ccadf47c29844cb57ecd8299eb8821cb11930aa7d950a43c7c1c2b07397563301ef43b34d681e539b32cce29966663b413e9a6cb071f5735)
(br 108
(k 8 14 0x89252e661c92d0c931c92c1c43086e20971a9867075b06d8131d4c5731d0207f23ea75e5bf10931e89f6a6571f9d0915c462f55ecc632a9b42b9fd8ce42baaa584612a60ed68a0aea64fd7481f5334b7896bd1fc63573a4466c3e0e2b87cde2b8ae1127dbbc1c048e54d0e743312c1c1f1ca1d1811ab838d211047a63c333192c5777eaf4093d5b452d07c34a18d225e984a683d790b612d62d034af0e4b230240f0844b099b07111525c1ccb89ad30a2b6f4bd850700f5a01a738a3993e847ca750899980724c7826079146d6f3fa983ed2409140eaed615c2bbbf7a45b279ef8b89b6551b68262aac780fa1b88f38ab64783fb607c1b8ab62b3a27821f58fe28334fa12d0925)
(br 96
(k 9 15 0xd21e268828f9d0d29c96524505c0ad7fe7d0d0fa1a7f91a7c5c4c32a82b930f8bb38bd795581cfa039a4073df103d0fb6885e44ba9cd8ae06e18576d551091b3a28463481d4c1e8384c132bbb15aa6710f44b6a869a4ae4c3d03f9874f15c8c9315caa208ba98accc762943403b8eb8531e123e348d3560b9a63c2b0d2120ff037cc03fc7cd3920fb6a08824f7d4d9d1b114093d34992158f9a49d0b87a78d203ebfb5745872d0240e1e839438fd99182e148962f46348095713caf92da2b974d2833a0b96a6809690b42e091261a576d24c3ecf3a562a458398bbd2942a1d8771eba0a8131ed2168f42a2da3ce34e0a9e6f41eb4e30570cedab1d9243b5cb9c5d025a7ce742857ab32e69710929e872d4d054aa16c5424874921c27d8e53f21d83ba54fcaab390e8f0a5043d2a8241dc4872d1f25)
(k 9 15 0x2ba29bc9d2ac6d41352b84f6d15e045c243525c56d233888560d88b189911170948aae760f87a559a85cae466d928b24b8c3411b27cd88838aa1737811e70947c9d1acd80f0dce8226b264686a3ede120446c1f37928d32b0883fc158ae4a3ece08894efd35330ba111713a2056d155c0f846745c24174ac22c62e8125d2b088b81f9d06908adcea2ab9d8a8689715d292e4b9d81c944b9d86a1707151a40448664ef6b0d6990934d18d807711186f091d95809a0d28234f0a1244c464b8123e563681c10824df27adfef9526d0c79e13ae22366a1a493113b08c9b11071503e49a72346c4bd5a3cec5dab6f41b1f07250f1741046e3444de04c551f037ca15b4d4446c0f8d9bc94cc38926690f926233a3606c447106c464c1f6f35090c6091f095744d06a251f6d1b42a1f93113b0d2925c115703eae6905a3196dc42be7cde58e20f84cd5b444cc970ae4ad24b8636d1f05ac6ae227615456de90928445ebbf4c220f9ffc970f8547125cf1661112e794e08f3ade5ab83813127cc8a2208ab8d25f9b4445a49a281f573486dab31889a9982257045b4ce095a40f8432ff1fc8436e231e08b19d84a1104423128455ffe60fab4adcf01b45b308e5ab838781531c3f2226f2287911078230a13622ef9d0fa3e11351b330155b14c6822888abc8176d046ac178f1b3b0d87))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch249 : ClosedState 0 238 (0x200000000000000000000010004008006000000000000000000000000001, 0x35d74c8000000000000000000000000000) :=
(br 104
(br 117
(k 8 13 0xea15b18ad352903a462e01ada3a0bab8520683ac12710a17f8deb4d5b40289c345dbc0c138b86a2727f8eadf0af0c3fa2b93c5d411b042575b05cae069a123a817d54ab3a04459529a6ff439080549b7a2c2b97e4ce9a1a05dd6de0bdd95b164e169fdd633cb68f9759bfc61872b3b06b8b272b4340063a1adac61a86a1ad5061934587435b4a40bfc1dd505138462695823611d0d170596f16c2e8f9759bfccf2956f4484044089d64033fb79cc450ac064c2289cdc272b1d15c3697fc1a40aba284606ba9c20d3b014d43)
(br 102
(k 8 12 0xec1d0701617030d074764d839090226eec9a4210afe493cf0ac090d02cc16d0490ad89a06b680d6dc100ee6e7068489a0ffd9c5d0e741b838b40183f430f3b6848b6185a7ceb9031709a762d8489a4db38f363818e8b8683701eb8da2d048c27f172fc858f2375992a9a019685b611c848991d17434526c39136464d610926d0e0e1b6742fd1a2ff6d0921c379b0773182b626df85d6d3b21c8b31cd839080e1d13407ae18c0ff1349b03fcdd7f22ff13446b64db5c0cbf21b45fe03012b73ae6166a038ecbf902c0f7e038b84f3505f941278b86a1da956c61b080e822fbfe25f96c632d05fe038ed6c5d1473b045fe01cd6fc1d038b875075879c1ab6121a824d339c1a1217710305)
(br 92
(k 8 14 0x84c603a0209215b1829b12dce2b06e4fe9bfc7405b40c217a8162e8e2de0b9bc10561d6d1848404a4210050c4dae93619359090d7f20483a1b71c6f5a020d91405ef80a1ad85fc85d9b00b3fe1fa1389fd2c8eb880b2280a1818610051f26ff438be039b6315a2135028be05f500c0db685831b7f0cd90f043ceb8c2d635ad8094c68176f2189a49d5808864d0c9d91649801c78b1d26c173b014ac5f4d1372605c3f2963a148cd4b083761b68d5eb4d8b825a7f5b430a58b8e8a501430b006092193fd361be6e2c6ab78d42d750421b3886b6218429901174f00c0210b0c02ea148566f1718252ea006164d6f632fc84ff2b433720d58e6c0b31e2c05b42910c02c230c5e6cc100818e89b00818a46f17277f)
(k 9 15 0x86b7022180242872d84243828b8380c92dbc42c64d8038e4e0871c05b3077f00c52009089a37808b629210b0b64200206162d90b3ef4400c52de5486ec629210b0a5820902d9fe0dda2de9ff5d9b02ff2d90a78de0317c2737b6948e72a01536b3c101d8eb371001c56d006053485fcd4753880246009b86f2593805328608b37c93f6816011c51454f693b59e278f6922e263c09a8810143030dcbe244bfe6b0dcbe6a1b49c372f9af6e6861034db8b180b2166cd4568590fd4032b42c859b2650f044db595a9b35012910c508dc1eac3512f042e060a41fbcf08cbede0186f4b23244ac0ba5d3837c91896914d2e43256365fa9611340200f48062dc858c03308bd49680fcaec0cd582f367fb05c521fb990a44ba76b00c01290a484d42d043506a07da1e416614d21582619b21d4e48a5ef87e4613141c5937b1645c420908422e01e6c014329bb7f10c014a887cf05174f1d))))
(br 100
(k 8 14 0x1f9068458c451dab84fda5614294081825948e837a5bf8958d131119c2ee744d7f32339caba1805631bca4158985f8194b7868522257c7c1013af3781d8c454310c44229d9aa86ae5a308b4bf01db627a9af2940e03df828132fc27535e05630ec077f0ec4c17f86c1b456395137e6bf04d8c3b03cf82b0e8bfe542503f6fe1d81e7c3b7a96e4bc195850ecbf6f01e0441f50ec7f079f032921c262047fc39b45204059320514ed5cd436c3414052bc0b3ec60c20e89edcc81daf5fc0b549913f60a158f23a1b3e5207499258288a180811a5d48b4fe12c153c3b2be42088276c20645126ad613f8ac3a021a06d14761ca1ab80300c587f3b4b1117)
(br 96
(br 138
(k 8 12 0x252c30a5b380a0e0382766084db1e9afe07ec91b9245bc610dc2d2c399086f614b15bf84d9f008372c8bec420bec433e99054f1d09f215911a740247875fc1ba585da100206094ba502d6626a5918165ff9364dc33b410d0825619c0f664dad0e40b0eafec05958feeac411341f6278484691279c9bab846411046c5b098480e13b98de46378df52824216c8c8f62bf802050309eb6130904e4fee988c827f3b4b11)
(br 144
(k 8 12 0xfe9979041af8d02c077f854b4e9297e0301dfc7f1fc444a1b83a224f32088fe119d00f3a4a046649d2c3f9280d691021605e49281d0d9593cc8fe0ed361fdabd649a4a96db82044341fdc5649481138a90ac231e0a1fb08c760b0ac46ca1a1063c85f56083a3648845e49664040526823d65fd346e3a26a744d010d096b20b2b4715904f32608085b68410b122163a04f3296b37605803763c80a274b590689a3afe4a12d6457edf8b613acdd83b8f3a92c9b411368207797f1121)
(br 156
(k 7 11 0x135141a3f8e4058ea58724e4a19e9502392589c4d1c81a96276dc11aa8a028e440eaa2ab968d2270d227ce4b194614d228681a169b5140aae349749424098e8a51134e6822820d2da5ff39cff928a4b04ba50b24bd112d6e07b4a540902528d82565c494c92d85b9f81082974a52917540b075140ea290a724b656d0d01)
(br 168
(k 9 15 0x9cab2506c4a4f93cc81a2713a0b253b4b09af23b5324e3a1052c8a1a13803b39284f32f2118dc1359ac2af5a06b3a28271d08c34bb4e89c9ff42882764a97863f8fe4e0689c4d339284f32f202c0b13ac874764a9782da139be2705278f22047fe8aae5a09a1a6967039020d451721b9921401fa3adf4fd7e092938fea51387f6f02771a559990b53c2709f04941484348b55c4a3a89cffe1a45aae2507e8d2349fec9e0deec75059592b78b275234d28a1a1fec1a4f0144e4a9612139bf563fba81b2b075a42711411029a37904fe3a6894bda0763c4f32220dafc4def159fda784264140eccc0a3e53c08908fe1d88a58279b908653b4b4fd80b25e689fb045563be157b881b8be552421da5dde083a4d046ec2b6f18ab2274b092506eda4c8b21d6d67264ac231b8ac1d410269a225f81209c69071456d20f912c118ffe644210a69324b0bc10672125b0412e24f250d01)
(k 8 12 0x9625e9a6805210091859b884b213ca6c78e20efe0ec129f9278da2690ce80409192da8a6a9b404bfe0253c093688674059357f2033e1a035b4422e8481a219d1b502026089a1213586da0589a26128a4b826164d012ff84d2119c0415a4211fc433a01096992283404bfe06fd4d210960917d87f4d219d00e428a3380cf8077f4384f13090feb2411bdd43fb783908820856724596701051100b70ae665e472254d2f21c8f23745bb03675b41b1c8a506cc8e67459cc8e53adb823a95e32e1894308e98a7941348ba4a1fb07e8c361098ffe0f386c2128584c1fbce3284a162cce81bc3450d09132399d01cf239104729fb05134159cce84634a6a2b68720173239f39d1353adb8209b9c1a7382b6d0d0bad27f9c309bf57)))))
(br 92
(br 106
(k 9 14 0x3a8276f0ee788d025ac27b602c6ffeb1a71a59ad5b8106a815b2b422e2077543927130519fead23446ca09acc11f08e8ad3f6329c4fe7599507d4752e8263a0b0741d0744dc45b2e84d973c6c4b143d71a63ac8164702da0e36e0a077ac0ec68ec446f31c76045b0aefce20b3e0183b521a4ec2ba9618d8bfa916e8605b58c49d08de59dba4c5ff04e0a81eb8d11ace4645861672b22d74ec7508c74c9075c420db8982ea85613811671d15c682659174d276bf044277f04d6613f59b85d693b8db733c239900cfe3a67aebccf8b24688f9c22c4fd71a23cf1587608f9c1ebdbd71a23cf6f15b48460dfb7343cacb88c279131d6d290d2263340c2ff8d81694275902c8c1109872148193564091c918e8761b0484da9613f95806370246f4b931bc2ca536c5ae8b845074cf8e3692e783ab2b6811711da9294da2fe8d84d1bed98cc70e98e638e96eb34d37f86ebf34caba971ad5b8119c09b5213b7020b3523a384fe37ad815b19c465908e645d3c7f03608b3cdfbdb9a18ea9814d0ffce11e7c5846fc6120446b08e907d459d7712921)
(br 131
(k 8 15 0xb66aab8481245211fc456318f24216727c9c5c14cd8179f2b884811af6e6845210245e741b8b89affc0309c6c4a148176e4b2dc97ea02b27f8d897d5b47a94ca9a89d2536c521fb0c637ea42379a4414b092e4b625a6ca43082d04d2362b99c4e0a2e9fd011294a9a8ad5b16e1c842e5682c8ca10e39ace0da846f722369044978105cb67f8f05c9d2f9c32818692925d1403271b128220893fc2581828da04db4a494631487ec3782b1b12b6818d20563045026329f53519c3527f8524a1487ec338da4ff5b10452631bf52104ab634ae8482bad88b6929b94d82081b488222362299c4e0a2f9e408120a0498c0517cd1a46d16c255c0495974ae2f3a1045c095740815a08b93a26a28255d6c35082d25ff1bbfc3)
(k 9 13 0x7121cda56c62be44a9a886148b08c9c35608db6948274b0573a276d228b8d24b8d39e364b9a8da3693a5c0563ab8b8ba25228364e1381704b70289fbf2925db4d48b0d80a962ede06429b429619a85d09818220ad84bb1a53820d8e4da03170538e14c29be0aca61484a931e1805630182508c68278de70fee23a53826f882362104e52da03176f0858615c360a2e8b36619b7022b80f9275be4257255b02e4e26c3a1959650ba066a361a4af5a4bab49b8d15af263f4d2b08ae2bad827c726b0ac82b65254d44ebb260e2362e0dac236060b9a4422b42359c3575b45174810956c8438828696512b6819365d275b43a209a49c5dbc2414b6936413f8b9722500c2e360b948e835290a5b42ed212cdc2305d2c746423152da06639b6c61bd4e0ff03810122e9e1e6147525d382e348da6d84a65c05118eb4b36cd8530a118dc2e121384e123502335816d0b81ae823053681b0281e08b6031703f60148f0c392509570b)))
(br 88
(br 102
(k 8 13 0x6109872210b2cc9a4782c84ec610de441c9f63942b627876b61c58c3f62796f0cd48b01ce45c630e45c4397e4e6160de441cd32d9deff89764d99e7f27fc1efc071d8e2c65a00fe77e59b284df3911845faccd8ec3f63196908c235827a21b9b087e9710701cec5d142942c0e6a5f898b64882c76265a1c83a262e0633fc2e750bf60393c0b419917f2ff16b5809c993e168204d05a23b0dc6a17b602da268e4a08745c3f60fd046d6159c8ffe09822617524493611d07ef38c2591228226308e514172d9d95a06f3e9eb267e83e783c898ba3c89e4a0821451dc0816111d1909)
(br 90
(k 9 14 0xe0101dfc092a52b3626c057403848053c4f7f3508202751fd0e4d8dd641c4468aacce81016910a8a20474eb6929444040142825ac3280802d21104411cd5f90a092b42202e33e08824690880d2cc80269088222ff1b62d85044267d3c1dc280e03ac8740711092b4220e8b21d6fde984e070ed484f0a024a00874091a4074440ae902a501ad4380e226ab63f8ec813517f320441cd43b1a43b11990fe110705616113b35dfa90b2c9e135a2862c0e68b29155a6efc0b2ca44811aad86dc4058c5fcfa9404e76233203b1cd77c112641c7909c27c112d4808839ffe3e7c089d82e96145d9fc7422318e2bb3fe08fe11bfc919c2cbf80e237e2c82d9e08df8aca77f719f0129004370701dfc0700ee24d7f0242ce480a78e8590106e0207b30e9992783b788816268dcec11268226e1d016917)
(k 9 13 0x23ea6300f2481010460e38bf84601d3cdc74038e83a3f88c960ede221b792992769170053a0ac05c4548ac04a41117456d20c8e8bea86a5d0d4351588aff400b599e34db9a809350136f4a128d6056dc45d3547401111925a1c9024e02d2260d5fc4c8966a0e2208958021b904239a088c2795b711d1c41d271c47256d2c601856191d8325fae8583a0e6a09b5408838aefc2534afc3b488e2560b8db70224e0883bc809480e7f12c00b0bf896094f1d004078b16c261237a58882e83ee2c013969179f0196f351a475350b0fec1110e2227f1fc2cd41c3700e4c87f736826a038322622121a808ef82ffc116e381da0cd84403bc8e49b4b57c82b990ed2f7cd6a4c716a2b181b18297526a52024741dd482444d20244411c9032c20c848e83084a78123a258883b7ec5d0740911190237e0e8fd1795)))
(k 8 11 0x226b17234847d4d56c6d076226d3501d3ac900ea911352163074d22e10822c61d81c5c2101f62eb60b8dab89a32b1c16071acec940790725af6d074ad6903c105676070069607f48b25859d81e7c074b9163b2b06b253b03fa92e07c16d3506b7e5b0741d9acf83fe0838ef26bc308f336071d9ab69086927184bb2e2fcf216279f116161873c12fab7cbb68c1118dc63411d056c7e0ac935fc711ba3c7107f9e911a9ffc9bbc125210181))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch266 : ClosedState 0 238 (0x200000000000000000000000004008006000000000000000000000000001, 0x100035d74c8000000000000000000000000000) :=
(br 139
(br 140
(k 8 13 0x613f8ab2e1e49373496903fa5f1246c132486c132d055713cc60d4920a02ac46abeae18aeb9abb06806fe14c620a6d78e0a5fe32ec265aae8b36528c69b9d02ff23018d8571b2786801e6ab84215a6c06aeea63050c7863a8c2791d05310b06c97c3248421d03a9baf537f06b49530a69236ae29af863c33113cc62fd3c4a48bf9084603129368b49a99260b4d825cb03375705070941d594375925551084a22df87f272144a34835144e7f90590b23ff6d9d251393f5570c244940f955168369b450948a129390d2885550340d47f8b4931b4501f61b23d0a219d254915c259b15c756900eae693fff384dac81c791d4f006f299109288f2d57cb2443091fbd2031d26c3a0e277f0543)
(br 152
(k 9 16 0xd22e0380e9b37df182ff1842ff0d41c86a40b83848570915c2e630b08d22c90de6c1e7c2e848040e108e9a4bb0de4c251b83ab819332441c1674db669a99080e486e0dd5c24538bec37910de4ccc5918c6f220f3f1e0b8930398f3d4c535705c9312ab8bfc1b9745c039c64b9ea7921b92c57358486fd4882624c2c99986b63408123a160b8966b57079f03036020b9ff21ba312a573a0dcf24b2be581c3a0a03a2e026f9092125c7342982a580afc1b82aa896cb00644cb1b8e80500a5ac8be48172d1282e598661753a72586984996aaae2ad2c5cdc167c249280404d19460142d38126e0a0d23785051ff82e0487fe0a9606862b98d3e15c2ff0ae6b091645e7c140cc4612582624c690a626612c62c239a48484b5d006f21865cae96b20baa50a4281918c42c9d0b267570ceaa17a31b124064a860362e3a0cc6d8c6318eb22fbe10c43cb8d084a67112acc780553219e68f1703010d097963105c6a579102e62912452407c899980b63d542d57952c45a0a258e65fc8c296570e918735791174305c37498922ac29aca89353430066a2d0c24631171d0717f205248a6c60ea1815c8c5834611d17015f)
(br 156
(k 9 16 0x12b9e688a015910a33012310a03b609469ae808d6a78e29804d617f49526042a82465016d0021589d6f52856d2bd280057594d445a507c82eb2915b4a657490827309e684b6522d29a67359171b024098d998d26386d5d142ecf859a71ccdc3625570b11666309e44c563cb48652c89ae80828021686c692c90392469668c9423d943405241b138045c29ab88f9f67e93f467f05034008695c5c1c5649524692b828ffc4884e3c134115c574177e80207c83ed260e6d2aa168054cae0a03504b157170d2e6194b219aff5e52205b983ec9103584691393494506c49250082e249281a0204aaee22b8982b3e401128ffc930b9279a2b9fdc47f13454b430fe3532c34041854aa66a06d14365c3302f2635450e629bce58fe460e1fc7fc75303e4130508c5c0474253b40220bfec4a3a8652a4491a900b223313204498b8da294a051845a2e86aebe06c1b55350d4045307f4691a2f22fc97c74071c00bc9740fcb7c1dcd1741fe5f908a271d012da573506a371ff38c120ffa92ac27550ae8a1b79d30757c272f83fa1b49c5d29816ae6a3617e4be020f9a51a33e2b0dc912b570742b1bab998280b2e9d21b9682c75040da28963305571645a5d691731)
(k 8 15 0x1544d5c0ed7a0514488985757a066d14cc9b128741c3f8b808aa1712826050b8e93616c6a942b05dce455d0c55fa817820087ec69e70b4ba13cb05e8c12cca582e42155a423df4501341690ac4abf570820295ab8bc7846690ac8a255fab892628ae544a2c832cdae9197f43aa4b7d5d54550974a822e1a04812c63483369990155c2576c2453576ba512aaa6902f5e37d8aa5743df1a4c64aa9b5a2855631a45c1717f809c1118ba57b6228cc02a6025140ae568c8aaa228045d0c34c44904d8c331241c451985a49079555026c60ba08e9522ac291449098172ffa29982e021a2505c551305d1448898131d45331cd6258df954911743575f1b))))
(br 142
(br 96
(k 9 15 0x5b4f0b6075944f4ada2d91e5fed23d92326949db5545b02809487f853296c02c8e1476ab0e138475a02ba80aad00474a46d00823148086a1d6c6c290cc110137d852be0fedb4a051d53e920231a752d6707449528b79aead25084da52c8883b2202061b83a01bab295e028b637670327870026fb0a57c376aa6e1e65e42da78b64f0d04eb632a48fe27028b24fc081b4a020dfa432babcb4f58184823272a8119d06c6e4e520dd6c13f332fe3fad9920a49298f05d67047be4f1480ad9243407e45be98516c92ca0bbd30a54b55941407c8143faaad93c39081d0b1180b328aa4eda4da7c84a40dfa7f5506fd7f0444eb64ca953e0a4208a494c78495537c0917f68c02b616424029e0ed37d265290d136297f5f1941206808fe9b044dcad4d8826eefde90040a2d814bf60056c0105e99f034b)
(br 100
(k 7 12 0xd9363707092d5a90196f494f004562481f2d56f0508735070fe13cb01116763a9fc9202561d8065c4121c7449cd093ae9e3300479259bf489125abdc466fedea6060394a42955fc266a0744c040d7b5bc5692014051301d503a26259d8af0d7b525bc034144c5da0a480cf948262044c644b3b57)
(k 9 15 0x1ea0cd056c131d82d54a1284844589a1349a107d8467d8d15f3ea914aca1f66c65b52dac09d26bc1d9be7fc434aa9ad3ada13892da21018f0d20b1a8067c3500b6b1c2b2a8d40f9a512c6a6915f66d6b49030fa3ef4802214267d6c840481e3d5c192d8d207ca48d56f05848021240724499f530d612ae0601c020644c5fe1a807240c0180ea952608090a5b80b58766f0a18db7018f1fdea551bcba9223524f202073e6d8054a26c3571508081d0b304067c8505d2b5870924ffede075be9407174fe1fd182a13fc96e7c063c84a42481f2d506c9e135303084ae08615d42c37458749b42909362781ab838855506c2606548b603fa17c89dfd5614848d458855cee1c1421467d22b0116cc538d9e738cf1456b602420eab9362a8219d38e29f4ee1c270b60a06f1a829e0f9017545b0095b6ab7829d90224a78ba0a1613f60492f7cbf613c0866258982808d60e38e2db289632d70217456ca0acd464652ac566a0996c924e0234a1ae5e69c22ffc680e784e37a48ba135236da03ece93b1ac3ba319e551b276d0c70513b78ed24052071cc76d1d4b2075e44c9c054c049b4ec0c8285ab818a34e86d6c65490643a0ea2cac4c24a780a2671aa4e224a790a429952c4e6cad2481d07f88b2b9b13336f174420c809e58c95a5db4374d8235b08525c4373309b79d8ba138150a2493c0e7c138ea5db42c3f84f8d3e209f754370ca6626da71826ce26813b72c82ea827b70260af33e0f2b211711998e65136d1d044fe136dd1692562b517c69f1f7557435826134ff33b1f8ed70f38e853291e1b415b2101290d)))
(br 151
(br 140
(k 9 15 0x3ca185a2f8da6a3896b3818be0ac429f9050b5865fc98b180b3571948c56338c92521141409dd584a4619d5846c5c050523abec30537e214ba0a5fe361a4c68682e1182135916f014be86064469117c3048e39890c141732af82127cde1085988297f34014c45f0c748b13e35052105c1082ac80a3a109a9883a78246bce692a63109abf4301c2824b1a9834c331351142e38b1829a91c64217456b0cc10c88e8a60f0a0a0a5c4431895892064e2490cc3630c45c6184e92176f0d0a4d40718b0c63149a85c757dfc05f32e922bd4c24a99689d8c63968377e314b58c848513892031485c6c34099254c521729c6310a281db91905aa6290b9fec109e69d769ff092a6290bf993e49f1154c49290b8c64ff8c68a18ac68a5a148de9ff8521c70841714e993cdc14352480a06a49afc30dcb54d8c0c9a925aa52175f015d202c289c428dc1417214dc9c8485169320d86df892068a86220df1c9faf093c6099c45c4901cc62f5ea6310849210926fc07359345c6c1b189a8319a988032445d1e0e1984dd41104d4c13af18b1a29683a0727c188393f53c218f03f6210b81710f088b18a6a91649212442d153e31a604c1f621c7c5308ba2b5842044ea1fb491a64f01ccf44d62e36268f2220308cf29147838b93309ba86548b88451133632d050e61daf0753c3cc98291e63b10e1d129b19a8ea22abc0ac65a24c1a06e4c75144f8b175f57)
(br 144
(br 92
(k 9 14 0xedfc6e110fedebe0ec632a2105615afe555b42ab68182b6d1cc2b7d379098e1995090ba162585c9208d041ffb284b784b0305d4e41099f0c4a70c3260ba30995052544b098187f2481b7af80917097ce5285c752eda188da966e5f276b1b4a5430ac160492db4867f90618f499d096496d1745d38f59266d31956b026030df67f96d0bfb3a10a544fd2ac56dad66a369249c4909692debe4984f11976fdbc2315974ab3e12f04aa158644fd350ad7e132a0b0a076fa4b651382e11848c90a27016ca194904c68192b1744f904c990c21b99742d541d1340c5d3580c8c5ff86a05cf02f463a56019bd7d04790d5bc2b015bc862622360cbcd13112fd3c2c8edfca732a78065f80e3d07cc23768ac329daea3464ce8b20a6d08d4e2f163e8fa3a649f5746320994ac38aa414e7499f14e2761208b8480a624e8c41327e8c27dc715b9a2317216b08d08d384d944e79afc1fb1f4242f80dd446114ff813034793eccd188ba08d8da15fa5d21c727c1409498501)
(k 9 17 0xe47ea4c4b0300e142fc242f3e04ca8173ecf90b5828c20191808273e828c42e80286fa9afe0180f901f24f4a235ad2401d32120480484631ccad5204a783200f986f4f033ed615a2c3f9f574810ddbcac86942b0024f5d9f03050421ac8c6e827fa51740cc43193f6920101c92017f01d545da4cf807551ad0a932abe6a0fad61900e3816560d8050c19139880071c7fba7a35f084320c95801654314efa538668d7d3f206cbfc2014bfa21b3512c2ca4405f5ac9f6064038e4a9580a860fb8e2b053118ea7a35f853a45f93368d42e2180bf193f53e355fa711e5602862d75235802bed317cd64746c2158dca7030de46372112c642d04189a8620204863908082b099f6b024090867e14031e05cc496060a1f584498d52e8d7d3c2fc59645f0700c572207d6137fb88f230c784efb7782062be0f4e26882065f4b7f1d1c31e0311832960ec0f0a09e431e02fe0063c4f1ab78852415c98ce756f084044c2484e3c5280d2c4b5392441131b00c2124c7c2828f24b3f9393227c780c050c42ca8f3761e497e63c92e17b47924c0f2a0393c6ade92009272a43135f11))
(br 152
(k 9 15 0x6a0461424852111a05908fa130a1955105be0b664255c1f4fe11a3f7a435bf2124c011d298b8120391fa35212fd5c01d6441c309179f6b15400f7ede22424981c37089df661cf570070995122044051fbd24392024422204aa855df04abcfc785791235ac8d0b8086a014b03186aa049685c88986ab0a046fd0414370e2c2010de642401347ef4e4a7c145f82809082208bf8dd2e3c050081a185a15d541415c26fdac01028022e066215654950b012499d4314c118422e5fd1044b65574305fd5501343cb048bd18d8c3428d6125595109a82e5184cac371a824aa2c86e8fd179504cca12424655c090183135e18bb786e036492b022b85c742c14311fdae35d9d8f7e42619250c1194316de19bd34e09b2b3818d3e3846ca3a08846d6034117010d013335705601410b402ca8601c1333551b0d409c9ab8ca877e04cff5e1971644af118af237e0a60609ab99c6c586a4aaa84153028185620864741a2e622187d6283ac30a3eb2bf9de1d00c10f372c634f462d374b5f)
(br 156
(k 9 14 0x4b09809ac790dcf2970a154ae8a491fc5d74925ac65530112c8a2493804bfb02092bb3e57198176b156141146974044c490085c117271d5d3f20ba033e3316476265fd050aa921704c224fe6345d230119e53e0e694aeaf20595c08a369c261d010d6ea2e8a10404411bf48d2c6c050b8224782bc80d2bd285ddfa00924efd9f15c491119c462b8b8d855050b938c51b88822ae5a3244402924454c410d868083ec112c82c0be49101e1490044e4c011bf455125140a08809b842bc80bfa5a18011bd254c751701403b3893114b874054c33570352e1d0dd261119c023a16cba9e7bc8431104d5c0d0895dff21252ea6431955d9f22b83aa66b926bc873e2192457139300149126a6bc2d569254c2d5735450926a6304c249984ebd4c3f9ada20fc8ca6613532bc08ae2488d2266498982c5892155474e2b96924dc53a447d8d797f4b5f0ae8a2f8b41d01531a81a1cd4cae6a5f034049fa1a8820229afe79c22d198826e25bf922373fb88432ba283a4eea0fe3a4e17c82d2ebab3805e48b5081722009b81a57175545d4175104faffaf4a0d63a04ede021b3e638d4e21b99ab8285d4108a5a05571731)
(k 9 14 0xa8b1b888249b8898627dbfa9aa80a046bc08d7a2ca8fe088031613a5515242b13536300a76098ec643180b82551393102fe1345571fc22198faff1a09e040213790042d95451549f09f05fd2d0c55368222e1bc448496028114132aa8222e0b9092f5c19888c50925afc0aaf1e05c9265119ae47b0a6ab8ea9361804bf571645a08f4ce7be03884e7aeaa228a092820edd446aa0ec845cbfa2642496ae016caaa17f45c608cb322e1208d552e8c125862202c8d54bfa0492449bf30d542eae8a0b80868c600b5d109a81fb7392d5d542b8075c5e943505c7421a694d5d14058255417f40aaa2ff114c66b8ba98c32b811e1a54bfb462ba2aa88a0117430d3103420a4888268604d05221250465919529c5a1343550b41a0de8a932a168f2271bd152426a6c6308c2490d0de07dba888b81756b081d4521968864506b262d1913575f1b)))))
(br 154
(br 104
(k 8 13 0x6b4397c5d8093c5b0300d141581afbf8bb274a8c655033411d5fd6e945587213509ca50b04eea019bef84243bb3888a05c6a8bae00b5805630cd4a03ada98a6860df84450057d4c5c0d042114c0a35d715abf96b01bf8424300b0e00af8ba78e807734a90e420e98d8e3b00d0e0e638211da50b3510e6e18c3fa763a9765f90e858068707050ea874d15ae233072186e1bd39be874d0deec7fca9412e23c8dccc74633a9ae3a028385a2ab8274a8d8271b45014024f1d2821ba518cea388da2eb94a5315c53294840476b64f6b04e2e05067162185c757f60dd0446711cc3a66afd0660a2993db818c31d14e66c60dd15da218ec3f200a0637a733758769)
(br 100
(k 8 13 0xbb07036aa8608d2c5c015788a2abca185605218184303aa85d3dfc4509f2a0e156bc33053b4fe55530306f49028760524a98defe0687633500baa209fc0cbafdadf4a1984c154c0101504fec613d0fd202982a645034304ba511819fc03a5a78b8e8957d1246a27ca838ca43b88cc1ad28020a3a004cc010075e965c0c05438fa7119801e32a43387c3028e8fb2ea61d892372ac60edf4871d998460140e1e2c4f748a51da088f6d2c5c870d86e014e6ab32f201a2a18894a171174e0e81d13d1184274fd2459e71c0d8880a263206594046bde4363a8a660c6575e4508b1632a5818a5af02c39d90e3286d547aaa94a05030750fdbd55665e41d454357)
(k 9 14 0x244cc91093a4231701c12179f6b0de66010063403abc8c78aed715d14348ea228aaa0614d455709cd38f111702441050261106c04842d9bc4c24098d15e463d3ca50284da502888cad234aa8371108c657569194bafea6570487311105a4415714caeefd0aad205ab9dfb3e32873c900a49e1531cd5444127854caad21d4269a05eb89ba6ae0fb4503430226900e3aae1fd2682235042672e088c6d2923e8c6d73b57044d20b8b91163045f55ea6bc57678c78623ecf2bb10a226933491242ec301c73ef0d41133970fe8069ba2678c7860855c5c691d82f762bb8869a71b99a4d7a9897110ff20be444d24203ab8ae0614aaa6b5700da45c6c4f64b3c08999f61453450462288998423bcf01d4d5c1f444ec0e4f80ea61d81dff245211e3c61992408998ed94379145575501c37309d8573b68b88118b3c8d35214c44d208f7822ca8a66c6074ea1638844c20e1a20fb22c593268d48d28a362b8de07e10d2ca8a42661084222693b1705cae0dd5c5711d1022177d1b02b531101cc67557124aed2660a622691155e3c79751303050aaa5155244462aa8ea06d24c81b753eafed1eae3e8eaaa0274e65171b29cca99790220e7d14d94842a80c1fcf7888663a89b4875075f57f608925331eae8a0a01426029b80c211711274387)))
(br 100
(k 9 16 0x4f01886218d808a1d28860a06ea01f94b1bf4ea06046062180a5a78b8861a83948313354c86062a90c0ed4c86ce18a94040ccc031d8969e528eccc5c0510c0e011d0694d380d8b0365c4b06c68961992e34171992c978d7193011c586c68a7991b0de070501714e3c581c04c4740c43f9171d24c86ae2b8270d2b8bef9ac631bec76e0340d23488ba5a783105d2c740963a622e1a2292d5cb11ae88ea258bb5875c109f20d2b8b8d81d489a00893950502987cba864acd406cee5c0b9d89a02561a12eea2303096de039a804a41d6946c21d293c67234b171da3611d35e2b90a9f905002f24b077a40ba7e68d0c0518886aa1a8c61ade09a1dc14fc801e9aff3037fbae09543794cc405ac531890e140c0b8fa6ac2430d42ea30d42e0a0e03bd20a08c34622e0252fe01863b70042e038b4f18c5531ca81580b1a783226a991600a995818023fd8accb6f01cbb019f00f0b2a526a4589a761d8176575004dd16328f2e326148452fc9f41fa2797ed35bc32c9adc278a4062cac343e8b80e0129019c9931d8eb79079513c1b63002362e0289e020082fe21185e8f450a1b0300d0a1b0d404a5bc452403a364fb15c644593ec335e0a4d427d86526942b9100c571b453335d2a030d822ed55136c50c1a8d806fe0186cccec1101419faa99021b14f5d8cc71e4678d05291d1324b05430113)
(br 104
(k 9 13 0x426b0a13932022e0648cd25715e44271d1b09c2769036aa7d35290aeaa3495c5c4d118da2821278a4140b01546d2029a4a4041082804750accc6c534a429460229b4c6d175c002a7c6420ec8c1b9dbaaa8aac6025540491b183b00ba8269423451b004c6090167d3c00954fa4f21036554fed2812a513804a52949c38cf80f58012b7d1d024077ae7c05a4a5ac0518676d635b1876df017864e08c23c7df01170766619b88325fd81deb0083f45321a291c284d09198750ea983a9b823a4c2020743267a62e8cc0130975d704ac2142c556bc3184c63a46362e86e57cf58defa0082301e9431f41743d706e57cf59f5ad3c0b048611d6b81d6108f8d6c044d004ac463605803ae0247d019f02655ac14a4346f04362a6b48d8570d1347436adc294a551b42454b082c5c6d1422ab8360e3082744fa3686902d12a81b55570b350d4368ec67738e5183a351b34433b901666360f9a51721b1d184341b14df4d406b6f18a51bc15b03411e8dc8de691d5223a362e4e176142e01252171d34ea812170242e551adf434172ab4cf8c25d2e4174b0b0d4097127b586636ae0a4988b6f068e843a51348b33086d2eab7465389a96fe09fd37f90c340d5b8050d931d0b0103)
(br 96
(k 9 14 0xea08884cc0ed55d409aa9994601170226617e91a5975c110262266230cc2e3aa68afa62484c475d143484815baa484ccc08bc80993fc44cefc69b08445357178f017c37502e092b11b282e1197f409574d0ccc5550663a2e0bbbf40ecc846965fda3097333b11826492b88a2811172147608b2c7666232fe808682115c241409975e40882be89f05026237e00ad99811cd48993460cc139a0a074239a9101178f124495f9962e0445e8c6c5b0846511a58b8cdcb46eb866718f010d4f1a407ee64040b8849c2b9106622159a68c6906622360baf4a308125637026092b1bb483a490360a27808988c791e268494d5ff82b1d11d18d8b61b274371e021a526894a5b673482634ba8d8755504524ce29845a4146707444136927022667f1a422387d54dd4040368c6c0680803a22e984552b898df58486e1304d2e2b85801cb368ebbf40102de4122bbbf67c67ca7c7783f29abff02213cd03e281317fcaad257b14883ec1852457130900ad20b2fd246102d8a377915e444dd40468c920e8993ec08d1925c4370b3393450925223228226299449b28e8680993451b0241d124440957eb228930a098d828fe294469a24a942c344d13cfe496f11014b03)
(br 92
(k 9 18 0x54f18962eb62d925a7021b604d44592e7ca605ab892172b8ffc2baffc5732a7f4bf2096bff27f41ff5204e98125b711d44c141dbf916460900b160904c0ffa90274dac9cbf24952da1d89c24ada2a98aa0cd254c16141bf7e7c2e0d77c6f24c75173c2762a1409ad87511adc2a29164b22c965f9698db0ad6a607d8d07fe3896d322ad86969b5a4c08d6088acbb3e319fdc41d05a14cc5d298982808350086613c50047400ae8022632915273c1d0cd8209270aca509259ad4b68552712c8a0ccb655cf2293b684ff0678b46927a8757af6e682266198980a994a4902ab8091143f975cb09a96089988aeb4a0de939a13f68ea66762e3604822360b822922484833c36fa15bc4b0b0505d031ba59460ba488808193799837eb01004374799819330cc0447372c01bac2c8b02806a62101006f2089bdf4243bd244911cd598124286d24056f04407ac19125bc1bd380e599c688b0d42e961606e962e6483acad625818091a78032712b0b46678c23a3601a342ba50150a1b4906d764c13ee4ca3499b813350ac063288e787411026064fb013652b088cc98d9990a1f5ad34231b938225d2ac112b35138d88d7135694468f198362486f54490bcf818ba2683ec958509056f04c309d6944b4286e340c3a84edc27616352cdc6f2ffc854f12c748c2c2ed086e260f29e92131106e228f0451ffeb287d41b1bdac9e1b8371e2e0240c6eea110bb9e1d13cdcb06e0a3e8e256030b7930bb9a27ea6ed61b40c4909888dc683a0757ff9227875948b03230129)
(k 8 16 0x841fba96fb0d0a660895c496309084630b8e9a417531520bb0a142c170705c267dac3092c04111e4110757090dc131104f241909924496f03cf99c782e04ab8a792058cc921712d1a91099f05c6f096b124a70a0b849c9530103042160702c6e2b02da49c491240c072d8e84e5b23c354f9ac0d25a40465848565b0102c434a00e97a20498caa7d5ff812c92aa7f4094f0129f2a0081607278481207553e90b5856158164927aecf8182444c24ac0bcf865bcd10c8586e0e18e4224d76133ed6098863c1333a4c0c0474a50040efe1094a428063c01036f49064120113112ec0440d25bc130b13daa1d76f1a799f01690529)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch287 : ClosedState 0 238 (0x200000000000000000000000004008004400000000000000000000000001, 0x35d74ca000000000000000000000000000) :=
(br 139
(br 116
(k 9 15 0xa4a02842160568e5c4098e5c1e327a02d044a09ae5de04fbc340b8b47c268207a5c94cc068994c5929cb98c1b0a5d3428d8140c3c59168461613213d6500c658641403171d05c214297fa401f097faf2fe0cd9b664b83de49402908bec60161417fb7342ca14beaff2ff5c4752e067a0e0d5b41f5314d8c2e084f4c61a98c2e2b5226c0ea6128f4b403350d40f0d0b0da06630b8ffcbf0987ac6172fc81715a907f81a0361535bf2103ef297030be98050306b7e430aba2065c5ff80ba2b1071e4973d02d758c5d1708423630d4161bb185c56a4150558c408a8140cb310a5c5c530b416c64b8b97e4630bd4a7ec650b20e32e6d9801c6efc841b6302b021b037917e4211b18979967819e81fd0141c16ba0a8408ab6818811502b196605ae8b8ffc4bb694c0b632ccba2e5f90e2426306ec6098b8ad483fc0a8b10f050302a05bf218569)
(br 148
(k 9 13 0xd2058d40b691b26cb7ab2146d9be6ac2d3db40d05a8e041b88c966a2fbf86a7a0df25a41c711727a7513c1cd44f20592656fcb486a4f4086803b485868a6c081e0e6a0a424c8469e388ba4b0b0d1230206a04ea167a0f52e8f7112f5609936042da50c811c435475a4ba260a3282c26cf0162702039a4350746ae32e069598b681a3a87a69073504fdf0a06bc4b2ff4cbe361a6b4c5c4710580b05850757c4c3cab3a8ba69215c41ee0875a5850b0d1742fc858165d7ad7875f5852543030961a04d9b1590ae86b22fe00e165dcd056624faff68a90f00a0da90bbf0a90b0f0757c4cf4689c67cc913aa4842709813aba90d09a8fb66922e262d2c62ad84d10b0ace2fe184fe0e3a11616ba1597cad1b85a5868621741463e266b880182aea44b40381a96ba910b6917)
(br 156
(k 9 16 0x1622542878b10f384950a7f905c1ed138497c42fe143cd442878584a692176c2b1567aca0f474652b1924cf2d31a53c1fae22ddb452e59b49e1e6a03cba2e8ffc1fe0793c0b0a161a0b848e9d283a6949250cad2125fcd234bfed4c174bfa82690d2940faea4524943f89a93da33f107d81f12e5d6427029583d694b87a911f0c23d1d2b0fe87a3cbfec9e1e92c946907e84b25f14d12fa6790bf204eacd21fd04c0a0fa48ff212f8abfc25a489e27667a098a62983f64c3f22cae225d946569294142b1703a13270acba9945a09d44b9e91627697fda9815f681fe5f90ad23a647996660a49252d02e9e250681d34a7891d1252fc91619e684f6504da5e40d2940b3220a59e81a695d0ca09b4bc80a493d2e8ffc25a79ce4b252fc83fc752644be72503a9e0a6484b6d2506a4c285a181a4d1a88a0d1c4850d5303d9f058e80d058e8ffced2fc83e71c79016b2353d0862b0ac1ffda5f925c13ac95e984315f684d3d4085683a61e80b6d418577f86979043590b3d0564303ffb4bf20f9a501a2c99cf93e56168f5a6850f05066560d1560e0d4102b4b01da6c2e20b4f0b491ad69173125c164592e1d1f0860f9133303d2e25c250ba502a19e865430945285f25041ed987acb032e961e9d47509aa6299a8f504bf21182992c7a58434d329ee5866499e80b610b48c8d3dab1844659998c2933d53184dc74ac934599465499a9267a308167a560dcfec27903cf449a98c26fd218858f23d651d071fc533d09e9249839a87a3524c9b49e581d4cac209d4a64a194174a053d43915f)
(k 8 13 0x122fec603a0afe254338c5a038e8561a2e4781fb02cc8921a0681a822e158162b09cc6961a02d8cf4318d69da42440ff6917df3110c0981e3a06efa0853ef2beacf58c14cac53074111e821a2ebe3603ff42b49085d38a98a62e04c1fe71122965a43926483a6927e8e24b0522d257e074b415a5b88ba182e0d988e2331a59a3a5eaa50a0e0a0b89111b485d0c2198d1f20bbe5f9242e59a441b05c42960b99659216fde98862185058f0f2fc0d8b8e8e21b6307a30c2ea58c25e9856c22098455986cdc417861b17df01907fe989430c242b6117718f0d1240f632184d32a09230232838d33095861ab071d2fc345c1d0790c2b038345f7c1985722c625afd0c2b03834634591a914b53178f5f4f))))
(br 142
(br 144
(br 90
(k 8 13 0x9f592da3c711ba3cbb38e08a8fa0c9c7027f91762fb0feb28f9a90647f1fd3f63f9fe43fa3e83c79925b06417dd48fb02d602fb6fc8ce7109ae2df93fcb3f459056cfd63f87f4b64fb8f9f0bace159fdc41164dd8a8293a4ca7c147f23c0fdd7c2923822a861749b070500ee22a0285415592a42fb36839a83c93fc1507e8d5941a838c888783e208823e26159f5742b0d64fce3bea68fe0781fa35112e87a111f5744d941586dc704c1facae20edb50a6a0fa3ee589f58d6b36d67190d)
(br 83
(k 7 11 0x690f1a80ebe1f01c066937098ba04c9f62e84c1333a711a13a7374104c1053c2606bb36ce208eb07da6d75222ca44790fe8eda53413208adbd0993ec434d1fcba139b25c4780e5ccc8147905a4076a90d769c7f5c806f221aed0b280e37648d20d6d02ad21e0541a48b4a08811527430b)
(br 153
(k 8 14 0x1a0a97c1d3e868281da700d57e89aec2cd3beb3806912e82a051fb4858030d164413ec6abe9d42333e25c541131c4c11650ce3a321a09c54fdb40644c0c0da09629dc93682606f981a824fdd700e331b2f826017c7ae9e060a328074e0f5046d2407104d207a73f8a701c6c1f220eadd8825d34898a878055f07cba0529c6d1b490301e16810e9024e29ebd04550c1a44c7404e229b07ad0f42334888e8220d102e30f9713670457a2bf66c0748d687a0d45f623071fc5f490788a4475941f8d815078227f4f5e07bc6820884df5431a1f918ce7826768b65d09f1b3891ad0ffc63aca04d5e5d0302c4fdb3e02cfc3243d4f031d2e8287dbb3786ea816098de160887d9434151fc26061b3f6d00cb60519d2e27154399)
(k 9 14 0xf4dfb0147c1f1307c01c3c69ad370f8558a9e9a44dc43d0f83e2682ce2e8f4cb3b4887c5f0bf2e6a32c76ba1a07a5da44d943d038766e07a1ade0367d747c6900c827a26160131f7d0d00d7d1f1c6467c04c54fdb4591a44c3d341b87d74262d866265d02ae209cde087a0261fd417d0263e9733a70972e89a09bb385de32d8270a2fea81a3f6d04f225d431652e2f898f4135d153920d2fbed39ae6b47d0b282aa73049c138bb732204c0cf4098199e689b331ed583d2e8687b4e05d6f033d099ba08583e5d045f5422e9b8ba089769c0eab56c1e9b8443c26e2198137108d38110f2e92e5d1337416710417c4426664fb07a7fd03c9dc40079a26663d04df69c1ed387ae342ca198f43d1d558992c868fc9c0fc1a067aa700eb78340cf4dd042c3306606045c46a82fa159bcbb42336f1a0d4be3a5d8985dad0cc740781c1a2a277101e3a0689a0b382234aec237a34836b407f61e27eea87eda3a00cfa1a5f13650fc3f11069aa079f8da1ace369a8c82f8291e1baa0982609fab282c0d3f6d23cb60509d1e0d15439904e1aed097fc797c149d1f43ed4a749fa8f050dd508226248fa26ca124cc033d0b0fa3a2c958c80d133f6d2c40ad49393a0273f91f8eea562df90347e3b4eac51f20f90740caa4775c3d098a9529d496d0fb71b))))
(br 96
(k 9 16 0xe904be314faf308cbfa1a09f046fc908829619a951407504bfa1bbe02c7f91d28f419d0d4f0368f875c594650235a8bb9378373b4b671b411ac8e81a5f912c068eacd4858da34f880fb12d5a5db9175059c19c452c3f88b4b88d242ba4698120a585a689f670812fc93f520f942858226712c2eec02cd2969117c8819f52d4b8938aad81e5d1bfb40f07d25c4494f11a3a370f9985a5d33ec19969749f6199a4974e1986c973e9727d4bccbc83c88b483ccb06aca292dc416fb467d204562be1e4887c4f8b25aea09228b244af451743b171a08bc94e45aea5cdb383e2952d0409228ba979a0897452968480fe824f2d31601fee9670457d2fb45f4f022fa0b222fa1e445a5143d115a4242ccb8b63d0a88a5b8a6869a703cba825283ef107d99cbf9a1589ad27502496fa0fa44363a83f32f2488ea79698b17d2d1f60da2c97be12e949919733e20fb1e496ce295fd7f37b4493397d3c298e8fa0ea4cb91e1e8eb482da75097c7ccccb3ea5c3d559f46c139f52f32f20a924411e8f867559eb4a45145b3f9249107e9225a1226a444d69054932e96e2ca1344eb604882965f91a469790de1ef4a092e2a27991762c07f437b3414b03ab674a089c7fe03574d22bd052cbf20ff0da364cbc89aab20a5c2802b3a5d63321d5f0b03)
(k 9 15 0x12ce2416712d3435b6d1e0aca3a7157a628821983f49ae6bbd0f2d804db75e144fce3820aece9346b650cc4b4687c9f62e9b8cad8684b710c89a16339223a350b2e2356fde989a488e81c07e93d489a2454ae24f0a0e8640eb2871a92ae1466dc9a1a2a421586a32cf4097c2e967db027e6a8dc4170825020d15064162df6d7ccc690bf234abf4696fc83e4750e9a7546ab78ceba1a3eaf89828e1150ca0b1315826ba1744c5d19c4ce19fc8262fefab28ba339e361746417020bb939e35c0a78132716427130cb9e1a3667a949904fd43526a5c27c22b027eda6a82607249a4bb9207c5607eb882609b58260983f5c5945d03d7a8d93898ba71826da5f9d342b3869da7f07c8a920e898297b504b42cc3efa974113670ac924f0992215a452e3d029a04d22c9d707c0ff68fafe560fae7cf1f52c4e5e9456bf84c13e1132265a0acabe4da1466ae84d9403827b6bfae0f8661a47aca272e3f95d28ad34d64cc32af8415d1f13053f5309625e6a373c099988dcf794580ed350a5eb91e3cf5f54245287fd381af384e13d508d8ba2682da496649b75d0a259a6844c54cb368a536eb9c3a61a826843ebcb3c7d70a597fc50a594dac6c67eb9253c342729a0452c0b585fb048276e19f573c6c678d8320c81f5c191bdbf7a63286684cc2713053f01379d558a044b1ce1d08b88929e2589f5d78b165058b140a597fc35e5d4cd545a04748b11eb8d0a601d4fbc6f9a12ebdc48b1aa0a969e32865ef7d19465114b13cb5f0f03)))
(br 148
(br 103
(k 9 15 0x749e109aa2141278680ef087888ce148e80f07f8116707da08d80eac8682d1d11a101e3f3b16607989d8e867930f9a6b307442c21bb39d8684e0d1fcfc670f1119422109ffebfb0222e2fb01ab6031660d41291b0b71388dc9be84188e9361a2fd9c44dc8cac0f05cc407f206f2fe6886f914a4c3c1bcd988ed3f2043cb711843a29b311d41037a937867a9230846308ab34e2dbd11bc87846273f110703cfe0adfc59c683e130504c3c7e826a041b72909c26f206085b4ce5607d049e328d8b2bba1230ecdc35741086321310dc37791d98c93030f0c44d9be43d3cd41b914591dd6c08c62ecf8280361b389c0f633118c631fd8075a36c621e01aebc80f811890c680bc301b650f2ebc8310f2e9b81e5d214101e5d19d6c841b964245d3c341a80e5a421086807791680779351e46e17670f114b00e6212cca9a38918ce118388bc94a529a8564b0d089b90208a082231070620efe27a04af41039b9083c9fc0827711744c1412ef30233c346cfc2b4d47c4e01fb45903b88e8ac4197316d0da821a83881af0346c07f4dfe03d698b884c3c0c05096bb9a0d8f27e108354fdb698f68ce08abc374b819a831d70bbf0960611136301a41670821a6a2fc27b632874ba1a11acc239ef20443c350507c461a421ac745fd868031ba0964dfe03d69894867058091d08b88222608cdf29e1e02696d60e80fb37e681c4bf1712049a68a29681e160a278a41fe5adc42101852c2ce00c2496161a15834031d3092ee22c9bfc2cf093f444b0389607cd06e9f875a6225e040a02c680a67c08483a97453f173d)
(br 91
(br 117
(k 9 14 0x11a794586a1ac986a0e24c0e6a36368413737ca795302408186e40b58da9e2e1180f6e0bf792138b290f04b716b0c6962e2905238b1813378db73c82616dc58c4d098ba5cf84b9319e2c259b8387837ab174ec0f5bf6c7ae0f5226b93e6ac1d03ad89a2e1ab1d48b70a420a3386b37ca7a04174bf302053683c0c5b8288d02db92e7cdac64686c1b1ba6424372e83e2c118488263031841e5d3b4b1700c461ce0f93b04dbc3b195e4138d1d9903b8d371197ebff1c46e1b9da7f4a708cef9c271186c76dc031b8463be78b290d0521a02533026303b4d29c766e118270d378db718246f2533e1192f1a408489b162e1fc37a515d4953024c8bf5d9bdb88f968a682909f8521c426c1271af7e6fb5c4893ecbf207565f9c471274b86e2682158a43f7321588cb69e07a06264583c8c13370ce814b4d0d43)
(br 137
(k 9 14 0xd70314879369fca42e90c340f344323fc975b86e47f9893fc06b1ea86e1ba3ec62a68dcba7fcd79ed00a6e0b29a3779c513446363f837f58508cfe3fbc9481df832948cb2e2f8dd0e656e2601a0fb291e4468fec96276614829b705d2eb40d434d0343f8e83ca44b1721af8bab309adc671ffd460e3ca59bd38564300c0fe9384e3409b28ac4f917c5f430fe8d856670189f90757d8ced18efca6dc4085c520a430a4fc813a80ac629353b49e3a425f93c07db7a44018dcc66ffafe4cf6e0a46c6e2d232cc1b1bcc89a671d2b3105c4213a18b31bb19a8861a9772194340147f22e09dbd0e64068140d43034b096de03cd43a1fd03a3f9b3310c65604c146206a18181e0500c4f0f31219b863078281e5f819883a1b98b4a1a86dfbd72e46a1b8684b3521057320d43043724b06e1a4b67f81a1ba5a7fd8c2b1189e6e2f5201e4313031ac3a0e86b189e4b175f0d60dcd0dd8e35ed96e316d0b80fb0631a6f03b1a1bea07da016dc6207c8c37c0814de641fdb8c40a2b350dc235ff93fa1b7e00c031bdfd18344ca504070695aa7208f27f0d52c1c8407ee641a06a0a184318cb80e9621886188b4d41adfbd7156c531850d63a0d5f0300f8a0eb785612d345a7f12c4f16a4be2e0692e4ff8fe09a1a5de46d06e820fb2c8fdbc432b990d40f17ed520a5f1acce1b6e0e84e0ff25021fb9903c0ad6028acd4847f0f50bb7a081e9c3637312971)
(k 9 14 0x2308f450c3c8383180e6cc48113a1a5843272f4437100e6cc645fc00d2c147e09b034b4898b6831630fc9b31a90621883fa6f90ff46fc18dfb194908548d8c5b44b0735ce206018c1a9373884d8c15b681ca43c2d988118adb4159b839be43d3c188962f90301e030ba6f9b634b4d0fcadfcd41a8d876820ba78c226ba9aa373b06e3fb92cc18aeecee504174f232b16e1e1845d3c18bcbf839b64f03c86120a4141309cad0e6427934142791a1908232bfdac23350d41fb0062bed05eeee4176f4100cbb2b7f0462e9e63223a1496e09412fd3c8d05c5fd4fc503e0fd278531a36103461e209384e120188c8d2088cdedc08d04dc6336db8524f0f8b5d08c40f3b69742fc9758c611c44d1ba0b784eba2e5686fd98eb94a6719d8c1883e45ea43c4f4084786026e20379135bc033741434b0d)))
(br 85
(br 163
(k 9 14 0x6784b790380e1325d788f670441c6c3c673165c976903479698f1a5050c4f03ad21a00f999273f0ff22158562709c88e8561304c134107c8683a09a6b4a1ad813810962631c4f3c6c7ac686cf27e258343504f93035e284be6a17fc346c3c1304e5c1d0be2648ac8363a7a508f4f24b12fb4139969e102b6d12c1fbaa1a860606c347f2c828691b0d2eff3f6d011c9050b6d27e420446c3d8c09b48095c91896cd5c9dd98693b118933b4b6701c4604c452c2b44e85a5bc052fec068e89d2e558d23a9713cf01a068ea5c4c0c325035ed6578253c6b0d0f09a26599c213590ecba19e8b90210e485f40fa9037e3f87a69130fdcc8052fc68078e9a636dc3d10a639105216b024ea4df2421e07af8fcd40746f1dfaad9182266bf96e1b133d0742604e35bc793b690d29)
(br 151
(k 6 12 0x8c2e7f17c26488212fd4976132efa46c07294129d3c3cd403e4c465608e5c1c0f3fc88e84f0f3f84c131588d743429436bb27a08792e4ba701c96fe1311)
(br 157
(k 9 16 0x340dcf674080d1b29013670dc70f4d22f903e1a4881c748c0786916d21d2b01d0f1a44d9c33828fcb444174b922fe0f0749691135f02356bd0d32e2ce5dbf657eba85f0d0349c2d97078e89e1f90e8c7c2acf47448d58ed7c0f111367d83a2e8ba1dedcd03e97cfbf0d726ab03ec4c2907e8496465eb5c7f293183a1fa12b027e23341307ddeb38e90f3504cb444230ada42201e23c3e207c3a460f89c3a56d604c345d099f8116ff8116fff4a5c3cd61f61fcbb9aed07c0f2ecbdf8978d0fb1d6626068746f1f2307a3b671a92f32212b09c26098692e133f19c9e24da44c3c441fe4ff0ec130d0ada45b078d226220a42937c88a061e6a4b85f223158232b0d0ea130369009d487b39e4441f63f98c965a0b90cb77f04445350f09af93ec07734750ef6869970fdf84c0c29558263e4b03af8172cc1ad2071d0f89607b48988d380f0d62a449901e7a2248b4f880f8103c1a520ac261a244ac06d20fd12d321d0a5a7c5ac211f83c865a0b90cd50f5f4d)
(k 9 17 0x3ebb1a50cbe1183e0fd2f8682b2fc99262249dd8780459feea1f3d34cb8d234e397c4bb4888997e4b817ccbb7ed5aea5187a97bf1f102d21e9a71c2226cfb07511230469709819e8264984f3d222b04c45a4cd0987abe0988e282e4317435bf977b734751d43d6f7e13a10ea1fbf6301d7e5f01169bd930de22937512f7e3e18a273a819e89c3ec072f83d1fc8ba692f847a407b4dec98d234e688d973d48ba8861ea5efc7c691a58e5f089e8983fc9fe3f8f222245d448ba958f222d24fb034271110c5207ec2fe6b5f68537e00d578a267a488ea3f9ee28225d00cad3b91bd24443f116bcb4a68ba1fc220ef218a262caea683e0a4744d7c170fe52048b8e8261e21113d25c2296358756b16e880d09c9a87da3c92efc75130304d6e05084fc131a8688b4d382b1741fad6264ad0c48bfaf88148c982e9e08dd8780456cbbdabb6710cb49cc72457c0f1113003f5ac35b41134b381a1e8fe49ffad887223a076443c7f07cf4915f0889b3ec48bf81f2313cff223a1192c931dae86829231e442962204eb63b116927d806b1da40c135f0523a4b03426d2234e3482721b4f8902291a41fa25f8b58423f0789e865a4c8561a1483c44131d5f4db9))))
(br 79
(br 151
(k 6 9 0x9e1e7f05c52c21645f6104a5848c319893cfe18dbc0500d0d4e0789b388a58174f0b2426aba174840617de476c61d06a1e174f91)
(k 9 16 0xf86fb7111fc219fd64f5742cc08fe219eae8be3ca189c452c3c899d4ad219e8761d9ffc751dd18f2972e258964e2113d0d740d085d41d8690d9c3d3c8e8fe2d0f2b6b7672711690bafe488e8961a16e235184dbc7c25a3fc30b3ea8623a5608c563b227a03edcb70748dbc0795a7943670849d2c44311d84c3d259584e25a1ae8270f06bd121051842e0e8ac3c0f689098c884b0789686ce1d0b407d83c86ce4e22d37205d3c11cb80fb7110221383eedc46de0f86121d1cbac8291d2ac59188eb68b21d272b3d11ece3fb189c811ecb83b1702e1a4327e821f09dc798c31f08349c452c0a744f64403c143bad15a0f0587c8638f6606ac81a22a18987a5906f6727c8ed2cac0fe964b34b02f5661230b356613d970844e0c6420f311d01427312b91047f3aa4ec34866308c7a3c9d8e80512d0f84339d869388b4b88520c58c2e3a158684b2303cc40798c882d1714867f51487abec36d23a8dc18c88e817079586f585d6d25e041a0c644743f05b61171491856620afbd66760a5d645a4910ac341b78922a76b1224f9712a4c6028c45cb5a51f203a561bd66ff06b0314a3e42d2ff581fae9082b6d174859f66a098ac31911d13e210508cfc36819887e0198b3ec3f18a3e5a7442597f84174f0ac740e99cac3425cba1fd0ef0847cada78312b0d694303c0b9689e670f6f17c5b4336cc60157c86ce06138494e6197ef4ed2c7504b34218beebc10cffa1fd19f16940eb79181db32dc434b673b691141))
(br 73
(br 151
(k 7 11 0x46158b891075d82303d7c1cc41883cb84c3117c3d3cd49318836312331c6291b0c88e80ed04934b312b12c9ebb0a62c4b270414b03135d0d10c1e0d918279b87838b21b98cbe1e9606e1f2e1ba5d385f0f1311)
(br 157
(k 8 11 0x7eba4209948311f10b3ec07838ba3e97c910d6e09f6ea559d8d8c23b10ea44f0f31043b33b11c88e80a4c43c3b2be7ac1b474c50cac0f83c6692cdc4f2486ba1a038e2078d8c41487c881a5f01acff630f5eb5f29131d0b4613542ebf46318bef529131f03a0ea3e74486184740e518f9322fc89b3ec0ed9aff65cf433c9767d21fb5d741d4b9b4c6262182e0ea1ad9d221d196812d0c9f716ba0ea5cda63132fc80abb4b92e1681a263ac64987445259b8b80f970756d0ea413018a7037501d3a879886c8cb708e2cdca5a4b70791d71270be2e1e4750e8c09c145c1b9c40c2e865a2cc1c259a90c931b9c58c4b17a903b350724c05279ba5af88bc91aa9ca43c06948f20697258631483c343f97691311)
(k 9 14 0x61ae92c9e4884c4f098f9e81f158363a7a09a588863371bf4119bd58378bbd690343a0dc75a4370687f241d0ac34376907a3a15b4f5b255f22e87b2269ad09e1a03eafd0fe9e8561e9bb4a183607f4f4459bb48d22d90cdd2c44169e84408ada2da434c593c349bdd878911d0f98896468eda44d9f60ff11a1193e44741ba583fb2358d7434370dd2c4404eb622f2244748c0ef58272604e34565d2bcc622ffd07527466ed24fb3145f08db81aba08a58373d07716ba1f83c2907868b637431169a712e1147f21e2200e0622964b83a971304c0e04c9c456c09cbc0b4801c449f37a334a42977f8861716f9d566f690a64474291840eb23e460e83403dd8263ad26e096561a1e41c935681ef296222b41c373c836463a56972231d11693b10a1e4315218b58d43c1c2c86e260aaf0367e3098b68be0c616b4b7110f0459ab907d5fa558d3c32e86062dc111b1b9a8071fcade9c07611a485ab1a4744ca45384c1127234363a071fc92f0203cefbb90765c4b1337173d71)))
(k 8 12 0x17d2c1f5d4881c159486242158623e1f8c4859f7a24883eba2583e49423aa4ee4751dd981e712f87f650d58363129611841e68d19fc1c7407043996f146de13351f13c5aa30d44f0f2b28c1c74f450908c4bb09d980709acc75c41d122bffc904c137525e88b3e143030613b1d3a958deb32ccac0e5d3769097761e9384c45f887ae21589e03692d430fe560704d726f693f086074b5f11))))))
(br 151
(br 103
(k 8 12 0x2105c8f9018785fd229ac24a7f29615974bf63ce78d8565d050374b01878ca5d31efc8405964cc091095826ba2e9e1a048d403085ac74088d5e435c7848119f210504f1d13c4424038880ddf9a81e780e03a3c44843c04c0d04221db3de4171240a359f45c172487f5b3c2411b287d30879fcac935d210d2901e9e378060e7f0a405034f35046b27d00c0a1ad34ce1e5603c069e0e3a118069609a1e96b23f98463e90ed9c032eca5f4ac34c45d8881e0b1681a410a444cd9408a646c23092b074fe0ccf3c2149a888382b2c84676130d5d3f)
(br 91
(k 7 13 0x122031f821052055607034f18c0600c149252149f852039fbf80602924a53cd4031686c0a4c645ac23159a803a45acbe245ac84a4311a932431893f40c1581ddb9a7e8218803912901cfdfc01ac8c76107052620f01c8a78e8de1fd8268b22c23593133104c661986869e1941b52b3a1823eb18f9dbc0d2c0be44e06528ecdc3b0a62c034b235d0d)
(br 85
(k 8 13 0xbf14c5c53030249608908780a5d014111758c6f845d1301b0f1122d7445ae89b384b0f409a8963398f7e4214e351615a5818122e83f4e209b38ba78680b86a09220bace1a823787d91797f0308d7e068b82e0519e2c96069e8603c8b53632182243082110f630441a06a28b8d886298ba7892971fc92221304466038b886ffe63f8cf91d06e380e138103a1119e9f2c117f04524268202726fe3591035f11606108789afe00c421e5f3517c5603d38f20784a480e158579b22fe3a01836909a8789e355f1108209cb1f64c7d49076fafe11a9c6f53a49fc441d9fcac46ba130d293a40f2b01e135d04c5d8784d7634340f018a40b8cc3c7445ae84c3504099982e2908c108d8a4cd5ffe60a48cf2120b852068d6fc661e1341113f)
(k 9 15 0x678afa5d95831c59117c0146c84fc5f6303cba0617414a4031480e2b3fe905f0f070c65d142646c0f312b11ec3223a820970a2ec970b1a03a769361412b22c96429f8465234d0a0615a9d0a7e3194c694a4591a0ae86827c958ba06019b8620290f27444781c0c07259bd38565d0964ff01e6a0e5d1753fe4f9052424b3701cbb2206813331493e4239101e424b37e98503abe0dc70c4862f86fae4582818bb07488dc5c0317c03e9a735244741195916ba1a829e078e15d8d9180f2908a06e1f20da2a087af85201a986e413cf08526a7e0e0184129c1e9e066e634b1105225c29587e630621e062e9482edf818ba7e5fb0c47fd20c4ac0798c88e81707817318d86252c2492b0d4105f1724d08318b61164378b232580f0521ae8420f00c670e878282b0287988188ba9afc8a7845b087e762c97676fa00dbc4281bea5958863f0a47e6a218fa523f595d7f0c6ce279e641036f114d))))
(br 116
(k 8 13 0x1028f95b2100a065b1705c029e504652099d426311284c6d2b6014ce82089a5945f25cbe7b0245b181a98058f0d5535786e941044f5432998782818a5ed09f9a5130534fc82c78668d17c0b1606074f4d208908222ff878db184d32a98fe109ec095e0ec080fb04e34163c104ce2c0c5f84085753429ad8418b171f47d7fbb0c62141131d00c5304d1442c604d14422e7a0850409f7524231eb8cb434a0e99c160e1954c53058b696b3b44d6f8a776130ca223adc8135d7f27d94a538b2108b53ed0335)
(k 9 16 0x231fe3c233480e221e5b212340b32a59931e23d4c3c5c45114a62e1a5143297e502270885f90bf24ed34a0bfe263e96e94147d1bf4823388845971b9e8b8ca7f1e417f53ea0932036ca3a4b9e5f5c43165c6e8a37bca09e8fa38b39344417e7543280bbfab1e0293b4f08994599d049945b29aa0945e4809b2cc9380997e5a50208a2e7a0f423a66626812ca264effb0d28a0f27a17716708ae23489a689945d28143d1765e15303082b648923d20e88316562e2085c3d3d0c1f4fe3a248144432be8b74d05914531984d94f42c6dd94453287888db181b5314d0c4fd0c6a61e88ae22bd965184c7d4d059c22c3deb8d2b4263ea6cb9e116f232a586d92a61e4f47d114307d3f8f83d13972ccad4c194f422fa86eff14c0ca672ea643110d436208ac136553219eebd2825bf8167a113308f995321898283a1b3f98c0b329984d240c03934ca1965c0e969e22856974b07c1b4525d2d4cf4651e9468a01c5667418b1d22c654b8411068d3c3d2c445d7c6922834909aeb84d1d45091f193ac682a6298d34a42d60326b2fb1853d72f8b9e83ad7388e20beb8c6d69ad23605c3c26a9afa786a6906b2fa98e94e15a0a68173d0b0c84ea7123d63ffd6ede820962e353d0b05c651f6295bcd2138e9328617dfed05c06e327a2e3a0bb485f4104f4a17e15307c1e6ae20dc530be882e863a7f0743e07d040720b8b38db991a858350f0b8c9e8751d488e3856769330331))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch317 : ClosedState 0 238 (0x200000000000000000000000004008004080000000000000000000000001, 0x35d74ca400000000000000000000000000) :=
(br 139
(br 116
(k 8 13 0x578715e74773c8281ae5868be40185d9e6cb30c6cd1fdadd9cf21617d5c573b9284a079a966371d01e6a31984fe12358b868be34456749b81074c636ae46e615c6c07e80fd57251b83e5909425e10f094231f2d0944d942501e4a6e0e82eaebee6660dc3c061e59417015decc63309e43502d99b8e85f1d0d67411d997e043bd997c15fc06ae2f2330f009051d77250703c063c8d5fc2cbc904ee4a08c4b860780cd47707d043b8286c8c2411c08c63705170d046360de74540d8f82cd41b4092abae836cbc0806ae3f90206ee0a8461e570544aee096bcb11a89a250981012ee0a079a1c446f20f1e55c2e9a89c271a8483c352fab818d83b828189501b589a052d01c078fecf2970b1b2312e572d5f633d)
(br 101
(k 9 15 0x543cbe0821e37053853ddc05c543c15ca83cc4230ccdc1e0cd84ac142ab08872301bcbf895640161dfc092f809052110f561095849795f09fe493c9b87a78be4f17c0521875501ebe0143cbe9e1508e1d8c05599b41f0c52c2ff19aca2f8fbc862049253c24a1d3c6b0525370f033505c0f2ccf39623030b335184f28a06622f8c21e318dcc51e6d88c453103772cc1b8186e2e01bbb082a352fbc99a3bb0877b09e4dc3c772f88d0ee6336cce6793127c8be591e48c23e58477abf744771fe988fe44b39817c1fa476673cd07f65979cb4f062be01918060b88c8417c7f60f901bbb08eee62bc3f9030b406eef2fe079cd25878184f19e5a1c4f4391bb928e81e0325442328843c5447c807a20180656aa620d84286de43c0c03ebc6d8d7c4103ebec22f84a9e1501cc882610c4bbcd711d773d)
(br 91
(k 9 16 0x25c562108c0f2b630b81e1eb181a2e36d2f935b7ea4231e92d155d7c27128131ff81f0a55b981e1ff9ccbf61182e3f92b4ca570492736a46c549cd5c141d2c54aae0e83ebcab15d04171d05c0ba08755ea46c2b0745c1f0204cac1d4b055f07ae61aa5833c696667411ea58e882df0b27a4b0f496effa50611b4b179712e553d11b56371d2b3103017fa5908c60e8ba167c1d1655c0c37158780939b180a064286335730f312144a08c6c952b828977c372fd5c09630bb580a0283a930a42928186849630f6542d0f0629625868b8e60c2ce965ff04a05e305c0c8c3eaebe9e129fc7900f34360d8dcac9b1289f21bac8371ae6460f814ae11adc3574232b9fc048d8627a9a952139a06633d097177360404b687a6a3a06234349e2e468f536c6962a04d3c0eb3acc3e07d5d8c8c330c637230d05f4f331fcc63723577315211af818c6e607f4467784b29e8234f00325993d0942a408183e2a91a786aebb8b2631384aee1159c338fdb84a037903b66592b15d6215e56ac8d0140d8c4e0691a035777732318c4e11825550d775d87)
(k 9 14 0x140d17cd58b2650bf0d970e9dc8dcc3b8f8c60be48dcc63590340f2baf80a1d0155ddd94f43d0822e30e685f610fc8e81e06994e79a0c4921a611eb8cb80a3899c6c548dafab82d3100a1518474b4f48102abbba599a01f6ae1feb28ae561dc0c338695cac0794a26aebe964390e20e6b4f2cb23f894668dc871bb7fcd359ab237315a776501e1365b9309c609818031d2b9de6437bb00cef0ace1683c03cd4e84a2677734b459b0973d0301d4b4f170941852dc45d351b096c20dae8a8355d1e92d3c3469b09fc0691958c231b98c6567a620f6744e07aba9e4aee1843407854141501869dcf4699ce3c0a9de940d596109e0a2bbb89a5c98128a8b262777300fb971ddcc2bbbb29e80a1b05c540140cf5dd2d1424578af028a098be129bb985f574b7708c1d06958493185c34ae0782e3a27455f1b0550bb38252b351b12e1a5287d5c09e688c1d732043a968abe1b8670d971585f731b807cd6a5d2c74c438f8734632304b8e07d81325671697dcc0d17c2d05574b77030dc1f2d1886e3992bb81b12b384a03351881325776d0140d8163cac3bab8ee3e315f934f33))))
(br 142
(br 108
(k 9 16 0x2d030aa2d1f05a66e616d4ad85716c5f65a0a00cf42a1e828aa11f197a3d3681ad8667d03d92da5ea170d3c439f8463b5d3e8e653be80b47e93f427e19567ccedc1e818540b0e95e04c70f4b4147d1983d33cd07a7f0199d3ada2c680e85f207020514816b2819c24280d6c06ad89e6a1c3d37670c34f284a5b43c19db4ccd333818fc7c13814da43968180f69c27c6ce42948ca370b5bc5909b6819981e0e0b414527f9e438fa9e408de0a06278fc87c7c32040dc930c9db43301a1d566416e8854070fa816d16818da5742857e3019e99ada2bc8ae850fba20987422de0b9b0161ec7028fe3a0a8f40f2d110702d4505044fe22abad81664b3a781a11293305429671742cec841eb88df0ab888a5b4e268b28a6e78b4c06054f5c407a8f9451ff858ba099e9f4df0f514ce9c5d1e8b2666f521cc97b30b00b15ed1d0dacaae2e85f223c063fd3fc8d371168667d8f0ff207be0841afa1c40cf5af1c3585815710582b4e1e9bada2c08aa2ac78ba7d0667d1fef48f40ce754a9c061ac0c2cbfa2e846d607c0d1e5a1658e06428a85ed846033882c2b9e85afa1688fd0b33a7084dd6c1405a35963a369ac3d150f016da1adb4841e84cbada328383dbb0b0fc90167f9358161a0f4dfabb3e90e38598bec1d0ac68e2b2de0f932b20e164cc733d0b054f09)
(br 144
(k 9 14 0x9a09988204c3e06663b7d0671e41a10fc3f110680e3f3fc8667d07e8369d8684e7ece35c15b3aa8da761a6a1a80692be0443c03e47da30d03c1d1f4347eda6bea0fa265606ea83b7d1fb6aa8da3687a4db8d80569d42a30f06b8db46acf83c3d3694ea10fe3b10060a0b03d7c3692578be1eb880a9e13030be9219c35b4050d43cbede661257ca1214d4921e0e03ccf627f9ef20546b6d35007e18506f0a9fb00e4e02b0a9fb35110f06ae3a91ac161be940e6a11850514ace21784d406df5b4ec3484671257c17ec030d93f40eb389c6b4a490f2144fcb28fa7a2edf47a6a1ada4b8ac0a368840a13879a91a1b88ecc5f6703de41b8671a0629cccf3b6413d1d1c6da49138f29729473350fab07fa09c68ce5d23410d0b0b21f5ac74bfda175646b1d2e5360d5dff421e5f0fc92e1a9580fe8ef781e0b3bc76e40f0188d9c352f8565f126e4a78d032ac8df4ccec1d074ec330503524818361a81fae586ae324d79360d4923666761e248ac490f5f074b)
(k 9 16 0xcc7a13838a75909cb8fe0d899589b1d9aae8fa0d414331e882ba160fa6a0a763f0768f20ae87e8f20998050457dbc76fb6e3ea2c686a09d7d249907c82d27af8be40bffcffb5aa3d73c2d991047333671d07f024f97014410b204fd75e440aa45d0b0d0b4921683a1656975f4b05967450ca3509a90fb2e07e426ba1641fa2e92e2655670acba6b9e24824352b2ed48d876a30ad6c55cb9742c9703f2ba6b021652c0b1a9983d03f5c45d0b1a84a7879af02aa709938ba6a361a86b32790ac9715ac87415a31fcba6a13027eda0601b27a53f204711044c6c55c60827daf0fb329f1a0146613db1ebc827844157d2c029f80abe5b6212d92265e6141470a78991b0293eb725b7e7d41f2033a52a4562a3f1bf56d3504e7e02c6c540f44c6627039f816a9016ba1f9951a782851c0816362ada3e8fbe6b70ec0e961f83d388d8ab69a848cf79048353b0d00afb0e5b96e1147c8b725b7e40736c7a228f907cafa48781603a144d09088796c408d56c661a428769fb02c0f900fb70a120d4ec34544502c14075b00a0e3e9daac3909ce2087f496439f4973607a2a8a12168ca4513c8ace1a1e48152a59685a135b92ec41b455f331561d8705f3d1986756ce00c34be82738750e5fa91b034be9e0ba6fd4b12f243d1156eb227a58e82858132cd6dc41608d74541725a0696be06afefb0e7622855450e6aaf35e1546a565f228e62d01855e4711682a19819a84c08f2330d76c2d1566a120652b5c1a89d5826a541551b3f57)))
(br 148
(br 137
(br 116
(k 8 10 0x1a823a10164617da08b8b617c8cabe2f8144b9bffacca571a0348231e1b68276d1bd2a6b32362b8711b0df0db45a0344e9be70db408b196e781b93b68d45b32f21a82d5b571b45f0896b18c36d15cb5dc4112e9a11af8166e0fb02307da0df8465f8d17451b74e370741a54938ba993503174354ff904018d8e926a71bc0ab846610b6afb334740ee2016741608e065d045c1b91604b600f6c275b057709)
(k 9 16 0x3195833f482c6565f37f84e98b186a522fbbe881fd2cd684b85f39a62771ddac12d2ee26731990632e1a0dee41bf53515c577712f32571ff8d4b42701fd1d2b9b807e6905c4272e2e3b8593592f328a4c939880f189189c30af8f299228784e4be8ab4c7d4d405147daee3c83cdc09a28c58cb4098293236134260a0eafa28be052b664c45dbc0c0f0dd9cb66d89ca42352ce218a0958c6228bafb08620346c068d98a282b312704746b90285d3455a62da37ab41b2292d943fd4d431014d4b4050146c5c9b9c4266d4503f20fe434c436ee474c6414b17030b02c6a6fc95c7137204138d7d46c0c4b1ac9c0744f5ee39a30e189e822e0988d79c915c232b89a2b59178102b3c8fe45b237102c3c6f4d1d01e211727050dc0bd1ad8b21f4f0e22e1a818d827710422f3a2d80cd64c0d8b80cf561ada28792312c2303ec5d418d38818dc2c34811b96c270b2161a12feba2ad350346a1e060153c272282c345cc4469c49ddb2086fbe1fd022f2119be18461c446f21881d984611859b8c35b11057709009950448414be1148cc316d7984791c4dc25dc1588414175f270237e7717cee17dd78a107d91b9871e910a6e46118e2851c424dc019c42385375ffe483e0e9181f07d8be43c88e141d0147f2e26f5a06c8c1e6646a062317c86abeca1180c5202b8846119fe423eb158d888781fd748a3bb0e9648c1abbc0d2a1703a5aefa20747f2228748c2f914eb67137ad3107))
(br 125
(k 9 15 0xb02e1e77090c4be26de4761e2e9083b376306c6e5d194bb2e0626c5d4fe8595e3107290c431210243d3cd43b819363c86c8c2c2fe68175fed3b9d82e0b42e9ff0fe92e776118e6c1e4c2068a122da8c0061fd2d31ed05c5b05cb4c4973bcce6e1e1f908412ee76308be370f2dc2dd14d988381e310c41f9b302961b313662ce462e48cdc175f0b4102c9b1dcbe1b97faebc1731074f1d12e2e02e0646161a8866c37204b62da282c8c2400f343b46c330cc36d079a81e2e8b7d2ee12194ac66819185b56e997c8f2961173b00fd974d846c3036466a170b0ac1b450768c4ec315a65f5619a856079fe4ba42018bb420bf9be66317f24ba280fd403e161173b8d25c524b871118c45c2c0c3510cd8770300e940bb09748c2425c5d841da30586eb900d86dcc90866d9c7910b29da08350b8586e2ec982c1759094f0d0eeb2087843c79130482610bb8ee120d474ee068a1dcbd790905f79a0433aee3c86c799b0faf070433a1596dc410d3842b61a0b8757c3510812210bd380e2fca59c42338bf08b43c389e4245b078b60f7121773b11)
(br 105
(k 7 10 0x4d8f2123cbf936092d842797f02c130f03e160a5b9fa09a8212b09cd6019a86b261208c2404918dedc2c350483cb28196e132b8d00c56fe760ee4786350b8c32310277238d1dd0424fc343f00b230d024fc6c049fc095e108682b6d1685cfe74058796e7e6a09976630b0557)
(br 101
(k 8 12 0x1360dcbe6a5b075dde456bc85c5b3502e623a4626d0e6a4d83a3587310065f1d1c473030a57cd5e5fc210dc3c06109481e03084a57fe014624202c6c31a367d84393a219e06232f87b286757eaf447360d824d326c12c25d87f23b790f30cbe5b88c140330877a92d1dc2f44239b311d410ac3bd3086dc5b9b8ed9c3bec3c2107dbb792a77254ee0a211388ff558792a0521c844e1a8f517d9093256acd38b421870fbd07f7e7708734c90da6ebc2d114861dcde40db388a10df84236de43aec4e0f7907e775b05cb40d8b405e10ed05bc3e6423f5dc27faecd412048bac8422d43854814d6fcefc20dd9f4c794f732311)
(k 9 16 0x4f3b87e2117c1f6ae048ae6e1f8de3f0911592ac7e1dc3477b30315d342b9aaf8ee3f116502e12168c2267e058116f5b9fbf822a137284c2572f4443f0489cd87e1fb2809e6dfcd8ab1b0480fe934dfe9b311d0bff09e685ba33f86ffd3b319409e6cdb382e4dcb885843413698161369d98b78d10b0ab83f2bf47f2b7113b2b0fc3fb30be8a210be1615e5cfc7f603c46dc07cd92e7fa6ce03d048d698e81e10d288b786f058e8120b590881d113b791c417048181f0f0e80bb30d4100f353c8842d3c77136b20287a28b67e10674794f0b571dcb20b8ec7eb61080a6f05d52053be10f11cd15c1107eaf86ce01822523a5e8b746378785cdbd9842ce0eb785a08d87e088fc1d3b74dc82202566ac76f23685a0b9d8e976e9116fa10aece6f15c171d0429fb03d3ddc2c468882e35573f870bedfed3b8034500927df397c2c0ba28cd61093f06aaff2ad143bb2859427f1a1a0e9573603cd42e169e1dc2c168489d5b84b5a34fd5c3b8481e7703012eede46a1c772d3f11730650d5b0358403d04d467116f074ae0256e311d2bd981d0513cc5642c17c6b527ffafec26cc47432ad9527ffafec3504ae0359cde22760445c2fb2b817878d15c821110e6b7e43c6db8ae13b696e6a364a8c20ea54145c3557093f2b23)))))
(br 107
(k 9 16 0xcd1b6737856a706e1b450f378387e3703d0e13bb81b07d8d4fd64109dd140dab9fb28a9248821e591da1c20dd86507df59760f671fde58360ee271257f8414e59a87d781b3f015dd6416f0c3de8fe0efc2350faf04235cd8773077903a7e0ffa6e401f6991b3f2bcaad53ba2b390e1708fd410314b78293b0144cb38d824fcac590bb650d8fec562287e291bd367104030d806824fcd0cf77a6de0e10f7e8a211546c1dc0d0e8a0b61c841356e6462f87e63438becb1a01a1c4fc8be43a7e59634147334ce6aa3994803052fb78267309feaa6f991b04c931dc9fdefb90ee46136f1dc777fca7c3735734501d961303cde07bb2745f548e73b5e16a1c14dc8d1dd641b0f32d243b80e3f3b8ff6bcb403b3784931a97e361d95e416c782e47c8786a1a0981b13ce81fb6b9a8794926e924cac07790740ede0d515ce1c051386e2bb296bb909993a5f126be09bb82f878be6313930ec5733e977b280f09bbe4caee404ca4340795e064f3704ca57c9d2bc0c9e29776702e40d9cdd7c9d01e5993038280ddc090361e139303c92760729794b)
(br 102
(k 8 12 0x1e451b0ab6704636668b0e3e8231b90a58264b4e82c7d0752d14b5dc40824ac4d0c655cf04958d8ce3345114d4fcc70aa92171b0ac6e3e93401a7e51e57260e85a7815b28dccc5d65c78563a1cc5a66c70e268dc5a3e86e96d616526ca7306f1e1681a5e880326c982d3ddc14338fc76461f8558d2646cccb12c436aa1f969263fcf0165b32f2e6081335516c687e16cc8d9582609a282b8f3b7d00cca019d82aa780d9c2c1d1d8674f0b37006161302c0db389aa813eb46a4c670b4f334b5f)
(br 92
(k 9 16 0x158782581f3bedaaa871dc7705a79524587050fc36819886d0849612034f12cfa623ea4c4985676fa4990a58fa62526a2e8733f17096165200c5c6201a5cf82e11959f4095d950c496c331c2ee3ca84bb82b582a9fca887e32a824e32a97f5dc4b29c55093502496352544b77059329c238d048aa2e81a585a792e33918663b87fa4605917e7359c3fd23ab7300b4f0191a5806052b310cf8e49083d6123107404925b63c0985a086d672abba59264f4e896d61752d04d41dd2e4c41175dc2c14a61417f4147d0aaee06873100c67850fa624b6b1f43b4b4d0763585a59b949382583f59465259f71c14be8520243dc52d342eaf4529229df45c0c0309d540f0cf2aab860792cba820491407b2974edf48c12ca584ba0786a266613c3c630fa9f9cf291f43f2049c53a67a311f2a0b2603cc40601d676d49be949d81e049481409353f2b1b0ec2a8a6552c1709fa3aca0662f2ee60a5542e1f45cec1b3f2b5f)
(k 9 15 0xc4311b031370dcac1c771dc2c7198839189d05cc816626631c13260b4b051e46624818795d4d03f095d04cccadfc32c760e1324b1827ed243c0c630198836090dc37450f019f81e01a48495f7933c24038286f94981c3c840512446370f2fa580907312921c9f953824620c6157c1bd39080e1ba7e4049b97e9c921e17e1e0a01c3d7c0f3103d2c92061980ba74b084622ea5a097a332588c4bab08c62820e0c51fe27f83127fa5be94a78be3f4398c7d175bc0f2ebc818a741024039dd3be94bf8063580701f448414a45925514066201ca41f524620f2abe036092b6d0143614a64247345953f553517c287b6acee46118ac171472e0619f1c8c56b20d40c561aafb9998118acc4335f730beca76fa03fb727d0662d313be38ee059491852560b5dc490594afa585612684612b3e8fb964618c2e567d3b0a46e57eb2c460e124dc6223446160729053460487bba5a0811abf4e66018a462fae63e8be47ea7f47d17f34c24f90701c657d3b7f00e0a18837354b0300f4b254c431853512c0701f24718f8501dac14be52168b20484ff4a98838292abe2e23dc6a32d0122c988392c144b5f774f1d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch334 : ClosedState 0 238 (0x200000000000000000000000004008004000000000000000000000000001, 0x35d74ca480000000000000000000000000) :=
(br 100
(br 139
(br 101
(k 9 13 0x4f9bd1bc582f262a88621c5f2ee5a4d8ef27c9b8863e2ece4885bce4b6522c059303e0a49cdb2bf85a1f08fb1050aa198aee21c5ace21d23163b8fb2a99281b8195854b395a98fe126153c37b710ef243c88c291b707cc55417f90e413fa2b1ca8f27f0abcd8524a786e209e424a79bdf80a4918492827f9305aca3e060286c9e7f630f352ec310b06c0b05bd1c323265881e253ffb3ce92c43f2c553bd18f8ee2a9886717722164f9bd2ec1b05c8ba8fe05916464c55254c10f3fe8aa8a2a806f25a3f3209e960149f37a3bdd87d9c3f8fb2a980a1242f915ca8d83e03edf907c87818920f13c158cd4f425abfc6fd184b7330abec1fa1851f61893f4ffa3b9286083f5e41897fe0fd737f0ee5a490490fef54eeaff57d81f9fe84937ff34a31f25abfcffa7a1278e35530b4dc866580afec64392a22d196bb8fe16984614f01f2fea60616b034f3717e921c49658eeff66125deb3cb0d4cf490f79125961a9243cf59401f67463bbf91a1c17310b1d)
(br 116
(k 7 9 0xae631fd9635611bc859620a96cb89b9707e1c5c8b858230f9683e2666099eb2843250366acf0aab82a1705467168bcb82e18c5d5c2c8c0bff1a261284a5767328f998ae0acb8c64305a5ff8d133d73)
(br 91
(k 8 12 0x914b83c870180aaa8601a1db691770ef4663e081f9507ddc95254a307eedddfb5540f4a8ee3b9fff9c613143e07465a2793e0f6327d2e0f0315440f6ac40d0ca307c23734894625ed5577993d086c7c10c403a32d15627bb8980f7a896cc8c2d249eb2824d58dc0c03169258c2312618d9d58fe45cac490790c25d84231ff9da4f31b300666410c53d9c5d2c74970e72ec606d5427aaa5ca8977303f922862063a309ce5d2c5c3415086db1b6107c0c034584a4385a36063e22c8c1b278f9994e1dc7c0cf5942304f946918f6acb706854231706e468705630f5d400732aa2d0577732340980e94cc8b23184067a5626eac9b410b42e3a568dc1ed288eacc9328d55bd288d9d045288d9ca53d1d030b139b397fc12a5fe13f44a5ff67234f4b57)
(k 9 15 0xc25633ac4aa134b1242b05d95fc4903ecd42b33934e12740a4ea7bf96235876557910ac2ba52bc7c78abc88488bab882c232a492226362b9542a95bf8e615ceee607cbc8f4815c6dff205c340557df6109b38263f8fb2818922b3a4175725cd644313a6445f20ad8c1a48abcea79981d0d43a46e6388a6ee7a01a3e4696e3ee63bb29e82d1d4b13025650348dcc2bd2b34e2773d02b9a713ba5cb86a3d39c972e1ebb8173ba98cb023d48793651b57910ca0759c8dcc4b1309409b28ca1e33cb9a84e8db2abc8cd8ae0b4744b5e0b8771d1348c08ca1691ae61f1303fce12b984a972e19e6c4b22063987c7307e465c0785d9c9c131683e2e3a36668a2952aae0a51f48b084d7eae360ad234a062455c54098ef327a07ec479590ef19105571dcfe4885f257a990eee4a1940d2a01bb9ef6aa9221e932aeaa4888f530ad22aeaa03050a83d9513bb82b48ab82b48ab828ae2b86c140c730ebb8ffc1ea46548b7707b2a3f8f5dd542b54854ee07da5a258ac2b74935fc4794c1494136f8ee9e07c414895828e6ee067a11fd31610ece56919557b1020a3cb744378b2452d3c19dcccc13dcccc4f4b9702d1b01a98fe25d1a7958e8337311fd21b969fcac4122ce6ce19fbc27a5d68dc3c478d8dcb48f7f91571743))))
(br 142
(br 91
(k 7 12 0xf4e09a081f1de9c0f83a0d18923b96dcdb85a4945027152910a43297710f8621b6c52ee087034a10c0c8d4594bbf6aa840d28150cb41550f0c0a41c3c21f0d9d0c16c66412c54a4ee0f40686019144eee5a1e5dd2474290d36c8655001a0d2f696986c93a817fd3f0c4ba567b157)
(br 85
(k 8 13 0xd557cf1144eee0980e0fc4d1f33ae291f4af07a26527e265fc918743a510c432777ed21cae25c6f1f0314d28a601e6407290f05b10cc0e5484e6467cc83f1305030d529cc82a195c2777186ae771ff89903132064588f0fecca1d2866432bbbf680e3f25c3e05030cc3caf625a03a1ca53f1ae9622f5f3c3b1f9be940c07e75c0d8a83e43c1d8981507c87948453300cec873f573505fbf5244ec816f0382208a3e403e48df520f91bc4da583948783301de47429117749)
(br 79
(k 7 13 0x14d022b89c6c0c0ffa2296770b44908bea44911b14c368a2487fa12445228245791f536970921e22914b036f05a2200cb5bc117307c019688be8777307feb17d45057412b15c41117d8b03cfe07cb8525529c37ebfd888a5a183fe807df162311400d047c5716fa22816cd9bc5c880a4da5d22a605664921e01a18919b294b3b00cfe0da2c4c0d95918450d968e62b133d3f)
(br 73
(k 9 17 0x1dcb4a5b13a42655588766f229ac2857351502a3b45e0a1c1f0fe522360fc7de4964e4c8664bb11a8aa0fc1486ed2d12ec5ff21dcb4a5b100c36529dd0cffa8a098966e91850ae6a2acfb086b12707845331d8ae7e262183c332586e7925cfe43325bfe4551dcffa8a619dc9cb4331d857333f1387d82943078961992dff21dcffa8a3b939681b93914cc760f466ae7e260ff27f8874304c132b3f2c5563f1fd80601eb856bc09aa84e13f69681b45355327d9761f8cc743e9e714518b6dc2289ab998f8ea3d18a863b7d2588d38a309948138101c27daaa264e9a70500cee3a3b8ffc3ba19bc3a022de3b8ef4d389fb4b401ca71f43052b83e1311b10fc2d2781b2d2461d4c13fc1f21e063781ca4331fab9ab8808a1d88a629350433d0f286fa3e3b8fa4b43110dcbb1f07a725cae30cdc4457350f066aa2b954fc25f1a7896cf1547a9bb886e675e0d54c5314cafaf5e43a507d0243770efb60a065a0363767d87b4e5397ec0d8dc0cee4e0da299802c6969dcec2d52a5c4bd8954acfc4d044b898910fe9d8267e2087397914305a06570b5621cc2291af8d4345013530314d5c0a488cc0e9e488fa911307d8fa911f4223a3ea444e362c09be877c53a81ba1e28887e3ae34cc4dcccb0b41f5e1bc383bc9625383c2682150b4350f0997ec2d1a90d1429274b9b)
(k 9 17 0x4b110ec1c111272c773b17f8564b37e83f91bf47c3d03a45d41a879723ba78564b032d3713a1d87f3236561991677224b13154573a4144f7714c45f4d29dfb4b4a522c560b620964e3a198ec4d245315429350ae3a0fd7cf0a7daee01c06f28b490293506a07af9e04e2d620f9ad283b8b77e90a85514827323648bc922350ea3403798b259391a4b15c6c868acfb07f836d30363e8b04ccc8b0f9fdc8773b34cf27f1f0701d2c2d25c29111d01fceb85376664b806567626fa0f88b5d999167627224fb0f4110363ab7137d045218e888863b974b12c761f0ea3ef20523b961f3d07a707c260adf5221bccede34488195cb14345026fa1963a7a0e91791bd2dc4333e8273373488489984c0cae58a1a283b199f4ac0e098265f91bc88ae9d2782fda0854175c911a84457ad32d2e6e488983ec09dcccc14b149df42fc85f9c1918d8b0ae3709b98bb2901d7f990a43ebc1b87c3838873791791f422088af23162184c57139f645cc111d4b9b)))))
(br 138
(k 8 13 0x610388d2ff93e9d40b5a280303f093cc49712e8206963081c8d205ad144f0399e2c5481e8a1e81f093cc46710d344323ec291e87e49e1602ee435859e97216815ac0e06c3f32e82061fc2c030399b2e8276963a02c0b3b4b01696af904b1bcf450a54e4b83b2b4d611947a015052e134628fb07e4752c2c0c8b3f0d22c06a090c0e10dc4051350d04ed2c4425c230b329e903228a05886e60687c433b119589e43918b57)
(br 82
(k 8 17 0x75bc0c913b0ee847e1495c27dbc0c950701cfd9f7a200676962225862730703caf2225a440e8a03d8c7f07949381e5fb195f0c3997e5020725c278e31896524f83360795c568440dbc764a95cfc071f89f03038fc03038fc3fa2ba2b3ed5a0398e1c0701e069622e20a41c7e13e06de4a83852952b9fb3ec2d15cfc0f0de1e76960ec3c1c450400ecf4b18d48628a1e53862a70f0301e134108b1807818fd041311291147eae0630a450f03d8caf8614a1f212c0c3c4ba7152c629610fc4f066d9c15e45e4911221e6207936520eabc0adb0c43c0d2dbc4da0a2d2203a1e060894a59d852952b9fa6803c28de060fdbf87626039147e22b18a654671d4ec33e5e4de0e1c57f521b031e4dea91bd2e3884fc46d8c0380f9f32521e4d902763f5765)
(k 9 14 0x234f4235e03a2b188a329d8563d1fe42d5c071e48a161142e643d07ac6f24b1d01c443d48abbb81311062c6219bc0c74a31389622579b12c1050c0c5200c469e8c0e9c2867a0d0fd5d84044f4fc4d9c7f1dd840d0312cae113b022e6158462c1170a5a1a68c6070fe529625837d63c9763f29d10264107ee650cf4234a48c7a4b0d16e7e0340c339fce8d8e62b43570b344071101c22579b215520354e139b036701c294b1841fd2640c29d13d13e061a4a80d5c2f1f0408fb1fc8dc3f2130309bea0b02c0c1f07014fd8c10d059c1f65234af453c85bb81e02cdfe656321cc8450293286061e9c43f1363255dc0b038a913d79dc8b4ca18195e26c08c58fb40f6343d7963031a2819e81fb67915e43581a5bbe38e876a650c0c3d03b183d431e4960eee22489564f0b122761e9fb187e1e6e35f32ed028bfb0ffe6d1814303572d)))))
(br 139
(br 94
(br 91
(k 8 13 0x3185c6d0bb884c0f870f4232454a2479c26e69ad2ee14ed26e1e812ef69251dcfc1a4dc11b492bb8a81a258704a0f871a5dc773faf9d05c4f8b85d0d3486921a90f1518c1e213f8112e121eb185c2107c380617078690325c5c348185c3eac018e83a2e0b8789868427e362940c15d2a1c155ae950e158ab18d63517434a92a41f34a1586aba2a06da37db41d03034fe2a2e0741d6ba54384d9ad485c54842697434c73d77311230e213c815b3cc8561325a09fc74529dc0c2cd285534567a0d83609aa694991cc5aaaee0602756049fee640dcff732ee2ad21223c9fd661d544590b234a528e35e09150301322428a9221d87772543)
(br 85
(k 8 14 0x439de442ac6c3400c9ad35e098ba03cf1ad2d4ddc0a9dcf423dfdde464c24098da4c133880276d4db4941fe426a60503773307a250f03e1c1c104745c4b0e8e24892b4bb84a085fc5c545d126ff220ebbc382e338b43d7fd82e7fb530b43d348daa9c61ddb55448b8848ee5a4a054ee4a3ff04ad31619c941b1687109f182507caab6826940904cb41413168da122a104745e640d0c098246c43cb9a58c07c866090525d8c3c11b19091e0541234968ff732169281a18460d04cf40b40c4b1626b989a251369773f)
(br 79
(k 8 11 0xeee61dc947b22068c4730de45dda44b4889691459b04c3626496a6ee1a554770da98a7e201854d4c44b1e87b23260a8d26204e4409b981373916977450912c5d92dfc2d3d73164972e128dc2e06e06875312d6554ac1315803777305ae64b250544a19af20fb13591845a7aba2e8bdcb731146c2a0481b31530ee5aaa294ef9659250369430ab59085cc59973d0438518c3fa7a1d59c7b2e2191fe1fe8b226118be477ab73693f)
(k 9 19 0x1b498736945114158e8b8aa0e976940db883a5a0a1703431b40a36a043d48b8812261e1232736076301303fd0352d63f9a4142ea34d2121a2e012e22d1fee6409251fc5d0c547111aac5601f1c1f2e83a5d07cd2814690d8d25a2e061a474860766d8c691a4ff634868b8a98819b9c9922298924625734517416a98d2912573437725c973d25da40f3082534acbc8f41c93118ee4ae67e40b7c3d48b88a9091300f52c6358b82603b18d22e0a159142e298b10f522e20de44cc29b48d2536d22d544d3f26086c712507cd29221b244cc15b88aa532d13050b81812168ff732049285c550c451aeac567683503e69469171b46917df0fc80faff4f522e20e9a4cc0c07486067a2b4860617691531075255d26c5d12a1c881bbc8f3224a0781486fe0f0e0140f90cc0dcc5d06f17224880ae6a64a10d741cc06a6123e7a168374533d4c4c963a00cdcba1297fa219e8eb4bb801bc928f4251dc4dcc0b2f2864a129e8380be40c134b81c95e4099281cf5a4fc3fa07cf4779115a0bac6ac752ed2488ac4b0d4772591459b25ce60db488a0d0ac1d6903310344a11474e6d20744d2239b481bb9989b0ba06aa6201402bc8192c38380b45cac823a2280c2a7a21d4c971594cdc0716575768b1640e919757e8915dad0e928ba1b0a8312cd398a489b968eeba06d2864381692b4a192e1e8380e92a1b49be44588cead21dc6e13697306ed20e2f93f67))))
(br 116
(k 9 12 0x755d1a4d9d475b31dc7d0457314f2ee4a204ee4a3b8ef1a3bbf8944d319dd5c8dcc2303647ce06c061e3bb34463a822b85a0977251dcb312c081db31dc9415fc1c4380d0cee06c840390bf82a0f03351cc5ff07fe951f0546a056040577090545c8c340dd6f3a2a06dd437073530c0d1a8a92abae88646836431d2308607bf3b8afb00e1e04de50c6c0c5d164e71a462f928c21151cd5a755d0341502cc80a428603594060e91bbd98420fd83431b9ab84301d194615599710b66735d4d14a050f05a0686218862a019346d5c151ac06120196bb929e8137904243bf04ddcf4350d90c2195f74628d0c6c770517c818ee19c2f92c9e80517cab5ce340d90cdf23a460ce462f714f65c09109de0ae29fc3f62c86a182d730a863731b0550d5c08d8ceee6ba9a2940a1e438e63d034329421a6b381d5c219688612ee4a2755cbd51838955715fbee48b2c88c2639c8c1d9c31ab802b591839ddcc4ac591a2e40c8dcc23075d3769)
(br 140
(k 9 15 0x6e9e7f124ce7504dde7f7725034b23ad98951f22c951fef15c9e6292e6b39de1d19d544215495dee41513c948603790fec2076cc358bb92b10d7224868b221ae41b56ce0341406c62b95455250aed71aea09434168289e9b255777732304a0f1b188364b988146106de40a0790a42629e00de4946701e05952a86a054f6113c07f792bcabf38e61ac1405550ad66422bbbb085535118540525797f070ea0a30d9c0575430e655031d42aa3fc8e15dc1292a9e8ff0dcac12ba8217f0705136156307884c4d45b9b87503155dc944e82a25c36d00aea7736aa8da15614068ff35230d136c62344b361281ba86b4f028c41d5d740560a0efe0d92a2105084c418806c7729e318f2429083bf9a8454305a5543ef1ddfc03351e564964461b39dc5545128099283c6c2543244460dbcf38d1051280a0aa197e4250ad48373146f16460a89857232a3b80a12bbab84a86e7720d615c5231b86d581e06aa9228621886e621c8d58915d09423bf2aa1b38863a6889e6e39a448c4911fa137325778506cb9250940992f180539ab80a8756ce098e89e2d630494f1cd0c944d2a8b415dc0c0183c6c250be45608d9cba6e08cf35611c29ffc0953c361e12bb83f79c12ce93c93057f0769)
(br 108
(k 9 15 0x63691a7448531902039881425c40d348057f091a42288534140d34c28fe034c281e905091a47a5b8a4881c1ea7fcd2349cc7a1207452e41a070aa817f068482b191873ab83812ba0ae42c61748cb42d09693701c42e291a6c24bbcaed22b846d3a33a16af451e2af78c26c8f15560445244245f914f3609244070f0983fea491850b457090fe12aff0f4d34ee60a4a218c42bafecaa491a6bc73810f4c469854508631739fd141d10da68cb41cc8da4310becd106937155440bf8465d0d0906955a33f96828694931da2a51146973918108a5a228b71c7323f424141ea465c1f48b9a1928184611974340748b49023f9083a11a45a68cb4691a6158601848d634c29083107349340903a72e43884e183d096b6303406c68e646d26e0a1cccc21218f41369912140f1fd8653d2681ae6920240d7734730ce34731fa71251a198f9b92a780312a64f41e806bb46250d00f3a04ae60702068950da401da4dc45250612e41b3b8a4601da4dc5725c706903677148c4588c230769372648a4adb860187a18838e806ae0140c4d02b98460ed25a01c46253d01c74075701d1a19cba6e460388c4a0f26c8b49097a1a48c4b8a349b88a3131c250f0fd83f49100cf412a1b497a373ff8436907ef38e60477ee67a02ae84d23690d0915)
(br 148
(k 9 17 0x122447eac23074f01c2791b05b4123a88aa39708cca0f321952f5675039a9e823ab33a04095d06f920ed2259740e0d4f42fdaa4e612361a4da1302063f92e0712e6a067ac6244ba1b83b48b82517f495a51b01d3d5c11c880375319e8560bb25a41edb846e6630bca87a6931adc84349fc979212cd878389b01e141203319a806d2ba00c127a0397407691a53f61a47ffe73f83fcbf217fc9f2a7880c6e34964469ae6ae0a254f434a64961e0b87429da6a5b44b0f0300cd22292d640f1cc0c69172381035230f1a4962e9f2e1021279231b8093c918dc3cc63180981231b8b80a119b63691b9c081ae8693d2e8b25d025a654050b825cd5c344b2e84b2e86c680efe07434a328c34242ed69a9e8fe0484bad353d388791a4dbf8561a819eb18ba0480cf4279fc1c369aae97e4093186d3503735707fb0d1755c2fc9cd3c9b03bf8b988464b205fc1166c8c9f9278716d7f0d2041b4081ada09195665921ab215d4f44895fb5611a464d6d08c9a8a2ac129a2ba32ff815a41855f20c6753db41ece8d29d6dc10f46960e28dc2460a6c129a2bbf5701ba30d074ea4a2b835020ff73204e14e61b461cc55efc2868e6ae1e87acf46db822d0ba1a06e35a425d9aa4e67a07b8b9aa71d57494240c4b1ccba4b0d0ad5c4b0695c91ab12c753c1d7f1743)
(br 152
(k 8 13 0x21484ae05e541bcaa1484ae05e544b2137d8bfc090248437026fd5c3f92c258c7378aa4259bb0847362092c245e7cc34283f84b1cf988979f1a57f922e46da31cf25249462125ac68958b83121524740b989582ebb3e05eac82258e8aa0ea4c2812492543046b905d2e7c0926c9fa27f458dac258492ab82818694a85e8c2f77caf864a30cd4c44d1752c48806bb92c634b393261a595c623a03e6a1db328c966e18a44ac1c143c388c64636251540bd18d8259a67dc4a92315c6d0a0a25df0dc09104d43cbf570146a388dc258c711533e0905176b0491d1a4bb3e24ab8285911a4c28968525030d)
(k 9 14 0x952afc2e128937e15dd55445170d0eaaa0f0eaaa4512869bec348f6fc25cd84a0f48d141a821b6643d4508c35d5542587d22822fbe2b80a354115cf48519dcc340d0d56d1d50c35540d4258cf4df60331ddb571327a57228a5430d550ea1a03fd045f7c1aafedb60d69484212fedb600a0ffa93987b181a2687abb59885d73174924a5584c125665c263ff126148d339d5cc0be487fe853997ec972288ca3d505cae49ab04aae2752361767c130d36e37a931c26e6398d8955c14855881d8577f81a55075045a2e258963634aa8f317f46c3524a3168ab0a171a42ff25b4345a209d46d251424c283d52968ff732122d28275552e447c83a56961b16ab828736d648f2229e807fa5d492e453d78d621d53f2ab0b4a0cec4143d3bed221e92d349119cb99a75734925431346d2a8d845ae8681a8a06d5aa79721574d42d5715c5d15a36ae6a0f9c70b46d0e8d8360f9075351b1684b2d1546c12cd46c1f20ffa90aa0d104d5b616944115cb45c156a5ad0a0e84b12c1ff52afa22b8d8560b8d43c375733053103)))))))
(br 91
(k 9 15 0xfc55054fe04af548aa490301f21a92554341b90ac135153f2905d1b0b2125584c6c0c372aedd1603f52e9b11a0f9739b81fd8f7040fca48ea59486b68fe9f2d8541640eb7230e420122a0a99c6d020601f226cc8d782da1ac37826a0f4ac15c29a908c135108a948790e0f4d27fda0feb30f8607f59872c4fd5438e1515160ed88d2a909030b3928b1541e9612c76c4912129a512ca5452c420a59094962452c4b4690ffc4cbcb69c468a7ecda6612062ade5622ec1fa61dc9fcb2aa21644861d6c9934499af2adb704c10a54fd7e0d484fdd2abe1484c3296bc24a9579151634a64450d20fde751b684819a26d1fc994fdabcafc12129154307ad22cc6849693142d2481c6a28d201d18068af213722b24231c1fd3ff83a590468ad20fd5183d090da122a1a0482159df6884207a8ff55b684b588f910a28ffc6d1c5342ab9925167c1e80c03338d1de8af2ceb608c24093586f098515438155934e883d1b59ea4e64c91442798508c733fd8ffbe3288cff1a035b5e4cc37099230a06b98d29907aca1a8fd0367c256e741eb68f22ca4486143fc69e4cc5dce9146fb2edbc597f0908b0a459178c9922aa8b439db78cb61206244b67922a2db4c3090b352422a2757421910e8464588645661d0c1da684d551f1378e5531ede3463cc925e491639343a1e9366591592118e9d792a8663d46db866698b03cba3d21a70863f8b1089171236f41d7907e84dc69e6646d21011f1ccc68e399792a486171c21055e469a91a50d37049b22d245d21372977)
(br 85
(br 82
(k 5 9 0x1b411a78509fb85212494878296d0a43c34a5018a4290f3f)
(br 154
(k 6 8 0x3c0c528140c9101c3a1812198294a01806120a867e16c2467d8183f8a0fb78128b1a4850c2ace9d23d0442fbd1050128b69433f77)
(br 73
(k 9 15 0x17a750f84c0784e36e4795e8071a825e9d479b9074ea838a0a9052cbd3a87c261540cea1fc50843f0f84d546c01c68843fc50ba523aa7e4731483ec5b1d53f20983ee146c9772098031d0fc4ea4750eab60f1d09c283a1f290ac7a754fc87e1f06c4c1f6830fb0aa468d0f20f7a01eb5d411bb8f8763f130d291098741486b69d9c62461d543307e4850c07daddc6b12a9fdc98a4b04e740704ccc76ff90aa364bdf0ee3e0ec7e36260fb4127d95234b983bc7290cca914bcf386607d30521f3f1100c41792590e39c78ee1083f422533a01828da21159fc80a8180eafd75096d2111d1dc7c00c6c975273137fc84bed3f6abad12c663d1d1e5d41513851743d0fc3f9910bc8387a3b6900c21ad7514c6f771f0ee663b1dcfc4c1f61d87e7a01bab5d3859431faf41fac8b23b691541fccbc81e420f5a438663bb70d87a6908bc886423a368f2ee3e084ec3d3f13711220380f32f24890d68778b10898072122c431a4b6b0fc8629719b)
(k 9 17 0x122692459f234f4876ef3f93fc11c28a49162a1c9197da7ec7947f93ed1a50a1c36050ba913b27f823431f92248a18be4850da1c1c9f77a079f4ba166641e7d0734d383f24422ee2440f8c0aa1e1b68eee301f90314d0ceeda120d222970312ebb09431e40f2484bbb7ec7d03a4448e8b4d6ba82b48b781a76398bab2085cd16d2861bc76d27e9a0a43cee3e3b87d77331d84d0319b780f3b9981b048183ceed27e26119fc3fbd1ddd4771f0fc4c7d118eb8a025a6845091a357a3bba8123e1387d812348d8bb431fb27f8ea3b038ee7e4fb0776f091d8fd343b0ec7ed24b0ee127f5ebed3876349fdcb58153b04cfc7f3a84c1f889d41fbb8f87e264fb411a469e90dff69bd16c3f777521c7e04bb8f87e260683b051fb4a3417c81ef421d0d6c5b43bbba83f771f2ec36871327d81e5d2dd16d210d6ceeea2983c8b771f01509771dcfc4e9c47bb842bb45ab4a66c1f63b8ee7e315dc87071d8ee7e1fdc93ec771d8218714838ee7f4e345dc2b299b6b9d04387196867eaa21d0d6c0d9f8130d5305412490f1e4aa3f84a18187e198de12b61a5650ddc5bc68d302f1925e443211a41edbc69e437f90d38066ba103f60356d546ca4024540c379981ca4108a4ec210f83828226f0a4ec343307dbddc290daaa363ccc9041b093f132f20aa58f24b55244d24202b0af26f07644250c1fa12c457a08822afd9b1a6b4a35689877094c8098fb71f9d71))))
(br 79
(k 9 15 0x731ddac5afa6907cba2dc7df4d2de1bdf42a1acdeba0140c628fadbebb848fa2e879a4ab3492c3ce29a4960ff045162e9a4841f6ce1cc44215d3496a18ee0dba9fd2e149641b67110452c6f693b044771dd15163a8f46da4fc2d122ee691a5ac5a0fd07d2250a286c3b94c7c772287f416898ff5e5bc2eb98ba223980febf88b49162102b0a96ce2fe487af03f277032d4316e3e0a6dc44961187c4b3388b480337913b0365604426367a1dd140983ee2c219e8db49fdc8de5307fa3791be812435d0422e9bd7fe0fe1b173437affd863fd69005091dbbc89c645884112ea152d0ca7078ee267607a2c367ece048ec0f099f9a80fa440ddc0290da4fcb5040fa4664169e8d83e87f66448cca0bc8690883f22b60dc911f34adbc81e3e83f46d146f01e062a06eb722ee121e9d64b2b0961f907a4b1fca85665c33be92c0feb488a182923176560d88be8131b0859c0314b7b4810828a4de4496760480f228d80643093d1541e450867a12d27ee22a9223ea449107dc585302b790de40c09338ce0a1147e5ba2165750ddc4883ec43791dc913b19d0c841d80a1ff41fe86ce354b299b)
(br 73
(br 151
(k 7 11 0x9137246b4263bc58862450ebc60bb8ac225221923a248d7a2922488e8ee27171a48a1c3b3790ca4244cf9d32cd68ee260fb24457eb2d64571a420aa1c771a80e973b97426aa3b968181ac70894bc82b15655c10dfa158f370430f111d294b)
(br 157
(k 9 16 0x1dc0a7878c8a2116f0433c58d0541f10c0f8a370302606293f7901303e41d1503f560826aa3601e3a149ba1a58ba16de4dc36150cc0e52078558f0b40d6cc1108aa182ba51b4262a7e08474031f0ec7f8224474331fc503e7a6eeecfb00cb136866435ba30116d1a487843c075d0cc97159d8aa773f13046364b0dfaea5183c331d89c6a7e403ca47ebff1d40f09c6a7e4d408ad80711370f8663b0acfc4c1f616c4c031f82365f6066e131100c66018de334fc8d63fe1e40d3f63b522e85503430aa06ee0786e267f0a06c963a1f234966e530fb16cba1dcfc4c0f899bc762583f211430b477133f2fc8063f07e2622198f24b430133d033b9f8ed48589540d0c133f00cb6ef0a0f86c96372907f93fc0750d6cba3b8fc4c169750c2d099d97e4370985f234a44770d92d3fa0d92c6a218fc8a7925a7ec25a18fc660ff27f8ed485281a18fc79770fcd41f9b8ee3f1307dc2812c1fe3a37431f9493ec430ee6e1f07d84c772e8ee3f1307f80e751d80e5d098fff4c5d12fb3701d74444b14a863f110fc331f93fc4c76a412da4223a4692cdc5d1f29a725c1db054f1a1f55622f23a46a5c764b03fcd4bcbec1cdc290fcb47c5b2bcec3c8dc0c03af3f1371)
(k 9 14 0x349bc6f0743f2438bb5a8b9d1beec797743006862d948791d1e47ddccc1dc7ccc1b690dd2cec3307f236793f0a414c69e5dc15847843c330974648d6a1ad891431dae88d3c998ec373f1304c331d948de04c74131f331742676ee06e5a5d03314661bb4bba18f22d0d20634bb899fc3ec34899bc398523eee660f8ba22763a84b6937246b576488e836452588a18f20f3143e5a0dc0c0577133f07f93fc23cba52ee1dc383b91888ac13693f1231a11558fc7f606de4675e0f809b9bb9990a3b8e87cecbb1a5223a86a64fb0fc3d558ef1413330763d1b0130fcd7bcb483b154b0447e218ff141d1e47ccc08aac263679690762a960ff1142a018527ebff0cc4b3b0a4fc1fe6a2e87713fc4cab11a90d2863f732da7048a1c38363ca19faa822c38388a0e9e61c40cf9b4422a86b603a143e07cd2b60b4dd0d14b721ebc1b9e8cd6e34a903fc07f9a826aa1150cb46c03c082a6e06d02373fcf0663f6d2987d1d1ba1cc82a218b56c130f87e443a5457903043221692207ffa63e66b6489229f903a22b686ee668dc1a9086e3fb0f07c6e3c8850c0eb63b8793307c227b1ff0cc331f57e81f03999f40c758d81dbb7969a72971)))
(k 8 13 0x71091a878181e00c148b0dcf4691f0f3303e6e0e52044125648976dfb4e8b5d42a884a455389625a066e0881fa2d1d432446e1f098ea1f0271e15c11b8ba6f244d3160ff04c14998ec7c1f73a2950c523ea441fa0a47e75c4331a6671e1a694d31f628dc0cb5dc1f06c29a10a4266e561b81e3e0e0d46c1d3447dbc130ee263af2d27e438fc3fa1c874893ec0385990794a15af4312242792908b43551cc091082823a248a1bb80790959164b12cdd645dae9c444a67402a187477111230e3f244d1437767da74b41f8188d2b0ac3c8b3f29359b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000004008004000000000000000000000000001, 0x15d5048000000000000000000000000000) :=
(br 118
(br 117
branch0
(br 107
branch18
(br 137
branch27
branch37)))
(br 121
(br 116
branch62
(br 104
branch90
(br 100
branch105
(br 140
branch118
branch125))))
(br 115
(br 117
branch158
(br 102
branch165
branch170))
(br 133
(br 109
branch204
(br 106
branch209
(br 103
branch214
branch221)))
(br 109
(br 148
branch249
branch266)
(br 106
branch287
(br 103
branch317
branch334)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000240020005000000000000000000000000001, 0x11dd048201000000000000000000000000) :=
(br 116
(k 9 14 0x51c19c8a7835104c4f1907223a78347106f75107a4f0f07a1ea28e2b60dba4739c325cad13ef427decb89e452c41474e420ebd54ed00d5c9e72321d60c2618e0c640e9c8ca260743c26334613f1fa21cc64192bef83f35e8a8e006af46418280c84d5e3c5703dd75703a30f41744c3478afde2c60c153d44b40d023190d6d08c8f5a2388e72458e465ccf710646418f604205b675461add191241eac88e04e5dd519702b27ca04347a0e83a922b0f516328e3f92e7aa2262a0e46413558ca728e04d1cc3318c86827c919ccfa064b4e60c10e88420669cc21305b103207050840a3a08c9f21a118a2420d832d4f05a4f970e51c5903fa832ac561dd327968c815cbed561d2d075ef2de10fa67374e4b53d455c1c8387306d3124b84bc0868c9445787f920c5ba2158117c8192e1665d44320c80a892fd859970cb2f98a23f925ca2154347a324f9099d1a3815320c839710306a218497550d05b125583192312e0f193f8ca168c9e889230aaa2fa40cbc1959120c9060ff54918a21e8c8781edea2c65cd1f642388fca212245a730e43c744c11772ca328151c4c3e84d3c057f512b1fc3a0e119cc3b1b34e2d517d830722796d88b24196b98060d0a12daf3d0f02ff03faa327ca04344c64018e54d120a96415190d14d06aa7f05fe0d4f97b5)
(br 136
(br 117
(k 7 11 0xe96c1807fcb474e439110ea1d2d1c81d2d31510c46522c23ee08814e49c4c074b60ca30b474e4169c888750e968e43a874b4c544074e4c4399c83a11f727137ff906062a3a719d065a3a721c888832f968be720ea0cc5442a4e63a1127135fd82d28c5a3a721c8885a39164c544310e4224e266fb)
(br 107
(k 8 11 0x20d2e3880eaba3c69c8728328be8471d0ca5c49a8a35f564f72f65c138c919f427f80b660ca5c4e3a72c23086cb09ce993c0393e40387fcae9f7a5997a394715d4474139f54c712a41dadabb1192d01bf74e0c8b69a8d68838b13e4655698636f406ca2cb62970e43655ffe68e4e3a9201ff5ec5938de970149ed40fe6c48d0ffad41d184ac14e40ff8fa3e95828c8496f064b3270ff81b2705470720a798c9ca65495113)
(k 9 14 0x1ce52e0cac82b391ce5c1ccbd1832b34e08c64a314cbf601da9cb08279709c8e7292329621cf099732623dec415f987f3da1ccc98ea64e3286297f700ce6d43cc3fe58b2a495607fce49d1c4c239c9ca1c85931e1051f4c259d9190e3ca09f96d4d919970e423e2f2801e38db79ca3905130d08c3a1bf5261bf474e4230e584076c7b44e5a321f403315903fe75239bcb423074e4fa92a3065883150a8ac8190661f3620d00b620ace42882f186751c5311d0e4a21ccbd185891c077a01a348c64970ca4262a2b34e29c467d191525f1d30c188ea7fc14e5840141ff628cf78320e0146434b12c4655a4b9468e0cb10c63f63383363de0714cce13e407c7b1a914c77f880b07635a016c44e97a31d2d0056fe91aafc7270560a108a20a620564757ff99626f064420b8e4eb2286c52e1bc14c4470140507e88e4fb0ac394757ff98ca390e51f1c9c7419378060a1a269e1c97239ef0386f970b1c51d39164c40c125447401ac8e4658c5120c15c18e68e7218a88e88e2fd88e4ba8faba9627294473d21cd48c96803168e9260c59506471d391642b22e5f615d59523a5a3201ff2b066ac631d2d0ac3a7208e9c5a62064b41915d5bea8e984739124bf2e2c8cc683a4bd394eb2239dea2142a3a34e0a2cf4eb235d7c0dafcbe586c40cb4ea2b2623080e87e4fa3151672c40ef0d1853bd0c9623b4fb17b567fb392d4f57)))
(br 148
(k 9 16 0x889822d15f204970995434fe4b8267209fb88da8bd0988a88a27f09e321a04d44fe3a026a38b4711032260644d9f2098a2068444e5f60c83226cf937f8721337e9060cb984eb4419c89cb5131d9f106cf90e4320c8444cdfe0443c19730644eb406c680d1b40bf8e8222d46d06115520436ff2fcb8a498315107f9263f8ecb88e72a3d444c08ed83a7f027ee236a09a88fe48304d1c04c3f73209a7a8e2b786223898261bf1f7c120aef4188d89f9ce8dd2381fe725167027b604d64623fd827b73201b7437dc514981fe0c546e4690454e932b0062b311d390568e08a8899ff4132f86f0f0997c4ea23f906213991fc0f110fd88e088c868a21154833ba094fc50505fb9970577211045b9374b4665dc40e96bf8320c8745a4e0e9c4ff2e20d2f5a6e80c743262a23752e11190642246bfa384f01e29725ae2d486283fea497e51fca9cfea2267a1d801c0868f4643f95a88bd458cb98833b0fe76565ec98a2111d0ecda06d78c938760ac4676321a70646a2620c8321a0ac643b4cc1aa8650cb88e2a27a127dd06220f4b483bd7f97d9)
(br 152
(k 8 12 0x1ff27014610993b3822136e83a3fe81e0c610881c052bee8c968363778c140e8d9fc5a1ff03fe916eabaf8271304d9c274bb74095ebfaf80ff9380ace06dfd7ce4671e83a0774d4c2255aff187a29906225fe36f09cbe3a87465338cf88d20e9e832af8621dd2d510140e44dbfa4e09851a70141b27130be4e59c375443c511b15ce407de8e5fd7cb120c32e61199432262b83439830a61e32fbc4ebc19dda303a26512bca9046bd5ffe61bc7aafb74e38511d9127044a243e4b117ff183bbabe5a8e04c245a098511d075bb621444dbc6c33ee96e2809c69c800cc474e4391130c72a27fd1445a47c5050a2613f8b22898898d9523157851ad08f7a731ddd2d3db5)
(br 156
(k 9 16 0x570f5084caa320d27d0c716c41d572d30c2218bdc5ba62b69c5ad20a2b8ae8a04447c184716c40ee9ab968618332822ad7d2b4adee088dd112be996828c8b1110463473692c4b107888e6118d11a1ed2a607fc1b41889a5544bb08b434a9837e8764fbc3d5d7ce409e88552beb87897538784cc41bd5a63c23ea3c621e3904fdc0463df41eab85770c7e887e1863cc826ae62360a2b8ae623795f4c713a9e8ae1bd5c57d1530deae0f78cafa303460af9b96316e829683d2d0ec057fd8a3d11bf4de1d570446957551ba5a7a1e1461eae169ecbafa8826288e5141e87b6c3920caf4e0c8391d570f0e5ee27a217fc1a360a1c95c28899e8ae4095ec42b15c343c3a9e83aae27463a4ab0609ab8e27a8a5a0b44439730f4169ebfec3d55064de1c8eab87afa3906690a2fa2bcbd192eb23e9a469c111a9f90e7dc595f558f0761c8ed560cd3621d8e43b55348f4c106434193063466cbaaab8a2d34e1e1c91eb17d186053dcbfa1b190f610c2145a69d4c1d1fe48a07afc08c25315dc46d24112bc6408a3de83261228a7ad0caa83ad272395031e3d3787a8ea25bb25c865b24708f46130620b4e02b66e4e4310293f23097a4f9188d82de50e4518d87ecaa868763ab9876288ee9c5afa37814c4d955831841fc873a65a329ca0fe5bc6f1d82958ffb469557cc5190f106e2390e526aa8d9711c5af71440a72262217d4c1c8397c1439730aabe1e0e47405513169b5)
(br 160
(br 115
(k 8 12 0x5fe27c8a78f42090c52e1e8beaefa1f4f425641e9a5d4690755fdc5ad085fe3487a9ff27c8d77950abd38783a0e4394ff93e407a2ab8269d24063623275650e4741d1a5d5bc390e444ae551d4f51c690f4df2348ae322b83c749f7ba5a0dfb262b89c620ff15c37c1988ea4f9638cb9d20eadfe3be3aee9681fb2a95d4e6c83add23abe0de80a0e8ca5fd5707fc9d0757c24e5fc37809271d4b8f1052b7f09c56a3a4804da938e8649d16cb9e80a19248a1651653253c7164249c44dd4e823f78ea281d15f88de1df7055713)
(k 9 15 0xae970885ebfcb83a0295ef4457c509684caa044c2271a32088fe3f83c464c0ff8144988f9805a3c7048e856328898a05c70233af709130ff2e03153add3158e80487fc760a23060890647fd92236241942478274c441411308b4731589ab8c809532b8120ffa5f26f90221ff6e906271da51dbb607fd6207fc3bc7488fe130f90fe1ff9d530249d7f12e3a8aaf1ebe720c8d2113f9c87f390c83fcce3280587de38222be4c655dc4c7348ac18831658fdf881e5c399c9c40e320371c650cab8896ec83d5f0afb399682becf4b5ee1e8157ef5fc24c6899730af9256fe722f9cc3d0269c3c61b8968c8fe0c833965a0749cad0e87de87f93418be3a7222559fc2222822f7cf064233adfb3dc110495f3c650c846747fe1c806c7e7bd1fb2e694b41c888641c888663fe0ee4fb98e577988a6f2d022de57f76fd8720e7bd1fb2d0e43237888731ff0b23b93ee3ffd308a055708867945703aae723dc146f97f7313471fca119057b32e111b32e110f4645fe538477fbd17a22194b9691a3d7d3dc3d19238987f1d846f441eccb876fa9ff27c9c61ff6a75e0f44c992a8bfc078993e5b7cc1e367be4e0275e6fe938368ca7f4af653106f044f77c9cd91e98bfed4c08e26de05ff5e18ee982afdf11dca6fd73d2bf661f63e95fb29ff0dc70f43d0f54e1e0444e7aff7a418f5f40c8888e193d1309b5))
(k 9 15 0x4cabfb89809f1a0ce42b89b8d1fc4119c88e0bf545c43489fba284504cc834450491f6c55701326670347d07abfb97f402311419c91fc46945991028aafa38634bdc914711c314e6be74471dfee3a08a34641a0b864e3dcc2a60495c2334ed8280bf4120aaf863481ff552b87262954397bb7d5d169f457c114757c5f2841c64568760c730c47fdd3388c222320e92469137483a1320cae333e033bf06628a0c839c8310c7c77c1d68a0463c60ae631315c0a31f1df04457d334f1b7a88321c8994451ed902a22245864a239026711ced81ff5111194560a226de5795d585f22c08eabe995407febdfd1cb4579141fe670f342e21ebb6ea238e88e325a1c9c41d01c64b4440c88e17c8e544b449862eaa224cbe7d15e68c88ef703d7c755c390e48dee1c8a23a0be4722b38c8ea2325a23a603fcce0c92eae3e88c45c54e27e5263407f48139532a7475e08d9c970c2d32b238cfbb68be2fed9f2189ccbfb079bfc2f87d5832510a2cf9146afbdf4472b1262fa2a9cbab82bf72f8a7ad3c546ea192d831eec20c9688aa84603d7c74833c88cecf73dce4440f4188a92275169d9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch376 : ClosedState 0 238 (0x200000000000000000000000040220004000000000000000000000000001, 0x11dd249249000000000000000000000000) :=
(br 93
(br 116
(k 8 12 0x389ea0c0122e0fdc169260c0790693ce9a092bf720b47a67063bb213d7ce5011c6d4dc46a685b8d710aaa70604f92d80a684653aac180626a556c3879534ca02118b60dc6d426863010b65a638d710d2f4925e88dae0e24ec285d3a224ef49327d0b29425ea862437f49266f6571b5036b2e5a4eac758b1d45a5527d0ecc18983359194895f1d05b534ed0899ab650a111d3d686fed88e9985585a761df991b2b58213280bb37a1d14c6521134f1b2364ce9eb435a983ba76c93e47bce866a75b7a1025b6ad913558351)
(br 136
(br 107
(k 8 12 0x199066e80832018f039338332c040c3fe4f8031e0093c0f6414c1827260273a6c8e64e0c6c81a0d46841bcdb1e030ff8d38f01ec99c09ba2913a30e7d6dbc0f1e3781cdd93031424f3feb64bf13cf8726f0721ff078f1427fd6c832c2631034661374b4e40ccc4fd480c49ac9c21ca9ef85b37d9dc780829064f9b61bcfce81c96a3c0f54dd14d7632130398d2d47833e503d50ec4f9f6f8eb8d1dc7ce9ff414390e60c5dee86761a904b4e5b0ed684c64a483009ba324791e0211b7466740313d90d)
(k 9 16 0x9f270cb63022887fc190b9e1b5139897ca40cc0e7c3b5f09f03319328439330705093e5031f0a6b89d808233b03bad235b0760fd0293b07ed480ae50e4a6b5849313190ec5684c9fea91904633ca1d84cd6de0dce43901184611cb74025a13190266224cec5b3701176391d9684c64ffa498bb191d80b582801edcfa541d0edbd7c136ea4cff907fe2d77d81dc76b19298d0d00ffb64e4af198cb09b25a2edac6d498c89839312fac8a6312ecc2322c80ff9996847db3b09c94474056c97c374b4260a3cab45a13d9190d4f0e43b3fe826064e4ffbba04e3c135596242061ff02693991c94859248b4e4064cf754405f3ba93a113d92e4de13c9994020e4ffab904c7fd0e4277326144bd3b4908c4d96042c9c8266f6505164265791f60fc83f4064ece4ffa098935939ad0d6b0743fd2883907f9b839371aca237e1590744a9bb79682ae86e764ab388b9d9a1931b342de269f06558dd052eca4340d07fc5d9bec14040ff9988d0d0ccd60a008cc3fee2418c77200c3a63e50c8680ffad80a9a308c80a44dc01802c2339948d34029ca6e6b0d01ff1358cdc05c403fe0d009bb8c188f72814836e94868dd0ff89a0a023276245ac832c477923348c0852bea21c60c419bdc8deca0145232028c25246370d07fd050331a1ff331325))
(br 104
(k 8 13 0x78c8833706e008fe7945f38b2a0cec6ec18981a068182669b8998f738998381ab1067620a06949d81e0ff8f5760783fe3d670119250253b5f00ac4251384a021ff00c008d86a0c318086c1d0c81928330ffa78284a0719cbe7652722f8250109f7ac2198e9c80947ae20e9cd6b08020db0836661e320c89ec80293ccc0e3a41802726e0341bb88e497941b92b78711c86a0c03005066e1d25053b004663b0524a3d1b22f94c8041b92eb87117ca643f35ab6068034979776a4dd0ec76b5843b0081a14928f59c3b650f1900a293781832253313b5)
(k 9 19 0x1be675a9c85939090270604ccd45bc07e56a6641cf80f74390cc2fd190707605391bc7aa33741494e5028169db7414e40281e7bba0780f7103daf94dd053b251903f96f022de3d05a7a5fb1b135ca3dc45bc7aa61c85a6e3deb45a320cb54441404010e526118081fba32378e2c22d1110619dd13d9134e537814ec26374ec2981fca76d66eec8c802a69b8dd14daf946406d43916a121c99c18664e8f5b3ba329e1a5a8c227f640f74253b0641c090919fd903d1024253b9d01c7a590727706038ec75ac038ec5fe328223251144bf232864a3ab565a83251ab9f04654516cad41b6d01c77aa6cad4d95ac7e4d95aaff4d95a9b2b58fcbc8dcd95a9b2b58fc8a2b55feb3f4b51b9b2b53656af2370a32fd7885197ebc5e46f1f9d53feeb4b51b9b2b53656af2373656a6cad5e46f1f9d53656a6cad4d95ac7e7559fada066cad4b5036fe812071de98e878a127c0f7435ad5ba72120c838a12d1c894ec1449b74753b3912830968c24bba0d9ba5a418cfba4a76324a8320167c3a07bbb21a527b830ca874a4e41928999ee090d70716488e28bb53729c9aa2de064f40bf53433195312a46999c86617e8c8e838711e8196a38929b803d93923c6f4d5101144333903f9b5014527226814f2b69c8023c8246c17e81dab586839292d46d5a8685fa197956a02d7060d88c371988f330503a66910ccc2b6488d8fe49101ab7c2d60603ada1a9129253b5f))))
(br 90
(br 116
(k 7 11 0x544978a61e8282712a20e87a1d2f0e6d41c47a9853392d066a23cf2c5e32b59e65aa60a0a35a5a2687226a09d8a6a2920b664c62f7dc0d236b0249a3291a789c485696965446b31942e7559bcb4932afb8516335942514f8913b5831ee18d943b4d2f0d006a241144b4f4136b4e47640943ee40da942b53dcb5236b89138301)
(br 136
(k 9 17 0xf943b8d190d005a61d198663100a892869cfaf40437808bc34442f37d3e199284ff779ca29bb0d190bd16018283303f7aec6444728ecbc2f028881a11047bc08836cd34451041fd0dbb00e660c43fa1c97868e8cd48135c47202220721a225e004444d0e87f4ce0ec3411a72f04a023303ff52e22789ee20a435ace466b584088224f9bd0029f8f04a660103374021a320c84d0cb18cd9f20453433184e464dfe03464a211bd022c20737ef0640245064521b76044ddbc008c8320620895145f8c3ae4f1483a5e321b521b8e40ffde806184bc34440ec3be514868c802231a1454c07065073f1e0c9525e1a9e20cdc147367f4c9f288e822513325ad2d1766e0ecdcbca2508ad810280888a22040a02234e0060a021d80501112f61590ca32510145107fc0cebd892a5e28866040b931e588bc144946604650c9ad1e0a06128634d0dc32628bd36f4a3068a1bd34225790646291922c251913444bc3524451452462188339f194f045271d0ca62015100a39cf98c045587fccc64940052b3e1213e8493e53709f2613b7c081d3737828c6298a7261bdc995ac379b92a2c18010049f061ff0cc288fe5bc53020a625018f05113dc22b528429499bf9429118318b3e0c26fb6b62f28eb2329190d13)
(k 9 17 0x5e5ff4518a229e8c8c63d2f250bc3d17d685ac62287a2f2feaff40f16cf80906178cda84a16894bc19f28bed6a417e98390f16f290601b505e16cf80826ba9785fb6bb62d43c0c804f400dea7c3a5e5b5ea6128452d0ec8a4a32169ac250271a6497f4ab6b2de510626116f0e2112d3d01810bc06172d672120443233ad64ce4cc3bce43c07ff7cb41c2f0cc3d198c82230ee9792817b087a66336a1a9e4e93a1d8c8913b512527c9c07b50a219250ec9d6a0449d6a13ad7bc13ad42f0c9453fe0309c320367c9bfcb513d584eb52d5b40613ad4b56d01b3e4270c84e1937f84e3fbab0bd6a17d585eb52d5b42fab37f84a3fb37ef2d6b74e7c3c391d8643b2f076333a0e8392f02fe11903dd05f3e764a1a1063a061ace424088ffa5e00c47dca1391283801cf99494ec14a41d80e9e2881e189c18474765e278ca079c818df04f440c03c7dd0075a0f3b00a1e0e321d81ff3793cdf0f71d5909e38199a89282f0d1d4320c899280ccc24b5a073e507f92878c8413d29c0f192551067251913030131)))
(br 87
(br 116
(k 8 14 0x4d32ec8c502969763289c48a601a25e76429028a679d941142198296856a694cb764f5440d0b5cfb2449b8b22d0353fe06b09c8413b13c20968e7be841785f249411cca87a66a2be1b82499b651fa6103fea117d853ce41c2f9ace4515b374765088276a20be0f9ad1954c5272288e69c1d844d0a8afe5bc52b74617e8466076ca1453fe3d336fea98a1516f17ca433328068fb11f63b28545bc6529a30ca27999c9425899a8d6968335314814335f0a40a0e4cce6bea2284ca7601c66a65f398938c5f1e9995a19a99c8465351d949284ca05284cb6a2e44d6fe8a49f43122e5d44fa1d91383)
(br 136
(br 119
(k 7 13 0x7b8a10d046a10d65034056fe83399c6833e5bb50a98394358c4ace6f72395168a359bc37dc9c364349c648186dc687f4f76f0d053650205514911465288188a4e32bdc346528a781bfde7c3494c423ed4c8b370152a6c9eed94ff8be407e7940356a8c995e314fa183)
(br 98
(k 7 10 0x514aa8e3cb16ce496254eca8c0c488c906328cde84d0eec7246ce49b29a06a3026daf4a219af4a219867b6bd28e4818283914f653441264da6fb27488da6ca980a29b3e76cd902414db7a321a052770619b6c8dbd190f753d977847df68a7b2309bc8c761a13998880a29515f)
(k 9 17 0xcee89c45c1891031981064836f007320e0a0ee44391b91a76148bf74644d178a629b3e76d7a221a0c98ade0ed851a52145bca1308e4a49537e505e1a1997a1bbace1d91ade17a041d4d7c192f8a21947ea9c5f08c64914d03a98a228a3f4516feb78320504e221a52033b73ec119d2206a44657fe105762087e5225e0ec3522328fd0469cdc0a4827722069045f029c889420343f214b39c97814aff411de91a0331f30c42329af0d072a6663382967411b852413b91196117c1a2fe785e068ca980288852374a94c6434055f04e2f0d2fb3ca6cf9db00a0e1b9792206a44dc8d3911a1a913b199f09a321d845e4068c89e5e6f7a01866bea25b520c5448d1286e1fd288c8190de0a9a2f0d1120cbd191d9025f41a88320a4645e1a0bc3466be22b60143418868bd4d11195c8675f01fdd319390440a6bc621a725ec2094640a0d2f80a5fcf0e40d1917a982f0d2fb3c08ec8bd4f6c8301b1a129d8ccf8a1830663406e72321a6eafa7de881028c9e695268bd7d44b6b4366bdba5e48914396c88bdd2f0ee44349c1c946040a0a4ec2562c1fe6eb628866065ea296c186695067ba8a2d43b8b8381044661c8ccca7b8ce7c0c3b4505071444f17fa28d6817be844f0ee0e541128998372f0d5fa30764e1853c2d868c4be6e5e398bc0281942be338969cc5441785fde335f1159)))
(br 104
(k 8 16 0x4c29190e41abe03c66d4149c97ee8390e4bc9906506a6a2361942fd530bc357c03f2a6836a2454c1341a44dc24734ea2d435226e32131fc80d078c9c922a24a0e50df7135084aad3dd6426a2de7b81a532f0723217868192f91250e542164bc357c251c8a2b2208943c276bba063dc0d5a1c8bd5ac2179c2060c8bd843c1c590076a260beb5a1516c8b227879cb7f404bc26119390b9394f29c264aa2508327206c074e135107c82fad68545b230a0cb54f396fed6872314e4940657d6f64a115a2fb2c3c64e40784c94033d5147d803512c83919610983e4284f54407fc65064f396cb7f54cd92d44c5392a8b799814b397c641497c95445c92d68053e6ce70af928068a4e496b465845a984e428af80661b54101b8f00f84b50cd9d84643351250f3b)
(k 9 15 0x309cde1249a7c1e16a8e0c32660e634390ff8382d1bc7916895b3ba5e220b51851f6a6209bde8f514469c9983908a682fda99ca39088d87825751c83d255a9b97ee96a0dc9453b56b0b423f43ed7940a763207237092f09872072c3ba5e2203c120b45e8b5aa7edd6c3ba1c96aa666329e1a0486548928de07d9030ec3220cb41f241da8812248b4ee0c0c24b22763204a76ca17e83b59226fe894910ce95b90de4584642701139272f066d4242449d4432928c9d8f712b64641e96895b25e0e1e0a137830303c131bc1882de121ef4217e818241c650ca3283390e4113796a89d82811d91786ca7e41b2d1917ee8222f06c1b2fdd030725e121c85a168142ddd25193b0d29104792f05214ca8c8722fa10537250888525e1bba284e41c8b518e51e8685fa320347b9a592f2842fd510bc02ec89a1b978685fa227b82d4117ea8b7825278c8e42fa11341ea68885a1b949786ee89eef0e5942fd070303d592856d440bf492a282288d647868186fdc17a7fc1117b084f0f24839c848030720746c249072c26e8ca289ed49681fb1293c3c92dfd0441c9440c949e6cb04a20f93644f9f6084aa2dfd03628819293c1c944949edfd0f039e5c520765ceb4610398d1181d189e450f40cb46c81a48ca1e0cb98513d0f53c9d4c83088255b0f5425a2793a8b799829208ce6e3220ae5940a67c0a321a01464cc16c08146b40822070503355ca051b034228328416f0ca83774a13283949c801546064d2d830b60609fbca36336a669050641d0845a10b46c392995044ef25330065a2fd513b5f))))
(br 84
(k 9 16 0xa8ff0660b1e320cec8370c8be4071fde8071f9cb19783782998fd442f8be5e720289cbea2b29e038760707692199f2913e5506ccc6406c64cd440129cea19194288d808be74c40815b23266a613545657c288662c45f2ca32be1980401517302f70b2834d7cbd954c641cc494509782fa684a0e5e6e131c419b893ce5395c40d7c075d9c4714f05ecb729c4940cc403dd84a6104f2948c8df0998b74de18864cc4d2ac662f81988080a2904dcc38a6979fa89e802208ca8b399100516390029a6e05aaf013f1482524d96d4c4ecbc015a86e9ac5fbe5374bed6a419ec8676a1be59e020660ff250f404251af945f6b5ea612b64026ce49467280b5c08ceab374e60bef6af940fe4041fceeb885e7219ed4d3129a663b52f3b1b04a6e0e4be44d9030bc24669e198063646ccce5094bceed45a96a7a38ec8d809893a4fb7f4060909add3937494eca4643425126360d929787a2f025dd3d191c55a4d18d9dbc04178380182774bc353c0bf414192709c0d09f8c967c0641c1654a42a8087fb0ff54cd1810cc330bf41c4d0671a3bb32b412b2020a2a8cc33924054c199bd444a0e407460417e8943305fa0e29894063c140c4d067ba179d87ec05eb20701bd19a98024bef5649aaa19928d833029c82d335109a8b50ee97a78a13dc5fb3e6e8ad4d0795295f11)
(br 119
(k 7 12 0x4592fb84fa85c401cf8cfdc3433912ab7113f13ee1bb20b4e2f71c40ffbc38e16e84074e01ecfbc486808884ea22867c9f053656a0ded5c429dc497dc34318e21a4a627b8496a5a81bf2dad3b8823ee003e571253101022ce8b1ca02036b534395ac3403eee20061a0171370340a953649e4927c1446862411a245f20be56cc64f16ae2513d3f83)
(br 115
(k 7 10 0x4f2d6e88af82d16c5ae26616b66860c00416a27b414457c1f9e86267074e1ac9ca1738623fa70220a0cf74fe8c1fb887f4eb3072603b91251e89f75808a52d808b73e9505115f4d)
(k 9 14 0x915082416c0d7c042f0f4c7067e0921a5e0b4921a33838b14d22034024a08316076a5089f613c1a01cd094954fc5710a107fad802a12d156469283130644904250c5123f114623f17c88257d9123fa39f5bbb0ad5b1680441490d00cbe89834d2f370624d3ab285f4d5a85b5f259109a4a9b89a2d9b85bd3428214e5a4606ba82d17ea0da8be0d3a8620d3725830dceab5448eb06017cafa685f4d372d0dd8c090b44963a10bf60d0417dc4829a062e247f86a45d43185b3e5aab4c4208b67d3435226e4a5e766ca741b8060c834906f0703121b60712568d9894d02dcfc680e27dce968978394e14a264c4112a24de0c14670ce9fa7f714cb39d931b8b60a69c29a19f31a68677bd68673a38dc4524f8193f129bb2224ffaa7365d244d69686cc4a6a4c180ae909f6cb3e51f62da7eb53402968c7af00c5f619ee87919b88b7ef1a4f92d689a931202209ee253750405b2095b2c26c85a2fbaf1429a37dd4f014b61bb667cd995290b726498929b423b082066f125e1a0bf4020b4b69fe9178684a791d8d9a138c189e3892b64bc6c94a242f901b12036278e7d2a4f8b638cf8092d39d2168ed8406cf80802dd06b39123300800ecf6b843325050cc5b6ac486fbc6d69b28319c0147db3e4005c7cc79808bfc135a50889a7225b342237dd42035ab614a020a37405b21a1ff80150d6c1cf9e64909e01d9ad954d04a1a3380a540a56e260c00a856c41952f375f11)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch394 : ClosedState 0 238 (0x200000000000000000000000040020004000200000000000000000000001, 0x13dd249249000000000000000000000000) :=
(br 116
(br 119
(k 9 16 0x68f4ab44ec86cd89292ad91d0b06e4a4585a8d09585fd342748b8933251c4f5943a9e825a9448e85a388e08e24fe3a03e7452891354c19b282c74954403fc8c1bd948ef6e227837fcf98c968432a881fe23d1244b7b8bd8ca2882174e8871cb28b285bb3128f9074a23fda1067ca3e48e2aa843f26ff0cb1232b65445547ad11cca44d08ebae9825a12244332050db6a128f76a5fba722c4fe90363da0d7631258daad8b51ffa858cb505ab5b12508e247594251684ad33762c1a12aa8ef52e5dcba863255a9ea391281204173e02c3fda10d60ff2302dd74c2d1954e0b755b07fe8f168ea9350ea943623bb3564592fd7b388231532a88897b054caa33fb1c4937b22449d9cb102f7163a815e7225b35646a28f9142292315fef63d27f94e51145d4d93d1fe849b9288e27a65bda3de8612501addb501d81e7511515702168e86f2d27d9421551d92742124aa91630a68697a4584fb276bd3584551dfe0cb54983c734c81ff930507b896cce8136a288791e239ae241519a882ac84d4f0dfb8d08e4fbb1810284cb08fe4b1815334cc67b0548c0533592500a650945f3561345f2e22344a12c49bec8d4f0b56a9fd1137a7927fd088d67206241379e0674ad4e828ce26c088f136b761a3882a2cda8154d3644a07920e3cedd159d1c4160a11eece39b021282d8c0500c8e4a5eb9cbd47d9753d13a66d8e596497e82a2f92305fe36423b5535b1432703ba0be4e23293446dda10d0a223e687b458ea8cadd49a9ad827f91f2ca151bd058319)
(br 89
(k 8 12 0x8a74d470be8e3a2f81a025a8044a8924ee5340aaf84a08d7b121a02f60188fe58d02aabe55dde8be297f47370cc2d3d00c03071fc81a0b434047bf083cf72d253dd580fee34aa1a2a9e8319e8be436decf41c7f2225643a1667444ac8285f20e97c3ff5af286d5de84f11d581eaaef51f94dc5b015d2c64e8143c268680d08c8ef192aa8423dc94e7b23590025f5905a15006ae3447bde50145550a982a2380aca6bf849633dd43a67f1de01d3318c9285344e4b6423508c881ef5f1d51)
(br 84
(k 9 13 0x47288520b51c29519d25046a228a9ec88e2891c1405874b7641c2689a8e7b3d20434169ec330b2e251bd474f11c5a7a0a5088e279683a53de0ed4c4f14d88a61d81651025a32ae48ccc33238a60ce1fa99b12d076ca332305250a23a333dc3b4abd9183a672984a4f2313ef4330cc8c99bd9fd9fec19866464a053055fda04b4f45ef9846169e0ff2043d1ed3cb43d27dea3ec85a5c899531423b99814d0d2f4a1058163ffb9063afa14d3d1441fc88d4c6883be2cb022925b519234b25391c269469c8eb2e57f09e2ff0a75e3f9250ec327b8c75ea63a8653c345901d1e6cabc0ad6a609a8e6e5491c64f4f7578685102995ec28f589b17b20c8b2a2165441237eb474fbd02a85864f46b4eabc0a4bca0954419a8f98a23d0a28fa772bcdfc9f21e95ec613e4cc7f2a631876ea19c27cceb1d793c34b40f752a2b2748a2f6fe1d944ea1cb56b2324a1d53401ff5ea64f190d2301)
(br 79
(br 144
(k 7 11 0x150e8a2891fed6545ade874b56d0613be90ecfe8f3e27e643464ac6256a43060c37b06328ea54f712a253a1a32254544a4189625240d036f43a07b6a8313d7f77a129de2a3ada16430d0c1d88367c897a815376716a2a8961955f)
(br 149
(k 8 10 0x1b23a163f8ce50c492a883a05986547f0e8347fe0681b2a054dc77ac370f6fe253b2049f5951b55f1646cf4bf8924a18493123b3dc654f24ba8680871612c87418477d2f7d3250cec2f7077d2f7d3185ef7a0ed9cdc346472a84646316d3eaa4f98c94ec0e858922785ba82fb0da6ccca3e40ff6fe9de983d8688f89ad190d9557b364e27b17d9dde87b0fd83b255a8069c75d97f83)
(k 9 16 0x69b40d950548e1e83655240f67f1572b6c19d81848ed676468c86840b94b50bedac54ee0c23a4864f4155789f2618ca22b42ffaa0ecfec228877bc071d94684010ec367c41af91244f98fe0292da41828c78edafbc3d41d08fe68a9e845f20ed7c514911fb7f1ea0d7f6002b2fe3d418be5b40120cc23b0d9f1fdd68920f764d947011121ecf7656a322a542bfb4a80cc8514f3ddfe2c238c8ec752846476bfb0ec19ee831d9443b11d45fd1f623a54762481a3d1923d4a27ca80cc8d97f8b002323b831fda983fdc0802925f00e83191d8fea2a60f41d83f60e0440da869021ea0f6c23aca0c5fd5004bf5ab6da2f9364024183419d900fb8764086da80e5a8c9d4a2bf3e08ed9537f068f6753d955500fee256a770611b1e7f7511cec23f6b2fea202421251c61067bc448a8924fb5d8ed1c343db09768e9e3d3703483a10ed0642034947a0f6040c9d2790702aa06123c69d868895f0092847509dc19bfe7c1dc195a1a069088e192888e833b530340d2117c8239dc6a0c754f1d475a73d9f5b012afe57f6a60ee35064082c94dfe069bc1ed0ea9063a9e908be58c039ea0c3a27d5407712a684646fe85f2630347499005435a0085cf94e634f8744f80d683d37f56c3a92a64488e0242ea4f874010067c1d532551d31b2473ffeb43a2a83fb0ea9885248103a2fb0d0470d538fec7513fd3eabaa0391d06a6320ea88449ed848900a38687b3aaac19dde9524f0054c420054c0a03e6847510a2020717dc68530505449015ba5e72943a408842ebc5f0d65f5302a0de903766060c3199a031a1035e5bcdbd473b7f2d)))
(k 9 15 0x7f51050742fb0ba117a7551330ea5b448583a2551490148925065a5751d89d7f12a8a98f57c1d0bd331d7f11d4add16d7acd6e8e863dd0b7505f61add423bae6e5866a13ad28ce63dd510c227cde86670926f5d4bd1d3b83152ea8d0cad52527c99f1d913f073b9614c3ab525143970676107563b2aee59425449571a3ba105f61ea849ecdcb1d9981f92649925a10f4992533d50660ea60a103967abe0293c4ac300a4ac619c4ee8c8890b1b23a688cb124aa21642cad0674eb2e5515f0668f93f855752b43b42160587b27c8f7777a02d4fb2ea1d3b014bde91244a8968f294216894ce9c01474ebda44a4b28651983fc014ceb4d7a602f291343b2a30616e346567ca6419c492bb205bdac8896ca78e8530eb284f47b09725a664a0bfa19f4968caf65aee95a19ea8b6a60b0632463a864757f07f83dd17c321a491ba5fb0bf7ea11eb432c3a73e0eca306068c906419d864a2bfd20c83dd0b4367cf517ec5f1650232c2db7a0f7615f7f016beb5065ecf65423c18b23c555a3ee1ea0deca14f96af8a20a332ca0ff6860e245920f741edc9c3439241cc8a12d3da7da8a11b865a73e3943342651d25b129)))))
(br 104
(br 137
(k 8 13 0x268747b7f1b858dfd078e2d9138e36a2a320a863151a663157f1b858a6e518c34f106a786778b943c5464046ca040121365bfa03ffbe0289c6c2529a5394b51d0f12fd1be586f72be175601fdc0a965069a5c93474075360deefe1613572008160127fc1928536a6e2a4378650b19b2f70fe4a10536a6f72162d6545eb6b389c0b1bb1808bfd33bdcf60e32419ec830cee8aa318a8589b081304f74150b250dc075943715250b5f02f930cc6c24a0a827f8a83aca4a162842a4af707190946e269eeea20d8cdc2c0b01fe1ff4e23f95c9281e0bf7135321341d4cb464040c1b3f9960fe5fc0341837b2ea160aaa70b1504a0f0a8581398c542ee6d44c0780c75055ffe25b903679b5bd711060f2d5e9ce842504ee275b9234ea59130b1933)
(br 130
(k 9 13 0x1907633ca0ccbd011909801ad0043ced9c0c9d81b0f01751d409b6c48ec5f148543b2c57c1b128f91ec26bd1d4021ff0726647c49683fc0584f54169c912271e059d8ff40b036d43686c48d82fd5858166e8c998f7193742c0406ebdba5a3a859daac1802064040f07306be17561061609c040e9a058e9c83a0b038b6bd011920c830b1361032ef23cf29ba62f84c152f8cde9de28664db9d4d05919ef6d04c333e1a0584c04ce74c1355deb6806a3c4e840589ba81691399f830e439ad37f45f30c36ac0697eaef4186846ed0ac8c84616f23b129e2c57c13cf83c2c073a84c153b03cc218454ec67bfe204c33150549c2c19138380b69a68163a0382c64eebc19058f1190f0743433074ec190f15dd0722db4ced340b1dba813fe7e3c2a3a8681b8f0f19012509c1385808f71d008dfd078a42fc1a7899290fe56c6517e84742eac4d24c2509d07ce9a160382ae70b1d2d44d8406c2b063a01694be168e41e36150b331bc757287412b7d38588113a68744089d341996ba8523a4fb24c36daa6833750ba78305aa16f035e493132da274d837b3b7f)
(br 144
(k 8 13 0x9520d6a2634e7c0cbd20c325af71bfa0f0ada82602894646720c76d40f7467e8bfa2d64cb5919f01425a52fad8653917ed417d5a1eca4a3a04b4a5f1d1ca195b1df6a51dab34c1d7f1b85f1ddb094be3f875bfb564ec21062520c4b3f57a64693c0297f6c2fb2d59233e3287928e81858f7391296a2fad4e44f128c8e839060d20c6415168340b83390340b2f9fe0dec1b84f4ed39f19c41c0b0ad8be48858164896cf8d3190f1d253b00cbe099df604ddf65ffe102c309c82c4e643d994641d07fb3e1c87fb2a0a4a9bcad6d5f0d2845f9502e44a1374e46e9c97ff8409a053f1e508ffa4fa040a72060eef456642fc97c360c1434f5abb3c9426e06a474e7c5f06819dd09c3b910b9f1d2589)
(br 158
(k 8 13 0x17c027230bd8030cd7c642fc4bd8730307801ab066257ce564009b8aa16009766e135317c0b01597f1fc1b018531b7f0be3617db40e4ff02a79c80281f68be2f82f083202818b20285afa7c48e91213816dd2d0331e030100c131fe9a219027e2069f133e0076ca6168041b537f08f390155a52243a0e5541c81a785afc185b372240744c680600353a712ea16c04dcb2224dc0175830b00e4485fbd5590313c2d8909ff1e0589fe44d481cf86619e881453010f0a60e895f190270b1533f12b2058174b06260780f2f8be06ca13fc39db35cbf5666910b05f193307374165f891d25)
(br 88
(k 9 14 0xf733ed52913c24484cab04c2c03449c99cc801750e9763d9d86e73124482d891fd8479cc48ff439b59f08fd895d9bf54dd3dcf6590cc4ca868723b02ffab56c4826de0c84f74390a85c18077b07507e22d587bf5206ee839611d816b20d017f0ccc70ed6c0406626368937da3c0ed6e3d133e1a2942c1cc6813ead4899983db09181672762a0cc02160ccb4327629d84e169c69c81928f7ed1e784f709cc895670e8721cc9aec615d9bf5437968263fd09f237b59f0dc3737f87fa1cdacac486809c4d08766656827ba00f0415a10b398324c9a49934167227c2cf61cc48c8661cc48981906f1b7639890d06e16131ec199ec2ce4a10c807c9c9ffe267c899583066721840e3339df02fd0b030e426070bfaa9f0b891d4f23c4e20c9c0b1df11ec2a0e89f7ea44a84e2ff1506ee91e30b2d8c5927017f04c031c9d801c7a68dc334489b78326a8a8899f0ddd0be3a018bec3b15074cc1c4d0731a0388534ec0ed356cdc0772aec44819131eb232024a7fd033990b0cc1c0300dbcb5dd19c0434590683be23d8663b1506c7b15dfa90541bba0e5847605ac83405fc0a8383b150b1840a8999d48d515dd184be16d7c6c269c8ea4d3b18476331e0c8e5633b198a8083282c0b1dd50ca5be5b15f0761989b38660e1db501c723709bea160200f5a9a058ab630159284cb6232064a3f9)
(k 9 14 0x9c0a838ed7c071dda8652f463a96eda9d867153a81cb19db28cf6a021d8be390ed9c5f0ecb5d40554340382c042446c2c0356004362687454e5845d859a6f676fe16a2a320558e06da8c8180f1b01e360e8ab0833b2878185803a1084541c05a4ec2074d058d35501ed4b51d74c6e6fb1846e9fd19013bcce9109c018aa457c1bb1808ff427017d26701551d4c61d65002bedd074341d0fb53b2509c0f0e436076a3ded4f6038ee3c611ecec6dfc0ed944f4a30aa49119efaf9be5a8797c0e6f81dbac20797cec6c6f83c7891d12446d8e328cb8e32394ec590b5f066ce6e81e163a1983da8192d890613827159927bf8e55f3a49b6a5a85306a6bdbf9ca31a35a62dbf8fe5a9a4a196ff261ec5a4a4780ab6c798d6c16fe9b06764489a830ff4c200985ecb5076012d25005ee7d6c03a6ca81ddaa682c7f7b0769b06c66e0fe9b064182dec0a9fc7f836119da926cb1084a0d8d891317c37011347b09b3da8b500a6815012c82ab5990b007dc008580d09cf2ca9a76f6fe0f271ad01134fe3940dd42c750c2b6631d2e27bd3055fd34ec3b002b672b8a69ecdc016662a4e05a04cf6a264a3f96f))))))
(br 100
(br 97
(k 9 13 0x364a2145bd1c488186f12162da24a207fdb2de2243fe569d7642c8c4ff88162042ca28e0fedde76da0d6ea512546d1cf6120a28f7a1fc2cbd3b5fe84a2897f77ada058c2de019862e7c1da4c552785b6a2656c4a403f4ec013d0a60abd9dec881031d49f12729bc7a025a1b80c3709054ec2f5d624893bd9231ed1202b1ec96b27c3a4a760f6d63dbf9dc98fe30876b66e224dc772ade0e9d46112c48594a68a2538a7d33b93052d9d3753644751029916b3bbd24c1d93ef684364529302ca3a28a2c0d84f287604b582809050076c23aae886c6d00a787fc4a98412162f74cea7622e7c3b28dea551ca6741da8922891dc99165115a75516d2764d1c89205132637089d9244a74dd42ec40923cea762f4ec5ec4c983b754485948022f4a4ec2316af42d7527c4eca69c8374f3f893390dd3c2784bf828de0751f604a982b588e11ef40c3084ca9487f0b1723a6e7a2fd)
(br 137
(k 8 12 0x122e40fee33b951c3309ac3ee1cca51dfc7414c98f749d585fa3693ac82fd3c8a47417e8cb9332c4eb21d297f0b4523bed9f200c3c4e291d750b067290b029139291a09150bb901ff8196a129a169642dc40bf5c4fe19a53567f1d32c1db90b473703a4e05fab3860bf40c284a42fd030711a750b39af4cc5ade80bb5372f5d4245333e42a14796331bdc94f7ae205fb960e84ec359b90b4719)
(br 92
(k 7 10 0xc9d86d4709014470b3ca76da1adb4813ddb63cea1202b6404e40651c0c050ec0547031d4e8bf43a8192a6f091bdb3126c9ca0bf416a43df799e4c896f3b0e2761bc0c7632b5b65d512029a08ed63a72934f72348ba9128b067ca2ff9b2b219918e9c83975c688e2959458750944a688e3a6e19852d98900a29ab471973)
(br 87
(k 8 13 0x29030fe11b4650781b58a83b0ddaf9400d1c9a720a01c762f595af944702c0e9a0a8fbed0ec399b83fe5e85fa0a8f9a14ce40f0500c2993c487fccc9302454371c8bf41cc9872ca0799844dc8cce43f228a2c673e1ff0e41e0c947ac4db52a40628ce43917e84b583fe0a24cab1b8581ce400c3fe00ee564e51ca4390380b7509c6449deaace6247547d94f09e52278a76417e84f0f2999ef8476503fe6675a7856a44f6f847650a948533e08e36a6295af28474f13ca765b414a38c27301ff334739097f09c390713e2407152843907054efbc0f01a2476ca19c8c1c87fdb3de36605941c872321ff6cb986fb6a243fed9273325)
(br 142
(k 8 14 0x8905b11d476ca07763a60646ccc3c050022a035b0d72d5b1b004062d9d8008de996c7f6d62d817641b4484eb6398e45f22c6343266da0762f9d30f67c80eb30761dc68dc33630fd162589dc69346e2c47f66d07b58a59f36a00854b14ead83705cf9496229898b0a200cbf407190ecca1dc880775a2d3407b53fa61d80d1200a24769a1d9348c89730a3d64eb622ceca28d1b40e1689ce6d967c8c99a9876275ec3367514680601449a619eb4522a47809d8288180a24699c8a4ee3534891bfc0173eda52b66e0e4ec1c5b22a7609d8455b087903b266da0e44e66198664e4ff0b1959)
(k 9 13 0x269448d09f3d60a45996911173f5a0e464a357a61b9456c4702a2ef5ac471c86e001bd37ef398b0e40ab111c66cf9190ff8013911c676417e8a4d9239561629ce7a68b4d392445ea38a8aa910ff92a7b29370a407fce4ccbd0e4ce2419b68732a165e8dccbab3882d1c0f76816475b0a5b32a3367c8d9a109c2facb114b66d46411ad8ad010181ff8914e728fa60048e1ff11ca5177a05fa39050643fe66a2b2268ab3a0cc9c5428808022a0a1c88e7637922d60ffa8809391d42c761c81e1fb0ff922168096dad9f2002d6776a362f43c03f0956549f0792248af43f7fc45ade9622c7255655b447288910fd9acbd2fd3b2aaa7212523dc5a015b0cc3335848a2020a1ec5ec9a39d8de48805ad446c7b0e51c6584a68020ffb662c6f245ad453d4c08e0151f715402f6b61442fd090ec23d6ad5440414273660400a8828a8139c8584d8f2f49cec1c828122f51e4402d60ffa88d81ca882861048bf423824e4df220280b5847ab0057a8d510ff84639d94f09ca20ef7c37e3e7d7a1fe20e4c216245acecbd52bdd1db4472881ef6255543791390929597f))))))
(br 136
(br 92
(k 9 14 0x2308f7a761ed1c4a6f0627c14bd054de0c44211ac2223e9cf83b69f49ba833d91ad9ca10dd8ce418158446f464596986456c1f286e00ea95a379f3a4591df69ff40cc9b58285a6e9b8420ccfe98326e9ae0cdd1d88de948320ca78762900a813b8f11d93908e76192ec76020eeb4ef23c6f288d010031bca6f2308fa619729c8308fecf31a9323872990e57b3a9323b586e1bcbf43b6727894591d8378d236b01050ca393787b9d0968d1e0c1dd683b2d8d128cb2664a38c948ea391242927ea54ec00d18020fd1bce501ad6b05a23191225301394fd94d134395adb29a2680af66e6c9c8090217c8e456874b357ca728e4393fe9ca396b05275caa11c948119ca7ec8cb988e6e9bc0be53b5e0723fb9d596ec9872296ca68de1becd339296cc5c188e206ec8339284478d3fe926476b0518446309d447760958684951bb07a6725211fe8f3911dac1cac88d3f646419dba6f8d018672ef74df1a7fd051aa0a4986fb1cce8160c30aad6c611ce98477a32526e8e46f23d91113)
(br 88
(k 9 14 0x160cf240ec49a5e93437199c839423327c51cfc98a9381367c91dba2883804ef508ce7c0cd8a3c0c03f2d9a127d1e03330e4d6d9151904e325e9cd4413c3ecdd084ffa125a859c80ac82d2692a03b1190668e0e4b3262a4e3a9e098b4133fe8a4330cc64033e00823019f6b2c44706405640700e4833470766fb019f8f026ef3282666320103250bfe2fe81ce19ff4530203fde1819f1847230a7dbc07fd94668f1e02c8c5211e04163845fe43e419058bff26c4e447d0851991cb2898197a3fe8325224e649c5427164e439498581ff01693593727cb2728e2e63c0601b78751347650dd7a391380b1fd85206262ad61ae049f23c7852130325016462382c8f0a9e27ff10ce8d68f0840ec4e47b0a9380ffa39954250818de1c859089a7c18460cec4e433131d7321982e0f542d27a985213ce426661c80cf8330700872130e4261ffe10e43909f093f64130380754199ff43325210dc9d1304d4c330732c0724251c89c2601ce42666309644e033f1e02c5a667b808a9149dbcc1d1088cd914f7a2ff02f24e684230421603c79a65a72676249811ccd08e594308c8e41ff3313030dc0ff2ec8f791b91af420d874c8fbd00b9fad374cc6e7fd2f4a4e40dcdfed9ed0843b0dc3993db9f990c27b9f4f2714e527893cf18d370e47fd33131511)
(br 80
(k 9 15 0x58646548d88197323c475c9440ce43fe2881c28ca99464a45118de68f026d609d7cf9387b0ff807b23208e2a1387fc8f13ec8cac8161ca38ca0cd443fe4a9976464753c4894c9c3193813c9650a6632791b111e2609b5b7819731387fc4fad93e3a524a0c25a270ff8c21df74672059845e9688e0b0fd88e09bbef84e7241c89aec8f23c768f7a0584c7664a4378a437cc8e41fe308e47fa3aa3c791e6f1494c65489bc527fb030ec1f9138aec87248cc826afb7b93e3243f29f390ff97af709d7aebb223c76098eb080cd9329b22af3bd290dc267104d72148c629b99334c5f9148a86f22727fd03b698ab0829e1036fe81658948b23a87524e4751189a8b58211319272132744e7f9708cb620dc4dbdac0bf272276b0e40c3fe5e8bd4d138afcb2c89d0826ea69a3cd529aac0ce7653c6f14826d10cc642909a38d61d5bc8f1e4f3e1484c098bfe8c0c960c1b8cc4c1d876463913c7872061ff03a5e908160ca0f867f2404e0e846d6517a4e1b898acc894a400fef260a6bd94390e447622708c23ef13a108c72d3338f14c391444cff64f031444e1315d911)
(k 8 13 0xedfd04c139f8f0184a588b59f930e4268f0620c8f3a1444d831fdc8a483a41876c45b09b284d830ec88e693184930126e8e277230c8cf93846076930630a0e7c9c05ac54bcc914f0ffb064e0100200b5c1802231e4192402064e99492011064220d1d24031e41849e520ec4e4e60c91c4c0f241939874e891e0ca1084cc644cb900ea389dca449c02d620c842508906119d2700c7906210081cf87fcdd2449c63a44e4044d1394251164e7cc27099ad6c2704de73ae993ce6460c2313e7c2700c78024f0311d9))))
(br 92
(k 9 16 0x29c8016b16a3ad412b651c6f394b56f0aa9381d93b23c18b559103b25ab940b521cc99d8d90bf4ed1c643727ca639124dd8c391bc7a23a9814b5d40534d91bc441e8d83da3250367611f95aed4519465fd8119c3b32ad4746f6464751acdf2d52f4c75e05a7ad9191bc193d111b010f364d94d06e0a0216ab3262d64cccd902809b2ab4719730670eecee96a6cad5c5bc129e87bb209b4aeb06388ca38988e050dc099d17e86cc09d51d3417d88c062051eb28e261c9ec1c8267fd051eda8019189ec88976255a809593db747147052d466dd0dfe71473d1767147d91902fd110c66e1ba9b58754d06c5a1c9ff42d6b730475417e875ed4d53050fe5917e9bcbd3985fa0a7a2ac6d8f3ae98e6488791e0b7bb2029e03aca378f5b29a8e017e9dbd829ee390e59c07c087596d444090ec12afe5028d93b1b3028e1b302766ca39ffc2396818761c8f6042534370ddac0a3d17e8fedd1bc0c6d13a4d59814713833745486c3cec2683ebca305fb6a0600e042d36cead51c079d96a8fcad60e80dba04875ba3f90121d499d80609476b05071472d0dc714717e8c63323899e8733305a060d879d902711da3ec8c82fd7b84f6d8f36423dd9b9b25e8e33e0a760ec9f20d8fe4bd279b879ca729bb9b39ca3d05fa1cf96a56c6f1e8d89a0ac6022a6c813f3a76f60a221bb74123d8e4ec056064c5dde9b9d51c04ce8bf400c55b2766f07693813aa3a692a03187744e9c8fe9a16c5a389c18f600d9c3a75dd01fa0ab611d0f67014b60ab667e74036e969d827dde8ec13eeecafab184ecbb184ed7ff923aaac753b55471929)
(br 88
(br 144
(k 9 13 0x2a6ed283d2d412f16ec1a3de91a418c82fd132956cfe1d81ce50ca3deaff447a790204d1c160627ec27246b11c064a05cc804b582d1e0e9474478134a06427aa6f03ab0555209bb0242ab61d91c3b20d1eb4095fd88e0c9440711ef11eed7fb7a4209aa411df2d4243d0a34217e88d58279309813d3c984c25fc07044ec3d471fc193d0a2760c9441c457fb7a1d839933285fa8e588c8338b5452676498a22a17e8588872192941da3d4817dd2818a85fa0e3a1e012b51d4715a8e3211e4c47374130210a7ce847a3278311ec23b186a45ad3ee824d912825d9f701ed40e8403ef80713c3f77470ed812898881e940589c08190203a694a8f0f37c83dd273b07a0e09c1a38a8b504bd8bd3091f7fdc0ed5333be28818a8bf67c11d6a1e03876222b5201d3d0701cc13b11a90ed5263c09020715dd0721b078591f6a139202ac23b1101e16078113f9fee3ed426646eb091cb50916b433e5ac7952090f4f95)
(br 148
(k 9 14 0x13dd0747a12499987b7f37494ec71549cc1fe938724a268dcf405a38bd1ca3878e839ba358482fd13e9a198781859094f1d0260613ee9282683879cc330493816070e26e8e2fd09c4cf464138c8bd4719a8876711682c272897a37fe48a35ab2fe04faa9f4d03c1b9d93f289a3189c65649417e8c609239b80e2c938c9e8081217e77405d28a22382e94242884ce8bf493048324fc9ee938a5dd017aa061b93c7a12288e20bd51bb02519d4713830248128998dfd109d8663f8ce4c6e7fd102163b1fc8020b0486ea50e821bd513b0f6513b9d17e86e1983fc0081c6410808ed46f400aca648c19c688ce13b390cc3307f8038d1d9c9ff407fec9a90235133d1e100e3219a88510b0fd8d151e19903a364a3f91e879263c8c97a0e499ee320211b7424930e97a7b9c8f5b2326603737fb67b43c872c31a30832f7a793b60643a3f96ccc86e4a764e2044fba1b85bba1b8581816120f4646f51331311)
(k 9 16 0x94c6331e80163094cc4413138e84e070084e199c84c459f20098c663d04c44a9048ef589a00da8033223b760f54df048c628824cf740dc33be4e02a60387a3d91f7ea47320ce774bf0909d193901950650611c64f447d916a123da10a25a1eb74940387fc0b1ff664619ff60ce4ce7c0e94d1cca0a6b372126a8325127010b48e0901c2761238cb270917ecfb5851011bc8f0603fc012d004b28d3feb64440cd64240e167c4330d6a633590947075510c9385a8ffacb0959119c80e48472c9ff4830bf46619f8ef81159099f8f20c0141da86b39099bec008a1098327c84e64d39d13642fb1cc0419268b3b2e200944517309dac78a64094c640e0581f2477b24e48413038333911b5b10a20c6d66e099eb8a3810cf80459b53fe80b636b3917e8186e284cc448d070dc0ec6838c20ffaa26623522c8664796888a20bf4f6c23987fd5133f1017e9cb08320b1bc5a395133074b28f53be11fac23926163332022167251210316437acbd8498c93a19cdcb0bf2388caca384821318a2bfd00ea266a60721232238cc335301a8ac92a169efac3918dec84934a85919333fe85117da5439631387fc7b3d11010f)))
(br 84
(k 9 13 0x44cd3a13664199184e63392509c99110cc764b3b5e08a647b3faa819630e928d819134056427122170200e160ca3d78253c74239288e2f405fc3925af0967795ac512643609acbf85913250cc3307f8a226222d66428cc889662318c66264a3f91fc4d1b88c264ad6de2f4261387605fc098d83a01e8c0928195902c74bd3fa3a7ec863190323f92680b698e2663237b92706e8e1384f6a08b24d6035e238c627af9d134b911d36644701d2b7604af047753cb43580832119d032d61388d0b19998103f6362389a1383e6bcb29e2fd0c632059396a7b0c88899e8193d06c277b28888bf212845bc7284c947a1689c5104deed446ac5a84a341b3dc99b2ea137f094193d27451b5110267a11ab01c2516a0b9348f293816b5117f9f04414e176a23560a87b11b53701c119f0445fe19446fc5a88d5bf804deed444088a87b11b5370ca2208d58b511557f67e8b51100bb511ab0930b117fd39517fa1451f643b0f6764e0bf25fe95f235bdc935fe89a3fb5527597f1ec7f47066d4f4195a8124fb0ec32b51b1ca2d1380e2a76a2237a6c803094ed444c8942ed4447b9c876cb1fc0bf6b53472168e0e1e89e5a0883f20dd9c0fba6ed18a952548a9525187fe3f9173566fde58a0476ca4a05805d0f597ed0277994a1ab3c92ec8abdd02fdab0b23da8c8da8f02a16471fcff632ad493111e87ee6465253748e1df61627a38bf423a788eff225ff039328a3235616489d926650d916afe53e451cbf624c12d5b085816120899c2536b29d9220ffe9fe29f47a9271d29)
(k 9 17 0x1227f00ef401d1832a442c8e06dd2523dba7b8b40f6409b51d0b5ef2d57fb7a42128f1af6e847f78f3dc832d03d9374136b3e37f409eeec8391689daca877dfa8d9af6704a274a05b744f2d7751c27da84b7f42ad180752847af9f1d252f43a13e4c0ba148cfec81e881297be35ece12ad4b523e69b20cdad5b09b216e44969495094fe12ada569418edd832d0243947b54f0e457b3ad92cfb7f4f70ec8eb61d91f649f049062547b58f9d08347bd04c12128196c5b7f11ef57fa24ccb921288303d9a51d024834f11e478311ed6f4a51e69ea5d95a8eb6926ef145bc09bb2d83f9e84eb58347bd2136491026dea3c1ce826190e929064e128323a076aa4f930ee460f66bc25055839317b0723b2061542fdb5099f6b03a9a1093826274af96d0732a1daf16d5e4e163dc74af270704a22cd093119f2720d9a27bac23c8326e28e9af40dd342c740c2892825af36f7444390967cdf064c8bf4250d96b6d05c190665488ea693e3760c5111bd273b03a9a1908f617f0ec169d95f1e516b11ec23b7fbd834715))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch423 : ClosedState 0 238 (0x200000000000000000000000040020004000048000000000000000000001, 0x13dd249249200000000000000000000000) :=
(br 116
(k 8 14 0x23f787647654d09a882865050cc03ff16e4b18ce4d0cb7bd6471a268e016ec699ace467231351890a672470bca5472d02c8e24b98165e16cbd145402f951c19924165302d1ec4e4391951c4c532f050d127969c94415016842c1691eda9a268768f6219a982391d882a4851a1168a69205aa61ff118281ff319d423b291b58ca1974cce05394f138905ea21782b5afe0a534152f0b030f2d0962a5652d286244ed60c89016bdb52396906e61fd1c14e260c65d882a484720c3f275b10b392b4b50307289a108a057f058a9b87a7f472f07)
(br 104
(k 9 14 0xd032f00d4413ce464068182c018bf41cbc3b269cd477c512093f441727a663b510591c868182c0e5e2a37d4419d682c64289dc785e6ea8891510ccf8513308276198ed46477c6e8919f0b19374165fa20619b3c2f37c8162f54eea0454650cd670660647867a39a5b5a2040c2c644889a130b030e41fccf816dd0ff8f4cc67489da882ce681803d1104062a16056ec1cbf1c94df0aaa470cc942332500bf42ce53c3d0e53f0c2fd96813a11992cf80382cbc96940c14489284a66128eca41989a963c1e99a941042cfe767fb00a37c99a7899528585f524a2a4e1862da1370bc33e2066bd7a04c2ca21ff2852a5f8e1655a6e8cd0832664a0a38a2f4f0cc94b20bd3c3325138f0dd0bc4e8419289992882179261617898c207fc2c264ff02c263fd4f01317d827df420c944cc967c0c60a0902054f15029c7ad0269e2b4b4264a27d3c1325c72f0d89)
(br 136
(k 9 15 0x4c13f62fb0bd7f624d8de892a31e1cc5eb61358813830675a325a04c9dac198c80f065909c7cf804e0e7c5f61782573332d3c41356daa7c17d9066665c9b10300e47125463c0cb984cd601ff33192c84e3e7c190667c19c720c7992bbe844f0a3e64a67920641bbc568cb98ac08136502787fc4c9d733e0a2ca3347072920e179643349a0c4e7e3c33418668f533589412a4b7c328887e5345e238940b114189809f5a0c2fb127be842381ef447516501bf4e7057b62088999e484ff268bc83139f030923260a3c1dd98fe452221675a333e2c9382685a2c8cb25e2a0a16b42330cc0a4a26238bd5a1785838d6531284ec229894b4331c9ba9a25ad0bc2a16321b934952f08c6e39610737a4d129689a0cec48c41359c8dd952f0b3752665093d7dd9503fe0a14e4ccad650837a1c1289289c1a286f1313426d684cbc4423308b4520e7146ee394d699292168535a49731145226b1c8a5a0522da9af03f24f23ad2f190d)
(k 9 15 0x9c186420c329a0385a8ee7922a01b2447398a81383ef04d0b83192efb358cc892832358d615610b0380b1904e0d1ed405fa06160bf51e030702fd610482fb04c7816099284d6ae88271e01c7fe2fd39039f13cb56f96a5cefcfc781ff29447df6ba902c0b2f016828e2e4cad6721212825b18102c651045fa8e5883e4893b9106720592ad684b5238bf67cc90b512c181d3f649d504c070951ec45e7f902706b11797ee940ca44506408a88643f2248521706067b84616c70911c2891c479f0b1105a767ba38ca6851a90663b51592700edfa9134468a5480e02e0f56940c03d69640c84754791b8bf42c2402ce43ff070ca3978a8284d03bad09a6da88e2511c47250248e2b8e01b748f6a5e2202fd15453dc1287f4bd84731797a729e85e02fbeb37ff28aa2968520f40c4f14ee852769a19b987a07a8a2a125f5a49190d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch427 : ClosedState 0 238 (0x200000000000000000000000040020004000040200000000000000000001, 0x13dd249249208000000000000000000000) :=
(br 141
(k 7 13 0x8d0228e50822e212a0c220ff0624a12847a47f2a200544e6230bf41e80b992c92a8989bf40f4c483cb0f47f2a34e11216f72388c6d683f5111efe2a0fe2a895137e83103cff324f5107f9139673931456a23883cb512d44ba84744806c488fb808e5892388e220b28a4f8c40e242c94448fc044c9284a1662006160589115113)
(br 150
(k 8 13 0x328b511415b08a03021285e17e97fa065085fb3e288443c111ec043a84a260211b50d4f2741b9ac9e640f35e5e6e4a0463cd60113bdfa901cc85e4a0a05e0301370b52f833b0bd02221a2a03f925133581301030a8372f050d7061b8928313254501383950bc71130bcb40c36240ec6ef7220fe0ff3b0913b257501a9a0b372f1123d250952a5e263f8f4910f732ce1dba88965008992a89884d0297a240e2d45a9a1d9d4bc23a04b449890349a47b5138304c060bc15ac510995f220c4c7fa099aed4bfe07a785e45837e5b5130d013f)
(br 78
(k 7 10 0x1123f07a7f5608bc80a809888a2904c14fc312d413013f2fff08395fcc5131e0bc4d044be7c142f22544c4541784c04fe6441c48b5114f8222a0a31004fd3c27827065e04e0c4d2797b3883b5810d)
(br 168
(br 60
(br 135
(k 8 16 0x61294481a01e522907a2479149c044dfa0217ea082a04454140a80ad4342f311f97f4152d4341392988fc06c181a23138205a44004c494895a869781371055fc17060bd044714058a85a152f07fab17b023322b4043626840988e89150bf4020a05e029125311f8479d05f5a7b11c4c0417c4da86abfc2f4188f1609794b2472260c2c128584a7291c34bc23868470b89831302a0a418bc34455f64182fd0a8229e0a3a8111304c13010897c4868012f3f2fd80d470048e16165fc1fd36b56a1a5e0296a1b06224142f0d11a7)
(br 147
(k 7 11 0xf6120d034543fca740a6201c036a7e048344f00834543fc81b3a05310264f06da9fa3ec2d0a3ca2731004fc31114ff56ac0ff4c8e5a4c834545103534264a028fed40507fa6472d2641a2a28934264a1fdab3e41f9687e2a28934264ab50540a31068fe3f20a814620d1fb7ff544705e1a2a2884c943fb5cf29)
(k 9 16 0x24c514d035d40d1881b12009f898514d02d06ea00b94a1d1139123f471377c92628a681aea2874417ed387ee2263fb3d40a8289e641361291d481204362427310a31a750044cfc0991cf609dac484e625a81383013f1fd8be43b0bc451a289ce4c08a8a6816ea188fc57da9c1112e7ac6244c289ce4c514d02dd41fac7dc31250444ab1891377c9260454534ea12ad44708c489949bf4014444b1209794c42844c04fc04c7fa81890d0ecea088a1891357d88302a062312178397ec75088013f046244fdc2844e0c22a2ef909a0bf949a1b12089d51396058228f020bcbf60e044bfe25511fd8a227e84ab58f02ca3021d60c2312535a08a340bc14890d110bd46b41128c98830b752d43aa860cb4239ae0c231231c8e1a189d404940d0171200514fe0dec4eac931453401750b4f68913044891304d5fe11326274e3a84d453f60151332611d40d1301d307f320fc2d3c890dbf1d40096a244c33868027e5fb1d426a2ef924c514d035d47b44898fec1382a0b323ab3984a493022a29a05ba88e8911dec4d1f6278542506c487f96884a17ece988518d3a802267e3a8258106c487f96884a17ece9896a013f47d902750962427310f4fc7f62f90451a13d464c890894534288ec9512ea2883d517b44899bf475094ec2f4189844133aabfc1506883013f02707125fb0469c0aa860c051151adc5)))
(k 9 16 0x772641ba8e2f714506efb0fcbf63dcc984018347f9e1f89d3c3db3fdddf207f4e71cf278fec044c1146827aca8c9816ea00e246244868fc4c09eb2a32628ba89e38c489438e787f63ee26ef902241a8c99d4254489949bf4178a84b1239494c409c19f8027504c1381890d05e2a009d43483088509ff44c36242f01a8301133f1ec5e513177c83944c3624833aa272c0b0451e0408b8838d60897fc4aa23fb01c518303444a6b4044765137ea36b427a8c98a17120ba8f6260223b289bf51b5a931c482ea3d89bbe49314634ea129ec4c7f60cfb233a83fc1109f287e165129bb0451a094ec05068885ea35a089464c12c181a017102fddd489294890305188ce7e11ccfb230469c8308b88689d592606ba96a1f91cb40d89285ec4ca7498e248a0ba80d893d89a3ec8d04f59519310712ea13944517b44899bf4a13a8a23b3fe87a75a7224253120cfc0114451138308bbe4288bf4623a97a3ec41a78764a111fdb8812a880a0deeb44088922763d898253b0a4447b137fe8471102f3fe91eb526763d89f9825594184546ef1400ba88b022060c17ba8139d81014f20454289282583450dce63dc042201c1898b206e7fd11019d49fa672f0d89054288a83b2f28ce9289c250685425478261b560682f372503013109a5e034bc270620d16256a145cc458697852a66060c5ac19125e1a26027e2f9))
(br 177
(k 9 16 0x7c0a24451a41807253b0030217a0c1c0d89110ec1ff4d0801594182f1544889bf40bf60c17e8bc069d46b45a88e02290bf4445941827808788a8c98623d0687e23837500106a7a247b1fd822534e1ea0c2f0fe0ddf23a9ec7f6e211223324492837dc25051b501590680a3f2843f51930fc2e0c2888e2444dfa41a04ea2740127ea0434833f8907f060c4947a110151ad106119304414310443fc428a254a0a0dc7045060d9dab0ffa3aa38252f7b09422a37626094044e0711d4424413110104e0e04340bfc0c27150943704b4227068a628bd66751d5266fb0bc2627eed826ab0bc9fa20c4e040c3624039780203c9794b2a20347f2501a50072883c56b42500d2bd81a14454b20d259131083458900d1383b501c0687a78e62d7948a270206c4809f8be418838bfe1387e033211c55ac1887e31017f590314d0c42fc40980f48890bca263421501428819880b1789c480f286e489888913015925144009654401130b039e9ee4748813b52f0d18f3a9309f42178a91c140989a16751fe82a8f121d9129a2f1d5022d7948f12261a08b5b12226b40444a68bc44868044ed4fe0c5a94800a88a878511505513320a942158303a782801810bd5217b09ee0313890d119f)
(k 9 16 0xea44898ea13026e24757c8b408a3c697ec750044d4493022a29a12a25d4891307c801a24144f323ab38f6c252498221e84545342f28ba87e28bd9062386c489a3ec93145344492ba85a89130e72628a69c2ea20e245144bd89a3ec93145342575144f627c48983e428c98a29a12ba84f89131fd8be41ed464c1104545340b1da25d45116a9ef613e0e244cdfa225d4762860c4c151104c257557f889751d81a83130897ec11a70f409d0c183d151151ad0940589806a27a098681a8911003513d0ec2f130d224445f204c138d2c928f43b098689e251445405948be2444dfa144f4b217868510f02f40d3c4868b214ba6641446b5e42520d9f6035ec5e008f51c0504b8b13075a2249ec4068087b7183b522427dc19125e223948e1a05a44592f2502c2f1ec4dc60c1783624455fe3d88c8fa11edc40d0bcf69e1ff09121631bf0f71a469bf4a438c18465e470304e672c928f41a117957d87a074883c89929781a06c4c1912225fb002470b034bcb511c14b50d8300a2f8911a737))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch436 : ClosedState 0 238 (0x200000000000000000000000040020004000040000000000000000000001, 0x13dd249249208200000000000000000000) :=
(br 75
(br 141
(k 7 14 0x1680bed4c07241128894721e0d1cc0444a3204465ffa12847cc09466bc19095df2088655607971428864b4f43c11c168088a887926078c93828a825516b83457804963c005440d190992a787a051531013054f128722d04a110113c902896f944c95141115019065ffb8bca1b12238650151002720e54d441c730fe6fd498e57fbd39833f)
(br 78
(k 6 11 0x20d19204a7828a82a0391ed41a0a829480397a74540a2c80988621622937c90a82a0a64905160c2f4820996f146794098c9486c4817ad4f41c130bc5b597f013f)
(br 159
(br 51
(k 7 12 0x6288f2847788897823b59e78bca1a2a274544e1fcbc04c42a57e17c7a9a78191ecdc820ff873c90b7022ad7ca12514be0c1320a042a22064830cb5906098c90619f3c5e50d89145123283889491eed60c834581a83b5013f)
(br 33
(br 171
(k 6 10 0x17878a2b21101068479d08e1e4e238281688a3da948072f2885e026213c046b0a603931e17a289d290d890ca0d010f41c049c88c7347833f)
(br 36
(k 6 10 0x22020a033ca2f0bfc4442788828a82f611d988478308fca1a1042a0a0d118900447833f)
(br 216
(k 8 16 0xfc1a831e844111e82a9f9e178347a110f20c7a1129054b51443c1a52009887613289f8833f16a7f9e0bc54013f0f0544eb52937daa8623dc487a833f0544f8920cff3c144bd6a7e509ee254c178a80a453f0f07366236e9068e4488949bf4310362423c19f82a8908c8e7f9e23c1b125a85e027ea61885e2a009f87df8a24708c1fe147748f7254a08a2419dbdad835868bc08e4828a8766241b34c247890f42323c19fb3f4891f964474886434239c9449f0611c64f42903624447f60fe0c1ed987e13c4a9e08f601dd184764603fc440edc2f7063d08a3f783f909807c1239c8ec1683d044410405a3ba23089063d08a3bff400f067382232382d07a088f98074f05a8f061151c5)
(k 9 16 0x1881a0989035067e1cc0a2a31034493da08262401419fed80d151141b121d9882a09a39fad808b08253c013f0f4226fd0c42cf144454013fd307e1a3d088fec3100a5798ba65e222a009fa7ec010fc347a0bfa05151137d8782a0a9889f121ea0cfc3d1953f3c1f868f4221e08e0a2a3104c1f974c48020d1ea0cff6c01068c42f1504c762f8910792e53fbf04506046a4b2130107f2f620a8ad8020d0220a2f151847662478472f15105141b121ea0cffbc20c331fde70228e3fd0ef343d4188f9e004347a1e4189f9e448fd4c310a8fc3efc0882a0c5909809ed6dffa0884f23c48fd4c4f0f11c4fcf0443cdf6008547e89bf11c3f4f0aadf982f4f1060c22a38a1f82312068fd3c228362439289fa986104a78027e1e1889f12289f87a068fd3f3c1f868f4221e6fb01a2a3105e7fb7987f2098901c0d011460cff6c068a8a26289144fd6c7f61ac5e2a009882641a89faa846dd224443d08a381a23c182a2d5981fe23a088e981a83089062088bff41cb06cc225ca3f9822a38a530ff))))
(br 24
(br 153
(k 7 10 0x6912220691223aa06912235a06912220691223aa06912235bb61e8443d088fec0d08e987a1137d8781a03624440d224476c151f878bfc229f82312036240fe594ff6c3f045524903ffb60fdeefe254cb513a1b1252da0362465239f80d891948e7ea611cfc3fbf0f034891129ab)
(br 165
(br 115
(k 4 5 0x1d605fb060e2b60c228e3b)
(br 190
(k 6 7 0x1fa782f7f5901c327a23a44292248e1f9190d08f1200ab4927e1481ad10354e24642b4928a0d893783)
(br 10
(k 8 14 0xf464343f2653a8f91be60c0d11cfc310685e7e8f90c5135a0fe649e0dd55b0540d37d82a1e9beeb43c1f86a0c7a419123f5304411ad0fd4c3efc151888e83890bcfd6c06c482a1e06a0c7a6fb0f506115b1fd9063d01b12036274c890fdffe448fd1f77ea60a82ba61e9bec11bf056b41fdfa98782a31036247eb66e0147f06112253a1a530ff034c78302a8e221e8b5190d08c44abe56a6e4783054451f241b45ba449181a8e168544754508eee4727b20c228f5a0362400afdac5a7ea6bf90bc450d0dce67b112d6391be58e6fb0dd6e0c222ff0c42f0be0e24833f6d)
(k 9 15 0x3103624833f0c40d890bd067e8f90c40d892d4ff543113cfc114de0e26b4610fd1c931ed84761fa3a3e4611d87e8faa3aa4cc23b2251eb56c151f85e07f83f7a60391c7f63080e471fd8020fd81ffa66e0a8fd3f606844df60684407fe981a111fd80e03ff4cdc3d08a7ec3d089beeb43c08e689f603624013f224013fbf53034221e844df611c547f7e3a847cd37d8018104dfd68013f0fefd4c3c418664d22b6448027e1e84407ad0027ea61e0c84c221896a7e41c4a3e4312d4fc04c1c4ea80e41c4d69bec470984476b63fb0c47e06c48623f20e251f2188fc8389d51d48389ad24cc241a381a44c18451f2069130611d5226b56c06c48fd4c238a8fc75ad0fd4c3cdc44b091326070350611470540a31068fd1f20a814620d1fea912b9359125b5a530ff10726071fd1c471f89e5fae11c645f5206f0726070fd128ee630907260720c228e045340a03c1a3e40d064449303c1ea8833920d1eb4a4309b83283477b5fc89223eb87f52225adcc477b0c4053f0f6498363c49bec6b008838993308ec0660e251d6c3127878bfc31002d6153f0341fa3e60c068c8bc2f830fd8320544fb3783d7896d))))
(k 9 22 0x419065e2a5aa942a0251c141a520a988620d04fda3ed6646290bd3e0c050688c488a035cc5e02070bc7f3b28c19f86206c496a013f0546209f206bff46157d9bc487a0d0be0cfd1f2188dd3789035067faa1885e178fec1200e5f0611069bc481a833fad0c43fc8221f963c4802053f17f82f8900d894511c04fdb4154481a833f0540d8930c2a7e8f90540d89054ff54150bc131206a0cfeb42d0a8df20fe2705ba2ff05f125a9062a41c49fb686289035067e18a240d419fa3e4314481a833fd50c40d04c481a833fad0c51206a0cfc314481a833f47c86289035067faa188a21784c481a833fad87f86203f27fb03706240d419f8bfc06c481a833f6d1fd80d89035067f5656906e241bd85eefb1ee4d222ca3c5e49164928f916493aa1881a77dae6242f3fad0fd1e2f2252413ac912928f92a427592252754157a88e8fd11c1ff5b0ff164922ff01fe0cfad5a7ec6b054bc0d3bec8393892fe9138223a0c6b00978d61f97893125fd20d26d104c9f79a0be24cffa17fe8b277d83f23d0fd72312f57d88306c485e7fe66fb608a1ff17c4906013f01a098920c027fb605e0209da9faa850c79141b12179f9b83580ad4fc2287fc5e419fc4b684506c480165419fd5a9811c3f9112f150b20d013f0f2d54a15028c41a5a9f82a0518834b53f47c827993081a725a814620d1fed94a15028c41a3f1fd84e155a87e0d8937eea82ab50441b135a478347e478347e8f923c1a3f0347efff3240d9d11d976c8f068fc7f7aa5a81b135b560aad40d896d29d3)))
(br 115
(k 6 10 0x7963d1c4711f945f061101fc780e5ea69e16846930611ef11e9e5903c443f908e2211ce60f943f1123f97ed59060e419d97e98891179)
(br 85
(k 7 14 0x72c1a448f0b4ec5e8e1d95e09d5035075a1f87906230887e8e2ff08f12239fb68470d41846acdfe3888c2201cedca2f47f30e21193039227641844fe8f9a0388c220887fa0fec8c3f0483f5bab37f82611f347ef07ed60391cbc1324c492608838157ff9145e8fe60f64c4488838392904cfd128f9ba611cb4f6038ec8911f30220e3bcd79)
(k 9 17 0x83892327d8e4237b03b0cf28bc540d08c48fd1c15448fc3f5b07a6fb0f1c22a6dc4847013f032e11508e027e0ff6e247f6004fd561fe41b7483230885206c48fd1d7f2148fc0d1f80626afbc1500a2a3f6b07e020147f921fa78a97815008be0c15110fc521b13a608823dead044ed93ec445fe0451cf75604625b5e40d1f8221fcc93c1baa18a26b415056b43d37d87906dd389064644a3912391ff2039e3080ddd015b13c0d37d8623f550f17f8727120c8c2214a247e8eda338321a3d0ec330611ab01b123f01b123f47d87eaa03624133f5b09e6fb0f022078351ca44506c487240a39fd5f79bfcb920dc46a8bd3cfe720b42a52891076a7e8e6e8594fd10bc8c23de0a96a7e0fcbc08d491e263fe05e0222070be0c1319c90052f1502a8eab3694847813fe120dd41e9798e98051e8c8225ef39a26b44833d918444d14f444611ef0bc1544bbe43d41dc85e17bbe4e74c17c49ede68483076f61fcbc898339c107f06e222464c23b231c444051781e0d2903423124181cfd1c028a88fb0347f60920c480e7e20cec22b6068443c17a79a29a1ce08443f4708339c10881189471fd82a311faac3fc0d2b4ad2d3dc188947190644c24c19d8457f201c0d47290521b12419fd5f780201c64d6238280e0518978a876088391c070351eac4713ad5b4a4830bd14830a40a222a358a436240081cbc61238bc77067fa6034642600a2ff151179f3))))))
(br 168
(br 51
(k 6 10 0x39f28a88a0d09409827e7ca1b8a0a80af28be0d1409813c5f3e50d378904e5100968039784f7c0ec025f4b1e0d25033ca1b978a9885141a2ad41448ed45173179127b13013f)
(br 33
(k 8 18 0x14a050694817c1a28521b122884125d747834c4731784cfc014487ae2055c44489751d4ec4711dec4c0d228634a03624633a2247fed720c5f4209bd88317d08131fcbdafec3b0c8f6266fb002623fbf09c5e6e804c489131fd82a05188fc1a530ff374760c9d4762389dc876193a8327577c82bca1fd0b882f891da081146c98c2324489bdb7fc56844640bf74463211a13a8222f3b1ec1147135fc811933a862b505444646b11cb44c5feffd08e224488ee244d08c84a93469d91227e60aa241f9da255f218a4c3213df024150518a24133fe751c5)
(br 165
(k 7 11 0x1283454a50a8141a5200454c43a89345378306c483f97808eb067e0941a2a418440a0d2908b060d890196115310e9010a979fbff444eb852896b01c3747448a85368809068a178a9068e7fe60aa24891f9221f8a87e02b2448fe0c0511e751)
(k 9 16 0x4506c48c4833291cfc14a25ac3144c78348320d9413473f1fd82f45225ac31116263c1a41826dd11b291cff4c311063fea281301471cc5e2a7e054c42d18454fc028a801153107fd4505a028e289cc5e2a7eef90133fe91cfeac02d28541a3f2bd326135a3e415028c41a3f2bd326135a3e4993588ec3aa6ff0942a128551f21285754dfa28a34ea131451a7509bfec8d3a84cdfe12854250abbe4250a9bfcdfa469d4263a84cdfe12854250abbe4250a9bfcdfbaa034942a11c942a6ff054dfb5adff0942a1287e2a6ff0942a12855df212854dfe6fd6d04b4a0d1f805a5068fc12d28347e8f907e8f5affbab29d37f104f61881b123f0c40d891f8bfc31036247faa448fd4d3f6188fcbfa0be64c3821787fe178bfacda92443f2febd87e48b3fe85ffa549cc17a3a0c9fe1e91cdfa1ed0abec07096240709627541f9185fada3585e7ea7e65c9ec232fe8622708e08059edc9ec1896854bfa5c9c43d47cd1ed6a8907e9e111ebbe4010f4551241bdb3fe85ffa106dff0fc1f9ebab10712c241858015308a0c1c614757d8896b0a81a7fe63fb06137ea4464890fe64025e034a41183ff124494c7fc5f061888a1506c48fd3f63d8624a1fabc54bfa238bf0402eacc2f6088340e91190531ff8339d5e1fcc956076b00978021fbd8624a1fabc54bfa20c3d4197b890682098bd1f34b53a5071220e2437e806d4af0fe64025eef922572419065ee217a0b3fe85ffa036240c8541c8f5e448631e0d1fd58132544b0abec0d189061506c482f073ff3d337))))
(br 177
(br 51
(k 8 13 0x2c92844193f8226fca2885fa7a0c84e1e8441cdcbc4e847b503c6607943454178081a9e138a219e5064bc54c4288323fb53026620054f263c8a0d0c59241a289e2a0d04a62450a8341f38a07e450c7d88bde4728bd275e010818308f28bc540cf2868320ff9420120c222bca1897bff41307e5623c91f425eafb0c48a0679437ccde24514487317da8389b0657a0d1613dfc1a83b5013f)
(br 153
(k 7 14 0x589ac834891101105151888a0d890f4ff6c044241462044bc61049e8a81a7e1e04d641a4488808828a8c44506c487a7fb6019e928c79141b12289fa9862024f4192f15004fc3c47ee5fa0b0f622320462544a5bfe06811051505e2a620684e2f1189034fc5fe0083412a79884708822fff0f035af520fff0f3592d796ad7dd04ef612520c851118f2283624473fab)
(k 9 18 0x585164c78a21e020d0024a06a79881304b58478f528280a620a25a2223a34322389928784a1a520086212e788e01c98f073068a1cdac521b120e64d1a0e60dd40680899f86218c48727e1d912327577c8897b07c87eaa044722a009f86223844391915004fddf20e454013f07c87801311f87ea6044722a311f87819391d9d4a61fe4fec311f9d3128f90645f520ca38327577c8f60f90fd54479891e4506c48727ea60641462088e454393f0f1268d0c9c8ecea52dff0732644825d408814546223c48c8bfc590fe0c3f0d0228d4986454053f022238c8a80a7eef9011931ec6454013f07c87862099f87ea60a8027e1e0e40b060a888340b08e1e32069cbffc1cc182a220d37f8221cc19bf4a61fe18814312f004fc06c48727ea6028c4074986454013f0f064193d068eb06208894b7fc27c99d465c48c4640a988fcc7890af9c91d4263fd056d5df21fa241f21faa9bec19099843f449c826039e022322a3f0f17fbff43f2cc8f120481925088a8fc3c11c3c547e077126fd4986426530ff0fc25235df20983e6245081a7213891fa981211c44a9238c8a8fc3c0e624dfa930c84ca5bfe04473260382205188a873123244898bffcc1c94825293b20cfc1fa989439838951c5)))
(k 8 12 0x362475099f82f8920cfd7f64496a013fbf0027e1e13cc40d0357f606df82645cf1068a0d53891d4267ebfd0af252798906110688b9e228354e2475099f8fec1793cc42f12426cf1141aa63fb034f60689dfc48ea133fef1069a11224ec078a8c439891909ed623fc7bef2d130644f0a9884a0cc1c49067effd08e411501cfc0c92834398389f30c42541c49067ea38a0056a7e0a21e2a0bcff29d2785e2a625a88e027e3fb0470f150bc9e15312d447013fc57f))))))
(br 63
(br 141
(k 8 13 0x33ad67c19065cc27cb8a129e84a04c94f4008781e132527c0b02e7c0c1908879c82a7881c50a2220a0f465cc0c81a119f0335e0c8460797141451dfc072507b80ac81d4444142049ea25a7a1e2a034153d07ace4a3201564fe13c065a4c8e2b22a7a35c64295c4a52d3d650592a8988721181508e3c14e41913110023202ce426231a0c4273e29a0ec4310187fc130c4273e09826319f030a82a783223285cc2ca8988025158819451887fc0a264b1207247130119465015103d0f5107112464480a89b139833f)
(br 135
(br 78
(k 6 10 0x1a1d8120fd8072f9927828a82ab5054340a520c8bc15013101c0a9e809f8496e9320a01ff1ea61786c182a0c9642d02c1cf85e1a3f4f89)
(br 159
(k 8 13 0x448c83257f8bc04b2488641f89feaa00a79786819015a91cf42394854291e8bc34149c85ee51cb580a0d4f898322444c19c88802592442919134bc34b5239e87b712244ffa10522f0d1849a0365fa326b0353e24e60c2f01a4f8983115fd8179c86b62f28225f6a4f107ca0ee3cbc54342f0f404c400979f87e590644d0093cbc34450738a2f0d830bc46245f20c964008c89e5e1a5a91cf413004345c8551cab388e5ac0506a7c4c185e390351ff37f240541d9a342f4f89119f)
(br 168
(k 9 17 0x20915051068b120ec54c41d978687a7e164190d08c088eea02845060e1f85e1b120c47e488648f9a0c91e3e0447750c47e0e20d147e1786c4c3fc0465fa1fe588f9a18e1832478f8111dd4054985fa188fc041c3f0bc3625bfe5a88a010d1881b12179fb694a450bc340b3fabd30024a591120b06110f4dfb2e43d0fd81fe3f94c868760cc08b58133c79d4310fcbf61287ea683f30720c4b130ff031c32d63e04ea20dc47317a38390625896ff82a05434a4623f096257f25a88a010d188027e114021b12db8a1e8ea5e04c5e1a8d0349624128c8bc2f013101a027e07b022a127068a1786c487b1901cbc2f0131004ff4c17c79d4128c8765e06809886b4512883e51786c4813013fc517c956418347ece058ab2508808523d47812341bfc049624058347ece23ba8cd8300496255fe0887e2f17c845130890633560662584830b054020e0a5124a3d4757d8ce07068027e0349624bf60f4bc3d19418469c245eeac008c83f37fa383261058028eafb0648f4f0223ba8021f97ec1c2502a8f06098bc46274c0648f031e750324a12c1c483f673a8012500a170712aff02fd290a834013f0d7061792c497ec2508f02678f3a8192589a7c59f)
(br 60
(br 177
(k 8 14 0x144723c0a0d81038a8074f3101d5201c544725af1065a15dd1ac24a4013f106722f16802cf2ff859254180a223ff034228327ec48321fb2e3cb523ba8220551e0c839322c9a1feaa43441a680c4abfc5aa26840503a245444a984423c4c1ce88919224bc17c4da86839c0936242f3f011069a398cc8abec591147e17e5c7906ea0896447bc91cbc0d23c1c48020e5fb00a523f11c7e1fe5c78b5110046604ea03464220346423524789a7)
(k 9 16 0x8d1e964390c86889a1224e60c81039071222269142fcb0f68fa11cd5f608d3c088eea41839068d20c0dbf01a79422909a1a010325896ff82a009f89e098c49624310a96a7e0ff55247896ff862152d4fc0471d3c131892c4a7fc310f4fc6bd4907427b8917c97247184bfa0ae096a41c4d088acb0159c47750d6310697f47120ce736255fe1ac3433f2964947a1ae260d5f622b2cce750c41b12418397ec00a0dac9e06312024b4e06088470581c0c8f890518819890d1f948fec8111c470fea4c8b1e7505e2a470720c834f03ffcf20c9fe4b121fb0c3f6599e3cea0bc321a009281a4f02c960e255fe07f48acb06506ce7511c1c179281b07125fb2043b238fe3cea06896269f1417816027a5931c321a225ec5e22f23fae43916ae584590bc321a30c1abec59064342230c197ec5941839814488d383d8ff5fc44c1dc872b920cb584731e827fc4c187a8eafb20c257520e240e5fb106cb8f06604ea06846269dbfe24604390c89ece0586606ac7120d1e3c17e8041c1941a340d4f034024b1209f06118901c83896ff81f8ac781c118917c827c1c48feac4f1649405096260c193d032e42da10a883890d48948ea0705402dff13c4f3117cbfabec41a782a7a449060edff05e1a831e8be489004feaccb3a81dfc2c914179248e599c47070304417e8285a623f292fd83d38c085e00b382303564191e3cea0c846269c7f66ff))
(k 8 11 0x5888e7a53978027e1e8bc3d14c3b152f0d07a021e97988836b58942018087fc5f1204c3d2f013f6ff8010d004fc3f05e1b12a65a84f3f010f224013f107123f5303d013f0fab05e62009f8b53f530c403809f87bf841b58f45e1a05f8e4a17809880d1e809f9620ff8be240c7f61e8bce50388147c311dca2397c787606796043454128053c3b15310938345023ca2f1520c41a9f289a5e1b120894d2f013fd3)))))
(br 147
(k 8 15 0x71ac240f012d42f010d08e92178080880c09467c0705101e51ec093c0701d3c1280c0cfe98b2134bc46f4458441161010118f2f3b0d2042f072ccec17f7931e0bc04bfa17ada3828a80b110380e03e28b5114ff80fa6bd0f013061d978682a03de86483efd48f6120a520162a02058518f01ab00e5ec23d966912f3b310bc2a05ea22a0a0681a5a508285423898152f3944d46d60c178a80297859451c1c3920c4c832f1640e8305ea2135371144511507f6721c82675831785ea3a61456506e29a1d60ca3ba0ea2706073a40ee61b63cea072f47013f)
(k 9 15 0x2883807a8828ea392f039652f3f0101c013123d3f123203f7b130141e269fa880ac88b91134621d44c3a9f8547127faa8269e025e0b5cb8a290bc52aa148bd3c7280806713d8e4398be473e523896b190d11c0c70d9c188a59c47738105e7b31071908e0223978e6cd19133d07fd6470041155ffe61484c49120101a22abfe27cc11f247598927849f9c99607002da1ea4d9c3407fc7247f301ff49090afff32db58129f123200c2d2780868da7bc7893f711cb5d4fc193de845f84b89562db8b587e650ca7c48988e11c1409f988e4f94502a46d609a7c48a1b1017c918aac826ca7ea306418bd6a1781cac8721caff43c04153c08ea29a832d1068f6a52008b247810384d1d91c3c474c88fc24f0551150021ff004bc298114d92508040c00564bd322a0a0049a5e1a0c802b22c91d363400a7ce41ff0e4bd3e24440c82e34050fc04f40089ac92209978293b05f23b89190d02702892c8a2892f0bc1c44513d87f12591940198a254cb24a178683982c1c64a27a0025f3a00564070bc062c142f0b110442fd1783236978682f0102fd10325064a22f15312c4512f8901c099e809f8be4895a964145340489532c928010b0fd4cb27a008bc81448c8680181449640e02c3f200ac9788cfe98898f1f964468a45e321a2682b820a8fdc4f45a9489a2f15111122f5a8689ac10fdc4f4008283444df6478fcb21786852099ecfc19288a9e8b5290020a2a23a72a289ec19892c889148c801132f0d064f416948026e948a2072f15034068ac7fc2c934bf25668d001a72f4f8911bd79))))
(br 57
(br 135
(br 78
(k 6 9 0x14179d91c3b051516b060a86814a4399680e5e6204cbcfc0265f1e009f9653c191249e5e1a068491907f826930a5351c7b0523292824f8389)
(br 150
(k 9 23 0x311f84e318901c7b098becaf8108b123f7fe88eafb134bf6ef9054623f0c6251f60a8c415891fa7fca11da2c22359041f2f20041c3b088beca9399ee04891fbff4130ca2d5f60fd34bf66ff0c40d0ac48ff4c310342b123fd50c415891f826098bec4123c084fd78bff44757d89a5fb77c91f6188597b09c48fd3fe054c450bd866242f3f1fd815312d4fc07f87fa478902a623d9244713890bcfd3fe054c42f3f20c23123fb01b123fabbd5fc82a179888a1506c48132f3f37d8051523cc441a28d61d9786c48132f3fdb01a2a095146b0ecbc36241d97988132f3f5b06312028c4b407a92c8258909415248317956933923898180082a782f2508942113d1509a192f310bcfc3c088f45f5e022021e1791c762a0a0a8327a2093c3b152f0d08a1ff09c1426869068a5f12038494d09979f8020fc04bd6a1fc489a0a8fc0f7b2484e2c1fa08c6832728e60d142f01c0d028191c5462028be24b55fe044193daf0021e0081c59471d8a8282a0c9e96a1fc93c3b152f0d009c1a287fc450ec111fc9e434be240f3d69a5e62134bcfcbf72fb0f4472f0f42d1c9049e008ec54bc344889a325e620cac44189ac5ac032287fc03228c427faa434be2412534265e7e2f910213012788e064bc7a11af0f604018085e761a178728e179d828a85a2697988222d549642f189068a1796832e6f6008440ffc188e5e271204cbcfc11c94bd6a18c48134d07ea340515f07123f450c42f892d57f8012f53fe0fe91cbc078b20c23a69789817e91c3c9213fc8ef6324488abec0c494bd6a8905e9a0fd046340c87907123f4506468b24bd35165a5fb9f)
(br 159
(k 9 20 0x225e1780f01054f0145e2a0880fcb96060ca42f3f0025e0a436243d83fc0d41b58bc06bd84e241fa08c682f0103625cc4707814418651c2097808682a046bc3624b4bfa0145445891f80d891fad80ca79bec3c3d0895f06520220a08978a9060f11c14150d291ec114909c485e7e9ff05e2a11ed4a42f3f019f50d0888b0712da1c84e0696ad4a41786c485e7f56107ca419da085a08879c83283470337f80fb50029e0ecbca4b4b50c8225e2a20c9f6b90b4928312168221e739a5a8541a3f1141a3f8900e5a078e4bc291fda906118977c8f641da8225ecff00e5a41c487b6a08979bfe8405a721e594f1e8e51cc4c180f391157f80e2f05e1a3d1902f458902c1912179c8897ec066ccf22f2ca792211ca464238c978688e7a0c8522f0d1ec320ed34324ff0ed1e260c8903ce447cc19d848e321ec1a0529832248917d8b4469c033ca3d19cea5e5a00a788e0cf28478f0ed04bc54343d4e8b44f1e97988220ca0d62d64187b83e558e28020c888038122c187fc8320c490d4d0921a32112f890494d2f3f17c80741c985e3dc1a690626394021a209e89306321064fb890bce44409ea4f6594f1e813898302f0f394488abfc830049ff2397a2c2f418991211c5f6730d1260c7a320bce51222afb0bd6a2c84e2417a683f51a02713068a1124ff91c765e9a8b2d2fd84d2f112470d1e8c8760c93fc8f0605f122fb11a79f)
(br 60
(br 168
(k 7 14 0xfe8ec252f122328327d90609c4cbee419410110be527ce41d5832c3123f7b09b061393464192f47394191fc8335608e32072d8b1ec1a0bf0624455fe11e2c0a7960c472f132a49230bd8c90622afb0bca9049493c473a8682f8f0447f6bf20d1413134bc36247e5fb04d27f91e0c238ed3447132f09c1a31448c91a2311a7)
(k 9 21 0x8e3fb0bee43b2311c7b1fca3572f20a51c47b12e55584238fec461ec7f28d79112d6c25fd0b9152f01c7e727b00e723b47c1112555a8685e00b94890d19251e873061788e283b2d0fc765e1d8fed430928c223134220f94228c8fe42d8b1121a0c928266183391120a22aff0bd0603c5823c7ae4bd06261524a0647249eca1611922c455f603fc11d3494bc3fb502227120bd069a0fd469128a0aa329a06c59697ec44808014d2f0c4dde519c347a320ec9fe478305f68d11a70547b0bc4e242f3f05460bd85e2712179f8620bc4e242f3f7fd8b53f4491c1f20a9129fb71f908cc26fb11c7e1e05e8e2a20d525a08bd9061113890bc02b53fbf0c47b20c4e24013fab054623f5505e9220ce48e261685a254910672471337d85a4910712263fb16a010d064f4221e0606494208c86819e53d0ec3b27f8268f063088949062f11e2c23c187a5e2654802251e8784a15491848e30c4bd8c90622afb0239492978536a09c481d8c8f65e9a0fd4681e891fa280e0362c2a86a68c9697ec13fc29478301a834d0f44cbc895599cea0a4941d9786a0d047a32448f506234e6ff00c979d89a2f0bc14410387a38a8c43d838ec17d8258b2d47291f80c9c91d84a92d1341917e2a348a0cb14b5ee241103c448fe4725a23c58c95604e251e0d5fe1496419732a407e6a42fd4ff9520ca7fc3fa6123a68471501fe47891fc5abec832c8892f1a223aa968ca68238c81cb62cbf60a8041789c48ec00534bc3b398cd48760117e8328947a7d3))
(k 8 14 0x1e8bc09b5854193d0f55207a9854bc34194e8b4251e979881358b5802191142727fc187fc8309282a1250897c4820a684cbcfc2f05fb623833ca3d1ac8e5e1e2a0a8b43b2f3103feb11ec22192f1ac190ff8625e3fb05462728b25e1b7e4183fe18f291762094c4bcdf60648f06310325e1bb6189068b9e22813e51786a9c484d2f3fd304fd11cf4b4169e9285e9e0efd454915006158107be5178264ff04d1e0d1409f28474d12464225e1b121689a5e620929a132f3f5b)))))
(br 141
(k 8 13 0x13812d1d6d714026abca5a7a1e800a88789459018a6110f00c3fe720a9e3981908e22088328fb9f37e811e508e228fbbdc51e878320c81951110f09f26192705151961283a881a03fece4a19544f464c4004a24a111358812968e7524919095444f13c51649203044543f91448319c50500c51591260c278291e3dec40d4c44310a18fc8c851194518899287fe243b01c7a24c1a885101133f)
(br 159
(k 6 9 0x28a9cf6145ee24b217a85163b098524491cbc6434193d16a06aacb4a49d7b8044d6e9481203a3978a81a0bc363fe0c82f494dc909ab249b38911)
(br 150
(k 7 11 0x4343b028a826611d98822089d8927b17f5462409c59f808d7a04191d868a8c23b31144511d8cc48a228838a2027e2f902f010d18822511d8a87b190bc44a312026a202073f37e80d2518806bd8cc49122d0383d51013fab)
(k 9 18 0x129163b0d144f42253434894c80414442c9288e1d8c8685ea10d606a27a44888be45a8688e590643494a1289e82947178f76a2c8474d7b891137e9960f544232601c1fe7ba245f67312426a3161ed7213192c8a2e622544513d8c27b89114d09c13470645f67312426a3173e658a209826aff19930a2148c8783292138b064b228b983316278c47e1e0889c5e088c94cfd587a2f04c7a09904da5e1a0b4f4132f31194516b0324a590887fc192f89144510707aa2027e2f9d309e178aa247f1f90f423aa1e80a225287f83d08ea85fb01664c252dff026594f068f4220a22a5fb01664c22380b7fefc00988fd543d0887a110f4223fb0fd567c3d014443d2d4447f6521e8443d08e787a119f0f4221e8473c3d08cfdf87eab0ff0321a3d01445bfe6fb07617cf8a82a01310329e1786c480e09809f8be40d1e8443d08c7e43d088fec3d0887a118fc87a111fdb7fc89004fc31448a27f1f9224513f1fd8be43d054473c5a869827a119f0fd121fa247f61fa26fd4c3d05444df61e8443d08822f72887a117fd87a11db045ee512d5543d08bfec3d08edc7e43d089bee5f73e44ad4895a9bec895aed9487a112d4b5d5550f4237e1e844b5550f4237f3e2d4fd12552d5137ea70ff3dc5e1464c9b6a2783625bfe2d4fc2f8917ce99bf489004fc89224fc89224ff6c89224fcdfb9e448fc891fed87e8937ecf88f89224fefc895a912b5db2256b7e52068231e289fb3f489114ca7e449127f9e448fe7c891f9123f67e9123f4fd9123fdbd52243fb529d3ab95)))))
(br 135
(k 9 16 0x5e0c9e8af2f0f46794b21e7147a2c978891e2d0656a0f51cc6021e1284c32112f5483aa69796a2d19c947f63ae2ad84a17a28045e8985fa0fb5530040f5151c47098096835a38067c67099e92c084a0ce9a5e029e2082419470328e01019478f20e2cf8731920c32d60928f1e41c5e50fe02470248e2fd3d09d4983076ce244ed8d346719d3464225e2a1a0082fa10be563c73004b4265491cbc57c9805ac130ff493478f9f163420103394591102a017305402afb0669d620027feb9c1f2b589e252756a4780c734c8af2846479f83017f80200de857260f95ffa094669f14951ac1973af04a16298960e846b018087fe04509288ee508f3e209ac4bcb8a0649c4aa39aca125130ff8673da3e4be0d140988313c59f064192c8b583136b027065a8ce2f28734d2c8254d0c845248311d3422265e1b120380e021644c2c791ea440387a025a8973394e53d0b191cc3a9280476894d0f40fe5225642cbcc42f036240e0684c16070ce22436d5343d0b2f013f)
(k 8 14 0x725e024c8949912d484f3a00807dd0097f44700a644b5f02009853c45844042f3b04ec7987147b028e1a2a128174a0d04baf3a0bcec1324c27563b018f0053c134bcec54c4a5035242684e0cb427978515b16d03068a2a204c62f0a3ca471383b50160b60c4ebc0b20c4d6c0b04cbe5408eaa5e9a0b8b063834d08f062613451135b2797da809f81108e233e128479714193d0008c9cd9c633ada93c0ce468e39398c8ae2827de85fa7319099e8682528802259f091275112d8e28251904c0b51590ff826058c82547f72c26a27a620944c131102c2362418a2548a23fd9f13e3259b14f08ce25125c508f01a98885a034f2342382c328a3113250ffc48078e41d06a2047e57301133f33)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch481 : ClosedState 0 238 (0x200000000000000000000000040020004000000000000000000000000001, 0x13dd249249240000000000000000000000) :=
(br 136
(br 113
(k 6 10 0x3b8d092769a18da84a2d027252d312f1848a0d095251c30a68c25696a780d2917b6c2d8b714c33e1325b8a613125190c46ea28c6b4810235b16b05141fe628a51e8c814983)
(br 92
(k 8 14 0x1bc524e2c8678d5f24b982c80f7c3fa253bc9c12f78b206623544e29610463f91dd6876b2509a6729e14f5a599f18928c22d0ed2505346405cf8721905111bc1619c551c4a0e6d46f0b3102c4418d9c46d62686b678de502c8ede238293898136723c3f619c444b5e608ffb5b0985ac5065ac4f9691fb53ac8ea271e50844237fdad87ec128c8321bd9c8cf2235e2c8465a3389b1f79422d895caa1190273e95314d08c3c91b7464dd118889e2531032f)
(k 9 17 0x17c6204e5a624a5e138624a2608113478b0b4928228c81139f5ead875ab045c10ff8bfbb16148c4ec960c813748a621382fd182cbd044704c4ff04d1d6e0ee64c4f498140b4316fedda08dfd239060d1403a689e5e4180e5a0bce53cc57c03a085f472f4653cfcb523809c791e7c191c81ff2d458305a4184e04c7310638edfd9f0d1a34708e3ff193f4faf0312f4124c4d4183b99500e2f07e42f4f032b26105f5bc807410bd3dbc49118c41798a7857d87fc26d89892c1803832f5147e3260c7e9204c5f060a20eb42bee7c8a5a1840caf450b00b0626622fb0327e065640ff4eb46595b08272c22f85f19a9519684e7c27184920a3fc105e9e17888be4f83bd06419612b42f751533e325a418998f787217ac85e20cbee4721641898f26f4193fc7356839613782d4807399c82c7fb26134e60c8169a5e0bd4c7fb0e6322fe107410be0b1c8381347988b22d5f2f09b62050b4165e059f8ca7813bd18831058ea268a178c57d1f251924750ca6823e74cff624f083a098a1c97a7c1cad08720147e0e73472d40a0e6a902a39fa4932622634c3fd02de53407125cd1c39d092a6739918c8462f9ca62a92d08c2cbd041909c1402cbdba05193f0178a399f8bd7c05e2895d1569798a781381052460a1342f0795124310b0bc635a1c8ca3e48fa61421613c54f0b68fd5185e310b0ed25060c598280b05130b223052f1115)))
(br 121
(k 9 15 0xc9334264a02f1e9bffacb4337acb4941d6ac165f6a3200c85e88180e722fd015922345fa05eb2d6726ea4494df6e969386a787a0588ad6059e8fe059fde4bc1ce505a9ee5c52e4f4af02d3cbc643d0f68c5ae282fd3d03c165e321a0c82c9202d244c6b3380e169a02c1c0b190f3354a058c97828a8160982c0b252542a1d9cd62a3912d054161285fa1513b58305a6125134e62a489062fdb51905fa9105e0b518a85eef250732c15dd375760b3d2444e9e4f8f470f78a928c878358bd2a3213c1dc8668794a5e0e191520c2a336a483034117e828123fc8141daa4395cafe5b44f096b2e5224a6e968c241014129ba2b463593f59bfc270a89e30fab8497246434a4274187a5e418f2060782c0b3d4194c984f0487aa5b929950640300c9f1ae60be4a3e53f8e4bc34039499ad61ca78d64f23435cc393f978a85e0f42417d1a0d020e73507a25a061ca040a2a0481683065160b4101fee5859e81948066a40b03411c85a39cdcb46872b29e2fd5f0e6519aa0a262a0682c05868544c94952b4e622814bc541cb51e8522f250bd6b2a0283bef24a4940f1e9044b6a1a5e916e605978a8c81523435cc390f6e43d208e4347f152f5f3f)
(br 118
(k 8 13 0x184b61619c3ca130858c82fd07de87ee6508a417e819427e5e17883a12904ff2961204192463cc4ec3b20c0a02d04c45fa91082622982fd411908868196803dd064fc1f8c464ec0f46252163f00b0981988bec14ee8ec193fefa103209a3f40c611d8771e62816260597819887314cbc64fc340d032b917818327663224a088dd5301444be208164a620601822120b29012411841aa125193f3920c1a0897d6c1919fea55f2904c0b41235424a6204434cf2fad8110d8109009816b379d81c868a43d2da0452e606964d50b2f193f15)
(br 139
(k 8 12 0x4c16862c20ebe0fdac316e9687e13fc5acb91ad72c2beb202b8a8fd03f9a10bf5841c643f17a1f9070237a05fabf575a11fa0e322f8bf5a278c8327fa65e04815308ff42649815308ff6b4442c22d85ac05fac20e5a0bf4271886858cd98192f9485f068c817868c97f740c17e5566294b0825130145f96288818584a01a9cbc069285464fd9c0c4942fd06b7412054941cad5581c12d5ac84a1e19c1a4a927e321f87ece0340e5581cfe8c150340fe838ff843c518941cb464bdcc018a80317e80963d083fe52178136397848a82806629ba529a22c25cc16818fe125ebe027ba06129fc1c17e94293ad0b3183)
(br 142
(k 9 15 0x7a5a320c61fa0fca0d7c0c9481917988310c6a4657c0f74184a4031697cc464ec14852c23397d2464fc00adfd2f984a42c18a78822f8c948390602cc4645e060c84c192f979f88f019887e03ca407312d058c8320501c06620c9f978bec188c818a0c1803879480e3b31192d20c6e9487e9e32be0981e2d0703c267e5fdf42188162f09881344142c81cf1bc130bd531030bcfc310c476399f8c81e031f978bec148c4645e0522f989e8c80ea12f030a45f313b0497319179ff78a861130c427670c2521d93bbec059480b3381d189c2caf82cc6e416952c3ba3f185be03dd7de67cd6e9da680ac78a4fdcc640f4a69411188518784c1fe054a6a7742e564642c0c293f9ba593843c16327e5e1a0cae42e4b92d316e8c872b1f74c4bc0c310c60c06948452d31193b91)
(k 9 13 0x1da682c3b0588892509e82433a68c4ee0c628447a1e3113ec17e8442e42c8d041481a638a4105b5edd5082ee4f40c0f20f940705828f4242da05cad6089040fcd9a0c1408a0c8ca4ec071187a5235916ce6e881cd2786afb99f8c883050149e620c9ac4e5217e845f188bf41cab17e4c1a02c0b6b052f8bf40c0f464140d064e5b950d19fd7cfc07834a406b7a0cc423d14c4290c6bc0b1cc66845f1149e622fdab0707bba03aac22058f4c45fa91016326eaac16822a4b91fcf28b9e5dd059e80a221a065a6182c3d4d2288a6217c341185a085b305e47f20fe432dd509baa1efb93d17c3d0511030f4075489d3c3d0887a115b0449a9e1a07a3f903adaf94228447061637aec9e3d1105091140a05817ba05868822d9ea283d0b0519395427f2842cad9e8183d5b095f3f152f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000040020004000000000000000000000000001, 0x11dd249249000000000000000000000000) :=
(br 129
branch376
(br 93
branch394
(br 90
(br 87
branch423
(br 81
branch427
branch436))
branch481)))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, true), (141, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, false), (102, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := OMA.Board238.result

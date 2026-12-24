import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d3d2cdcbc98e887f7e7d7c787674706f6e685e5823211f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100251ecfd1d0ce4827c3c1c726c4d4c5292f2822ccbf31c22b20bdcac6bb242dc8602aad382c3dbeb73c46b5b82e36b4ba4030a633b9afc0bc32b63fa98039a8353b4c3a5cb34164a0ab3437b1aeb0507aaa9075989c44a3944d84ac968a474b666c565a3eb2a143549ba44a9a8287529f42a261916aa5514572a753794e9d8f698c97998149629e4f5f59928663655b5773898555716b9367836d95778d5d8b7b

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
    (hk : reject3 e 238 g 3 2 2 4 h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
private theorem branch0 : ClosedState 0 238 (0x10000000050004002000001000000000000000000, 0x1010100a1118140010100000000000000000000) :=
(br 108
(br 164
(k 8 12 0x2a3193c2f1b11c2e1e2607cc2722385a2e1345e2622318bc6704cbd1c322a360580b473904f2467170f2b01563330aac60f893c40f8572c422fc90b02c6311c390ab1f899bb870b185b3822956cdcc152cd2472666702a66733859c2ff34719c162a82be2662f193cccb0c8aa2bc39256060f81f5307d9c16a688e1cd9899795813210e4bc338184c7c2c04cacf102f0a98568d099788e63670f07)
(br 188
(k 8 11 0x98935987613391e2aa31acd16761315033305d2f1f05c278f83e498b899783854accbc4c8f178a8d83108eb84a157304ccc1f1c8722a0dc54728e0f8262a03894e6ccbc0cac2385d64260391c07770268eba0b90aa6c7121092c5484c5c13393306c8e09e49740ea623b24bd5d04c1cbcac3c0b9d84c5e8886123898ab482f0701cb4070b908b2320e40c1e1983c558c248541f0a17854640f07b304414d44bc54490a8982f1539472b1d)
(k 9 15 0x1d150f8c2630f074562d11df022060f80c2c3902a2636022961533178195811130445e06178a8e8c91e2f0bc74211787c2c7519e7c3c1c038845e2619c2c563e10878b8161d079dc0c979585603e2c4d9c1c83c3a532b12ca69fbe1982a11168e8df11530265a5e00fe3e60e94c5eee560983c0704cb79c2f00cb4dd9c29e7816330bf3a7de85e0e8a87c1e9f39c15078325e0fd22c1307bbe79582f030ac7d3ecc0543e17c12d05dac1c8182a5606c544e14018e4151b0e826033307c282b33878bf3839032143c2b338f8061d04d9c1b14ddc031c83a398b332b15cf6303a16818612b1522ac61fbe0b42a061c84a4b198bc0c2f1b2b04c3e0f8845e06160985e1796818c211178a8e8c83a0f83e7c1117ba8b40f83c5e57660e13cc626038f86090b1878b8bfc3f2018540b9982608968e8372d6716439071a4074f1a59c4cbf642f0cc57260eb4c283a330542c1c859563a5e2e9ac03bb9582f37670f530cc3a108b82eb38ce563611d850a3a2a0580e5605c0e56ce3e198ac3a0723853198981c532b11c363a3fd0265903a9874850e9582e668a058ba471305cac0ece1e35862ce3359c3c21428e82a0a884151c83e14740af0b395815c9330363f7)))
(br 78
(br 115
(k 8 15 0x16406a9878f1533c4bc0f05868380e3f390541547936ac3599ed4960f2105006086dd644292e392107d81d4c0583b38791645b4c0a13e12e8754b078554cd30284c077705a9e490e4c216055d673f3b22c8f04cbc1c130b47d150640fb2f3903b385339076ce2f03126ea62bc434ba828e54c75159a4725e67070f08b2483f84ba07a98495d673b1141c0387854140a93cba6b339d807672b390929a24a4dd46715133f110a42e916ce767e028fc672b0f0056b068781361545540a52029fac87521555ac292c8ac165e11416eace05885556e815d47731948683821785ac5e1786ba85e561ef34ef1a0ebc2d6038c6930b2f3f1317)
(br 129
(k 9 14 0x374a67314d2c358282c2c999680b014fcec663a1987f6e19a681bb70ccb42d2c5b8cbac160d2a49eb25708516a6adcaceb1ab6ea616365e2619c132f1b0134b931acce767e0892aaca6c28425a104b226e8856676df14b04cbccc1f9d83b57331d03116692b22cfc099fb5856696700e531359cac450c81cfd2c04d3cfc458184d9cb406c4c1306f5c070183ede403a680c270a0380c190d81c4cb4ac03ec0c074d0f303b6a7899f978935307e4d6bb543b72d589829b2037d04cbc1325c0cb4744445a242606178d66717f58ce2f490b07d67144bc4422fc5142609819984b0aa9efae63e84d9c0b445346d132f1b2b2147d059d82b7d1788804eae145eae663a1d98c561da783b19a78e93367c903a533b33ae9f8a8a61882642099a5264116ed65306acc2828698b2dc7e086dd654c1dcfda2ba571d3b12c8b8504c7e2e876263f8b6b08a4282898d20e0380a77458995a989753358fa53104161422a98ae0a2a3a4b80c2654839788842af164d25495e4842b189aa97734ac885633b9a46b1785e1a2a2626a2c050bea42a0b132bf105921086ddac5b859781d2096416140500b31132f1557330f)
(k 9 16 0x49835d44c5cbc24cbc4c4419c5e56220ccfa0bd3554ac541785e142a263619c5e220bd8cee67022aa132b150310434b5916ce76338345e0e02276062b0b8220e0a0d8359207056e66b068b89878071fa490a07edac070d170c40c04cc50a0a03896851301b0a3105170f154032b8981e1981874ec428182882051744c6c5405c1e260795992098b9fdd95c0f03cfc1245c6c5be48d62e1e260725c0a3b5600c1e15028e8661aea42a1e26070fae607a9958e6531f4d75a7fbe228a17924156ea1a24db42d0b2f170d649978b8883836948169581a1615b68b89978179582eda262249866069b25e16262a36066964997a481b2f0a4bad69331acc540c5306a142a04c6cbc53178882a088282b8292dcc11530c42a14a586866112fa900e15214227b0505c4ddc07697dd101a0a02834c40d8c814a60d15026365e0f9082060d898360d1704c5e4988a141c1b1481c2e632b0b70a8d8981c05296901c1713576d0f8912617019785e1d1101402a6985f462038147d730fcc502839e54c44314441c5915f152e825e1e05a31144bd540a560b14c2fc54b8143c0a25e3108c998554089dcb8147431089841d3b20814612097818a9b8071724896060581c3c088e8220606416760e8611d33959645c450182e9a6dcec74443e5c075240c6b0b2d667398b8d635ab8561dac8b99857b5110f050fa64dadb8ce1d790663a1a3380666258b42c02c292c332d3f044663a920d6927e0fc165e0d0707d3cd59649fa05e08e61a3a0e8fa8b2cb98327b6b0f171321)))
(br 113
(k 9 14 0x3c2cbc86e17acdd83a110a43a124485214dd839643c26d6420d6bf310f02716893592c07c8a6fc246585212d612c243407671f0520f890e83a07670740e03899783a08b4e05590f007c828789998071f1640a124185933050feb00e3e2c8b34e0509097562c8ff057e4b8dc190507c87e19080e07e6d072f1089a7b181e07ac8220e038c6b34e15e9339849861e111d970acc626108e619c8909b9836b6146b3199c5973210f01e26108e8482b0f1ac1a0e01aea0ece3e0a0380e22089125e8d0662236269efa0b2523e1ddb45204d14fc24090f8363f130441fa2a2424290ea2955071fdd01c122c8fc3c59038fe1b591a308fc2d8d590498905b08d8c29302d1a3e0e169d41636884fc1fe89d45a0e448d899780e0386c7e1f90898262906bcb17ba85e520e3e3a8a4133f091640e048987868424bdf8252b8301c4bdf80e4942916372583610c2563b106560f2622308ec0a1da5c84241095856c2188247d21089d8618302838785e0901c1a0fd81bb6d121131d7b)
(br 103
(k 8 12 0x1e260300a4f130ef124f2b1b03a5615b382f030acff44670ee18393f0e8ce066792078fc0f1d06cee33130062a0184813533599c3c391d050fc1f8f81856131b0ac7e729e320e82b376713cd6530132b4f2fd113c5e1581474159bb3bb83a35a7cee693387e183806398bcac09878566b1781876133f18426c30e61477243e82636563f03c7ed6028061c89be8267e6f872d21e3a320fe144d1f968726187b58130f314721dc5a729a132b2f0ee5639b097e21128e64c391304d7e390f1d077b0448e442d60a1e1799c1c330bc1333930307232051260e1c89a997e0f1990869070e44c0f3b7b1d57)
(br 133
(k 7 12 0x1740e0642c4118c837b25290190b39132f0336306461297b830bc1c65a783a4fb30aa130bc1cac89297b490074b1889f0a2f2b390c43314a580e5e82060bd04670507456ba0ccac05030cc0a26322680682522a4480e6e0c85e318c22fbbb329184612f0725052624481e140cc28a82896150561435c48dcbd040bc341c6b104bc070d297b0f)
(br 93
(k 9 14 0xe82b8ec28328503a59c83ec28e87e074b49057bf310cc841ac10ab99a6c287e334b10485211d391341998c78660cc65f41595ccecd2c18d790a423a9206134fa7e03257d563065f47439448891ce5864df225ce15f4330aeda89104e72d8c0c5406be8720683c18570d4b05603633e8a82c9c8c8396b0e475ec07b3034b2070ea390e567c42c8683b9bec283fc3164a45909ab8ba06874262a512d666ae72620ecb20b0194803330ecb22ce18b266d6ae0cdcc3207116c304cb266d6ae72421e31b2407b192ca4290521a9b56038b20303a5807259f8d71eea1f9f454031481c1d818647507d50bcb0641f82d2c6b0f29211f00cbf10b58062a00ea4030e83c033fb7688371d30cfc55740f00c3a0bc112dd4030e8a8c88a3b0ec742b03cec0ca419c16133f089633333819863b920eb0c0311207926632fa1160b099f8d606428ee483a321ac0c3a52f6064c68f03076190f021469d8ae140c448841910c281e49987e290d006ba191483221851db309)
(k 8 13 0x61184744f031504a15109f8f80753338038f8554d847b310ceb557210f0fc065d03307908eab853c980c74a4240181a1e12413394f00c5e5e86b19fae81e2481ab20b212903c24acc7c735987a98bd1f2497966058f83c1303d9e4fb3730ea2963bd0d070130d071040c0b03816072ca087ab83e090781f3f07c28071f079283f4f7d024bb2087ab8391501c7c228399e14ddd9878254c1f0482113038781f073f670593f038f87e29090d3b01eb2054e44c45128180189a48e40f04a08c8092f43282130f0a745098492445410357334b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch11 : ClosedState 0 238 (0x10000000050004000000001000000000000000000, 0x1010100a1118142010100000000000000000000) :=
(br 100
(br 132
(k 9 15 0xa6238a4c45a078041203874445337128020984bf8ce786e250128a00928070f148f828428a4047fa0e85202a2420f82409088e80bc901074a61480bb96dd85d809fe148e048024a32024ec0b012963007250f04a1e1a1f4f0178142cdc0261a161d7921042f210dd9280ab80a5d3f859059280a05809485e0f048441107928523e025d45afe0e0483a221f0282a010fa980880474010b77255dcf0840b00cccb43f8e801250a62a017f0b094cc6475024b41c0085822091d074ea07424b41c0f82414890642c04a5dc0a87c120581276025a1481c840101c7c167eec7f0d8133313e0e1e2201c44361a01c442d7f1f4f0540786a58521dc3c34140d03433ca0cbc8192f064344544829121d0192ee81d0642c064b7602ae2ff1c40308474543e08474241f0a424345b876599f570eca41306377071dd86ae3b94878693e176635977291f21432114cc0c5d1d01a4203f0d140d770f839764481ddca424140ec0a662f03068546c0f0de36661e8bc4f330305e3d6f01b3e1e0e038078c9d88a0f3e10815745d0987fd16a7c1ddc74442d2c8663b854779f0b190845a19017860599b18b20c85cfe4817c82cb33ede16474190b032f10b4142f0d7400c4b9085cfdd83218c3e24930b44219bb3185bb9480847454640a43c646185908680b1917d064271251bab2618587759098e912520aae020f9)
(br 137
(br 93
(k 9 14 0x130d0843cd50a5142417a48424919832497f092b04aaf8c81201299f19e00afca91cfeba16a144a0cc26bc8a392b124251080ab82f0a4852417d4914fe0aca484245d2b8097e40c1060e574286878af01a4852079b8e434bc7f126035d0cd487a3fc3072ea854705a563d0e64c7f0b4e44c349c8783888fe14852192f08d48375dc304c19178d2221e0b4de0c1c240195d7c750240b2f2901cb4dc0b03a281497859280ee893018e2260983888ae2bdf97e0fd15e4cc90583808ba5784c0232070900c0311174320709042160701c111c0d1c4241c255d81938daaf95c061410a4892061b81c2412a5c2c2510838094d583b1fc6692060ec575e248a64c261b832421da29fc0c244aa157e8a048c45a03e4ae5e6e0a4ae9597255da0e0c81f0c842bb8807d5630a4c65721250151)
(br 87
(k 8 15 0x419bc0d018a45138834640b078cd5c542911466ae12124622a0e415133b0d47006852397695191502ad20a84cad2449038065119097f0640711c6919b701e32079f11c3b098346456ac1d868928f0985df5390e4351c31478567e0f70c26349d878346409958567e388e43c1de4440706495299709f14cacb84d74070325908cb84c0e1d94bb81904432de02d14250329979fbb0663f6f1241c6f02c1e950de09a9331903cf824864fe55757c30464524a0cc26322a4a84c7f7151632ac3b03bc8954702c1e3249924a65c07822ee7f0731b88620c8789b48e202c8e1f9970791915135701)
(k 9 16 0x6c418d9fc1e298526e834280928292ba280c83288dc6c25049cf5d12466dfa2fe3484ade3182ca4255701150567f611a404531a58469016f08f298df3f74cf7f5d11e85cf214857f2fd59063fc7bc83888fe0d8783b830c6ab3cc1b087e2547e33033b85010683d0a68a8e7607fe23999d84c6cb501f9cf850587734e797c3d4184ca2c6660ec26611fe8060679f0a76a32afe0987613853646e576f9c4df38bc8fea2c20cd14c4289842c2612022a3f89472428090a01129071e0dc579e1840e56bf2a1d84c4739038d2021e01c0203ddbb8371c82a0125cf5d1dcacff7429b08de0f0aa0ca6763f89826099c43c1c951f83ce4372285f957f0e39e4bdd97c9406ac1c8948f1fbb838951f83ce51c95078fc05e44464018482a36098e4cf3c838393f53110663c9e8a82681f4774f22204e3c6612fe048443f0640e79b51daf8135e20d343b8501c76224a0893416345bccdfc04b4550984a36298a63883928535d14c64534707a1307b48132d2b0739110dd5315d540c82d4e5cbb31c19b808e2a0d2ea608b892808110c8df76ee022de1c80466ee7c9f5d064d53986103a9aac441500a7c674472802a2332ad204a0611054b4a647c90251c8184745741e5c4132d11070a22a25192b7f2f)))
(br 107
(k 9 15 0x6480822720a63222324640434251fce4ac0c8242b9e83425448842d24ec571a2d238aba481a1e5fa541e7625c844a4ba28a6ee2ba7c2d10dd8322d09492e2210845ea6ee2ff0892d10dd8e22129bb83e415d15123218c3492432a16025202434132e82656922e9c82b0a68e2692661c9244202442921a10a98665314d7424a9dd98d2c49473b1243b0344c7214c4cdf76ee0420d13491cae80854c4d2447392b1105b922484a76094dbe21632092193b14c2cdc3b02276e24a08813190b076324a1484ade937612413109ba5a1ade0982c06b79d8cafbb8320dc42321637833169d8c9286a9cdddbc521b894a24b190d6309410a4898197701a2642253b01a298c924dc4a20cbe131934cbe924216ba027e08949210572149133306e4729c265f0958c6d5721330847110a49e9d821250ac5e72220c821251cb1816ba0e2aa2125184261990a48e62d0b4bce4adfc0c4187f2b133d2541e198984a4904c1e623d0b012ec261ba243dbb2f858133d0136d0b017f2d089012244c728e1bcb401197f2f04c721c8ac3f8bcac6627b2178346f3305e56fea215866be638918c890b03cde331301711b)
(br 147
(k 9 14 0x2c64191b06c7e0bc6c06160f050ae969247819159c978648d85e72321cd58780c9f9c8a63696220ec14029fa48482209124164c93b8390848c808160893c3c4f00844fc1f89e1e221f859890f011901c5d279f9086871110072c8781e4202320886819893f8d836063ae32039f8321e22725ef213cae25808680f0d0720d4b47838882f80e0f4f0d11191061a0c888244701e22091907c12048083da811538f0020e574b050440206804010887c48120f7f00c0353dc41c7c0c81c072b01c0f194f11392f75021048c8080f03d6404141ff254c29888f8246f3ab243f191d41e1097cfc14041c2980c7f192f0643f87a98a65e223604f1f3f110c833092100c1b1cc0cac2129821bb084eabe027e038482a4c2819848493305088ba249cc5e56fe198ba160206072a62f2b1240c844bc25fc34b6934de00c92fe16020e198660a2482407210bce4cf278a7763e223b93c17774f2eebe4281c84770baefba02dbeec7c04fc330f52c890d034530e4fe5e56331117c6485c48920b7f011b2d)
(k 9 15 0x1487f2b014fc1b2f39030294b070d868290bcfc1c291c81cfee61d9fc0c7c0b41dfc030fc032d148382848076f064060286c065a160c80c0db70661425e181a3b2145e09590bc2f74b4fc019780b03b99680e1e8bc2c06e1f1785ee80cb47f2058f4076a16944961a0a520202825590f0347207d64930a01524728e7e00a4f014fe56930a124cc0a015703012018f5241a0a3b92a890502c3405b4816ae92025200a120b4ae169582a49780905088690a5d968092d89124830280b773e02b196a0d24ab9480838de1fc22016f014fe014f858933f9795838de3f93e021608892394702492fe560618c142542434ec05c180b63050630d9503b7809480a1109611238fa98490258c14bc3b0284434129242cb200c85490ccaaf85a4a89386160257cee0cdb0c80c035905013f5d2107c0f83c0f1d81828481e168c90305093307c830388803110893b2900c1c24291f053d06f1b07888038a4f41407111f5303c520ec0f4f4b03c44fc340291231308c20f822986c0a521e028571482a58683aa14cc0c0e0efbae252038a43403079925703ba84a1eda8961a1e92c3ca414040ec0efe5a0cc02063a8b41c3d0680e89012905090524a7f03b1c81bf9682b30cfd748e3a8387a092d44b0d0129051f6300280ab8de561e07cf42500585578c95c24cc428490a0a15c2c94040cf11d98c04926ec140503c446424828a6728e7e0f83c7a0ec227e1a010705a0f258f8927a048689209096121a7601654955d00b1207838259700e0b03059fbb2240e0b0ee0edec61064a05bb5701292145)))))
(br 95
(br 107
(k 9 15 0x755e410fc1fe20343c07abcdc74372081aa83a0e868987e1d02ca2621fa483115c3c4c342bc484c0ce415c6e38944643e16058fc261a1e058ae26721b86e8e290f55c098f484643d0f4dc3d15c4c84721a3a155925d2b85912721123963573306e8e290855e4c0c14448987e92288145d1f51c347d00ace8e560ab054706899f83e91c16ac07a39b819c8315301e3d470506ec21308e06238982834e474440f0640a5ea08185118867471f11c44ac1440b922f74574ac03ec7537516f0339126066791cdc29a3bd40a225d80a13ab027a29569184de5e818b4dc6475fc0ddbcfc3f4917a522388e0b2631224fe531685a6e1483f24640851cfc2baf624715e95c84a5242c0657ac62bcac1615aaa5c110464c151cdc498280f13388c81692420ac2d13197f1d010ac28dea0c560200ca48e820a432c6159f51c1437a082c1b98cfa8e56318642d47136d03c56124ac263180814830a008c67d051903c18cad5504127c42caa020dc2c568504432fa0a5a8b44d1c2890432bd1b835540a0caf5c439864060a0120b194c485602712412b852f4921d4dcbace3a9f4c967045e2aa5d2b0aa45e4974ac0c311982d11189589a3841631752406239581a06a389b79c81cc79442b2dbd0820b4a2721680e7deb7871110e482630a07456aa16898bd0b1921109b6959ca38030522cd22605956691301197f1b)
(br 132
(k 9 14 0x15e02908cefe07c48ea0a555046f1d082de36060297a29a244a32020685cbd0c808931700908024a0cbf8e84f8641424333fa08ba57148ae4494fa9d431ab92808188216833ba02008670120b787f33b08bc182e0c92b8801470c828d8582b9b84a1b8fcf87438a9b38884a3614eceda338d85a12cf8887b38cf8ea9f671f1719c9e0443e9e0bb3f8bf80b5ec44fe123f8e83e527a0dcda1a0dc4a1e01864241cdb443261a0a7f0e64110954369def4cf066e128da1210c9868b858380f0d0f81a2b834292b92878033a838257349948f8284f8393ede3efe0e9bc6c3f886f41d1906e7fbd0397a820c90b780537842050394b9821631c5eef47c5c3c51c2e3fae98cf66eabde8ae2b8e8186e00d5e3a0b37909fc64056419dfc6c3aa38443a3a8441c89038d8680e889fc647f070901b631fcc4228e2c8fe36de428fe5a320c8deb2238eab80801d3dfc02de3e3a87fbd591ec89631b0161d210eae71218c23debde097adb7516b68689e3598caf122c9089efe323d93d12221685ada16b780cb196832123598cbd7b0d751f1713)
(br 137
(br 108
(k 7 11 0x5d0a75004b406dc45a03a20b8f2a60480e825b7606d26389e8bb38361e9bc3d09c28b8af0140c26ea0384cb4246b4286b71164d2bbbd2d01190261c9ae1437795331413d914c4a1a61465846f0124cce0339fa29f55b483b88391a44c0e03cfd5be8a92b0025649b4e88e5190dcd1692dbbbd11)
(br 129
(k 7 12 0x315c261a0ccf4060ae667a2b898682854e4974ac77071a49f2b612f4667a08f92560c8ba1a7a389a41c3c1d51d925d2b1e8185755a386947053acd20e3c80eea1a2b9989888560642256c20fa16428281dcc33b88320a0706d79e837188641af21c442338581cf4070d9f6f0148b1901c44790d1317)
(k 9 14 0x68ae148c424921ecf434143dac95c410b2f60a62029cc62c604d1c18edaf5ec345c550285d1495818053195c0c2dbd590b46257490118cf65704483496902ec20701cae0a019f00f5305c1e0e8e4181dec2b017906193418b85d0655c2c3da494d7a56025212e2ede0f03d540f1ed069225c562e1153611852606b79260f185260f2b11d4ede220e4980e14c9848121f51d240c570ea1a0e1e0a1f926575d0ae8e0e0ac532624a4c220e05c537a7b83551268f2e5d85326248383203633d8b29302c1d5c1405dc2881c510385607837b170327a0f65a293d4900efa14bd848282b073d8932b550aab22b970ac1406bcdc0195c1239afc5a090a4322cab81a4826510d051c52e1b816074906c981b060360c0c95d786e0581524590d93092bc1906b897e0d053d06e1919c35e45712e1607371c464591e81c367dbc730c877790d13170af2e2b8297b262b8e213bd592140b2913e851482ab81816070a45a0a7b1eef4ae922c82cc903048520a429921e26048c60ee23202420b293574101cae1e2a8140d610def6648343c1c44148283d98c165306c2411b0ac0e5385697af022aa9712422e3260342c112b83610117b791f4b2079f6f1701c3483888028388bd89f148587b11075706c323a8a4827b03630125)))
(br 147
(k 9 17 0xb3a83868192b87a1acc6578917ac660ab93c4f7d390f470d3302c6775048ce354cec60e3e0fa67390ea72321821e7539570d330500c36b48ac75168c83819670196102d1c9e567202c5667bd1a4641c7dfc692242b0b5a5fc244f029d442beaa4c993531f03c0e3a80e03ba87c48684d3a8389e7e1dcd1168395855a381c1447038653cfca915c143e8ca787f58575108e4b93edcac7e2ba5c9eea27878c832853d8ab3d9f83c7567472b82c58072b047194f0f6903e82838323a83a79f8697101fa071a5f51c470eae6bd077b0cc8e7b1edf53c3c34e444030f8239f8f8c6065a078532100dfedc3f01968c8052dc42321e0246401a385a0182b18a263bd1f3f5915c3fbd0b4ae16b1818121598dc49e058d259217900e140b3f968c84f49c48325316bf889ae3f13dbc160594c0aea3e0e0201e0e470d05a56690b462117b0105316a3858560f0b42d8c0b02d74c42b0782c642b078882dd651ca9070f11c2c362438a98b4166dc5a8e622a4ac16320783253169588bf82dc289c6af5e145a0a0c89a0f52560d391b01ace6c63e0d01b2622ea0eac63e134eee61a1631889931118c7cac1c1c94d8c730d05363e10448329b1c481a548f58ce4cc190e444c6ed3ca14318596958d803b1b980e930443bde86bd80dbf636d0b37a01d8dcc8b3058cb23206564735e8386908c1630885e83b19ec0a3a8220e9e1a7201dcc3295304590749a397e6b168050681ea416e65482c64935d9260747bd631f3f17)
(k 9 14 0x9078067352891823e68878290f93070501712390060a4a362c82d0b37838ac523f164361f9c86f0d5e83e88b86983b78032d0b03603bf06c065a560382c370fac9f8320386ef406521b8780832730de7266b443d6402878cede5e8025a160e0d80213433120a0e03c15640d00bdc2ca40105c020e3900419055905c1f008caf42cff0c038de72531700e1212832721e0a338d6320219c5c090519c06ac01472823609414040c571286701fba08a52e541f0180100736246c4487c32030b0f05c370c4032d890103c0e3e5600e6e0201c0ab2008142c7cfc390783659291f81e1b1c95802411c81c58721bc17a60e1c82cfd9d1c25c2d24720dc3d0fcf8b42c5c3799ac90a00924728e7e0282415d64152449858af05591703e499c52e921602520080a09592081495e5c04471491229570549224573339031244924c3414a48182414fe1c40ab21c9e8e205490242d6f0d1710605930522d2b82818ae7102a48083882090f8592083868525723a492a096030714cab195c1f0789224c981a382841a4c2ca46f12412167e0c924053894ac863c30cec72a1487c6f0f9ca3838b8490b03d645911c2e5d060c81eae1641606c60a020d12b59058181f71077f5d21)))))
(br 101
(br 107
(k 9 14 0x587404010663a22420840c140e48263be0d804a44b0c2761681bf816b98746bab42a08d80f290ec747e850fd2c1b148fc3b5602320cc0c0c81bf81a1f8663a3202421fcac013f1cc74ab44818561d01e8a1f3f1040f7c0e62433210357004032129056306c558dc64041d83c3210a48083f8cb583402361600822190f0640a379c80f190a624046cac31068d5468d8c2fe30808c8d73b43d74336f25466ae220d804108cbf858221900119330643f44ac740f158423195c143195e24e4571fc2dc1633b330210521432fec6d604484720515c623f8c8dc6f2e95c44ec740c15828533b474ac4424f6a5408ec945dc955f2558c0d4f3b0c676378e83b190f03422726637811193b0657c378c958de1102c333b194f0343782c853bdd1963013f7104fab1106c2200c3aa28d05df027869c9f85636022d6763f9c8840c7f00d1a223ade00d3c4f830fe111d53197d)
(br 137
(k 9 17 0x821d8a4198ed055cc4290ec66ae420a0dc7632309058c42fe064ec3b8d209842082988d84d6305c647bbfbe836f603637177b01c147b0d184366a81ac22e330618406b0a345dc431a88a22e0b266a2ae0a620cd5cfe2b8398b2bb98561da2964c460b1964645c843c050cc8417379266f0700a7eba02146cfb791aba76075f2ac1ad60381703e88cfb4ac050fe0ed60421e07d14abcb489f0f2341c9303577127c30885bc3206348c2560c9bc2e3583cf80eeb56fa0e4aa24c5d84ac030781e211fa35bc0f5701e322113edf062e761580d9f61035bc214195c37c18d2e61a4f9cc98423715724720c868783bd888111912f7633210c297ab428d54d429682b0301dd45a0f20c2b7301eaf54149702805450cc595c054b8190b18522280d8c2ada4c6c21a5e4dd199da5669cf1da760cceddc56bf96850666bab3498c8464066be7635cf9a5bc499d9ac932b13ef2d20e224280e221990803c127c520e32aee20b88a1b01806e26a914059481aa80e0f0ea0faa0a0ae4c067ec603c1b3b1be2d3b34b27572c37dc72d0607aab0a140741908c80f108586e190700c3276ae0c9bc3b570aee234aa80f690507117b01)
(k 9 15 0x31050adfc13414ac20b9858d8074b0b80e03051f1cc4f1b1cd062e068a52c4d12c735131050f2dc2b1fb09ba61290a47f0a1f80e1b1fc0d3407018fe14b40b1aae61f071aa4d2b058d8164d030501022010d67359170f0043300ab818570185a220244844341c038fc441a0041c06165ac021eae00a7f0bc98521759730c8722c8ec720a7f030a4193f038160602c6ba4214c1c6b030447c11008b5819d9840f3e3dbc87b61290f011071850a03888cb88522b8360c0ef6020de1a0e030e23203888188280a66b2ae1e0b88b192b8181a0e3895c1a5202421040e562913e2c296b014826600c5207050c20d07171f01c620db0817733790857050b8a6051bb706c7b30d76422e16a590bb99082948787500aba5636016376e2bba8182b75071ec0a01f67603ec1453213a44205d7bf0d5cd3a838b8420c98442561083878ba1dc57c30f61113764495f0c842ca4058d142d0321f170e6028a3b0f0212ba2807f5b088464419086883029d45ac6308c8d80858534b0316b570c4a4147318831c13e9cc845c014732117637f03c07948280d7b00f7d7305171f590a60d0f62e526f1f27c014a58c7111532a82e1a1e0e062056b3b08839dbb1bf83b6f5b8163b9f3304fb7815acec223e058e1636b019713b20814cc6c19318bb7b2b877d7630328f57319d948ae1907505574d25c3257210b01038d)))
(br 93
(br 107
(br 106
(k 7 14 0x4d108686eeb8689a229e87a1a1e9085948e4011d8c61a0b0843b190e444cb0f5d43191f54e4344c3c330cd8c44d58f4c9210b114938901e7a1e83ccc84ec09b27126672061e819898ef547a11008320d08c6af8a21e8ed1c028a1145599d79e9b826034cce231a88268faa0ec268e2272046fc3d0b064221e5f9562280d8fdc516b33211d)
(br 82
(k 9 16 0x1f9c80dd51d04c16058ccd57d2b1b02c7e333e8fb9606034742d030904d340b0e8fc041c87c6f525109a1f12114ce6e021e825121b80a981e9b8e83e14c026e167f86074066e299cca80328878a23a099583aa6fe05816011d09afe56208040bc33fdf5d0f41b0106c6e3a0e8683db560819560f6fc0c0e818013f0e80cb41a0f9144072bea0fc1f0f0e9ea9a38361059c0c1b1fc74011fc76af540f02d2a3625775563a105fc3edf03016360f1f809e87e0f1ac0cab288e908068980d3700859f8ea19a0818415f2bcdc423e9532afe28808e848c876890ed040d35c9a2695a282ea29e87a1a210b0111476068842c208044106434193b89dd3d0f08be23703c025600b2e24af368568a337757f127a362bd2642158495e20a2884f4741d88a3a3ff0afd41d9072c421e3d0329)
(k 9 12 0xe81e36ef9e885ac1e99d7e13f503d4c7c28878df6b02666ce06078e4730b4046c6d1cb39583b5dbb876ba2b04d9cfc108dc0c0183cdf13390027e0f37dd3d50b563a220786b010f467ab1b0b19c3e1b0443c4c67ae872d234b5826ce3a1a03a3f5d0d11aa6068043adf851114c06c483aff0a32148961a1106c06320d832060c94c481baac741d0d19210a4960c9580852098e82c660238a293701a0927e8ccac6af90a2901e1b0eb483a1a32d6e21c86c1a1c8ce6e04c6c3a1a1acce06068d22b1d06c133967ab114704544aa818360d80ccc130db3856131dab0ab0b1b0116904d9eac7434159c80c1fb39377c7f243f469528d0261a7e1228878eac91b87a2a59c242c4f9e9acec0c2881e6ddf6737cd2d636035928a2bc24dc517f1d197d)))
(br 132
(k 9 15 0x3aac8263eacb9b1878d6019d40300edc170cbad486b032d63090fab2130ec75131d41c241cdf45c63070f1f003a2966fc890384c190eac90878750428a2e3a8433e18886dd643c4d1141e6211d64846d268da62219f1126d311e831775f1bba858b23716514972144c84741dc3c93135145e241e9dcdc1eda9861e8a0c4034dcd3bc498642165202ae05cd6122245c04091ac3c1e94a140464031bee6bf02c7a258662401966ec85ac3c0c42cb28a2c9be53123257e16591d49529897b015705a229fc423a061b817750f4a5140b1996a531202164076e4192ccb1eb9ba8b2031b5127a018f484a43c4a9482e1914b5875030f5125352227040205c3242d600cec7a892907c8065a12c682058d6632b8e80e2248aea2e0e90898c101dd4521cc1dec6eee0387517136d16417131350a17074502eea2bc28751932c5c4c74ab80f9772394c4878ea4d09aee470f03c572ac5dd44c4505785890c5143d644d18884710855e7cc90ee26ae449145dd423f4842e6672d042453a8dd12c67b1dc771089a8b8622caab948580819770cd2abe6b04d9c2f81f3820c85c77077501e4b03e41d12520996b18191487ec4b0644b0714afd480e5af612399141dea838f6260f62eea0f6631775070905c59070f007cbb9ec8e1e048f41c0b83c9a07935158d64a47c340ee145a06368cc3d208ce7606298341c242a4f514761d8344c1ba988a1a0e1e2e99c4281ddcce338cc5d03bbafb88079f33be92a475704fca83cec26ee64876ae07457b1d11)
(br 137
(k 9 13 0xd5f8820d24c98830631866ae06e08820d0b94d58320cab9241f6aca3822d0d13066427f0fed615e66ae422fcf52d470c676521d93e1cba99ab98a0818060707a7221428c83d3900c855c730e464625f87a722157170e21cabea80e9a03c18734738c28fa1c9888a3985511f4730e72c1c2e1cabbd868790a018528a6abd9882945631563142abd7c070c5651407189b80e8f288b21303215701064065d429035f00c858c3a8df74a201eac75517d01c211307b897e2f8c8269216a2bd8685f3590afa323a80635a5467440300c66a45ac6fe1242842ba1906e32217d0ba8a8e1ca4d5c2d0dc1a8a1d64c060f2d45a1d64e141e26720ad74020dd4d0a34b587e956707710dc04c1dc40f2144d1ce55f74570e57e2bfbdb86e07f260309da9cba80e0301c042b8ba934bf2899cc282fca838024985f95130083e08260185710568e0e4ac1b13c90ac121cc98ea260efb56038ae2bca807757d01cb4dc208183d925701a1e01074515c82056060f9700c1e761cdf4c9852b89a381e4983e9c931307397b11)
(br 147
(k 9 14 0x70f4b21e1ad2c2e31490d63244aa45ac60f1d40c85a06aa3d63070906b0905818092b05812ea0e3e0012b1b0012b1b1fa487b47038073f6b39850021b338f76e00a6958073937c7b8b493f2d0e4199c8040c23a141999d1e4ce48507d1d24fc0101f018f9307750336b1d404333b0307cfc7b1e9ac36bfa985f2b3d8083849be691ace4e200eea854751073e2358e41dec3c441f8b83f070917408c4838c67b1ecc6722e1e0d88e960911cf61e1ecfc65825ec3c5edc330122e1600802160f9523210915c4f612319ec5cfc0441ea4b21ec44e4319ef2c7a22848b87e081c87c64010f8b9f83d0482c2232658f44509170f12c4b32c7c5c0b268080277090883ba80b1b09a12084042c1c07d8f74634b01decfcb434008594d3aa48183a81808585c4b2c982721c8be894b7501cea3b1cc7385359c8888a35ac96e393d0681abf214e4592133171ec172cc280b8975010f57)
(k 9 14 0xb80e030900e2b12d644b311eb980c3c0103cac079d82cfc3f16a3e16208787f410903b70042e3f00c2c0300cacaf0f9f8480907164fc23c48e41eb9bf95872091a295345ff2c893f84a08187e08163f1891203158fc0403158fc7c071fc7e06125a0f43c120103c3d0900af81e0937224e6192240e25858967a020f6243212135640e191f0d2901f2b85d643c7e2381e21624cd5c0c032b8447a1695c0449844027e4484868383d01b18c61a2485c1e2481806618598624c48f41c055ca41f8680f677f01e2b149e8041a07832110325b587ece8e058067f2b002090d3f0d6063980d2c177f0f006163f9583e01019f968063d144961a52c6018ce012c88e11030f575d210017b310f8310f00e3da54f4a40602ae174041e0ec3cfc090f8aa1e04808390a6b37d7c8e2ac1df4ae06220fc34196b02e1f7f6700f11068381a2efa00cfc52bb003dabb2b00dacce8e078020e07804a4058081ab9082e390ea294b0c4425a06038ac1094ab8173f09aea0e44873c3071e8961731290d0f03d988b878ea0e4ab0ce26181dd45a7e14d64077503e24a47500e96038b856158b81c3dcc032d7f1f00c5601858ae1e6495c2e037549a0eea0ae9a210f1586b4d070750d4d0341e62210b11c0f0b8ea971605c1fba4b3de69e9480841033a8d60106948060041dd40101f5a87c48960e1a53521481c3301cfa337f032d096345)))))
(br 103
(br 90
(k 9 14 0x1c818020d22838721242f06069ca29f87209a5a020b405bc013e8fa1a03534fa5a1343524243d24dac13e0dd4345c1c378923d4b0e49200a6872737d2d08b393d172b1b00237cd29e32360d2327a72108394fdf172d4190fa33122e6481c4f190b9c868782e490eaee1a068b40d0345d3c649bc6f238b45e2cdb01ddc3525140d0b52493124345c8413e162cdb6b075074b13c3c2e1a727e261e8040640504268681a2e261e89504dddb4341c24099cc1c171b53e13070d0f8d12a321303495192bcb8120c8b41cac0f0320d611dc18de068243c035bf042e0684c18389f3b01cac046c9258409012ae1e760aa1eae02378ed4e03da5541ddcdc7d01e570b9d883078683cf8078b9dcb84100aa98477072b077077d01d24fd1449208b41a06898de0f2f837a4f04360c60868b44c1c0d1f8621e324b84c970344e357a0076fc1ab0c25607370dc35f45c3d40e9a5384c3c13177957211f5920704c9f0f3e8c21307a4e145c83038f40b839be691901c2e1a260ee563f4707e76320637c5c1a3e9b93e06cb8c8797ec49e49522683e7c68b4c983b980f9f27c5503e8c996a1edf8262e208dc0319959757391d)
(br 87
(k 9 14 0xe190653c4783474359c806c79832abe17e54f2ce6b1d190047e00835bc0c8099c3c3f8bf2b3ebd0d2320d791d0f2fe5a0e259e40f95e8bb881d6262a1a3a0352c1e378ce1e5e8ee08de298e43c0f1d9f2f4b41c08b169e1e2359c1c6b2359c74672b177d007c5c2a76927e030b51a0e03cac2ac1ad6ba0aaf4f2d2168540fcbcb381e20806dc2a0183c1561009b958ecb87e4781ea62d070954792e1ef2d2478548f1936e32150fab1d00e562dd2c8b2d14c0267153f0fd1ebd23c2b563a92074450fab115f5260e8561d93071701c6b1e59c74344c0d07d5335878ba67158edbaf47d038352c3f0a6673f171ac1f84c640ea61e1b8d26710577d441070fc2e0f191042e1a3af21f84c061d0a67e1d450741cb43397a22d58efa9ea1a2a728e0542e1e03ce40c2ecdb3ece0d237794fc78086f09b383b8f1b808783823c78138f25c02324f83b58130f15ab1771f7a24c6209a5daeec4783c9317132fc1e173947791d57)
(k 9 14 0x691300404db77cd256361e8cc02061249e248de9ed2261b46e131a0e004acee628657d765d8ac5f33df00e722fb3c56026e13467a2bb691d01c061c8723f808d839670300467393f1501e34390e54c027f07c72ce0f8ba2b3906c4f8d7f0923e199cb3c582a1fa48fe1f8fb58661708a720fa49fa9ef8269c9587266d244868980e4b9540e021d8066f410acde0e8a0189a8f7906e69cfbd7f1a49a0a9f8074d054fde4bb2e8665669bd391d4706b0e8c83a6efe13c4c0f1a0d2723a038680e1d1580e1d697f04c0d0704ce53ef5f407004062a0ccec33011bc1e34070680eea2f87c077f6f224bd5f05ce60ba999ce434debf9583917c061b15278c84f1b6f06c722e66260097a7d0711bbe1bccef57c2e9d81d1426ae8260e726c8040e37804006f73cdc19deb4e8bf8e8038e84c3706a486e0d008abb8721c81c1d01769b959ac0d4f074fa0e4ac54394f333f71)))
(k 9 13 0x3a258c442066f80cb21d0106f3dc50c83ad219c0c3a31df152343a0e81d7c241d068e43110818620cbf8080d804f4641d0d80b0de2808ce6b393115470e4391709a330ebf814af86b7f0b311b030fc05bf8e832470cc8e76375921e8c8583b6f23864cdfc0c331bbda4b2918296321582ce40b7f1b150fc03330b817070e8322a81d341545464cc0dfc24032143a0fc12322a0a826f401a242c7e96be0183a6600f2c0ca59e8c42c2efe02c610613070e8080e8d0992423c792c127604c1c02f0d2a8a524f84c31108763bba898584510a542ca634043403868133d0e80e03c6874261a1e0384c3a120c92c41c691a0f1389114134686df80b03948740b2cc69b808bb2901c038494868520581e0c26025d8132e390f37647131d21170e4490e9d81d971c8b91a3b03a5a46a58d8182e0f41a96178d06c0c908b8e878254954b0d29034fc3701c36343a761ad151a18864745c2403334ab428568909d305c12aa6f8c612be52115543b8ac64ae1582c7652be3a2c82c52429e69f6f0165a05cf8c8ee02cb33f76955700c1689295f8d01417b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch39 : ClosedState 0 238 (0x10000000050004800000000010000000000000000, 0x1010100a1118140010101000000000000000000) :=
(br 140
(br 84
(k 9 16 0x16625491749e72098ee5607406560e8344d448e078e4069e0a11cacae0681305394f0acae1ca7c9806098e88e0149e1a2672ee2200a1151770a2460e834157461570940a9e012961102ae95cc61287a0d054fdd04acf5d0061fa928b184a05579509ee13d15c2bd9ae8ea39d813190149c1d01a4a72de0180a3a139c86f1d034e40716be07472ee0787402a28981a11398b2b01a0f0ec7405089cc5ab83b0443c724a076ee060f08e220d39054f0724e0e83e0d3907a4e11474720357d900639c90955d448e0780c729e0ac66602c7612198183e24a9954371280a3e1aba0940c12815143c25492b0064a1282b1825034f91002dad49d792188f4ecd923c629eea1a1e8851ea287a3e0a0eccc940c911d83b332524461250f914343c11cf41a2608a1fa93851cf4250d3b49064098686285197700b5e02954cc05069da2853998ec6f08bbd68ee331bc66113b8b01b26089dae9b8de33044ec31a91bc6f931986f033b510ba0cd3844ed849474d41ea48310ec64b31386bb8323786892398681d875dccc66b4490ec362cd57c1d0581908d99d876be0349caf052b0f4169e6e2783211774a8564f913041a190ec44d40d0ec44195f0de325602cde329e214642fc8cc341dc794444d6b406924d49e0c9244f1bcd444ec57160563a3baf1983b330d632501)
(br 78
(k 9 18 0x760a7a02c159c04415145b04414ed4c1d8288a82026eeb6414886a91f09d8147a11554375dd8d16766782066aab617cd446822a8f415cc3507a8a0a41670316a9a619e8af732988806113b1cc07c44ec1145535b14cce2a9e85b1548c0b82533b410f057154d44c353d33d786a0c42226b62d450b75d0f4d4ec3d0acbaa611862233567131f4915c318c9d8149302f98b33066ae76064ba2d8158f543b31775f044308cc18626108aa95e1105370c786139075e553308863e13ba94ae30ae9d866c31d876c33d0eeaa2e95cec441514743380631a29f4cc9c01938ec0eea3d62ba2898896801fb571353110223a1e4c4772e93c44aea6761385aae66b60b51406570f8ae1f2d9cc73abd502c669a338fae622cba766c89a988829c8ee1dae83a4e3187634c2db4d32ea2d7c64d41ea0844b43d02c7a32110501)
(k 9 18 0x1296115b13841231384a2719c335f19c663b25410335f41090f8019141a664e72960741a4e074855312c05f8eec18de0b22ced7c6494040f8e44a57334881d0183f6482010cc1a19ec90402be008020d4d4f770ec020e40d1f3b00ca92ac911495269c8949c25007c272ae660aa060125910fe804a99d83202098090d3b00ca85311434ce1e128084a0723a63992a2567009018a63f2a25a9169d84b221c9225103c7209a92093ddc130e41f5241097369c9509a7203c908a1e1d1c84a064e128450680c4ce55f84cc058647a0d5f1280ee83a0320d0104858f57c1e878be128a079287c2b859ce182b180c66637869ca59383d3be1986ce19f0e2c19af833a92b2440da967ad17c911981c9399a47643b094cd22a21fd0e4129101e4a1f1c87f4333b99d7f0d8c142d84e4a56922c60a0604e66c3050f00d632508833ad31829ca7be85f2d1dcae5d2583915f69f4445d01530e4024f660657c0757c643b0eb1928c65f07804252f98c3d010d0941e9b80464749c1e8cd7c020f402335f491070a248763a01dd0cc7a0f0ec7a921d8e81642b78f4057c6422819010192eeb1a081f8f0022281c284281d6977746445077863e1cd144a0f5144a1e128e8ea1d818f807758c066a48254905cc0c8f0f4643c1ea1464740982c7a3202be0a0c814230c86845a586632be05030261a398261a320f464143c3b01abe32050163b1925014f35)))
(br 139
(br 130
(k 8 13 0xa51b059840d874d45a263902636254f026392d06216610a5472d0e82d0b11c746c4c8c09446195551099abf81b01e36fe46350360db1b7a2ab1bf9683613d7417fc436bac6529751dfc8c19350b410098e826728e66129a872199683a1a998c85a269c904538e5bc958dfc1c8b40f1947064d40e89e66268d7d0620e8b4827a8a0ae941efe159c89e2b25631b2702a878d8cd14331f066320ba832ac6fe6a8441de2ca2fa12b181f1147552b1528e11e37c41fe558f2c789fe34ba7a0ce346a0eaa58c242c1c8fa3f8e58c6cac1f444e452b1bf8e8fe3fea84ab1bf87f2c1216114b42ba2ba88e7f1d18c471139331305)
(br 137
(k 8 16 0x77330c48a56610aa6604554dc8a7619898b62d39022289a8c8225a0a26ac208b334691bb8d4ecdc3b076c26a8a0378d110666aa2764a09444e5c4131c825710cc64d42b0ac713d370f5144a364e128660d8ed14728e128331b17cec64d5047d144131dc6b891c3335483960963012235c444ecdc06c5fa415d0255411c44134a5711cc652768a388563b634288d3b11250ae1315ea82b7123889c8284597dc48eee6b1c4550991676326a025546f08205d504d29d81947136304e2d11de8d695294b41d84e94a55d23478d0e40a1c4c60a2389858e163099988e13b88aa28938e45d05630f0b4461c2aa138b0c517dd9bc975c428aa8325b1321425612704baa090563a52b7f)
(br 74
(k 8 13 0xf80f999241eb78a760aeda2d8f99898e51c0988e725a0651c27998983ac685e58e56ccb357f0323f92d1cc6b617c728e198c616fe5a03c766d47230aafe4705d3b198caf9aa081f951fc3e0f9e83e1f521fcd47f5d4136cba9e36825220f9fcad31a2a2cec7f1fcd4ae1d8c68a0b58c7c5739e11143e11470443e393fa7899985a3b003f3774f5140b1fa91b6762d4443eba8e488127682520f8669f128763efa578d05)
(br 151
(k 7 13 0x6d0fa383ee216bf866114fe56360646afe922619a348d6d03c668a7f270cc364718dfc1e53cc6477f23244951983c6c27de84533637f27032be18816960eccc65fcd50415426363b631c2aa70a2ced1c3531a0a342e8d8570ec658c459da38329e41330363b058c61ee2017b2e26a54a383b6341294502ba927b882d20a6a558dfc3314891550b03c47333b1f05)
(k 9 15 0x1b4143c7f32f5462029fc242c410286b220120b1a3182504eca4251c8364e0e444360c9c4d53c491b46c189b46e2d1c3911c12acce5c42563a5092a2162cce43dfc22d493c8e0a561fecc09bf8269625829a85a250123e5705334049bd3e1286cd62cec1f1c89a88050940a77169ee21196d660280a3b93cec95c63431a0872416f06a8e4f06a574727907343f9686cd50e4c51c9e6a825058d547108c6a8e4f0940a12a088e4f4563072e27f0e411f8bb8ee6a8e1a91c0a820e24a02b641e2347f14f8b3b014451c814318d93a882b124d6b4789c8ec6a2295c580c91814ec77189696cd53963470140b22ad82208a28d80a729e2603e773e02636118584a0d8b48cedc43b47770b6054706c0a08c62764ae27d4f8dc13310413c6c9c82398b06c06d8c49129ad3a085a2739330d411a38aa6a822084a338d06e6d0fe5aa828584f125c4d45b1b7544727a68d8462d924d44d2d12bf84912bfb0835250d9388e0f894d4711344ac6fe2d58cb63898f2c7d27c2aa8286604ac60a2a8cc9c6c13acdc40512b1bf9c9591a0b07ea407bf8ab6325410834e66429d44f1a9186a18c14adb48d318d49471094147c410c24f4d2b082c68d337f559173)))))
(br 137
(br 146
(k 9 16 0x662fbe8ee098e4cdc406766a2aa0cc32b3af1301911666bf5e1ea28958c7718ccdc415426cf1609b1be938d809d2ea81a1909012ee333ad786499d78f4128a3914a661b2518c6e0d8635f772bcaf1c8983d632733d904b161c8958d45f4ad318d573354123211770d5048c846941cc32a35e066bc1139a98b0e409146bd144ac666e20a06607d87a361e321dc6425630504ac63c88a0f90b0dc3230a28221b199287b89a8220887984110640d0cbed68271699b18987d3d24c0fb3504e1e82862d5a5bf01a05ad7d3545b1398878d84e0287f4311e85fa6ae4c199d783108aa8311b0cc37061981e3d1b2706cc9331e82d798514034b7aa660cc4c098287889ca3801232aac60d864190498515c49c110244511712bc8a096305184aa2286cba0a14a9411337125085f31980538d6a2ddc642900a1eba8a0cc1ec614b8929a808321196c0ac602423526106c05c463f70aaaf473b8c913b891e2c54a2f240c848f49d8ccc0484f24052f48c6a3858fdd742c610285dbd0a2535514c4d1c8c5d139161f91cc01e109ddfdd8c112e89dc43c098056a321e44c8c0996f54225a0e619af38554190889c5836ba2488a7324d9825b311797106c32308a2065849309535514c3226462a84c450c91d856c0d8b754120a0075401612563a57f)
(br 149
(k 8 13 0x4c8a3b1c882131b0b441231c465fc0cb88e24731ab82835253f9040a2d814e4470c6ae0a39076322d11815fc4eac052d80a463892814dbc8ea4aa2a48e8d232d89bf8e72c49aa91a26390ee03d6ce51cec12b88462541034e22636099263b09b8904d4115c6cc453501310237137128e4490c8b3388c92808b65e8de37b18268ece46fe3f825191184ae2526ac22a4141aa09860a8a30846822e82bf9e871051a8b31ab89061905372280a14c0aaa0e232a60c82d49187119b37f09)
(br 147
(k 8 13 0x22cae1a660648ce2064f49c6c238d8e231ab998282951d9c6c3518d0619034c606ab81233520a7186a672bc581a570359e951c5b33c6998068d8451c0c9a88efa4288e013108f565b118b057d50c8280a270ec1a5a8e01633300a57014234ae229464460500da5332d478d775f0315b330660f0d0507d23ada99c41a2152ae203765f4078696ad953470511393340ce6ca82211ca64605f700a361f911b9b2bae2d8143c0148cb6c60ec640a5b8b16632492cc45c4044328eef1a118051b6367a508c5a1196fd45b13aa82227050443d04846a41688a38ee678d0d366350119337f)
(k 9 17 0x46cd4c82419551c3091845c41104828b353208140547004c23080445c5dc3e8890506088280119004610095e5445c4940291d6c2d9f54c2d29b886171250e25aa38782889c8f74feba540900ab7aa308c85d7111a57f00f47770e2ee253fae80a0287ab81b8455dc43f9c48c0b2a08adcc21e38815f67c091c40a2217d1c3771771048e7118466bcb33e9b66786ebe3215e54ee22e24a0883366ff4b1a18844579887832451c4c41f4d6630d470dea869085ad046357cd2e3666a844b404239662571310c472221e3fabc26944711c4503c0222e316128e48ac6ae2bc117f19063aa11251dc6c0d6bc4ae21a529dc5fa0c464231a9fc188ae3ff6325d504a02234e396f331143892db8209c48c0b5e1c4d40a8b2a2d966530d50430a54d51c644117d1c8c350882414469b8af660888d110905014308c808c21dd863402224a028be3237064624a1b8c20125113571d72cc1ba324a020482b18c631bb80ad25d2bcba778d470231a770c6335e00a2801772571a52908d27308355d469db880689ea63423a343412760a15dc43583208322b86819333535cfa11a326e1ab8998d938351751c8252034c64e31ab9982d79663529805fb5e8e66168646c9c2d1aa085d19867862fd0a4272b99d784757104a4ec1514230ec640a14c82460d4649c8d05d708246270ec4e0a1e578142d3b14c82de2f4b40a3197a5a35192733106350cc9c6423a08def529c654c8c531a8324ee22bc76bf2a42464632705957f3d))))
(br 146
(br 133
(br 162
(k 7 10 0x18c050049407cb8c888bbf014b61e015cc7a16f16370501451cc4d08869ca39925b063055bbf3249e6e0057c0a70b8802c68a13814024a6a0f4d44f089524f3d71318e100b1fb8e601a57f)
(br 147
(k 8 12 0x148b4713811470358cb4332f4356c02d48b69e33835920696a384e198c91792294cc1ab6238221a5abf5e354221a036a49c1388cbf2d2de097a648886a38110508e320535016d0444e1be2c27633311c0a273d124631693878d58f58c159c492a41405145b029164e05a8e4e067aac60ace08faae25b3549c1358ce27dd50508ee205110d3909c9e31893167a118d402d4b185a1691692468ece18c18d48168b491935017f)
(k 9 15 0x1665b0cc1a0a1a9f4051ca38a51e834035239711fc674704e7a1c86805c5e44d17a1148a68686a2683d1c0511ce5f59c044145a9a388780e980e49ccdd47a2d8047348828e5343913414271d414e26638414f435138ea0ace016d405158c08aee0057cd539332701a01770f5c6660ac60cd7c771982be832d30320a4fe33505a2d8b58d7c7512c326a2d011cc356712c5a1b066a9342d3d1cc2d0106888289a3339470143202805140d110340da55f9f41e8e5283d19072770d1127c8de0c8de224f9e3331448e4f06e8a238c9381a1e8c828ea026ae21b5341e278044f970d2bfc5d786613814041e138c60a1381405b4010794a0f637f1c80a7d0e5c44711872e2f21f56c0d009a83fb6c88a48c39f88a4231b43644470083444174c352d95e0b5cca9916d0500ae616b3805fc72c69a0dc14a5710b4b3717916efa1a814041e4dd320cb61c8b49c169e8280a02c68a08a4e26829f44d09c0422e2ee7183211709141177713501e3211368e44d5294a8a269c87696fc74db78426f182306a68041e22ee8e3cc3f2318321ec79341e8eda0784e350111c47c5e1a57f8b55)))
(k 9 14 0x2a86ac292128da45058284a016a434050b04ae2926a023f84431324ea1a6a168ea8e0a152160cc340f99b18d44c14243f8d42c7f07cfe6ac204423351f07947230794591a39abf89a483f8989c1ea282c151c14cea8a0a25631fc4a1388a8e1a1e8343aa28958c1411c65fd24d4043e8888b4703345637f270fa0cd8cd54745af0cc3e0d0cc477d111305396735462298898419b8a0ca9270454c0898552e202308c3061fc226626b614c115b471347ac60f42352530228eb7160451cdc1908b882a29663084c026a2a87f53610640494131fd4d6c236a8ba7a0a162cc4eaa1189cb62609dc41c5149d1e440fa4aa6aa238da4533131106383613246eaa2d8cc4c194f07a6e632705d613703327374509cb35523d2691612571350372da2d781145131cc3d2d4451d5407ec3d22c6e236a8e2d8d43db56309d22fa24515c6a4141228ae24e2988b45b514c6e11446d51ce20a38814d404340d2d84539d988e08ec2a6c6b6fe11dc4fa220344c3326a28af472e8fa47131105390f))
(br 147
(k 9 16 0x34166d3f81a7fb301a160a0028880a294cc4435c5dd7cda7f091fc0a091bc11011a5475b1c4774705333b12267050b68e4a97c9e1ea38299868f835472783424bf82d7f46d98d4047f08e492f48e5afe46125fcd42d1c93b391a36868323fa4a346a0c93414044705a49477f1fcd4659d623abf105670b11c2da58d4fbb20034a76e20edbc3506822774b160641b4ac6388765b168113b16b8d2c68e20176419716335c3393f5e962c47139c6347101a231606b18e31a389c60cb8c59a892ce0c81a46050118b1f636956d3d7ebc351ddc63b9c26b9a2db658d1a8b472346345d2a44144eda16c0bb2014d40c9a93cd68eb3cd0911e82ecb18df162786a4f8b0026a276371450089262d1d6c0d1c444140681ace8e1898c0d47712739331b0046a050760b335b14c5b028046a16088d5d4347d22c3b2db1998d83b02ad82d82b580ace016a4765b331b2445b268c671a51b16b525b03222ea661b5e1d8043b0cc2c22b616c2d22238880434067826b06918d60d5b470b60d7d2a4b6c64e364687a114701a66067841a3691630228eae0ada0ccd4021388f223a9a88e19b894c4435010d08f7100276326a6a8f49c6c068621133475b0910da9002323eadc28a99129c0d2bd49994eb73b1b404f451068882a286723114671b0cec63898d3d1a4611050c666028616319a286216a6b6fe2d80a2218c34479f51d6c5b0e20aec75397aa1a145c4b547110533390f)
(k 9 16 0x1c4299196d1c19069c419413503423c69e8283b0aa3d61710aa3d1941354901419069a871b30478d3d053708283389a81514711c4d4190e2326ac24a022ea348d333c5aa1a3383c8dd51144a2596d1ad60d4d1fc31a28cefeba369fe34f414450d4940546835253fdbb5825634699811cfe461e3f8fe469abace0cf1afe08d67f17f231a86a63053d4103d5d0f635fc4a0c4473d19235c6cc2289574d4632691a6d17514f4140437998412d02b39c8d85b11a4846050f0140471770bf12828784505014e24a02c620834ebf6d1ce2920f41a0a358f41a8e710f3519c175c414fe161b882fe2702c140b2501053475b1048c0b1d9c67f0ec7cf41402a3bb8054738ae87c6802053e80219c6b88fa198051eec550ea4e128284a82713300f11d3416fc4a1a1384d450520cdd052a476e24a02c6014f4050108222894fe0ad6229fcf41a12814043d7426944191b48ac7520a2883d0f057f255525506975c4044374c7f6306d0dd3db668cc55154ccbf1b86bb9751c631b48a374701ec6fe826a04e028a8d01418dac95041a3d014042ca716c269b2020a8a5392b18233e9c6bc4b1a669e2784735830b404059682ef8859180f19319aa08413d115546e61863a7452f635bc7f22879386d12b1b343a8f58d151a1e8587520b186e7f510f05671b91))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch57 : ClosedState 0 238 (0x10000000050004000000000010000000000000000, 0x1010100a1118940010101000000000000000000) :=
(br 132
(br 134
(k 9 15 0xf17c042c1702c05c40101203512250b01634101a0680a39c444b414c1771579310417074055cc417224048231802e24a16463582ec60343c931f475b02441128083d0f1101e2e2fc042e8222802761d8e88802ae620745c1a0fa256c008685d5e4c091044a0200514442547495013b030223a1d868382eb33e0b891250f034450472b12826194b224a0216f6002ee094055dc45d47b303a1a0f47444319d8185903a28d635abc485944b9889737b1b47b16406af12d6822c83b6331252440e224ec0ea6221b4ec6d18ce37b89413d044450b0628ab23188af7224887a1147890d0f0c61a1ac0c08c98b73b9674a8a063a763d9b48a7a910aa0d0f1ecc67b1212128ea450f0aa8226a28ea459dd143e246d44834a7453d2244a450681dc0e248b6a44a448a1a9a07834c42ef1914f42c045b835d407d9dd14cd2cddd5475228a97b0d9100be553160fb00a2a440c0658d221a7a048f41c7b11fe24d1e8fe56a268c47a1e1751c7322817db5c8bd89a45630d591f05)
(br 137
(k 9 18 0x4e1a0f49c6c232d8137b38938b882270116d66208d8820211d6c0edc446cc0a388410108bd8220d295ec14090082623670a0d816050304806036cc4c44089d8096bbaf8222cc8cf6f216c22f67d1c6cc3b0244e7a0b0a04802b2008930509106f67102889dcf805090154a3300f057b00dc67c44138b8a56101591660501014242ddc23006ccb60320218a7c6d647a4f5e6e02e017b4127c00c1e575281e2e76079f7b0079d81e7dedf4440b878244727decfa4f8388ad87a0b863339e99be8711c40564388b83cf9388e1b01ea61e81c9c3d294ba76077111044271901b305d2b8ccf444529d81b1d8765a621141030f4aa089d89a8508838784e0b03c8516818067159ae81e2e761383c1c243aadc1e624f858082a28610cee276411b18cf63e8c5c45c1846c61175927063313b0fa4e20858b3830c414ec6c0c3102c66006aa62760a27d1405590e262762e1e13e1e6f0700afa1f566de2ea7cce0614e7c3c1ae20280f5306cfbd9d8887b0bf4a57b33b0644f8365bc29a0c93e46c216024a0456c672302cb49f11ca8132708a384100d6e4c1059c8c2c0b83dccce13818284e0b82813ba82ca998b500d6e4c5b0020646160189c750f1d45a120b4ac64780627c3b5da511230645d2347b37f)
(br 119
(k 8 12 0x9cb7267d0ea71999e8b70cdd58c3c1420ad822b39ddd4142c00803665a1dad8331ea28b659cf8335b3fba8587d6702da56b7f0f46766224751f6b5b3b0507f2d3047f751fcb4158c0881603765ecabda081807d4df4443d270961a38889fecc00cb5fc230f81f75630443e1ea636a44033a85aa8da7a1b87c915f5982d4fe18eb2af603eeeea2d630d05071f4171885a177d49bd8fa1ee4cfa2e4e1382ef6b6088351e06af8162287ccd9c6b33be82d0d14cb77614c44532287c3655ec6d1997cfe1b467538214c022f87c35dc173fa44db120f9fccdd4199b5fc368cd1406671f2d630509c0a02844020d0442d335f77b313)
(br 131
(br 170
(k 7 11 0x142c0c65414ec3881ff1053b331ec0b053f8129d85cfec26488822c33ff0a986177619660f6efaa0a161a0e06904208954cec2b83f2a05adf0dac1d98a983e450d0503b2df0c15ac050d1716c46b37f1c420b9915ec71b30159)
(k 9 15 0x891c0ec0cf41566458f5bc20a4489050d0b1847a11104c5256f0342f340b16522068998922068980c0d0b050ec11070344d3c1294c1a0e1d9fd66ce944102822271309c0a3b005cb6341033315ce23598cae4604dddec171d96405d8cae4e04c35eea4c4573dc981ea09181a01250b15ecc110944e620b598ba04c35dc1708dfc410384c47353cbf6f21d8764a0c45d111ea282c1f089d82802d8dfc8cf63d83bcb6305410f445010ec442288ad84e5b028057b2d53c44b30280868222d845f4d5068282286938453c5c4c3ead88c18e0828450595245a7336300d61059280a3e0f895b74af6076f6630508cb62d834760a16ee1196c31e082aec88535b0822e009055c8c010bbd89c910b85795311e84e188b8ef221dd8c8eafee0a3b84af6138b8ae17488624a7885c6b2a5ee447c17340288f77f1cb268aea71ff84b32d9ec0aee634ab36e33cbe57713e8825b7b044734103482462e9f47d8f01cb2e60a1040ab2075b9315ecc131dcfe0e594f850621a112bf260086e0d17dcd2c2c9e820384f4b0086d9882188b9aa489e8c43457b305c077f4f270347d17016660d4b2440cd052cfe17aa2081d670a2449c4b3f8998ad800835dc669a00514b203244347b5b850772200ac8910d304a60d271331033632748802ae7a034aa62068664e7a114341c06b4a8fbd86e687a1f04f9637733912447a0752788045906838ae06919332c573d0cd96489e922621a1e80858fe1f0fe1f068381a274a1388a0d13334f0575))
(br 149
(k 8 13 0x36802b6d28d80a3fad8b891028764a05afe7a82362b9fc27c1d9c942d449fc4c5c8c6b08c71836720c4d231d45a620a1682ee2b39180a36867121759dfc8c26816dc94673f8e631252d630d76e3d7b410312c45398681a17230f37a0b5a506e55fedd8c312243104ff31a57f632d27caa1dd76914b1b4c65abef68227c6c322d0be57710db3304454d08bc2228698857069b4c49b3e2586e297853e8a894d0ccf4772242cab85d1784450d1ec8eda62ea1cd221a3d122670d449b4c4b4140d4f836ea035ece3961ec347b1c4f6ae168ea2db563598183a82b19220d31bd9c46d34710917b0d03722476e9f612501)
(k 9 15 0x1645b1fc454486828a6319ec9e1a4e260367c73127c29f6b27c341429be81ab60693832ca72baa1a0a0e1edf44e01a3ffcb1221a9a0a263e04d0d0f82898f64f939121f0559011d408822274f3d0c4169d59c14046c09d2edc05599689e4d17cb444068be5b66116dc1b2d03bc8c491435d4140407a1105452cc22765a138feb609cf4312dc789a035acc4e13199cf4b415d47c2d89e4c3193be8c6658d6ea26968f8284e9e2e2609f041d8b5c43b09beb385a8210671af4f01624710d74a0a764a0c9f1098f4b42d3b04c76ea0a0b4ec9f27baad82d0513e4438a798a63053b251f05a4e118b5044a0d896cc4106cb4250fba8280819984f23318039f27bd8e6338669f22278389e590face0e4e279ecfa27b583b4f3306311a7838e27d27670325174039f04aface00f8a4129a28854791bf80607254f110face0889d3c08a7898412316e9e4eb227c441c67c9c1c67df4459c1c5c170628453cec940c3fa982d7f0b9382e3b25591844f4f8887b27889e81c67c5c9c7d2567071f0f61102ece4e6259898fe27d05ec934f9384e2db359016f))))))
(br 97
(br 137
(k 9 15 0xa168d90b18814d492be3191c16a388e6a92fe308661b128265e91cadfd24473f81419a390a0a6272028fe163f91876058d91e0a47abc8a6a62820604c34720e67b85390524c02a69cbf826611b0f66e7f18c2a9b915ecfac23f898b9380a4105c49ba8d4141c7f20c14e47b01c26460b80e4b075606dec071cc9acc098e51c17277d0d67d9f2bc0e1301e0cc32bc26664eea419a82a687b832386c3da7e0c5c2324d8dfc7b119260b59c19ab08170dc6decfa29904fe399311e193500ee61b7d01fa5f1b87693397b0559c288e0b856364e5386b06c22982f067609c6c4c1311d0a0b9ad7828794727c7b850539310f14c4105072a607a4c2d497fbd1a8079da28726b47c98fe92115d46b00e3ca4151c0b9d8070f24c924a14af32672d201a4c8e13072f2c20e5e41cac2b84c252b931142081e14e414927ef639a4c070f0e44c03c1d1442839c9390ac31dc720e0a04cc207bb61bd87b390f6eb5a8efa2257944375313904292085645110baa8be260326a0c80d8c1f54482075ebe61abc07a4eec22033b37166562dd861e033b450509)
(br 109
(k 9 13 0x58164d170705a9a171b71216361966a3ac888e2e0e488ac162797a575e0d4be8eda1985c17123600a4f33b7394b07e720ae4d222149726ea11584262e0e04f17133302e2656364e13814029a85c4c08e9b220a520a6054b3312cfce4259f8963d9a928352381754c21609c0a0d4172f54054503182e59a898b838f82e53208f62609828a64129090c682152fab3273304efa6a8274bbd630ddec6c0998c56fa3b854a29fe1bd8b8c604a14855f1f5ecd5224261245637702c14a2ac90a3194c4e182cafc584e2c8ac5df4092dcea8ac6660a015d4052906c56c23e857660985fdb1b0bab04e051cac95a5d1c9584d751136e3626628e1842d661144cc4098582662f60242d0402662e60c4aebd7c6e048f90a2a4acb213310ac26128a0a6a06ee6237b1061b6111c1b229a898309ba982e75270d68e3d9a89d4988ba350d752f612ea48ec7263081c8216298ad5f7717cac470268f5af606c9d8df435989a6e510b5abe04b580e56fa0a53462f60d8ea294d1acc412c6189ec4d0244cbabe189b952189ba289a091f3505910f)
(br 81
(k 8 13 0x2583893129f9c86c4405a496649059c8990a309588f751283811ce4b36e960444dd407253f0960a028441ca47c1f2c82c5f0f898b252121f8a4b385188fa123ec88ab04d480ee619d9a5952b30c68a132fbe8ab0b41107e20382d22c22ed8cc4946c112077b398502c0fd87cec241409c29ac15c98c5e40709a4413039ac07e53de682716fa222087c5f1c845611fab00b7939311e43b038e64cfa03e531e0a228e044637a5dacc9618b59762b794702c0bab4284e13a28a9259131637f0f)
(br 74
(k 9 15 0xd52c5a8e4f224fe163601c5f4f0ba8b2bafa3a59f88e7f0f636369f918b88e1b11cfc070b39047133f0a42abd8f7062e0e08e25169d8474b16899f9c83527976440e0b46a8e4f131b1100529110a4449185a082d0babe967e01cd4a903828ea9105a0b690a2d134a42fa385c48943122ccdfd24632589fc6248c69efe04e4c12f753c2d473b199f9c8180a4f1842c238ba9f2202a24bb470cb05215fd8d3ccc0c352ec050980a498b3500d751c1d84c4b394702c7208cd44e0c01db822e119ba89a6a0a9e7e02dec4881c181aa6ac889cb0881829480a015d4fc75184d42c355d46a1632c2c2e052955071f07e760b8d44c13224a41ad486329890305035315902c0a7e08b2c2ea5af86af60768a6a0a0682122258c7d0586a0e05c184b0b0236efa728e618ea8e35063520886c16260c45e0c736ef60c98c08a45eed4ab3091212168230cfe47c107f867f8530c766a489640b2ce180cc318e44fe02514fe048f9a83f4391347c6207ca4451c59073594d27fa14121ee444504112c922263fc288e6698cbb8653136e1a8189ad4a24c13a8d51eb4571ae6882c107cfeea3563331868a189f88e428a6240c14df8e4068518ac8049ad490b1247138b050f)
(k 9 14 0x5c360d93872158d88802ac948f8726108822ea6587262112d1ecfe4a0147ca418a49f8621f0b030d4823d98c14172086303052900305630446d04d145decfc240143c2093cec267f038b5e89e0bf124e4f7d0960f772783e0f8c44cd51c3f0d8821a8285747390f0144e39031fc4f7d13d5a8e279a018821e07c0c190b878060b8268a1e098d938369efa1c8171b0b4e44c3e1df2c393103073aa1c9887a3c581b09ce44c4f1f8f83139014854f1f030145f1ca08162f8e43faa31470168e558c6a5fc3c0780c14258f04cc0d8fd3c0793c7c140c83696060f41003314900e56291f04aa87f208180a1e00c3e0b5a662c924131b07e0f95a487e0f95a7904248989256fe06015043e2c7f0d4be82125fcb41340692038b83dfc8ef4478182e3e05acc3c188782e1b878524f1a8f81eaf6a0457e3c148f0f23f9a898b83c8c0b17c9e41110fe262e038893fa08188a8901dfc4d2402a08787c7909e7e0fc569a936e72968e03eec55098f8330f391deb4078450aee690eaefca1c8ab65ac8fb94079c87d1eec8f07d2c1e488110f77ad5f0500a0659048562e214142d113905c6c9c1f11c0ddbc895836033304c060188e22721f3f4f7d0fc2084cd40a06089c813209a823be9c8888e11188730a0a1e03e0c2684cac2b0980b221eda362244a06110fce401845346c1a8140c0e32c0e6a161a9240a523e1a84aa852092092b350308539128188e222704a561588948d8260b44a2272093f8b7b73)))))
(br 137
(br 82
(k 9 13 0x2300c12012d410262b1b00938064106804190184828462700c0d0487b6f822d148282d410627d1b00938060d01aea120081a03092d055faf0120116a08e22088202166a1a87a36388b9f49c1aa3c5a620e22e7a4e1a8343d270f0529a1582cc40475148d45a120a8a2087301a63820cc35d43c143e8b806ba8065a9a1276f82064cdd4559569a665a7a0a4e7205841dac98aab5036baf21540cb42c8c19858245a918b8830b413505c824e182b523030c103230f0d419338d4f43987ace461e2e05c1e9a066545a1a8b8061e7a4e11406193508c23031d401fa572a6a335200fb227452ac0cb42415fc7f2083105106761360c620a611b0d44d0502c29052306b3b053141030c2177d00c3920bf8f2711c59c5cdd419c4d64c7319cc41b0305270ec4e61208fa29944c45c0b7f1748218e08281605c189c5700d341400d3415fc49c181403338ccc5c4d43c2ab98563f374d47b1bbb0e2522a958185a351ccaec2161d5a41703974ac2e95856ea2d02c712b354d050125)
(br 62
(k 9 13 0x1c8c4164904e6e03d044e4a6a1380d1147b304e1ca08880127b31a84905debf882010fc9c312488a39682720a38a63752b664e004c401b3045251cdc139a9289f492d49c494720c23fb85ad4926a044134947b307a0b41248164947124d59dfc8c310010d81c8c0391b3bfa4811170681e869c804237fb502e72624e1184423064042c6109c5c226206c0c221580a4928128e585ba0e6a42561094720eee2234808116907222568e2481e4a478889c09919060f25138720f11a57fb303c121d81c922227032111383e4273fad09dfc0f138c4071103c31271240407008895929ab880d20c98c4350d882224189c822e2b80282270ec7a2b119f1040216056c2070ac04452514118b8240488c5c02ae05c0901b508a033f312720c1543d4e4c15938aa4501b50a62707ede034e1faa81b066201a0f0601005152444dc138b80f471882ba93081c773e2b94ad326227210a0232418e4444191aec831cf64464c23078042c03089aa350149257b)
(br 77
(k 9 15 0x2cc343e82b01be87938d84e021c4c42756be808e32261a576622048fa1e0a38814820280844bb028bfc0d06206820284e4580d74c404fcd4230fc0e010d45aaa220ec0e01117116a6ab32cc8cb32d27c6a3111ecdc49c4908876071696652120a5c40414dc0394c8222044040b18a08225a08803a48880b89a8123e8c21d83b881e5f5311b30115f044b4d43571002e2620d85c710180e5622fa0665622154cc6ecc9c01c3b293d1111c1a98845040c598c49c07110f1c4516181ecc2411045c4ae189a8082a280a499f45a07b66470305062e22e4e72028030782d99f4029381526276673e1e0760d9f428a5840e220292405c40b0021631411388c2b1040c15a68a2621e02c8c0414076a2621e27166c207110145708a480b89a9285a009a827004d466ec2304e4a80919ada8321846494130ac266f011111c070982b8b0135234905a071104a17339248cd414014d43c4589a482b0f2708b2ed284605956914a0387b880b2a56221189585051685d5f7109b37f)
(br 67
(k 9 17 0x2201cac0113053d8362a40e2622012d09c1383c341401c0d05ad2b117d0b4320480e1a1604c34020a00412004143c663f190143f0d71ad0ac014041a26660f04e130d208de027f16046021601404821bc9c1e0389869fae9a80a17184de10b26e22e4e0b502b89ee149d66020380407710907d6f0707d1bff4d060e3087b38c28d64d54ac44dc02666269f8dcd48c35029660e366326a214ac143c34388148c5c7b1a8147b02878429e8291a08269a96856462ca087b0ba6a063ff18832560a020151cae1ec05c41f9a87d1b028d434014fcd4057c2b0034d2b00b0a7e0216a6ae22e6e4f5e00e090b8c807092d350360900464d4017b41052b3209e8a661052f602561edf47b00a483571b307110f6221b0b81771350d4f60b8ae0230804c5c67c01c3444bd38ab45df4388b44403664e18641039e8880c170455411070f16434d341ca4112b0105451d40c8262b0d0f04c473e893b5751f6145a9a1f48e667a4e0a0ac34ae00f0ae20ac35f49c5c315988e2381d4c09e6ab49df4071e84cb43aa39c4039d41a3ac98ea66275617dc404eac1df475472b050c2072b0143a82838980f309583ed26f62272016cc2e85acc138057cb40b0040682271900c5600968c414d4158560e22078ab07110506c2e4efa07892031387e6b0c879a8060f13904c2361598693071106f3f75148326a022eb2a35ad06a563f8b017b250324e08968e235231c419119acf812ad4d48e4c3891809191640480554ac0b8c89919aa48be02e32466a0a00aa604804665423470045a3571b37f)
(br 162
(k 7 11 0xfe4e11c009391c034f822520fd95b3191fc41053666e2cc928eff2a1c6cc948c0c4051c298c6cc773fb88628f820187a239040c44b30908a224a91ecc04a41400ce444027f4f8e2008451c140508804ff661fc8c7f010b2d0440f0c49c2236058497f2327c64310501044af5992424b30ac14250b012904e01311aa1e18808280216094052401b33f35)
(br 172
(k 8 12 0x23088e4117f011472d14a22177b01e171fd78f66e6a620f4447b38b08f6198e2226a773e184ecf619d842e4e1684cc24701e4aa617c568a4e186548ef622fa0d8b4170f03c068c9e882064600d340d5fea47bc33d2713435310101e7609d58015f065f46b470308a7a0309bd888d70c9b8768a0c8d5fc24141843c8c1a08a7a36254f5fc9c3f8948c051688d34389284a46c21a988086a139c404388c5141937050e2462d06b2a32fe120e40137cf8d4ec83064ff2010ac6a1a04dfc5a7d53ab15256062366118132300824140118402228a06a120a11e544735237f06c61230882b71012549)
(k 9 15 0x23029ecd47b0195c470c43319355f08cf606a32120a6f5e1a83b1100d98093508968373509c5c22f60f49c3d1380c1e220df640b989a83366122cca46a020a8a0539511b3045ec239ed66225a7208c00444132a322db301232004928e466afe2085c0d9285c0a1e208d42e1aaf86a4a05dc46afe4608d240a0d5c6cc040b8d4711abf9181a171c5fc6a4e028b42d1a9180a687f13014fa760e5f566490de0f3ed21bc1c013b2902752011c46a0983df41cac4ab89ec5a1ad9924fc44171c4143e828d57c27044b3011916803190d5c415142702accfa0470c293b7b0acd4dc388326a56fe120442d2300415a28882a388e0894c460a44412332a2db30c40a13824228a088120280a76232a6e089cbd85a0c414092d04412328a2881e1104bd9b846197f3507ee981e0b8142441308920e2261984824e0780a120293807828388df9660183c3d03848280a4e5498430a29e8419bc1e8af60e220caf41111bd9a9b9660b018356f2313871611bc1c44941f49c5c3d0ce7b7d5989889c80909cf449133509c7104c7a6a4611677fcd002110511c831251c8c1288da48e33660289c113b6fc3307c92b884a2a4cc448e2480c125492a0e4711050ea0333277d12a123b1042325138d8270d1884a49231707ed677052d68e239ac6bdd95117b024caa3918290226e2e0449c11173f317b0228e255a9ac0f7504423093719062115a9f86e00514c4a20f97135ad)))))))
(br 147
(br 82
(k 9 15 0x76010d07e1a2e0781e0b010da0e2e46244729619a443c3380c2c310f0107a7e0f1703cce7f090fc02008586aad6a47b5913ce4343c07009123e16e072791e587bb72393c027a1e2e006ff52138201f12020f43c03338f87a031541c25fc071c9121ea28083db50b8f99622a44f43314e44c43c7748866910f1143ece121aea06cb20cc1636be1a1881712020160605b3bf8f8671f06619b581bf84968281a0160e188d8161e1a8e2d45c310d71036560f03c5c670181c241b0b825b41e8c43c3d170623d750582e1e02009b3523381c02a9bf0945050ac1e0b06b031ac1c1424230d83c5dfc0ca3817048c87e5ae208ece1a620b97a0c5d412ce1b260685a06364621a239c404fc048c88e18b8868b59c2c090658c694cc02163584818ea1584996310485b383b0b9ea03a611a38010b0bee81a016cb89f828f9a872154ea0e198d8b8214a9797f531b06c19a4437521e1a499c9881a0320d89393300e1e2586c88de6299c1a530f1b2b456f08ae245106c3d06d4c48783e14c1aea48b68ae241c0703c56338939177d0242e0e27e2e03848174707b6f521f8201e077d17048b29624ce407170f43c1382ea0f88a7f0f0480d398f81a1e0717350b24d166a4cc391703d330307ae67e671f19cfe1f092d051fc0a0d8680a12dd434fe068fece44998d8780f624cc6c451fcf41a1e2c83d75453f174f27)
(br 77
(br 98
(k 9 13 0x5906c441398acc9e59875194f0f0d0141e1b06ce31618814ac388c4194f0d0b2620a7e0202c8e24828089208c920a020e0583175050c4a2071d405240c0b01b668e270ac2301051b6d0021a069383601068834f170c40d4f271909cb4248ba0262009255c141b02807a78d8887e0d87a7e22920e69e222e15c1403a7924440414524fc0159866014f0f0d71450149e0149e462e00ace469232d9c1917036674917a1e9e4602fe05c2302809580a1d41405490109eb209eea0a9266198620216061d4141185afe052b4913471611885b3849471381632dd434029e1251c3786802929e461251cb426988663d0c4057c8b230502e3d1642e66e60581492ce0c42c2e5487b1605fb17e60b9d4df4e92025480216067d6f5a91bd64ea62289e28b6614564de008588bcb754f0d713f1f)
(k 9 14 0x449fd3c7f490074487dc48efa07ea68a1586e24005c401473f1f0a636338041dfd24b4440f83c44808923e5a678ac9e0386c1f127f0cc1b06c3f6562a87af85a3ee21135692168483c01ba8b47df444392f8021cca82e0133710920108ba8225a8eae0a3ca4c33bf9893c9303e7a11052dcf2754f4701a96068b82e093ac981f0d03c6c330d9fce4c401c241e2207ab83f2d1f057119c4f33c881e0186c72660cc037329ddbb8e2ce0ea3e669f9a0b81e3608834671f471b42b33944114727a285b12278ea06671f338b1d41ce08395f0d33a5d6be938360487c363a8243c141c86c9c078d924440d938660d9582f39e849330ea33490b47c143907bf8450cc7d242d3a8388b981b851c80e1fdbc1e36224287f112d490225a044fc0eea3ea612472113f1144b75112563aaf8e29e221e056da89111b0db3))
(br 98
(k 9 14 0x2708802091902c9fba808281245816ba025a12dd4752d1645a361585a7e25d687eba0e189660545ba80a4f590f0d0de071ec0a1e1a388233f054901e0a38938b81e0b46c3dd4acc59052787868660b20a074b3f495faf0143de9868324288c145c4b0eba68b0134c37e980bda482d028080b231d4750116802960a92060b40cd68280926b31ec2c25d682868ad7b4908e4605170702c0b05088230b1686831258b4152423138b8db68ea24b78060709005310104858362e09e327b0d1d4142e1e0441e1a1ec452419028b9f803c04352c008685c645a069240f170cc2e0b1d43c041774010242e0e24892de0b0b8d8193d8685c3a808ae1917050fe304f1b110162c9d43c140412028363f11490661201022de09070c29611249f859ad4883352d6808786816008320d0f05045241908a78bb8a280b1901200858c8160a01524165a0612464924042c645a169b2160ace249d430808588e2e0585c140b138315f052d00d02daba9bc02808584905ec892a22482c04b40b0287a114917713f1f0240384836025a0b47c143791836710063207cb0ac66025a2582a48461165646360f177f)
(k 9 15 0x4930085c8c4b0f85c239980f75010e2470f1757096fa2ad2c1e8e0580e3f170f671cb1887e081fb50d63e2e08a92013f17c26bed68396a19394b1ec9a259887ba8713d8383f7b010fc7cb4341413c3c344f1b0b70693c3e245c369fdbc89174903ca993c3c6c13d14fc7d5a93c3c34091bc6c9124514fd24279f93424d24fdd44f0f397b07f1b1fa483315be9ece4239ece4499c87e930aea0f70aa65ab06a442aa7556a72068f76aea1e0a3880efa0be397d07a91c4269bc1c38b78daf80e3f0d8cce43e299c5fd24b44401c1a15828f8029980706bb9ee4ed4e5d40d1c80d42be93c6dbc338fc1438829c8fa365a038481fbc8151c0395815c4755687cad1b0ac6915839cbe8b938390d03475490500a3e2287d241f015240c15dd4343ccc22a484502a48f8962d39075394b168e2120e14ce44738868143c4412c5a0a920483856720287bf83229864490782c2817cfddcae0aea2d01b3))))
(br 82
(br 157
(k 9 16 0xbe3602dadfcc4673f848010d12c161c988b83609016520282f6025fc0b8080e3e8e00e322d1f06425c403d1c0f710d0040601bfa09882e0d0f42e0a4f46283388680814e2a0c041282166a13c1c314113e0c7d036c2164185cfe4b4f0ed0653310f0070d3500ea62e3e038acc2148d435332694a1b03c6a52c216019d4669e024a0b80c07a99042e360b8360086c2e1f6e05c3c0b804ac6c06ea0942ee26b52224ea1e0c894120d1ca580330e2856be2f99c42ca97d4c3c6f391b072565906c1f1203c0e392b53177d0cc0d818782e7e224ccb20b9fdb94a0199896173f754f2703a8d959c8961045a4d33d582941312509a5a7512c4d1e96939c8196e1382dd46a0183696730ae5201dd53c35342b2a8e4961482e394b0d153824493c8f25d4ba98a1735273d05239a8ac94c072ae7e0594e18b257330b2533ad4c88698225ba8d49c83259ec5cc43c1f8a5640e128b712b999cb40c1a9d41f541587872295902d14c4b981a687e05cacc30b948780d1a9f82e1e1a9861a52b20b5fc0f3b06a2da5139981988173f3c4ba16938181ca94480e2e527a3e0ac311285818252b0942c6c4d188783d030ac1c8f259aa1582d34946dd4591d41c16079d43db5017bfdd388ea362583c161747f51c41f23892959a85d2502cd46b4d03c5d0b31017ca6c48ad4e7a520201dd4338040cd441008be1a52078fc7f0301dd407019a80f6d764340d5f07a0b83868f94d481f3f07ca40d070666b7f112d6671f032d0905)
(k 9 15 0x48fe463f87c024a07d1c2b7f025c4d44104a06761c4d522208040d6400a080f910199c8c0d958fc91008ce361e4e06c25597348882066b52620fc341b19c03b387bf8b58301250027e12906fe1e8200ecede0fe4a36560352c027e4e07836417f17a1a3e1fe0c0786b8929ac98893f80802006243d078b2020040c79168db3bfa09180da09180f41b581ece96082ce060f7f0522d732b80928c231209c4090aaa5590480bf906791fc3b83031cc1ae23e6a16079670b2943dfc030580e258d80403b3bf878027e4a0041c3609512362086c0ea57f0f0b2027e4e9e0fe268c4943e01030b04a89911044a09030f11cfe9104a4e068943c91011b1cc02065601812760f859f8090707c0c048383e01048195802058f95e1f093f2940d0f858767e1c81c165607cec7205825040c0680216392b03e763912a7fcb04a081db87e080103033bf818f80602160380236398040cac2700b315f12808242680d64163e7e5a0940c121e8343c07868590301006024a0040c7c0384952590f0946dfcac01016024a398643b00818f9f9a812112b241128783d05afa244a0230c4d07dac82c7dcc0583cf44483848c85f410ee010b2c8f8353125032905))
(k 9 15 0x120181c01a0988a6fa1bc1d244427c19040b0453c0406889440d7107c378d83c454df494190728e1e457753d0485603008020e3fbccfb8da8960780c67791221ec2018661f12079d53e02e262022328e9e0b8242983888c51cdd8590199a78070bb8b3e68b20fcb296110b8780c71158dc5822224cc1a674bad7d2703c02208445d01032f8019eab87c0f038b46b15802458043d74a4451c2f8a2ce01279885a291f0025d00caf3c0303c030795aa87d7c0083f053c4403116661e4580abb883e2483e0e1b0781fc1358188be8283e08878fe01828483e0f01dfc071173024360ea0a3e22414240c2711c114f164564e13ab82879983e14a0c5d07110c5169521e392b1b2727c00639892714c59595c0d958a57414f4038273d378d8880dc28551b3d270fc566489c1c443c01c527a0a03bf8050f03cba0e223ea60754b270f1d81593878886d98822709c0141c508b1f06a883e02004c49e4e24805057c208181c0d0b0353d670609e22278f8396608a7c1904115a8be62398590f0d4f2719d6a03d7cc406904f42fa098858b203007c5112b4f011907c4e5a01a1e248344406b08fa881f06d98309f86a7c18921e8f81724acdcc441c590385c1a0183c0f613127056079f0585659059880e0894a4811128181a5281c44ad3c05c4164c42e1e8c49c3c2b2c80c590f41c06ae020fc0f554d1c4710300e2c01c5af85207b33d0253f5907e25acd4878597103311f0535))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch84 : ClosedState 0 238 (0x10000000050004000000000000100000000000000, 0x1010100a1118140010101010000000000000000) :=
(br 100
(br 84
(br 98
(k 9 15 0x921f08a120e005143c39a285a05090330087a286807018092859009481c1481c144a063ec602c04050c848569224838120382d24493d01c1602520028a120f8041401250f210450d2b15f0622898d836491281892248940c55084f4a66698c042ca4540485422ee3bbc8610386857038681424220a4ec610b078a9b82a0d0a5540a149d80b152bc7612a201f63b1508b081c1101c14be028a0c883111680e0a020583c628a75c0b07c18c8a83745398ae060981f601198c8482903a6807370b17a4908b22e8c60aae94857013310632570f3b0622a00544841914c18581c9474370c86e530708ade20d14746c0583a22be378740c8a4aee607988b2138505450445a15d643a09858290808210f1064202058d81905bb81da8eba0c841d87842166e3a2a0e83a2a0580862190f054070f37004011987a286842832028a0a0cc643400514140c0d0843300a29d6ee3216198ee33190773eba045dca4743703ec088e834ec098c8340d04c7445dc1c240c8083c83110741e20d143bc18c80859640dc443c1c0f03ccc418d8e8193314842830b0103258d)
(br 158
(k 8 12 0x12028440c110564e13ab828784e360f8441d416145a020487c13c3d143e221b8f130244f0104402089283257050f0120a110949e57010321034121289c6c0789c421a158be0c95d68482813bb896a442223490a1dcfaf8422557011d003091d024090304e19091d11413a2e089e89750f0500c1a22a249c6c130d8fc2d1b83b852509413851144aeb563a0c8142282ba8ea4a0c9683205074b41d25d903016309c16048042d1f13064de012111d009d818021600802111303a220927c5a0232eebe0480c048c8264e0a0140c1a271b0070a096144eea074641970819680b18260f8766f25034f8d)
(k 9 15 0x298a8721c9244c319fa348d291f01c3a3a89848284a178749c0b144ac262a360e87e2a14826098a9f84a3b160a8be3a1327bc8131d064fc53290427e251823a0fd7c4c65e58c59032a616138d0101b1c874ac5404c2a365600454567e0df3cbe2b1d8b0a4153f17c75740d8e4ac2f10a3c1c1086842920a9c9f8250fd740701c84ae0c610ec1c49218f1d790520e0981c7634440508802452100a0185130070508958e81c95a246c036defa562234808a82a1d0852bc78987393048e8492b2f95c841417c78136907213772b0ae24546c130e97cd2578e4420d8e43a21772b110e63a2b9087e0e8ee7e292bd58a80c583a0a6a42b89150a5771d00e0f1307221771d690ee260e8381d770741a0e8a0741ce420c640e3a064740e1a425623c6f038689a78881d064fddc0583c4c1b148a819770221983251d690fc038689a780bc81280ab80904cb20209888e80f8284809af8e888380289474055c050886e114482c04a5de34df20984e571d13c442b8e8255715010441f0485e271b0038f88a98bf3e3c1391e3709050946c3081f148fcf111d032371103237cf1b155d0399c9581cb989a78889e02f22b8120f99e120a0a41c428df3c74445282a115d1d1b00b371503419068a8164aae02ef1a0f81a12034fc061d1507c06849b872038fb98281e0d1788a3711e2f2b3927384cb1bd4a24546c19224b5060548a1d19850145a3e06475d257468521d074fe14942902e34250961477091d016521d1cc77193f15370163dd)))
(br 82
(br 93
(k 9 15 0x108087c2f91442023a0695c6ea28749c3c07868025f108e8481f0b224421f592f001030b0e83c941095c3c079867e0e12078dd03878e9281e00d740f8e7744cfc1e8380fba1c818e9785e0900412ba0e44cb24e0bce4018e8085b46bb8cc3d5edfdc1287c0c1f0e4bcac1f07c725e253f11a02038f85813a29f88a1d8f8640c1f019151a0e120064e570384495939baaf6e8a1dc1c3babdbc687806270941a270f006420206406be5a90848ee08019780824078685e20c74138d0d0919046e586878aa2372c347c0ed580816031c91a9e09a3434bc0125434019b87cbc241c1c8685b30e34343c070e80d1a02ae0f514060902409af25c0e0c84a28e474030e48a1e0cc0c7e3c1f1c95e391d1dd121f8d2f277500e9e85e064e720986806017867eba1cd1ab21f9c87e3303271f01c133f0e84e0705fbaba062e83a4f1a020183b0300c7574114dc749c01804dc1c24b422878040dd163424071f0241e01f7e02094500e024a038fee9a81e938687a1b0851a4a01f68a1a1e298f41a81d743bac81e0f1ae603ed143d0f63c0c7c229e83b450d1148d0388a033b370ac7603211d0900e0b450e825048382d129b89b12160941c4d1e85a2877740d9d4f40f895742c0b4509409450eec818770b8d0129)
(k 9 14 0x15024cc391d01c3a1a420943c8d1f1bc191487829450c8e8aa9837128a819148351403b9928783a0916c7c84d40c494079297a983d290f45e562d86455371d1aaee890d0bc32030dc37bb0cbb8b60307466bc534190655150644e241e8c8321d19ada28781ec78453d2d0a8dd030a84cbcace49c6c0a40e030e9283a0192978dd2903c4d1a076261e0787a16521b9f85f77228e8a8150eee83494660c0757c945e0680e4a0743f0ec292826214a4543464736583b0a5a0984a3a5fba0a49425350943e5a37864be354c53029450f1147959091787e2a116542f4b9b97c74646e9fa34151b1ba6e5f0712e6e5f1d2d2707e4a1f83c520e0cd7c19970644c74bb39894291f8686430c34fd3c1d0643c138c85a0d174670cfd7de42d0246427c187e335f25030130a019287712858685e5a074570c85bb83a2e85e190a2d335f8d2101))
(br 86
(k 7 11 0x2a0183a036f1143a8d072100187e084c5f1d17d96b6078748b2b1546938d88f1317c4a391d0771d1c958a84517c94740f1a018721d2b026468153b979f348eb787a0d1873e2d1d4683908330305b1e26068e4841852e060b5552e568a478348401e69c8e8079f8d2711)
(br 70
(k 8 13 0x10627007118d1282a1b395308d054e49c6c00e1b458f2717c1d250742a72a6220aabc2fc187e2a4a025a00514720bc4e01094454cad30d74c45f0954c5131731d09e8a1282213878251427398b0920945052064a1780e9e85a5fba4e72bb1e0083c5a8f17c11008be1ea6049687a1ee18cc1487888764f9984c7a2c68281d026343407428098e8690a29098b05e2564d863a92095d02c571d2ec8533098d050e429493983f3903a9872070d0838b11f86f2d25d8ccac01aea37943301c671abe3a2203a66be1fa781144a072f3e14875a4290eabc582d8302c1ed220ca55c0f1fa7bc84d1d148fc0314ca802a79fe1ae829052e833c9379757c0e82c140b0d578d0121)
(k 9 14 0x5b0e80e5b0e9683a1501e1880824740e84ad828c85b0aa2a98330091601970301c2ecb8c95c8501cae12014d064cc1bcc46f5a792b856ba163a0395c00988c8c53703eb70a188cd68570ead8940119790f210942c80c2822868783a02ae20c04b41d0a83ae60c5dc0f0c47404450020d13770905190320dc642c542502ddc0411228193b2c86e0e4a02a0d08898c8220eee1ea60641bab8642c740c8e81d19111cc32310640ea64a1e1980e098c8e8482c824c7145901c293e019983a0b77190741d0512ab8090c680a8d938251c8e87e3b8e474554c1d0fc1d450fc9429891505e1b97c4a6e9c888e80222404a43b0f05f1ba89a8442522808e8aa9836131dc1eb081d147230c3c6c4bd78528a023a05312362a4e320721f53dd03e0f270030f27c103e14dd2901e4e85138f07a6e73188121a9786e00a2889cc6404a28e45f850dca63c74146902602ba044023227310e4d21cae9b97e098e49c07454644e00414a546ec08958331d0fc353e06844aeb41100aeaf80606414263a0e81c495d2b0dde2a700414a4d4bb1a81d190380e3f072d2351d5107e80b04838745f3f5dc300fd9f0de0624949e66f148e9a813088e83b0081822089d9765f011d9f03c195d8e8a5a4290357c1d0757c44ac6f09419590f148de4f8acee32291d358b052018741d00ca40467942907e801031dde63abe1240206669dc2bf31d355d972195)))))
(br 84
(br 132
(br 98
(k 9 16 0x1d061a1e03ac22e02879380e0f0e81e9e2201c356a0b0643d06c882848161854e4baa4c961cd0d053293d0b0f07a163603027a9309e819530641a22763a2a0e82c0b191655c076ac642431074ab0b1915122131b0545a0a8c8e8880204c6424090e8895c340b9383a22044163a2a0380a1500c64530d0b0937770b43607836262783852b22e03b1d19150645a2239854244241e621983c66b40f570d5f01b039645c0f03874349c070f4763a03868481e0313c1c441b0e8a9bd7801cdc74440f4370f190b0226e03ec113b02cee3b37191d1503bab3181315318e816b232026c6160c874190f59050102c0a3104cb56303cdc2f070e8c8496a0500e160504d5dcc6e0586f0580ac98805130deeb630b004050f37ac8c80e1d111721031631b829160e87888b20e888161d03d640b2c8c8260b01e42b2ae0b2d70bbf0741e42c60a020889c1b858c96a5a108ba91ad03a6e321b8036ac60a1248862090b0441c3109c581e0b039b80104da8420905244010b316300a310f13821051880ac8b8199e8e84405cc42c04310080a2c81ce991a5a74f81893e942e2691330f3243b170642e263ba9e440507090d4503ab20701c3a2206c0583464d7113b1d150c432110c4320d0b0c6a60282ccc450588a621af9ac22a1b222789e3b4898ac80a4f070f0546302aebab0858c641a160219c271d3108816c618ccc0c90b58573b1d0f0440b19106210b63011ac3b1d150325)
(br 101
(k 8 13 0x5701a9e670555c1f0d85c1f0563dd01f0701804a40315c37318c834042c1500c2a36170067622064541918e0c2c0475dc0305c7c020342242378741ec782005bc31004147614190180c808582257106ee3baf8c2216b0055c64ec7456540082c74110ce231610a193b9f0593cdc008593c0ac606660a47c1f0705e3e0600c2a162799dbc0313998d80a9482ddc6f05b385267110ec0a8cf5ab86f059d9b81502b06ee0aab89a21670b0d0bd2e20ddc2c1b0182b18086e0d2dc52c65d005290646e2a021926e0b150d570f91)
(k 9 17 0x740fb3be8021b06874546f07c4c0e9e0083413171f41c0ec64547d0bc98627d0ec54dc0772a32471504c0ece1a3a4200cdc678023b8eafd581e0300bd76b2e9e824dc640e802126766e3aef9e0b46c01290ec0e1203878ba1274a071306f2676ee3abe0d83d3c44428087c0b0e8a8160f838cc0f8042a6e7307c0210848161d1519044020ce14242b5aeebe1081e3e024263a0f87ed82e0b03dcd910f8910a21010f832126639e5442f399f08320719cfb583e0f244240985874020907e0802488480e3eea008243e5ac60dc543e0f87a7868130e88a890f0d0323a2144ac594c481959210f1702c06c88843706c487847210ec1913771d1501a162c815d70b3727c31750b2130f8514f22528a0b21e238e89908313a8542c853a8543c91459dca624055c14008e83a2e0483a0c85a0563590101c6b1bd8d640b2c8c8b81204c14740982826164f170d2106c1901048342e0485d740105c2a02848c80f0ac880b02898b86b58362441424910100513331dc0dbb99858bb1c48050f122ea2627c0417644143d6407c883806b598c4c18c15d5643eba838b8f978098bba805133311459371d148541d33e541b178751d22ba0e86c1a970741d0d1bc3a362c8360f91173103f2a44e08078126f2a8a19c4812331f750dc3e5a04804032c81c7c1e520ac611ccd916f06c061333042221b0b8eb38111d1151211015370d910f1221e0a868310287ac821591d015727)))
(br 107
(br 98
(k 8 13 0xa07529e6c8a286805453249337005228a1a561d44c3d21084558c8dc0963450247c1415cedac94155dcdc091f1282f0b2149031144a371344a1a6303d744d06219010689832398c434b541df8a507938ba4d8337af04c4e0107a6f068a563645b6c27cd004458c9dcf81a8b1399adeee1381327cd09c2f05b35bddd8c08de86e2510b1ae863192e8bc20cdc1a19af20d143cac741d0081e03308427a058e9b82a8192806921e8e81f550931d37610844a02179a108922506c0a213d03037af1b0e86e45492b8b0c4ab19184dc1089f26e2898f389224874dc3f7aba0843c0201821033b08421030f8042c1435819283702d491c023610837109e821128dca6eea73bd70dc42250b1d6329)
(br 103
(k 8 13 0xf037a962ceddc09bb91d74211d94809d5ab872253584239475d064a50d078e44af2d23a08f4a6f1d074d73e3783c771d5d278053d01457211d290311472790375e22f24ba73a2dd0bcbe0d835f4074857cfa008bcbe7dad8b03a422f79772f41b0361a721c836021b8e8723e8e86bbd6a3958471d06876021c83b9e475d0848a39154393e842f226ee1c8021d77472b0144a2a84c21128086879852e9c837051ca3a783a0ea3ab9f81a0186d3c1b078a5ac0d084ac0d0186d3de407b595f340d9583e03249f82549db88a1b3d0f5d91)
(k 9 15 0x1240c0d0f124108c8e808193189804130f17419130081300b1a39588e238bb7a630b0bb7a0d3180d13034f22684da6f40363472b391b06ec603d48b19dcdc427e056aa6e45045092b191d010045a312443a8b0f574dc4711d7cd20088e7a6e3203c4c3a08e72f2561a0f63c3d370a52a06e535323b20b46e7a2f064741a8e0de8b225795808ea29034ae258c6c9c0f018c23a0343c210dd540e44224ec6427064ec74910d1b15c0b0421635c895ca41daf9f83bab1b95cd23a3202ca42bcae76323a068af3b193f1dc9e5795ca427d78dc8b18092889030e88993392447c07e443c45c48e46c391d0d07e2b8b2144e22a381f235a1d816524883b6b09031f03c931d57370a43b0305602691d0041ea287e76060091c015f1b0ae8e085743bd3c5af8ed580d82c043bae0fc041eaf95c769c0308a023a126e17c041595e443d010f2a42baf15cec7434642906474012783226279d9f81b0e83e19296b15609450f4121e8240464dc14874360f370f87e573973dd06436072aee62ac0464745700464fc010d81e010b0f47404a2864eca65400875828a078022f1b05e01ab084bf823a328e0581652148481e9b8948e0144ee8ac3c29278534e372217c4c424f019d92785209896b126096b0e9b872d927a25cf741f1c81d114eca7641921053260989951827a1e884741d1c839abb52f470940f8991036305)))
(br 137
(br 101
(k 7 10 0x14840d48524041a13892026e0b8ee6901002066a0d43c0216108166901491903c060bb094465b084e671704e170f35790f2672b8b80b2c8ec3cd484c407014ec370300105850020a531e348340602924077dab210772e034ecc492f22200e1e27670d402061a8065c211786a571980858271b0b8670f18442066a620084201030563)
(br 98
(k 8 12 0x1939832115d00f27048c8440c80e2227770dad1cd5c310b97a4e5e84849bd1109c1bd241c4405b081c240f13d7b982e0781403312702c6205096337005184c45c3c07d8cc1846cc40a1e30814613117270c22e23984c41b8341d24446301476a20896a4ec2070900e0a188123205270884e1912e3249112baf80a2857988c827038c4dc4429c0e5e32310b232573182808c60195cdc292b9880f0182862b26319090226e398dc399e824260119b50641431958c1450047a1619792bc932c80926590f5131170a402170bc0109ac8c9261724c24066e164269a0b0bab8932b0981c3717114921)
(k 9 13 0x4382850f0260321490dc4209c59563110b180885499980b81dcc33822d130608b82e0e72e6850f0575a35832564263090d0c602318b80986828c63498c8505164d207491901064470d5a97a194918c631924c92050d8517210141906906673100a073d06c28b9c978720d0c58c370c8cc123998c343e8af264983b99822d63390506647310ce6218cf4dc346c39108dc1081a8ef26211e14520351de6f423bc8158c5c630642c8cab8193982b1df95a55a2cb2325703d8d7c398071f1617ccc8f5a4b8c40ac66e00caf59038c88a8f16464c484049c568a414018ee2d261dd5827ad0d01c0218939260300829bbb87d3b01a920e1580d6123804c45f15be938ab238062c4703804dc3b038682a28627d014270b95cbbb2611f45d05077311d263179390631e3e8be570505256070b44d26ac571acaf564a9ac8eba02e077723a4bcb48ae09e7c472d00a49ab578b0679f14caae8fa359f67c493594d69b92a0c9bc4e079f1ac19d6bee08de5a1888e071840e131749790d2111)))
(br 147
(k 9 15 0x3419b480f5672278f83601c2783869c8880b1582b0d1b8902c0b071f22c0b02c1da4970adf41583a7869c8b97822378d872070adf45c9c08a48041a0b8590f5faf0ea1707c5964070c4221e1a8a06804360305c549642f82750d0f8905e321383d5c2d1783c440700e5e2e1ab822e1e1581eaeea1a7200c7e5a3e0a2481a0e3782c6c078b81a4900a4f0d0f5faf06f1b07c581eb205c1c314c40b5a1e1a8a06424ce05838f9a84f035251428805247c0f0083a826ad141f968f88828489880e59058c8080f058d868e401c05e43127c2822052d1f2f01a2e03c2c87c48d988220d03704bd2d7d07c0f3105278f01b2202c640413cfc0b3e838680b3e83de80b3f19170fa720383644bd17270566b1900e1aeb4ff045a1a0582e0d3f07ab82892198ac0088e720d4f1ac8e927e5a124ac0ac35242f5e4353cfc5c27b48788892058ac1c2b0587c1909056120b490316459050b879a9082e0241c1e1a008161706424891c8786e08021f049684f038b80b0113c1c1705c1a5614c5c2c6c912440e36028087c481901c140407172101407028d80e9706c2c7316828070d4f17390340b279c814590149e0e021f81c5c7cbc1c9bc1e360485c1f2f0241e0643c0c80e54e65e73820391cb4149c0383c5c0103c340f170c4190b01c142514028080b19028481e2e420165a04828185a0d671f3563)
(br 87
(k 9 16 0x6af4bc4a0181c44330351d3c0025b22168883b3800c1564cc0d02e492905c3e24490683c881a8eae07c021659097294903002ae11073505e1a0500e02119f0b20717138940d0585148b22501e5659170b252188dc0d24110735ad0fc0f069247256015cc17184d52564028f80a11390526a9207160060712a4834042789c342497de84a622e1246717313504a0f390561e07170f40e921f81c3445e40d00872071713803010b9281f0b038940b038b9a807010b452079a958122901cd40c158c069c81e0d9103c370706808189fb38317931958b81e064621e2e0a416320a4076a4f63012502b0707cfc34458780206ae00c1f820480cb4558094b18280e35872662480d58ee6b15cfc018e5dcae2c171f49e1e0ac0e1f3e019680f24c58de0f0129370560e1a2218c022e490020a1b98c5c331d85c024f002a20ab21e2480524acc582e45a49e804a4010041401490704459064ec94630280b632d1f0146301cdcb232122c82c0b04828326325010335450120f0243e23a497896445a848878a4f4396731270192487c2c0b2493d64fc630f97a920e5e2e358f4070ac8e6b190120f01e08b58cbc143396829170283833a79f9c8673f0f4a52448b5876171c9e82e07670f1102e492b05e070b1263d1785a48196b0b249192f09030920605d662c05a485cf4a43b164c4192508b164bd44064f1f052dc57914ae2c2b3d170f355d)
(k 9 12 0x9e0703c0207c0601ab00604838a404dc44140f0142e3e13c6c1e3f13c0c0e2201c440b1901250153e670dc05595d122ba560c8c4220d804dc01590305d6a0898822fb7a0b20d010345ed49131792703c00a0607370900a06029481c7cd40149e0e1e86e245c2b1e89ede720167e07171a8f9782e378d84f1482c6c0c018280e2e351f0142f950be4405189a879281b930910f0ace45c0f0a45726366205a72562c9f8b2070d83e065206c727a590387a1c978187829380c8c4045c010040e310f0d00e322d1f06a310f00e6a3e03a5c610b2780928070b82e0d310f1d41b0940c0e6a1ad34623354e6a7a5202078472d3f0183d350f404a429071f0526c8185203012fc1cd42414590699c6a1643c0439078364a0d8040f2248f062ef203c4a360662038fc074d0fca7293d0fc37070907c4a09ab0044adb8a46a1e092b0b401250f435330f0305274563))))))
(br 76
(br 98
(k 9 15 0x4f5b02629158c8a80a82a827606c18c82e010696c680b83e5c2a4e0bc5c0f00e5e0f130d0aa3b180f0484fd3a5c749e341b0183c46c8b381e1e8d87a1a1d27150e71a5a08824095b0a42b0f0f422091842209771d155304e5a9e1382e0f2f00c970f5b02249550925e2708827630f971d05e971d19cba79190740314c4e3b2e0ec1b18a8070e868b241858b24e11170ef2e4f0f0060f0e8c8ac6a39b81b8a81a62110f0342708824dc411392e8ef2078256c148083c3a074024e8323d581d270760c308ea981d9747370a4271d06e4e5304d1c3c34540d00422a6018160262a0c2504188032e3a0092e3a12188b20d970f2709c22188b92e0b02c66621a8f1a3212e4e33058e811475b09ceb1b8344401cdc9c2634b40b0a9041701617bf010a41e2aa60782659158b8549c0f106850d010a60d0f0e99c9c04e3a0f97419b8360786df8aa3b1a285a0346454164b51d6c0a65c9c5b05c6e2d037665c16fb858168300e5c073389da8130d1547631f)
(br 99
(k 9 15 0xbb33847884344421174f1a4176701a2204ccc5d3eb401c5d9c174f8d064034543cdc390e445174e4b4423a220741d151903a62152101572ec370f978149b87837af2287c722e0e91a1d370a5142b1f01970521d158d80d2bd043c069f8323a02018ce0f14c88ce56366e159c8a833078d81b03968085b3707a5a8a1f88a0d590344c845d3d8c0accf2e6e0c85ce41043c02b2148681e348ac323a0043d3c1d679703c3a0e8681a2e2612f0ace0e83c15868bbc974e48425c846e25c69790c57444e4744b9b872d2ce27ab4f21ab6178822b868787e0d25c74042b0e85a8a0b4a4571220cbcdc72362a01e1a1b91018ba5727ac83a0d81c3ace2f064360c2c87874015d2799e5c150cc3b760e8355c9e0e8cd9c4e34851047453428b8a61706904bc2096c324519c343c0f03d041a0c8e80826591582dbb8e8aeec5e5c00836141b0096a781b86878290d0647404890645b7e079065e6e391b156347)
(br 97
(k 9 16 0x24a41787c88a86c4b848ae1e04c88071ad5c3c198922639571d111acce074ce0d7902e355c6281f0646a444d5f945c8402a832f0f0542644151b024210f0644222ae8200c5421488f8c6151b0885d3c1f4983eb21785e0d215707d3c0d042110a8e8341f0ab3be815510dcb2098e4b21c9bbbdd836336905415cf1646f76561c90613e34bb397d68073905e5a6e29874131c97ac8a60583cbc09908e475a4591b82e1a3b81fc6d203d4c371d17dd958211c9780e0f0d04c723aae07c353c0787e0b268f854dc0783ee30b7705cac34130a83da59de41f8a82a0f5333c0b9244c3f07844e55c740559fe65605c9242349cab978171cb48150f8360616279f9bb3ae8210fc98425315c741f671dc0185b395cbcdc1d1789e3eb20a85a152f05e26150fb383a0f5707d3c3634390b84225c74e40c1b0181b1089868262e392f0e4ce1c8680b4b8e99c8406cbc280b834b86e1a392f0f32c1d0dc180d0f0e88206c18d9b836722a078ce7e4982c2d4f330bc132d21413b50d171f6347)
(k 9 17 0x39048b804013182e0321004360e836cf5663154703a3941298390a6013fd73e8a88a1f004dc4f0d8d47092174f122174fad468691b9e8043a245ad741d8d05c1c8b8d23a620ea4f2ab8491cb485657348e82dbb0e41e9ea624892691b8e8b404792786a3908880d8742a6ec602e343a04c062405899c82e3e15530631a0ea1615371cb1a08ae24808098ba72164957172120c418b8065c314b8622e722080e920d05c1b0633cb80717390dc1a0c99e5c723a168acce0f8b40b1901032d20f864acae2e02d5cce1a260ba5c6700483171cab8581d1fb3a4ae9081706c18072e3902e729300c1e2b97082170f8e6dc06d042e1f1cfbbc83e012d0b5d0161a1baa9062c864065c418b9c8e912390f81b0f8b83ab50d9300e1a0d8361901891c87c2c068e45e5c4d8c00442071701d21130d01c7d9c0682e1642ae06474931b0b42d891eeea2d370b164013dc842c5c1d07842890b0ee26661a5a81317971f638d0820620906130d0f0fc550349124831d0fc0d2b391106e32410fd242120cdc74045510403061751a0213104261e0b44cae2419d742c2684d8c635d2b391b15472f))))
(br 98
(br 132
(k 9 15 0x4194cdc024dc8e1a1221e095f00b0e80802270f0b81d850b84d6a28362c8792988281e0c6b4341d11013ad0d09026a6184ec513a898e81d130d15104170a82a8276830093141055a88c41a763a2abf5e074410307cf8b220818765c2f104242c09cf45e1e038f41e05bb84828ea1b07a82309d4343c0bd4cee1e3b848588205030f44e1d9dd4c7454dc270884f6a0082409bb970c23d01048580d008be82078749eb4c41d0184e428c47a570d0f0b21e1d0c47a16021b80e0f0d13801a505f2675a120a8a03c02a61883c0282189380620cec7418a094c2c5494640d138822703c270905370310f0ba990409989381491c2e621e0f4621e4e05cc40f295c2177e021b8c57edd0905450730f2ac0414958c97004120a2085276129042c1387ac84a47149ca9709938e88a1d05897028788a050159173100a7a030c4970585f6b05410d6162c8ecc4943c04c316f8b318e83a17f598c2c1d3782c76b2020b32ede4b8b20a1e098e8632cbac042c5c1300c13170ecb80e13050a63337318584806378041e760760601ab024dc2cab1b8e8a8c8912081c3c33838b86e4983237972717d2637311d1121)
(k 9 15 0x1392e0a8a0c83207051f014b50bc17824dc9c149209cdc270092b98c8e8a2472988e0a0588a1a4886e16366686e1652458ba09c5bb986974509ca26e1d928e9561b91cbe82228945f37270dc8a048f82818c8a85933817d91d03b260e805640cc41482600ae81831a7028ce263b56078745e0e8040d64640a80a3a0187f340542f4e0551bb07e8ce0a81476b40eafae9b80b028c94e05310015d0b174090f9262d64a4229b81f0b80a1e6f9a5d070a613999880b8243d15a702414dca702ac8c956223b8604e2c088b862098022f5d1745daf228a6ef1632b23388b1606423e6ba561e058490085aea2ca41714c4713899885e2e9b8c9010247601131df0cdf16321b93e621b9584f56223a324dc41104937e133103c161d126fc4f82d7724150eb78c8008c89474440e5c84228a87c8203c3a2a228487c14670e81d05c302e190f0ecb9088a22a089c13210855e1f228280d20878043f2e5612e3242192432e8257914011f054021f9705030360315629540313054420ed582a1d008bc0c140143c1d15451087f0c29114533390883561e324a64e211d02a2287404011f052081cba38272504aa6162084a4e12a98a8e604c3c640607a1701006522a1e878031909bf45059730f00356064a0ee8a52031f05dd63))
(br 86
(k 8 14 0x441a5607cb828ea4e12844311cc3439112701a110501a0a1b0e4449dd47404c34bc4e0140e1e220b82e4a1f0942f1309c7434158780c0f0b8981a0300f3f563a238242108424a0f8242e178061e0385c7f04099787c12ea0a0142e1e1b036b70f0b8720f072562e2605c0b56031dc117c56028181a0483c142e2606872322f8946c75d49d8c0518cce2e038262e3598c147c1b0b8373e0d85c0f03c3a2f82032660a090ba243eeac64e01c7c378b85f630f0c60a3f824a077040d82ede108ee0b383a14c3c3a0f3e231a2386c33c89288d4703c7e0941ade06a38e908881b0e8688d6b31c886b11470243617878220d558be37511d12e8a1d8fa240c0f4487e3464141c87406c60e86803639100c260d0bc1a1e1d1b2715)
(br 82
(br 93
(k 9 16 0x84043e084043e5e1700c4e22884047449cb95e454487f74063b8ba77708434e8a891647e343c8d0ad1a1e17d040caf2288474241c818725616404179c819f83d2c87233ba10a2472564480e4a4b9c818780e0487cfc2504818064b87a09ddb70f45012063f07aec04af84e1385cbce41f8b87e120b1fdd02c0d0bc576e1f2e260c43c02188f49c212284882010481e4e063a02406160189c74a50eccc1303d381a16528764133030f01226238188910808584200a2894742109d140315c2eb24a2384e67121f0fb78dc10568a036182501073450d1f034bc030c8480781872323a0981c03bbb84fce12b4527dd007708f868890fa39880c8f784668a1f12a241f44a393c6809188bc0d5617eac0f0ac7426064e0482e621de94091143ccc9e36ec1d05c7226468f80c8d11a1a26cd0f348011d2b97750342e0e8840c22a24f41e8e869382141031458d0d07a060aa8e66d4a24f514449ec6938787a31076bc07c6c482b4481ad69a07988ea4d6ba9c07eee69ea2884041663403c68ad14347c45038323a065143c009b885041d019bfdd15a280f0f83a46343424a40f148121f069f8450d0f41a323a23a4c3902c04fc049e8360b01290ae2285e328f7e70938ed582f19068892dd7427a79124407978f4642c6c73228647457004644e7e0e9121f268780f0fd4904020839a1f127a224f43a1253ba224a43a449788a250f8e43fa358123ae10263b1d025143e39a90bd1c251ca08930f1482627740e9294a8a3905e1e1d77970315)
(k 8 12 0x4851b1503a2aa655a348d17018050a018a9081b0f8ea1615dd00217891287e34030e47403568dc53258d0aa088d06e0a142a420680d210f88d0dc1235d42d6a05e243e0b9c9881aab018aa397836031c874a78d1081e1d2343a29019703a85149082e138d056021797bb0728e0325c271a01e2e098e8e704172921310820d0f1544a06374fc3a02076ac1d0797cf4392f1b1527))
(k 8 13 0x54822f0741d018aa3c0d0aafc59250e61e011787a8915dd0c57e341433c691a523587e9223556323a027568d1d0d1503a62074042fd59a46c542b2f909383a12464843a8c81a2c8b98c68391040c0fc44e544c4030e86c1f6719093123957004361d074363454bc110bc2208c78e8323108852ab0d2101e28c58bf560d875a46400a895ad6223d469190f0eab81e2912f5a3a1a2a054621106852151f03a22054429d4c43eb4357ddc170081e8782c3a2a320ec0e1e0a62c7445740d0041a8a00832310f89578d0547)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch114 : ClosedState 0 238 (0x10000000050005000000000000001000000000000, 0x1010100a1118140010101010100000000000000) :=
(br 82
(br 164
(k 8 12 0x2c7c852999ace1e0e02dac6605b38181e0289e2b271b02e3e0f0f4240f0487ecc9e0e01c93f095d989a0385a0f273d048281a282308d547a2e05d547a3e0f80aaa3d0900a0b1f07a0a120609e4e2e3613c2e1e8482866b61e2601c9c0387ad82e093507c12350240c298b4ee120e0a128ce460f08c5c05153c20be4ccd4242c29c662e1f1307c1e0e9f1a0564e910f11226a095922d6134ad540513a24054f13504f42b04b4f22ce36208a21582c883b252d8e61433a08aa67510f4120a321341e56209e88a3904aaa82660e4ac396f67270315)
(br 176
(br 137
(k 8 14 0x6101504050145c0b4640d048c028b8f25dc28072e824e1c41442ad8d60a8216c0b06232518401a6828066116e16cc9c3c2682cb41dcb85a164a05a3f907cb9390a42968198342b885a8527b30103209d545f132db3064d611864c50c81e08326b75114065a0a12019bc67098de4103270ec1e1df096627010ed06140c8284c018641784551bc32853b512142a8145a7632820c80ea8023b0950a14f046e07d8ec0233660940c45018c938de252084107d8ec648cd159adb090a2f88c01b31ad2a0a320ee01192b270915)
(k 9 13 0x9454042705a75332c8f85935598592d0b48c6a16022cc0fba828984c6805279180a4f2702c6f5302e560b550acde2d85b38f81f050260aa606a321a9187c14051ccb6cd54240b27acc041c2799dbc2794c4f676f04cac9c1319c2c552a482ce562a2782791151584a232c84a0ca448e342c046c0b1ac2b05b39280b350a366272d10a9e0981c2d6c331685d09e59342c147c017644ad60cb3813a0aa84a0520b395876e10ed445b09c94273582a78ab1913a099812b39386682de2a096cc9e1045a25972b1044123168354d250b010d5661546601b32d154070c9aa08ea5f8388c8d331c20e708cf65ac14240c2508d0420c88b22e0a128830b0aad80e70976dc15ac0b0572c0785048b222a344c0ad38828d779108a2a5d2bb702a57c2a601853059a84b6600f0438e29a82854ac411288c2c80edcea04cb22e0935058d550090527a283b20818a80a2d8164f410281c6827048291a4f172156c4ccc054ac0e04ac938039285d1436138a612b26a27918080381a782609a789141152304c0d938a9a8077304c2a36099222b960a058c226075b670f))
(br 68
(k 9 13 0x6f03c1c82378de1d07230365629dbc671a208e938060ba4a06130f082460187bb24e3a03c940b9043c3e01bcc04d45503c04011041eee3a4e572e1e43319ac2cb5b8ea0918822519632121f07c46ae81c32020754c2404a98b919a85801208e841031046c06d44a6ba298c2a24b80d05bc41191d2306f250c9040c006a24a19a9b784a5320c2855bd5040ca600b88c8e9a80c9e8e83a0f4aa8266064e2a0062a012503a02002a63aa88e8a8c839048742a324f660185c4104c711d17230e6034d3046a410703fd339196e8f1cb98b8781d2b0f46600ce6193d1d3901c56398e8b87a0386c7baa0dd342b3d4511a661d1e81879382759958160ac1c5c4c0f19c68f8060e40c3c3d1527ba23a02c0c209e8e8c8066a4f4749c5419c69a20f8461f0ca983e6a8648d547b521ed98384619acd141a9985633a90827a1303e8acc64740ac7574320c856aa3d07030905)
(br 188
(k 8 12 0x38f839033319c3c030956600d9d3dbc0d938940b9e82414139c87c1366561cc551e8199c140102813b783b3a787ae83e090b82e4e5b072173305c670b8793a784e0101c7c0f63c1c245b0fb3056751f0560e2e0f41c243545ccc270b9e94c591eb999c3c144c252088cb62702e46268f49c118384671171347a4e1e0deec351901848284a134f49c214cc9c0409c783207050b4598f0c9384807251387d98e81b19d6c3c3919d1e360e6141b270f2b036392b268aa6484cec6f139c9983d051299c3985154ce209e93878197a128187ace04ddc4a0119032564e0c3824169d71042bc9126032b098f49c6a8f6a402416f3304c0333a15741840caca93d270f1d15)
(br 44
(k 9 16 0x141c0701d3413468bba8026719c2659c68670315d703602674d0bb78275f08c4e150484f762087a4e1e8ab384108c95bc852703d70944e0900905340d49c472e05171d054a60ab3874150e836236708c05341519c8c6ac22e9e86a4680c3a0a1216104018e9282c411523122a61765c756c750e8d61d4d048ba7a0a3b9740100e0c0573175ae34d43d058160e058141bd35d0740a250546e9d9c3c910384a410e4824d138a8184d411341c243789c6a0ab3eb934744b11891050a2de3a0d60c91051b150080705090b104030392815530741d8325055048c130f43a069104c0e15672721491530e816ceb6074d69a106444e7a35848287e684e16c1705130f468b30a9686a2d410730ab60244115910507296850e5665a2d8e4554115270305a050906a2ade0b6cc35050827a2a4e171d330f4020e4559c4112841128782e0f1d970942c0d87544a6411523082161387c0709b3036e6011442c662a5a3980c1b91074364e1340c1e0583c9a2a4a0e41e17734b033390b9384d1b09ae6062a1f0663a125a0a02b144d199392e051702e271d2e84e2aa20949741c5074360e81e1b15412703a67791783352b)
(k 8 14 0x9826150bb78ce010b164010b098543c97008e82a0099c2c130f04a5b0f008670b230ef2e4e13864547584028584c04c046c540712e322a1725c9c74f41701c26176f06c4103008242c0145c8c3d0b9380602091d04e9eb30292c4a0820b22028b9221327b709e4611a0d6c035993c9de4048289cb6ea04e3a1381cb9a87e681e098540c010a84c6f0145cb30a938e9e805098822a061385c7424cc228020f61250011d0b81eef2e4e01c0f450e93d983e13878240f83fc47a09c103e263d04ba828208087c0f2709c5c050945012a6718b89809190cc030287938057102de45c74d4118826ade06ca9208782c8841030d80ffdf8e8c8191d0d803390e9988a1c8740c7a1b0f27152b))))))
(br 84
(k 9 17 0x1a8386a0388d580a174ac0507273707c02091c80a090f59007731ebc81b079580f557083d2d986600e0a1eba016b44959ae966f25602f6a5e1983c15ac1b1c9240f056700717934b8071f0507c2e920c83c0f666a158cc268bdbc660386c5c170fd101eba169242ef34a9e2c89e272ac495935191756a6b24f444e0ad241f4f03e1793278ce93a26b7a06c1e9e02a48883e1e8721b13c3cbde6ce3c4c4ba3cd601602138242f4780f58c803666a01f452acf9a05c0f3e33832b335cd09cb32f3240908846110f2ccbc1c2f028b9584e0567019b52f02b58ab2c8caccd7442f1385e2359808ac4f97845ae96b4495992a27e559fb42f124220ad60b865666a0bc05116b1ac7812030f49d5e599c822093b0bc22029182f0482d78463b48c15664e118063d2703c2e5e05fa27a2205966230509d9a903c5e118076612a20bc461604844140891a4813660f8aba1264c56b9c9256088364a1e984b505838b9259c8c3501c4e2e89c73248441f440f2489c7711a52bb3791d014118449411392b0bc2503285050cc94dcade16b04b66598c9a835ad09246124734b66f2560ec724a10a19d1ad054f072de07a6e233b128e43c11ca85f4a16598721ce8de95ae818d62f2780468ae8bb221e05ebb2a9f0bc195980d285835ad0223dd15d00f5123112512fb3792b1b1e4358326b5a79d1334f32a669e694691dca5689587ad352a70113b0bd4694d1049cfb3a569ed5d1d15)
(br 98
(k 9 15 0xb301ea6528cc64010d83e3c4c004646c2a8f46632062a00ccd6c5b04ef20389c27795300407498f2308c00c78cf446474232d801a5030e85a1694ecc1509c025309c02498f1d230541b0ec78c95ae8092d03a2a2154c3d6c14c241c0300db6148c410f433030e8a80b77090060ba502db40466340bc2aa766166ba096cde474050bc681e038b8d9731242724f3bc8e828b78e8a80104e281c092704c162f1aa6138540100a4ee6670029a09b0a48e85e0ab7805277301c2ecf1b1e460080a0b825256613c78985e2089203560063c2f5d5902f0104da814034923004072e84d98e8ab1448d663a08d66a2062a0b82ccf8e808242f02403565905c670104918582309050160300c76ac03006a23a462b1a332a1641d03c4e141f0143c1c2d175b01c0914c025e3a0091a2a006344c8d1440b4115031b2020a818bc76ac8d59196b01c098e96464130a8748c478996c031500e172b1180389c2e03a482f5a46572a3ba60a241138a818b60e2d83c36070042a49671300c5e9768804d58c99e472a3b9a05817950f05123054bc032a3a0b9251e1b20323178082723178b846923a0e86c1bd1152b5d164135dc985e16cbc5c5de68098a121608c5d3c0308cab118c858c5008c8e8a82a0482f012ac242c178e83d0b0a227a90d876de3b562a320b83a1704da832090b85836288a2323a2a472a23c042a02a322d010489301278b89802f2c8c5c120e2d8231915036d8dbd)
(k 9 15 0x8c972493cb41100e19169b8322d59270b419334ba358b41d4cbc610393c9c4e3c4bc78ea138c978be04ebb6a49d10565fad16a4e495d95230445e17ae84d134445e495dd12d1d08a0619c0ce41b0cc37bf0dcd32a3a32018759a0ac6c3a158744574b4159c8de271d10467ae89c745d19eba4e365a09c6c09984373480a9856694f8dc367680a88e8c978566727b3c33874657c4f0951d195fad05116858183c92056aaa23604ccf0cd49854ca23aba462a078741d9f19806045ac746b3387e6807891640619c3c1c17ac8c88eb409b389215338eaee880e018bc0d8ab38583c0542c6cbb3599c0cbb4f816ce1f9adab619c9e9607454320b83d2d6c33858553e5e0559c9e02c0f3ebe460482c5d198a816072ccf836594f2d03a2a1ad4c754fda8070cc7858322a5e24c16104767c1dd3e164f8e8c8aaf8de208e802170b02c36378e8ab391ca80e06c5464070ce0e96195b0ea1603a7dac070542d9cbc53009ac130382ddc079f04c0e9e5a03a7c070049f170a85b38ce0546c2e262145a7a67074f236d8d0ba3a17474551a05e4e3a09c3e342789808b4938e8090449c757401c443c131b1e0a4785447ab5a4d1092090aa891e4f4aba3a27cba4fa58d2309e261513e352c048c81e070512c0f530120e39190bc120d83cc207278f13044270e64e2221424038893c78282b7917d7413b9a984e39848373c938885d610981d263c8c6690abb9e0489d7c64741844474960d8de67ae8e91816030a2ba5f1d191595b3))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch124 : ClosedState 0 238 (0x10000000050004000000000000001000000000000, 0x1010100a1119140010101010100000000000000) :=
(br 100
(br 82
(br 123
(k 9 15 0x3e356415c9c097119028e80f1d04c0b8d0d06c7e214f2ee3a2a0509c9e2340e42864fc35dcb57c03b782c05214e6048c86859052d3f0de0e0bd4c2c763986434a45901809179dc2c0b07acd2c68714b809190f27028ee42dd864bc74570645ea61b017a98c858de730e30a09190d3f24c36048c8e8a9b82d0701c2c0d978340a5205a16362685e2d0b0701aae070f130cc2d02834a6340c8d8161b06948ac480705948760b56416e67e168182f051cc065a2606c68f80281858760c216e6a60d45e160a5229c1c760d5cc730182859f80b2903439868c2321620ce232767e2a03436161989a2f0b038d03b19971845e358310a320ef040dc40b051d250741d03a68570d1847a09350b0de077770a243c0f0162654025643c3b9a0340a590f174742c8763a0b772e84b7503c3b0bc2048b20b0d129ac6d280f050b20a96250941b0a0968e25ab8289dd41b0e8a8ae10a0913a5075bcffe028943229a395c050900c26598517d9a998150760b77257103c0b0f412f21cd4d064a2ff0248e03bbd282b8aa986f048393ca8c85d251e8244b048687a1e0a14c3a2a0f54c3453419297e25268241f3d05352945)
(k 9 14 0x10a2f16c5f1075e55451d150b706530b62f130d0323a0d0270ab64e1e03c34030bd0a26b63e0943c8d018f83a184192298614754c540196834240d00d07c2ad8f8533914c3c1ce0818068668b0ab63088a7a323a2a8e760f8130f0ec1c721a1c8130f0e65e3b070d0e406071f4f06e390d0b2121656c132286879993a5829ad87906531d0bc3a14d143c3414506322d4509011435441dc28e6c2a63a2a11a0773530f2516c070d03f132d128398981cfc35c47cd42704c6e5e2288a7a2f1d03a0614c1a7e168f4749c1d09979c81aa68bc943715c0e72229a845592d83207394b0e51a1d2f0d03a0d4d658720ff0c753314a29e83a8e9b8e4bc9c3c099f83c4b1281a1e2f0705e26198a636ec058fc52b21782c1c331300e1f1ae61980ec319ea8660d4d07e4e07149ea28724793554453d234bc3d3b0be8e3a8bc28a2a34b49ccc0c7c01f0407754b00e3c07138665403ca9a8030ee08066a018bc7a0d0e94df85a229481e1484e5a8a3a0d179b83d17dd83306a880d0714caa283b3d178cc0c7c270741a272d0343e0301c3a4e09d141a138e8ccaaf848281a20c0a308e9281807530e90a42ea86878448e7543407468521d075bc1ea6018292979aa1b43d298beec3226065dd5e3a098535507214ac2b149ea2878321307a32032282d2f132b3927106131cec8720ea2a881b122d81aa20cc185e728e0c80c2891ccc4c0cd7826da6a8f43d0ec1a28032f392b27151b))
(br 84
(br 132
(k 8 12 0xc84a1f5d04a02ae1287d3c075cc2479253501a250fa781a15094055c1b0449f09450062a03a0c3c030101c4494d4038a7d46e088541201193342905875dd749e06854254f84a52150157022034330673094500e3c85c1a3c94d4bfa2ff1643a0e8d89e00ab80e5913c0ebc110481cb215c041216ee6e00f3b038e8883a0f0d0dc475704742d6828b20b0d350101422cf10a0a0d3509450545701088151b0786a57010b06c1eb241854051d8d86a02061df3c9e03c34d41c943be7826074f1fa5)
(k 9 13 0x1b0895bc89e0787c226a0d81f3d3503d1b2b0181c45e45fe02422560780c1107350cc1a8e2a835e694049d81439a388892088780e3e6a7e0383c49a58143c8383c3c839c8895802ae0352c0a05a727e0f112145a029e0240e008781a113f4501c05169f8f9a80a2b0153c0d05e0d3f1f3509e357310a3e5e078e4351c1341c442b1a9e8351f1c979121f06ce435e63c4c04804a41cc155c73353f0051e1cc14250157094d7340dc24146a1189c6c370dc7225ed238882f39114722235730bc4e110e4363d741b0891c3969215da128d8448e56008248f01e1444038061494d6b4228946c7701cac03cac1c944701e0ce4442534808113f0078f4188929abc8e81a88e36560886c0252f21cc6f0c84a2f2951350ba295100f680d804a5a43b888ee3656094acd5e45fe0564a1c8a4371c8ea3ae80ea3958361f00c564a6b5a348391109472891b2b1abce881ab0a488a25010046c33114721e2604a32f22386c22ba08e2272d2571d08eba23ab83e19929a8180886d144a39790375e0786c3a4a048221b834508e36735a574a039490d0240937239d8370749473da47115d0349233077451cbc872475d112b0ba8eae004641d02653771da4a281a3e06a14490ea883b850125353f15))
(br 78
(k 9 17 0xd0e41a4e088610887868c84e0d80c443d088785f730f422a63e0a05e0a3e118443e920160a0211815240c37888114b178687c7512dbc751a85808382f11390720685e720e220c8321a0682cea0a021e0e49c490f89222e60e49c221f5303c721c8220e3e5e0446c1b0888a6a1e1b1e2604ccc3c808f49c951aa3c0eefc041edf9c835e44414808ae533714ce4bcad124bc45110dc11450105f1100ae80f1786924035e0780e220380a284e1b96aea222b979cb98220228a1e39278f0500aba1e4043b9aa4af82242844534197a481e078fd84223c9786979045761404dc8c74038749c5e0e92c19c4818bd2427258bce44b1781b1d04ccc9c35428ae354b21414661a1e03f350d4cc15cc5a92c1e0a1a530266a332f1f5b0445139002161c9f8752429072495d3f0bc756c0fa489252030f44901044346c0d394b0a61e0f4263b3f0eca524111a4be1ea99d8e81d178983b629e8760c6c1847a16521e8ee5d0b3f0662617858d814bc97ddcba692b8238a3a020080c36002c28a3aa2004744a9b4f45e364e008452b0cc2264808987866112fcbe573b1d0d190b61e2d81876132240d24551e8bc6c190c2a2535f0442f53289b8e918a9121f02a8977330010b03af8008e82ae88a0283a0b0791af9a81a028781a0501570f4b20085a27345900b010f83d4eec0bc3415746a520544c6a0fa799fb83e00822028081913151d5f004d49e0582f15131a8131f4f33a58d)
(k 9 15 0x1d2d8b68d16e14ae5a0387c070cc19a49f89a348c4901c7c163c1d4687e1d1503c3a02c3a02098d2d828265b46a78c81b0e8612b8ee57491505404fd740f0083a2a00695d40542c055e354c01c457c0d4b2981e110f83d290939c198f6b57c9c14270023200a5828021f038e41a808443d4c350e4222f85672364e0bd44853a9382c789849032143729090be6e4e04407889b93808939b8350125832311435250466e03c3402e60a00412114f822f26e1c86e02ae0880d1100bcaf938c84e1a9788a25011ca6e251ca3272228f014021a88b9a98e804aba7e1d5f11252ae320d8131b1ca5938320055c1aa4857454480859486a2b83f4451c80574fc1e984642f0117c4425351d53159503c5e2483c3a2210a3d08a28787a2f392709cda13a14528a1205d13bc9b8564a3a0493c1d0d93c791801004749c2a06c0e220e46c9c270884e215140c24163c248e4398f050e43a8d0a8d8da0a45494060cb409036393d0693847828660d27450364e722606e36159c938a9062c81a0e4e0ae02090501e1b3d068049d16352c0f06c1e222e97c0285a371e72262282703889c81b2f27c3969111144a03a60d82d39111144a02ba3a0e52c0f1c85e2d1d110a45d3f0bc740454150340f11096850501458d53ed))))
(br 84
(br 107
(br 140
(k 9 15 0x5ce570dc4e1100922110095839114f0455c04c347cd6f4012b802394fed13c02844e44aaf9a244c21bc9407b4394704a088320a1e089c84a03da1c83b2305474f2f428a4d244a22558c86185128263e1a6b5a2440211bb444ac069788d3c0d35791241a1102c1f0d24c88921f04874090d3b0e6160e44c440d169df08048e87c4a76829d81f03094450d0f9103f7a0d35a903404919d8aa0d128be440d76828370948d545e078e43444bd355104676068e43a221281e1f0d910741f0d356109224c14e5cc5e1d4703405128181a3b0f05e04cbc3444e53d74398bce40c80c94ec2d0dc34550cc1a1e4b222441d1c99ca83776e79c27315c0f9115ccea657641c83ccc1a0c95c741d09513b59e1ccaa3872254f0503b0f0ea28191d2143318475440c9409ba8288c869d8f9a81e94c14dc27a4e44950d12ac28519250163)
(br 68
(k 8 14 0xc3a296b00c3a293500c3a07414a55c19094d41cc14e40e8192abe684a3579072de22524230512858190691246163608c141a03444e444828aa4a39031142a4f4144e6e25385a312361e0286c92520441a8a0441276270f42209053701a0a02889c8224a3aba064141a3914c57010cd013d024ec370f86e02160a5201402390b2fc72264483205bf10a3d00939b81a1399a24a70125911b112371b11409890f828056b154768933250893305014bce40c138151427370bc06ab8bc14e400464ec513081928eb181d2702c3b1d234481b23250dc530749464255dcf07c049b87c140c9b87c8c230c92b582ac1a160319253500202e243c140f0d00a11371d00205868780c0881661193b1d25578d)
(br 176
(k 8 15 0x5004351417889c86e0d4346305450021600844348a4a02844e4ac006449400b19d835250288e1ab0a486e1b952324a0216520ba4a76390475e45014943712809dc26d784e014500494eec61280125634f9100a35af1c872f222b188a251cae958462ad0ac68a089c898d863190320a1b2309c318082a28093b1383b850ec24141ac8eba76226e1b82f0d051da4705113908a3086c42b1808c86b187b57444ec31809da22564a3a0e412b583b1135ad0e43abb56044964c12809056bad00a11550444a3aba6e3b811551d8d6512782929180a0c8364e0482a280a3e0ecd44e288292b18183a0e8d82208cee76060686e44090248c2cdc1b078460d0346119010046c2c010d632113b1d046d6064a0180a0d131f8d)
(br 188
(k 8 12 0xd044e4448c24a1a392b112d6225aceec64f1127aba1bc4e91123123963330ba63890f1330412b1c98198918ce44c551e872258f2244a1e1c97ae958d8890943c25013b06a76178d4f5242b04ac657894aea457894ac045d1263d5d6b31c48d9483183c671218c247c1405138c60bd74ac050f014a6246c550ae246a2f490ac110f076c6662a852333b0cc15ac940d844acad09a0ac6665e8441b02b1979c81892318c819052300a5602b5812d707ae80ac66e006c618402321b88949d846190898c660c984221e564a0bd1c0306828ba5711391d)
(k 9 15 0x224725d76808804941a392b018160c88dda56360c844a5e41d044465789016323591928763f1a1294c720788a25012904a6a1d8280a7206006fc721a80494740769efc7227852194280928db184895a786619c88a5ac19148561a6a032ed2b0d04a5646f20bc0c178d859221e1d4f802a28943c36352b38cee52ba0d86a910d8043c00bb8e83903037127a09cae3a12661288a251c874514487828250f0e9a9221d0104f962fc6e027a1c978d9581d3507a0f0b0e8282f1ed4a246c0252c603e44ba129a8251d2246e250f570644e662b9481f0305cfc683e1a804272b998786f13998492f095bc2f1e8c858d81b1a8c623050d40a321cc155c2c191395c3c3d17b781b3b3791a4e573303184258d0b44a2f6f18c6a4e129527746828d6ed110ef1a36129aae866028d4391288d486e258d094055c740db780a090446a010f0d4023a0024b06363201a1e1d1c86ea4356106c3a024e5600c450c8c606760a00cec921d8e8888a2506e4e3182896a425028be246c250bc4a168900bbdcf06422bd2b2b8161d2286c19256377010f419116f4c65600251632524c7c2cd4a4bfa2ff)))))
(br 132
(br 68
(k 8 14 0xbe2406c1ac64e6e19cc65e271f0ae021f0dc74671a95c5c1f0d19cae37b192cb802171a8c65e0082f63791a928582e0a47cbc376795c9c1f03405824a2b834012535b503e1387c34bb9e07d1d9c376b064d433c284e0688a2f68231b8343c03cdd14298902c94055c15c04220d451ac1480abc48ce3ee68f2243e13804128905e1e4b821b89453838f809371283b49f09dc7e940fd284e090fbb83227e1337509c0b0103352122535045270f0086e121f296305)
(k 9 15 0x7c571acb8632f1a81b2f0183c230c95cc6024a163b5ac0d129a84a735702c251d1984a358f94b18288a250fa78118b8debd12178f80b8ecf9121a92e6cb85e351bc060f064d4033859a02ce57250b0010bd780217450042e3e4e4482e3e5e0bdac0b672b92da8ce3500d3d0484517b41f07cf41f2f224291f096b050228a0443c5917199287d3c0f9789c6a0ec2e115d3595c6b2e0042e5e35174236b1a95c942c06c487c5d27004170dae9ac941280abda85d2ba293e2d1a8a401576b0508a2e250fa797f45fe118441d1902e476a4f0440788822770101d2277090516401068765c59b5244b20a4e6e059191708897278981c010485869a84286878c61aa143485570103c44009ad8c223598c9103c2868482801590240200ab86a570db533c39869a81eae168d58c149d1407ac87406008d6570fb50365e030d43c631845fae7086a632bcbc1808586b230882f0f244058c140f0bc220f0701422350d81a7928072701ab20b83978c72e1ac94131ad6417072fb533c0f048121939ba8b452d6196738f35ba8731301968a58c1418c940c26074f1fa5))
(br 137
(k 9 14 0x8c010b80e01492f2d49c39ab8853d248248c010483d8c143185c24021cc5c02461ec5b2e1546f3983918b5244485318637b8f11e2e568aa1963019700919038097b1f6a4e1cd1eea2d0242b01290340f270e7b2470f5260f0711214118f095d0d68f750041106a380e3f6735c2d68090f6305370040f0085a126a1d80403804dc070d4911007372c80822239845c611cc24319b9580cb9380701e1434428781a7a4e0e60f070d1114416bb81e760e121a8110736c24dcb204b18082a2849b98170701e1434140503498cf59c641a2e5e06ad41345e5e9eda868b81eab895edd9214ce126bb0aae8e1e83b99822d6305270346727168aa0706c98272bec85d850fd9d1c37348342ecaa164c1c1444e419c8c22f206c0c2f0f630d43b110bc461117057113b0d4ac065c0f0c236038b918c200e473e29172f156309b8c82b79231845ec6021610a06461d81c2b011109c022f630502e46079236117029784186a4d84440c8bc23d6230526f110a4de3c2379014925)
(br 147
(k 9 14 0x5705278b9241105c12275909c1e1a8484f249f83c440281292158b8384f350287849110284e11353fad0d450160e608781700858920605c143d5c0ac230b1b17126ea0b05cac02c8878172b058d869785617815d4171b13c07050f118904d0b82e1e1a0a3489e1b25c15838282b074f170d2f0070d1715c852ba38ea0e0a4e00e5e690bc2e1a563a93c9233c985e170d3f05e9e050f113905e249a8160a060289ede0b07003868593cbc4e168289202926ac4902ac82e0b8042c750bbd4141903a7869a9f8f875050149c249faac24814fd64d41f8f8023900b07011f2f0d49ef402cb202390f9789c64058d87c720f9387e0f0ce0bb6b7b26008597a194f3f1f350d0fc05ab1243407a78560f05890de0e27801ab493f1f118f00e1b069783e0780cb81b07c0439172f00e168bcfc7cd42c428f85a1f012247e1f9c8ba780222878246b01c0667951f05c0793804128a0192a1f120b81fea8b83c9c172f39c100727390e67e3e5a00c24079380fbf011440cd4ca84a280619b38ea0b178b41705e4c2f0bf53f1f350563)
(k 9 14 0x5c19010fc0e015cd647c338087c34d407885ad013703c3e15637296142808c92837068e4ac0604ac80937002c209590fc36d40a4e1f8920e06c0e256b029240501ab1240f03c52020a6e008fc34440d834bc0d0d8e49c3700cd4671b250523e3909c4a00c94d43e5c0f928251c8d8722e5e0f9a8581e1b0461e2e0de0e39172f4f072032f00e2e148d8e49c350065a09564d4fc070b26a06523e0580c44e08b41c24531d85c06c48072c868f45e721792e082f03291644a0c80ce63e6a1e0a08e4e350f09c2b1492808020f8240d013507c4d06c52c2024a1605c3c3e014f0722e00e2e7a2691e0dca91cf43c9cbf23c4a12caba80b0f43efc1b25350946b4d01f7e05c1f2b4e7a52021f83f0041e55d41e8181c733381cfcd400a68f4a403148d6d73f2d1f0a46a03f2aea079480181c7d44d6a41f2d09054563)))))
(br 76
(br 82
(br 114
(k 7 11 0xcb2149aa23606cb46d06c548d048f3a8362a0081c5f1b2d2140d836ce821146c0e0117082be1a960d80e025bee4e06c1f0ab68587205c4c0993644546c4b11c7c8539122364715033300c5d0389606238a9c88e1c81d2c7c13173f5b)
(br 107
(k 8 13 0xd40d8360c1906cdc04370681a36721683f398517ad80d0780c851b0ea89181b06df81a28ad8f9aa380f0ea3812475b074729103a6e025e01652021e879aa98d623878746b1b00c3a35a146d6c1b2f21432473501b2d4a8caf8061b1221e0311c6cbcdc5b00c365e728220882290f46f0d3f012442d8f4fd044aafc3d37911a804343c1aa44be2a9b915040c3d1790a6a228640474950cf220bea4b626da0f514452916c3c5b1783c4c2d2b0edf826339585a25a5504f57ccb42855911597829208069cce17c19e9b8d85e4aa083f01b38352c11ccc4c672b1b3927)
(k 9 14 0x14efc3409410f9a8a63d868da1d4103407531f2f00e1a158a46c3f3903436038dd06341ba3d7c723a4e09d2c6a428bd1c5d0389c5236b6104d40386c5c411d2f0e42e1b4d6343a4e3581e095309c350b848e80e1b0791237412f5bbb01e4e4b03c3e6a1a8bc822c81e8a2fc651e451d27011041d2709c1d2f7516ca40b9524e8a1f350023a009496dd80bd043e448e01e1a4e16c5f0d0f414b03413a28784e3e6a01f7e1f350521a2d0ce1a1e168e9383a412f01164130f0e83a521383e6a562fee118010d0b9043e6a008e4f60f8e42ea60ea09782f0f208370af5c3c34132c8561e07948b82e721584501cd1d03c820a40459469228a1e1a390eec93cacb8120a404121a2d05c96030968314b08782d471f14c256c074a4dcf7039009bfbdf81f1c8b80741fb86b981a19954700d8980c48172343a52026e074262e72a60b872360b60d070f8e45c4c3af65e0bd1c23918bc1c29978b8078d091061e1717ea62fd4c29dfc1868082514170025e3045eb62dd9471f3516c89075848c5b09234bc012d92a892317db8124a97812b6ea17c8c5e44809685e0909602094535410b)))
(br 132
(k 9 14 0x4e2f022be0985e16dab62d8165e951225e273316eec059b56c33235f1525c160586e5f1d155d16c462d03617036172333015272d9986898b62d076d4f02c131b0e89c0a99816dab6002166e1f4a8160f8a9980a805dc2db4bd9c0e8a802154b0020d0dc7454bc0d0b8111d152d00c111d0b82c8a4352c3d6d5c415d854334f0525b0d0ccb419a391fb827239500219868661d15470642d2daba093c1d0542c150555d4c074f104570d1688c0d088a61e095b1063a0d8352c462bee048ab1d11c34540cca61d15472395775f1040b27a54640e80d042e092d01dab02e5464092deb05c02b2148532e14c3c611e8529602090b2786a28412f10454411dd1d926f01055260cc1577472311c4e170d24c0d151845e067ccee2f471cc2b06160214e4c530d091313c05918b8241785e4c29bb83d472301377472f048585b0f48c2d3c341c0322d0b01144551c4e05464079341036d35)
(br 107
(k 8 14 0x24c1a4503e249306bb85a9e0681d0d951041a960352d6cbb1444e2480b39783a28904ac06caaf8829e475a16c3c3f4917c740e8fcb4e4951b0225a1243a1b372f010d1371c8e8027e06cac16809fa7f08b62317a540f0ee8846248e4bcfd9d741d2983a03c7eba8eb601e1d008e5751c1fa48023a0fc44e54cbc0d00474724eae0d8ab194106c9c410680c3304ddcce368e13882271444f562389c3465142487e03410a47e0f0d1914c0d0ec6c928e477e01874270c9580d00a588c37808c9f802411049c28a39181206d3c4e0ea084e0ef980d589e4603d3c1d270d19ad12409c04fc011b0d00e8fddcae03560e87e021a32230027e06878ae3aa6babe08d6c9311a481e1a1065f190d01a321e034f1f35)
(br 97
(k 8 13 0x6c061605c13110dbd8266a1e2b8d4740d85e1eb233818ce0e02282ae170389c767c1b6d05a2e2084b779324d255c2480c1ebe4501c7cd4fc2581e17271041727095903c4b090d022521040c2406c35ecae1f1205d6467a58681a110342786b68bbd8a604869b4d40bac8341b0b20d45177b041095902434d45ff7e0b49c095300c3a070d8b222838bbd9be68070b9180e0256465040d0e8bc5f1a41ace9609f0a46248352cd51c7306c2217138e827048b868271b196270d178f01c36a240d07291b489060d8fc4c0e2e5e0be442f1b0b8721ba088b58410b8e8760f83948222f3f357bad0bc061f09c7433a3878a444a4926491d07e8853930e433978f8589311a3a48061f046e667474f3f5d)
(k 9 14 0x46169380f8e45c05ae8e4351cbc1f83c34925a82c4e360101e1b11ce6d40f96a7836228e4fd2445ec272b8570d249fab4068587e92ba09e360f0d00e4e2e11a4d780d80591a7838685c935ada05d64010028e0387eaea696039686a281a2e84e2ea79f968f9a80f0d81a2e034a49e024e2088202004a47e07eb082021f13c9d64278784e05809483e0f249f869a83e390e46c074487c041b0b9260e4f2700f0d13c0464110fc041c0d2709d740642e0206938320386c8d3eb5b4298b8444e0786a28077b00c23004ba5a7e9e3e6a271e5aa3c0240e4e412388968857308ab48c5e2b82d272309e3c069384e475a06924012b89cb4278f5d2ac27590684e478fc1a22092d4535044111bec809451ca082257138ae27d909cae821380b988226938bc131e01c2e12272ac1a220102c308bcbdf801c9ca45c97038884e8f0137cd08c22948036a006d6549c292f0932a6b00e92e625d14a44425e3c9c274535ad7b1d)))))
(br 82
(br 93
(br 107
(k 9 16 0x1e88c2f191d445530afaa2f390d09c1e448834e44a9ddc20d3b382246eba7a2fd70f4132fa71d435e9d14da7ace1f22338251bae99e44731794ace8e1e8bcce3216360e44c473b06522821c857399389104d665aa9aa6654922827a2f0644147670b08239cb11c8a1f448ce89413d104725e1e48864240c732280cce3a80c7a2f47026ee17d791464229e9381c9d8722669d50e4bcaf229eab8e8e604a281d3b0300216ce004941b8959f3e445100c1352c30f412820119039a913074e1453d270941ea28ec3c73019143be1094d501bbd48e89a39837545e72ae208ec721180c72338ffba39f8821dc48450d2246a0327a8a1a16020f9340f85978450fd48a953a2809043b893d0f1140be9efc2f1e9bc885e3d49c48d83d190f514745f0f83d3b20877641787876413d8f0329)
(br 98
(k 7 10 0xf004030f590b81e0c8485c4c00e265e1a098b80619c321d81dfc684b680585efc040e808ae1e0bd597e7a4e0b82607272a6fc25140d9380e3980d343c2b03a560bab02c0e034d012509db2473984e4703cb20773750f419090305cce1782c120600c2c3a82fd4bc23173f131f)
(br 134
(k 7 11 0x910d2f11448914f4349c4483634488e68a1a9a069046d2a4a946d3a2939e8244344e6f1a5e1e228898d14e7a8a1e2280b92c19bfcd453d0d0108a1d191143422a4434010301b1a06805143a32be0028a1d27074bc00a286407526e1203564320300e011e8b824090d451f)
(br 161
(k 8 13 0x5c1a1347a1a06a58782e0f1b89a03ea929aa03a694e7a96020349a1e6a93404a73d270340303938f807a90906425e443c34070f43c5c539ea24040393834be122583d47558649c0d0b979c8d61f80c0e4e0241c09670d1f1306a839c86804019281e725e0c81c241e8bce4af1c8c802179c86e1e061e825149c74138370f1144a02ae17037520fc205d6417130245e22986931f0d3383d38095303cbc038486bb8136702c07cbc3e5ddc0789c0b0104a28024a1da4c7f8694138360e17e104c068bc3c70d48483bbb68260599e941f024652207c4c9ddc191143e1327e1338d)
(k 9 15 0x5c4c2317818be8903b5e534501046734d0170e8693e585d892f0f0f80d130e80d12452f87c24034fd34009f9285c2c9f978910701848726900e1a26808f6443d178199c3c07cfc5c3d0f0481b1c998721f3f07978984e09178251c87b985ece0048209af0ec942f39031d00c3e0fb380645128081e89004f53987ab8061280d5ea8730f0f804008e81dbf398785c1fa1180297ae0775522008184e0f73934d04e3a0f845270fdf87827390fa58bf0f0e8b9e8261280c2612c68582e390f9f81ca3495cc16634943fea1e5e1387c26dfdc2303c064e1f0742e0e938890680ea439730f0fe581e0e43c9c13468f9e8390f0161f1a0b82e3e11ccce44cbc23034131903a32477e13806130e8caf848192f0f82e030781e4e010724e7a16404720f01978192309d7c26a4170265e722bafc570b9c85e4a1e1f730043e0e83f540b9181e1d270f9e803390042e0585ce44c1f8d2f47b700c030100c2401049f80e3d2c8b2d21c818780e0d1647c72178721f179f8b80e670c80c1a038f8482e390e434392f0f13094011eab84100826bc4a39031dd1c1)))))
(k 9 15 0x4a0ea08230f8684aa612a09a83a8744c34250fa983a25412f0365e0d12904410049475ec390386c1c9f8de0faa01c364a397301e4401032fc6e1f8d055251cb9855251c818e9380f009280b894054cd425095048c1c86872f6165bc52244943c3aa62443c3d019487504bc0063406de0b88ab2234261a0049417db86aec880c3c129a8e83a520e41eaa07868740b965745df3012b2707c6f0e91922074b2a612a0809781291a450d0f910b21e0694874049c0104e0d45098781392a08181593928e9aeccb81a0f82e010f919a9b289039122e1f0643e020b9c9781e89404126a04a246a4606c722e010491239130e9120906512020083c9634bd4c129a9124895c01195f1e494251d23112299b89634bd041f0410694ab80824228685c010d8722e5e2605c240911a08bc2300db8a475ec2c1d004647203433af8ea8918725e10a023a078748c010e8e4bc09078125f8786874010e929aa98061d3594c0c91c0c3a128d91912390dd4c8e5e0e80c19ad214324a6a821141e1a2a845290788a674e53bb9746c1aa44340f198e46c4c036443c0d128084533393f1cc8a1a86c02323a03a3d452f85e6e3606d7c6e0d8cd1504184d474943339032715))
(br 90
(k 9 14 0x820513ac827b51902909410036a0527370a47e07cb80216490d022a61382c640beb6d41b08ca6bf2287cd42c340f8386c72038040d393f00e1a161157e039c8687828ae1bc1c233f048888a22838e43524270284e320b924be8902c7c8c1f1c89c0d83c02be1f350d8f13025ab111187224928c84909c14490293f41fa6e0696a491904e6e25238f0e43f14804228284e0500844dc0d089c83f74c2c8dc1a8a01444e4088d65c9735cc12918250d19094531b888d4130d49790270286dcc249789cdc344704b260d8301c4e1701ca4dc440706ab50f4120b1e4e1b8160518402924a2e4723094350d4948c0093da83723050952466b40689c1232049d8a61908c4e0f37110dc46471709c1ca3c988e2201731cd2e0bc462e010b02422014979571d)
(br 98
(k 9 14 0x590a81713f384ab31e09e340b09826ce2a5f90a17ecd682a3ee6115cd4c34068a8130d22b982a00495cd4d5c140145d1ca6029240f0ba9df816b505c14054900c22239bd257c072499c7e3c24a98060d01524231e0069a0a01b9cba7983251d06c060ea98030d926fc030e9257c3e8e2a0282a0685c2d1c0503c342e05c120ea77e0280e57530040f6a84434030e8aa3af81e03164064e0140c2b8085c192c691827b5124298581492da15c35143e09ed4931e2624892f20042c0a8a20c04924a3a299140104af8024a0954cbf1293da81205c4c060bc2c040b0984b680900c06ac4280ac8ea07ab86a282c68260bc04fc2baf8947422b3c144e4701614ae0827a0289c823a01ad03aba8d575f01603411392d582f51024922b8ea98360300c377e00c3aaebe1f8f82918022bc53450f13030a289879242e92809f8ae09ddcaebe251d0d1519)
(k 9 15 0x4503e24720a29802004bc223273051d14c0f018740dc76321e1d5d05150a62a0646ea65e2302f01372244ae60583c3a07c48945416348d0a826068ea352e0d9a448878743454641902e3957730220d391d1ac068fb3912af1a224695319152f07c2f07c9339750788892114fc5c449145c3c0443da52672ae03c441f1d4e439572f0d02280d588c7824c5d6939735702eabc99a4e4446c8880387a28498388869070f0ea223a97899cb9868e82e99cbf56076261e1b0eb48c872930741d67ab0a43ad222088721cc9872d21e1c83b892ace6732606044e4044e576ac755ced0c8bc22488da1636292b4131ed785d2b9ea2822179ea2226723a1a2a0a87c220aab822098a8ceda008e6ea574505eee03b38f86c6828020d0145c9215c5c2f0d02926fc490163602878bc4816050140d495f04624ad429e47e3c9715c1492088346719d5de57c74672b82e0f0ecb8ce570b0ceda890f82c68416b03a5e03049131b0e83a696bad2bdf8a6410d87733a0818673f4901ace068155c33a894c792b86bb8eaf849208d6331780aae16060825e16362986b193b0d922821f12036341e491f152347)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch156 : ClosedState 0 238 (0x10000000050004000000000000000010000000000, 0x1010100a1118140010101010101000000000000) :=
(br 108
(br 84
(br 107
(k 8 12 0x1182801ad044e4ac910785e1a8bc042c48864008bc4f46b41e83202d15f1bc2f190d45e1a80e8d6c584e2f39c3d1ce3c270f5fd15d2b1b09cde3789cad0de77173ebe3343b8b19351179e27c13338b956922c5110d69a2288848f1792178021bbd272b13e775f011bdcf04e2308878bcaf4467b4caae8e835370161d772f839f32b5d0cc370c958561d99afc580c9189c5e564f1a88b190ac9d7c3f21997cba09916766a03a460c9a8c24a0d8e4beb41b0e4271b0f17ae95e88325f0c46e193501e6f0583223cd975d9503)
(k 9 13 0xba0ccba5abe1983d9c9e1687d3901c5c9c0c9c8fa11838b9795812028f84fbd170ac9a0d8ba49a83e0dcb37a4e038880d959383e270ac47942709d6408878241d7c3f2138b207159aca8729789cc406cacbc158d9a8c815a4838492b1b078885ae7978be313e9383e01cb25e1701249ade89c784a1704d243eb78490fb38d42c091259c0c88c2c9202560e0484a4985168090f927948e0f92654d40c110d50a910382822232513c2367094671291958626a2e1e42044acce248dcd4370644f161bb386e6bca1ade82711cf8de190ac9e2c2708822ee138467d757c1095842ce3502712958c8927d11124d63c190441c2b3081c9701275f1f45e4b9f49c6b7a1f9035172f05d1e4e230882c8c808321211af485064d6b4bc2334801192e9593da8120481e4a33c291992270760f5f76ae81c4414028564a35ad057926f0bc580a2308aea4e88038897e7c0eafa220e17032115f045f49cac6a33e6810828c96e9f230dece220c9ac585e270142b170ac249246084dc7303884149222355d951d))
(br 76
(br 132
(k 8 12 0xbc0384874b42a84cbc2c138c83a132d150540c8a9193e0b03a322a5abe1382a375b02c0b0a89978170a8e802150b8591b38131708cb2020906c2e793103722130ec27131d1535041033307a172308c098f48c6c542c0550413038b9187a7815109380b0a82aa79e09b3978413ca7c330d8a6160ee7c74557c05c2d041b0e8ab39181353004130918a121609812010b05d64c40094c2c53138e8a8c813a4c74330b010a616122c84cc50b17074548cd65433a08bc33a08a8ce629a8083305bb8020ca09a8012085b38196a0466a12160c8b4170791a7839265f0b493058b85a120d8a9a8322d06c3517234f136d)
(br 162
(k 8 13 0x5a3391a493c4c4215084178d8a8582a0a918f2421e0b4104438af246ce1e42a9f2316af8d4743508d7ce7e108c422f074d40f2480f5f1d1c8af9958360704c098d8ab385e1702e2f5bb50e45b1b310731e17490e45e1b152b08433adda8675b310aa466704636262a86c72562a1e1c802930445e1542647269f2b026462f67b505f191088cac2a84c8c1e918859f5c2119c8c3c132f1516c222697c11550acce2646923ba20742a4e23a5c3ca98e8060d85847531d152f0040b172489f9731402410b3045f9f1ada924742481e3385a0818670b1b31462b397efcc5511d1523062492b03a2a2f672195)
(k 9 14 0x5e2fc8c5e27150543a6d2d01b1523108076d2d4f13c2715350ceb64b8e854973e93c2b8a0e96c0e8c88c55441303d6c3a0e8aa9e7809c742f0e90be958d6541516c2a1a8122a3a3209e7c5b0e9a81d6f07464548c478996c031509c2a3a5abe02a46be3381e73338725e2ca6ad85b179592631249a8492167130e46f1b03c720c84c6cac67031508c19118a81227009242a24854841505c93025241cac8f4c774405c8c2f17c8e3c4c672106a461a859f49f013352317844af4c743785e1636030be35191385e9fd31d1595ad039be938980e1b07ad806555444e061380426362a11c4c0b0324e272e3a2d855031529caa3a1383a1b03b3d4c8e266a0d8b606074f074b6629685a421194f3dcacf9a0584e3a18878674705667132d4740f09c74554cbc06d0454410a8e8011504c2799d1c546c0e0882402150549c77ac070549e4e004742a8e6e0d49e2617ad84e3ab25a01e1d371512405874bc1d271567016060b82a821e9e4203d3cce01806ce018062f33a69585e05b387ad8015f124d44982c1c36154020e925616c3c164967334560086c1eda9e26248a623a08784911d0554cb1088e82160611c9e26cb08e5682362a4aa7c01649077713196532f853090b0453e920fa63bcb9584bb08b80727b514c269215671d2379)))
(br 86
(k 8 11 0x1386f0705a22360f0249e060b82d1b14c1c441b1c939580a278f1307a8a158980549030940a08bb80f3e0980d3c08a282f160b899587908271c95872510c49c55278adcc050ace4265e36098ec720280a392f370be56462eddc9f9a2ecbeee4f15c5818a85f370be2f8921747ad230de07376686f039b86e1ba395d688fb8cd110cc37998aaf9560762a320ec548d467c150574c978b0242a538ec190509c599b48271914442018649c8c0ca9832531ca38460f099cc1c4e2389c9f0721112b951d)
(br 98
(k 9 13 0x1947898560c8d832062a14d1e4642a3c64740d80c310f730471e191d0f20eae87a9ad8531503a0101c254c8c0cdbc0294c2647dcda62198d04c3a5b16c266205613231d4905541030e8a821370160f2114c540f1686c2f1a620cc491d2104cbc0dc7454150f535b1241d1732c0f73178756c2d878be56ba0d8b6150b14c3c15196aa3a130742a17772b02c491d0a892298a89b3bc8059680855058e826362a038f2160669ee6262f1a47ee8e00e03a4909b805130a8170f11c4e06426200a49210822109c58a818420d89809b50592474ac64028181cf15d00493058b8298041c365667491306c10c28648e062a16724de0380f008241d4c5323c2c4729a4aa84e23a4899594e130388e210294c5d9c748c078022eb21308e1629ac81b53132f00c4e170500a1d15074160203862260b0905c6f0304aeb010b09c76ac0e9380c2f818a80a030141c16126e2085c17cf80ac8c80a0485cdc0b016120a151901405278f1bc361731037e286474541d058084e1902c1c24073142c0505898ba980b010c409bb99c2c5c1d1547238d95)
(k 9 15 0x21467796282e112156c4c842147524158190a3a2a46098757607256b66200d04720ad447454bc0dc74540b0abcc970ac54166e2e8ee5726590f02a3a3308a2a488ba5607930f850741e03af2562e0a6563a278783a0fb51105c299587817791e4ac2b131d5b2123462075e4670e83a671a2219822151d03e2f8e40cdd9d6cb42d2898a138d13d6c0543a6e3bc9dd9a45b0a8751ace03a7c283a0e8a8ba0a8741ebb2781ecef2b60882ab65d0040e4989b380e594f8d532f0732b19ad81e03cac6c545f348130385f4cac741d06c511d1502a3ad200c553cbc2b124494d0b8e86797278543c33ad8be2a5a03d6c2a4b85474bd7407ad82f1b06c3c543a078757cba0b42e26298a80e24e88e8151b1242a3aee5605e010b07bb82a569e0b42e0b8592e0b0f5b01e1605a482b41098d8a816248544c0b9701e260de9893a2ba3b82fa6563acef20a9740e8a82e0d8a85b3816058d8663e0f01c2f13174f8d23f70742a1581e1d9705c4c15192711a6205cc6140a8c88d1531532f02c9224e281e67970a61e058d85c8f49130b719de5042ccd0c2110b97ec4113909ee1e572e428ce2b79491d01617678d05d02d9d0404ddccd240c2084c3c2f04d9c2c6c8d0be678d532082a979842c333b511d152395)))))
(br 84
(br 132
(br 68
(k 9 16 0xdc462e0d128f647110945e0042eae25230b06a251911da823090040d088780ecbc28a40d1e9a849b81a0261e1a4e0c80824068e81a121b8321a1e228a0443c2e0a55c04078ec44461312119293e0bc65d47b291f0505c05044d4dc1106462110446e1a6a0d6d4624e0b86e02165221303878682a280108c5d5e240cf221a172f1381e33ba8a4147dcc2f04eae128ea59098f86ec8148f9789c27009ada8338f9799e4e2f894d4c41f0899e3507402675f310cc3e21452be226e0b1e02c340357cce8e170508ece11895af0405044ec2759014220e0324ad7833e17c068eb382c28091285813010482812238b98844d4840187c1401019281e1a02a246e251b0110c9d83d05828941a9b86c8878221284212d58dc2c64570d0108c4a062e83591064462666094643d230b1b01a22004945f108764bd60457c3b258b0f421129d868c8130515c775f111ac2937822320698a328ebe52a7c4aae76076220d5f1b231b8eeb80291858de4a06912160208c23050b068573b0ec0c943c2504cd4256f058d8299a9b8d635210069a8c95cec94770401878ae160786823031b029815dc8d7c428289cdc0886908ec981d8e9189c058ee211d5d03a03370750a29230ee3a0d195f0dc23196b050dc0a098a616320d350915)
(k 9 15 0x507444362b8a4040b0284a9e2e39944192b8463c0b3704e17858021b088ae7de81f048280e090e8880b57224165202beee128443a8b42abe0a008024a358be6b15050be2a2fa7888c81613173302c0a150bc0a178a82900824157ddc0b0684a058d64a5202008b816150d7120a1eae015d4660480d2d010b6704a150b19a7c8807abb5af401034257c170843d3c0ec74dcd603a3319135f15353140ecf8ba1401290341706abf680a1b06404220280408804945e2ef61389422016e602afca0a82a361263a2a1f0463a120a0362d3b098e88808c98e84a39ab858221202beee0284611579dc540942316428648cec0c1b0322a0a2f00c1e0106454942c5f03e0ad601422be9e26660a82a230682659038f8282a110bc7c0e91805478b474457ddc1647cbc5927076060b1505526030388ae815068754285414057c170680f05db85404c1428b46b151d215702a044142e0d0f0f8982f0d814540c111783a7a38110d64a2a0909404ec1700a061b150848a1085c4aae0844b5632020dc64241a16008243602c042eae0eebe2a4f190c42a4f11027b98782514344c010212f138b806d41704216022b8643c140f0681e2e5782e4253a28098ac8370913c440b05c7612498786839a8160b81a230b2502825370684a462a1b8bc4a1100e3e0100a1222beee0683e5e1b9280f115f07c0b8042c940ad6f6068844a0699861098b84a1b150642237097701422310621e1b4e6a29c451286878230a4157c02db854844a02ae0144a061184437128a8d813331f4f91a5))
(br 107
(br 162
(k 9 15 0xe80b0ec163abe520d83c1b2b910be5602ddca4d42484872560180335492900c52089c8111a95868781bc8878a42709c3c2f392b0d652014220d5f0f891b06c0a110c23d370dc4e361b8844413084f4146bae0d89c2111028d43c05088d5265e3ba2108e4260315805088ebb80f1315839c10e64c0c4bf68ea380daf9580a1b24819ad2922028e4ec449a3221e03476462f07a460d050b1b124271b0ec0a1b0d5242ca40286c220284e28340982a881baac4469190e4421a0a3500951371a2d24246763a2481e0b1c82912391b0840f14c58428923c10741d2102c364989014e64c248ec4246109a8230b0e828481ca81a10a548e162554c61048e91c371194c1aed01aa2219523829d9da950bd1c44299d85e090b0bd241f4a86c881b81828a621490e8920f03d14131f0d353f)
(br 172
(k 9 13 0x923b9a46c0c83211af064228a13c44e42d228e5bccc230ec6402889c87d3300868321122a246c3c4c01436460286c023217cd64239110641b2308c320aa2260f423ae23824320c92834a3ea8248c5f348775f359a6ac4694113542266de763a06446111308c2276028ec49015f1248e239888ed7190920886404ec490344449008c89d59a81a1d878199d8de224a1a868080a23889ca79f872891f4933eaf8881baf12a24043917c744914874047d0dc22015f1b770e4020757dda226606c729e01afa4606c22725f5a8e01906d7808320cc289d6808a48364d7cd4ac6283b0a19124771d4714494ec1c929122b2703d333b2244c8c6c048c83a4605312e61d4faf889230cb580c9d998473b3f4f0510afa067da499f5dc757c21098e4ac76e08bd3c953849e8e336b1104a6212888c2024c24f10c287e8e766e074ec33130844b8209193503)
(k 9 15 0x561914802ae09cae3a1b01252059f4757ddc2f959a85e0b048012b1b006d652034d4576b0f9115c110081d051243202beee0073c00958029fdb221b8213b4981a19015f353f06c1dcf8e83a2931452273709f1d6f1491811c5016035609195f03a031908c0a52d6244522213884dc0e9083fab01193508c491c87e1a0100476ac232ac47b214c481abca80c8d804ac5208dbc129b8346b23193300c250f08c6cfa4f03c011b14b5c885f1900c361d370ac251b0e869a808f04cc125606cac390d8561b0a0ace5cdf40db981b2b0d5f0640637802323a06e11390308c5e3a8e0940c254484a023722d62a402361d06c3a6e04c0236578764a3a1a6a1c8d21a2b03d220d44cac6c009d948232b0d5cc0914b58725e0608cec12814eda40f05e0252563ba7a2044ac1b0dcadf411004dc049f4748c1d1586af8032507405ac034acbefa0723626008e80dad1c1b0a414a88046c051281b5c880a2504c0c89808d8362a819b813009584a361a6b4a1c80a111d0224a020284a02be096444906494044903c3a378740494473e9c889582f39072221a06822548c80928ee00a38770300c88cc153c3b1b8250f0f8043401074192480d59821d371243a24894064c3b098269e010dd3353fad002111ade84a12ab8930335950662f030e811a384a39110cd220a06d60940cd4238cc5e061d0066601c8b5849154940cd6945504474021f4cc05828112f39474f3fadcd)))
(br 87
(br 162
(k 8 13 0x1a4e1f83f42a4ca97c8811cac35da0e8c8161acce167e1fa4de9792abd271702306a7c5a0e030b0262e090f42609a38c113950d1d15c3c0ba787c495703b0b89ca8be0250aa2d7221a7e0a068741d052488e0149e493f916b03a49ab02e0f0717c767c0e82e0ca85602924747e5a220321e8b958783e4905c170f04d262cfc1139cac7407dac5e92498e83eac110fc7c0382c3a59190912a162b03b4e933f490335)
(k 9 15 0x58088bc1c042e560149f168080e22be3aee0ac3ce5c1006165b2213c3c0dc1d24ac1ba48e9a83a13844ac03a39117d2bc101c8a0049c1583888ecf805a481807492b35953952a5e8572a126ac1724dec8db9da6b0dc57055f2d254937300464010e8325749ab022491d37353f057220440a13b7330663b3e2c83a6e6a028d41e1a8186a0e05df417270066733078281e220c8142e49351304a620130d336b050566f923e98ce04844dc0b98ac8223705c37072bd3351dd103c0615838b22441c351406978445f24466d60a261f51c06b5a1408834ec05088069e7ccc74251b81c37030140f0084c64010043cc564d69405088237a01a9e677d0444ad7822485c4f590689c0e80928ce4f02722d60b0a0043eb200813670ec98df4c11124dc010fac818221892832021f1dc476749ab353fad00e021702a5409802170883bb8cd23ca00e02844fe46b42504c14232afa11cfd3c60a17955c574f8b48910a0a11132380288897040982c28113f6791ad6b0b21e30892263a038b28a308e8922c9983e490b0e89819ae680a1bce4392489b3872170944535590e4111a8b95878e16b02f5e0889958c907622de17330142e3924a3b38ee3323a780a250ec45591f0081e13170f4761685c4d24d4fc12808143917cd65a2202832760041232028fac809a3864fd24d40c3ebb4322e046d6189f7b45c944a91c5c9c01036140986a392a5f358c9da953580d3b671705014ed35a4c6f1385d9c6f0bbecf8ce56a55f4d78208ecebe5a220240a49191bc4e173102e624911351d8b))
(br 137
(br 77
(k 7 13 0x310501048195e856593501272f4ba004ee2c249ac98883b1241c02008288885470ba7a188b844d4658146247010480a22ee4e6e0480401350ae020a0389202038041444011ee540881a380db0804c40a6a4e8a028bc5e8b939c85e188780e2202c92320288808071100e22248c95c0402c64040700889dbb8061c8ec3c2202809981b2a0780a31270883211013525)
(k 9 14 0x28807b4271782e1201c12be021baf4440908adc0108ba8b4fddc37350036e2b85669117508c4e2f00401378388cf8ae7b00e22be52088ab12808c8346e6b2a028444e0b84e0211bf066229509cd4dc370647f2a4a0c4957d1139cd022ee08998d4271a85e1b9a98806b3c28d24a35050d45e3392a4e88561bbd91c3e888224a11df4bccc973de6d284e248897c2512444ac110944e6e0d673acb2089b8316103869a9fd6800938c88c118b82f19010b48e232e0050a4e05ce4bc9f353104e36128b8334ad48ee95612145a8e22fa022be08824dc4b5205c3c13095101e1a3388a392e5f095a46a020a1781309009a88a2217844024a931601a725e0b9385909d789209770dc270681a12bf2a17a3828727297ddc038288a932a016145e2d47111146e6aba05a6a023e85a56498fa460e2216a022c8493824aa95856be924acde0e226e0bd2407828d415939b86846029440e5e0d6f49c5c029a87b3707e6abe1ad69380d78013503c020a308140207110d4221b11c0e2e23a546a024e8a026070f00d8593270509c6906978b826611ec7b05930c40ace186144e158b81b836b6151df44f89385471a526eefa10b26267b0507113973))
(k 9 15 0x417230040b07c5c7d255ec3c5a1a0a038670eaa5ad7d470d97a3e89e0e1a2e7203644673d8b4142e3e5e048341f1c8286c1c958b938921703c2e720fc1e1a07c4827978b8072f0f39c101e721f3583d8687be82385c34e4bdd41d41e720a3e93c5c6f158467e930a175160d81c357cb444168085a920909e2e491241ebf5e0142e1fa4c58173f59012158b838227e278143c35140b0481c0d67093161241c5f055905e2d1385cbb7a1a7e3e6a008141702800cb9f6f6449c03bb8cc0d91245240f1dd22520a22008441f0507c02926a052024a0516a0217028048057cfb7b224e3b8cc3706c880e920a4dc14441f17c041f0a40524d43f208822270940a026e1289d640f0d02c091c952010f592446a0e0d46612809b8660f9a805640f34271a801251a8440c1aaaa5cae2c110451c028783e1103355da507c4e0908857051382e0107c02921b82bd8060735cd0520f5909c2256138943105014440e2c01824110f050220f03275d9503e0a0787cd4038280e9222069f43508818223ec88d6f49cfc010b8020a1641a4701c0447038c4147cbc078d81abd1703f591f079121f0d912701c360d99d242481c1fd6092563602924fc1f160d4500a49070ac6c1f1203926493f1f11022920c41422020285731010b8441707f1622922499c48804c43c35140b0399c02ac8161a19c03d60099e4c010dd301401490149207165d3f1f35138f)))))
(br 76
(br 132
(br 164
(k 8 11 0x2087a421e0844c5c0597808ae0383617008580f1115c0432cbc2c9e2e26ee2f84c171d504ae172af6008a62f07055012f0a8580d85cbe4c05bd9189802088bc93131702e0e1aae03816eece07c36170b4344c11074f470a646208a8197b238081d82dec044e0c8aebe37809008c85bda081817930ce2e0b9780d7b17d4c242c114f070ae023b8489c0d8a8322d01077230b498b816330d4700d09310b6120c85c040b807341903f08685bd815068d84627174f1335)
(k 9 15 0x3c1354854742f3d8d42ddc521ab84cc01089e21b054155dcbc2c051c660582085f8d49540485bb9ae693e0210b7b2b9799d1c174f80c29cf83926cd1305e29849b9142cd74c1f2f974ce4f01ea60387411e287a380b09016ee1e2d01c00bb8591af9a9224fac846090241eb617908593def0c0f04c74210b2425e022081e0985908b8008b859120740436264f06c17ab808132f170b770f41708cb81c208785e36084245c57010bc307c522da5c3c03078342e15704042e45ec058220e83d6c54dc1305eb262151f0163a168896d7c970c4165a0842cbdec0845c021600b13211702cb2023a108bc3d5c008585e0e82c262a66ce0546c21170444e210f16c1a0f1f4f4702a4f273d88e239ecc514272381b0347a3a8e2a00ccc590387a79b8460e8b61e093103d3c238e8f40ebb898aaf9a87e40e8357c0aae82aae4e19c072c99c7d1cbc150a60d155f03a2ace4606862151903787412be620f412be2a328218809772304c02465dc74554c0998822298a82a1abe8e6a0697c1d14aa81dcd131042087c881e04c3c3410e69dd3e3a2213e223a239bd6457131797004125714c17212f084231781e1721b702e12017502409cd35410b7b95))
(br 162
(k 8 13 0x7eb60b978222f0747eb682074444a8e80938d12f245a22444cfc5c0f0e892933f112116c0889c86540f8e56c4a8592484bc078fd6d2a1087c1b392f15084b60d8a821054e744740e8086c9e5608404014f3fe1075a60a8725f2a098544884d6c2a1e2d84239171dd105a2f11e981390854b7a69e7ece8e0223a0096c111d0a8caf8371d0a8b518c786218ad48c5a3a00874010d155f272fc1248c4e111d0a9b8498f0310d0f5b04409bb845242741092313f22808e805bb9480f0e8070cfc557d4c1394cac27299fa7846154dcbe3a1534d861b87f442f2984c1f4f3f5b4735)
(br 62
(k 9 18 0x1796c1d2da085b0e888151901271242a0e8549c03d6cc4922e075241d1503c7e1d9312e3ad222420b7141b8e854154f2707e2a5581e07008682b868a04609491d0fc1e1d153701e2a9ea61884c158081901311d0a83a194116c2a9e03d6c31058490700e98987e2a09c111dc241f4c573f1d535f3500749c90881a9e044acae1fa7a28390d05e0f0d0b918d21241cac249fab93c844c3912e6e39270884625c049c22be124022712445541113cb92e4921044e5a41789c5c13bb8080d3101d252e2256072d22225c84055c5f55a4c4601d24dc3124959a8e8321b01d19168083a395317f581e2f370ae3a178db48191d1046c8c178d8723a1a87868020d15cbc6914d3d045301e088ea9af8211d0db48a60d4f2301a363f35d70d2572f03b1f5307436d22b06d3c8c230ac34d704230058ea991af9a46a0e4fd3e4c540dc749c113905415390547d4c150523f155305436111d5f0beee5603e0eda08c6ea62984c343c4103844a611899f80384f4ddcacd406958162a94cfddd3c1d1c82eb20d575b04c10d7a5c11834c4160e86caa391517d82a975306c0227a60e86e179c8a82f490a93c85a40083601130a8581315d10540e0385b6ed836168725e2490f585b0aa9a5c1f908163f5b4f3712e0f8997c984905a5c3f4f5b25cbe059252ea63a0fc163e262442c131b1523776747)
(br 182
(k 9 15 0x2171b6440b24ca83124e29abd8f60b938d47b138bc490b91836b41709d6411138d435140343c444f120d5642f1a868f8951bc313e87c88d5ee3c4c1aa3811977b1ed6a045ee5c9c23822a66a0465dec313e8117b0055e5c9d147403cd42eb203cd42e1a08c4826cb1ec5c01c3af7262229852f66b7e012a66a6185917977b3709c6a0981c29038b81b22099860e6af6078d43f4f471f0fa2f07f0a9e2081c266a8e1785e8e3592e132f06c888207099abdd6ad86a04c229e351f019352702f030ecb8d41b018fd3d1eb4545b02e440208e9e57c33f044570ac4818ce57008441c17124061700f2ce19fa3a788eae0f40e3e87c8bde28fa1143dee9c011ec9e57172549e570747d2787bd888ad7d09e54f75727a38985700858410885dec474f0f08e035be540467cef2a2ef6571d9721)
(k 9 15 0x1ac440e8842b2a67272b8bf1ba99a8020843c3a220a83a1516a085b0e848024ac1c4c011d490fc554cd57c09c845c21110b45f0880e3eb60c94c54d53c010481700802172b0f0322d010321045110b87822061385c6c6ab6168171b0782f110085caddc011263c0885c3c8654170093cd44c4bcf84e172b06c02110161f925e7c5f0c6a0592469970444e02e7622433e0892e08be93807cbcf8d45cae5475ec1f8fa0e0b844e41f938070d1145210fa4e239ecbc448685c8c7b8f0177d2f01afa1fa78890898f67d01c360f01c369a1f83c363d93c5c4c8c5505caa356b0d4bc66b20d85c2f3ea388e7b350d5b09c957b0bc162a84c72fa8e2f9042318a39ecd474089084e5f350bcfa0a40441068782f2b390ee88d22319dc21b2a8e2a0ceb722178b8070d0e8883f0d0b99d2a4e0682b112102e26158e81a1f8e8a9180d4f13d6c153482a5606db40aaa804fd3c8e1415054fc054343a4ed208958b6368fdcc0db686a780f9b8362b0d5b677d02615003a23ad22d90a3a06c342e0bad898aa131c872da3f152b072b61d0e4540d8689b397a380f1140c840b8680d0f1106c72172f130912f03044d610427225e0d0f1cc1a2f1b5b11c270b802110e45cc493a22484e0ec84467c19042131c888b95ca8ebd85b55074b6260382a013f0c482271d55841150e9b83f150e868c82a0381a2a70822ee0441cac741703c561a36ad89a38131d27230411b1040d6c5b2486c0d16c2e561e260042632171d7b35d3ad)))))
(br 90
(br 132
(k 9 13 0x323711022013b030741c250049c3eb206afc0d11104ae115f07452aa3a8982757026a62377262085b9290475104a4343e44090190314a08343c3b5284a3caec87341dd2bb876521dcf8e888220454c1b220895c1a261387c1e6f593346f9f0242510889d81121131d1797024010254d041a87804944794c2919015706c0e2dc53220c8da082f0eb78213513171044a129a84aae020aaa66a124600824460485202820384c6e0b909780207250bc5347864055c342c07fd4342236c5c8c1106a510f0e91a383a1187a7cea008461e02c8c24d4640d03c443e0444c110687852118343c7c07cf4dc149e9184a9814888e83e11b2c344e14888780b2301c26a612338a07cbc12808581116405144a3a29825236b09a11450a42991038f8687b986e5701e2e44894043e09238f05)
(k 9 13 0x71602ac8f86400acab80f0085812921a0784900918440c0d2f8e41c00800858cac8786a01094440c7d2483a290892008460a06a4c781a08a48140289c5e721f8f044840b04525e43fa014191195d240c2f125bc16118363c6c0688444008685802298e434238f050fd3012060682e390e434443e5c4c550ec03a627155a6221a7a29fad050d39f248894a138467e9c03524444c841b08b4ca51e67e9c0b24b4554ad052500d0f0641a4e0a03c645c68c99a73e22720462e010b02622921c8fa08a4aa8fa49138b0121b008137d11192fc26035f4449caf08c22aa04935212301a4222262fa65608a4c16490f43b0900828920c9cc16bc050320a120293807490288a294882091044e2f048ec208c8783217b98682821048c819095709c421a36cde4a6d924848c5c309b98661208c81337a2cec1ea603ce51c1ea2894722387835cc20a98ec470f7906e2e19399bccd15846ee69790d22395c58de1704ddf36dc06b7864232707b526f179f2111971d))
(br 98
(br 132
(k 9 14 0x43f61b378120e818120352063e6771984858061d02c24557c64189184884c5714649c556284c13451540b03c3a2b8a6e058c42b98bc81dc58dc74262a0080cbbb142c24066a4de3a2a46bea6315146e2501c0613315146e32138161d1514c3c12024ec0907064060483858320d2b89b680f00a9802274282464010b83d5a0bb398a283f40c8a8310f0080f0982c64243f62b812c523d5c8c010a80b2304c54246403d14041263520c432020c8a8daf8282a250130a0a00ab23585b99bc5c0bc98544407ac81c3a095ac12160b8d60209050ec16098e8a8c81609c3d642c8946413271d1642cd3b78b9890a0e8120480858c809024642c208041232621040c3a2adebe420584e06878ae3101050b21519004360d0b91802170681731214351416b4188880a19150741e570d5f062221888f230b062260a0203c8c01804642c110c8161902918e8a81605898132305172147)
(k 9 15 0x3a138f0148a028e84c840148c0c5408c144c0c9391c3147828e8824703a031905150062a164644c331d0542c8c88c4c0669c0a13311d27c90d685f31054648211a3823228dc4a3a1f874554c230757c15f1538320a9248c4c3167217901c21128e823031500a3e0c88c844f34064624e47298e88e53150441d0242c2a491905ca60592404a7098e9181e53008263a6242ba6281abe0080c14052982306d687d1c4711c0a8a08924050103c357c03938147e3c4cb50ac2213310c4642f8be16328206227088357c6457a491a385f1b894ac931b86e46f2a60181eab0271e067e0a3a244263217c650417eac1a3217c3e26468e0925d3f795304c1b0787412761195c321187d1c0c14542f0bc3c2f0309482490a6011704c2c3c09c45741111e9217230c898e832092021d93110bc3a6e008263a460e560c4223a1186422020781c070104474070e8162e0e8620292265624a9c128ba92021d5f064c94705014014908c744c0c238e88e0356558dc18854923a46f27e43a62f8140b29cc40a2e81605a4bc8380f00ae8478b124248657c0576ac188b8045d49793f2100a530b0f4053b0ab5f1906808823b9154c0657cec1642927e2a054140bc5822ba421391c10492195d5f21084be4705ab077533709c2a09ddc8d7c15248277712462babea72114c312167791dc3))
(br 86
(k 8 12 0x392f298670d0880c14690e42f1b0e45cac9c2f1cc44750e4451c069784a464284826ab11c0c440e51c0e220373050342e1b1140d39111a408a28947256e64e3a0f856674880e1d338b8681a075a40ec5958b938920d0a21e0d118b9281a4241c673f2dc179f026147434140181c94338ac1c5c171c82b0981ce46b338bd5872061e01847abb725c2737af84e172ac1c036fc19f1d112100a361bc840a471d0cf22270741402b38ce1dad47ab0ec0d118287677339f8463b11c6e230d20fd2f8dc641474069385e2304d221a0a36a2022724924494844e1b88d9a022ce263b44c593e6797050315)
(k 9 15 0x5e238d2985f8f01911af818a88a25004460748c557e3414312b51bee0742e0d3101a3a92f2018fc920c8e82f9d8ce263a1a2a46a5c0357c723a6215c340d0e8086c54089c81b26098e41d5f311a4b52b0223abf2e15212701a41154681d248690801a48a8597733c68674686a141953131f01697130623ca5c345c314b888e87e030d87e0c5441a26222a725e02c1e17890021f0b4b8ce890fa4c780e0d25c5c0ba48882e3dc2c3c92824242a3c33a083f1487ece76160683b7729a098925e41e52444030465c0bcb98a0908e8249040c35a0878660f07b8a7641098dc48163f1041a1e031ac1a360355c0f1043276064ed4ddc740e86de59d7c670783599c2d0492062086404da4ec3474840d0a5247c541d1481a098b8423b2e002beae1607d4c210d1acae05b38b9881e0d0ce263581abe76360c8761a0c8263b537702c322e99c34847456348c17818ae1115c0f112148c0f97138f04c1e33d598285032119c23573ba3c0dad023160083d641a8a2adcce41e8ce261a3497cce3499edeac9360a140c84740647434011c8ce33868d8ae271a4ae0e44d9c3476ac0d03439ab110021dab088bc64088786c3a46a23381fc10459e2cf52bc98da1d906244246062a07c0ee090918098a8f884343107444165cc1f6190a8f80ff4621e15535f7703402118345415668e81a118761d1106db94b0a10a24543c1501e220083c35151252ba0423a2a0e888422289815130542c04340d02a26663ece2c834058082a3988926232c8087c48853a8081e1d155f578d0547)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch186 : ClosedState 0 238 (0x10000000050004010000000000000000000000000, 0x1010100a1118140010101010101010000000000) :=
(br 84
(br 108
(k 8 13 0x32c6e0ada8354782b6a8a0082466ac0f89c2bb2250302d031f048450c8e833d912818aa88360700e6a420487c4e256303c637523cd44c03be84a27630924209179a8e81d350323a036303a22491440c1b6f18c2f1b0e8c958a803bec78fa4223ca39e348adf4740eb48c5510253951cf0dce6fa562a03c0e420d8a8250f8f3505403330640325010024a288a8eb1d2d680a1900607352106ed2351de504a1e3353cba061cc921113bba7c2108ae8e80f270393e241104894250f42622288a8d84e111cc5e2a720540c3607490490a8445f6ba2481e220e271d2b79)
(br 98
(k 9 15 0x32c09019b837298451d0ec0c9454121481c01031f5103e0a0d01d242f0887c4901c7c84070fb980397a481e4a1f8a406071fcb8f00a87e3c978a0a8cec8920340f1d0711f500e1a1d253706c3a5d06c1112c6875bc150e824640d0ea7c0d17958381582c55541b2f0242f151d00c45070942c04a4cf0c82b151b04501048996419004940e340aaa8bc025218d742645036341e9424895bc52055243781c4c7c0f8984a2a1d0147c800c92de2a4b820745411490347c1f07453f51ad0110192c683a3d40494843143c1a0901e0e231a21370320604836340344d1a0e248355d2dcf941b2480d3d4471425869ea7311070022a47a0c440109194500e092d03a120243aa28301190741d191441d8f07492108f490300d5147b78130d5d3f0351e0e3e0040c0e108e856004640c8d0706c060ec0242320393444760c1084207111d8f2579)
(k 9 15 0x366e2a6f7d06c0683a6f14928660c0e92c788805e408805e45a1504a221b00b7f685aed03c0d2486c491288805bc32f29e0fc540d4b0741e0a0a80ab8151b0080a8d958029e0963423150bd1a0013f1125155101a96050bc4e151b01c1b0e81c94463f3c03a583a95838883a151b7d05409050bc450c8a8d8a202c75a15d2c4b0353e0e3f14908e6831d4ab29371d06c221be781d074164a02af1bca1c872070d0fc0e92039d84e0ac343a2a0ff4320aa4978d80e01d2472e61c81c1b1c899791a2b124727e04a56428d070d07e320d128720392b48c2291384239128395804c189c1c14926130749210840e4b1e3a220525a19630de07149087c072551022191d04a0e12948251d19630260e9f0602f2ee658121f050743e16848062a6e06c55440a80cdc1551010851bca0d825214687842111d18c088786e3c4f8db70749f3e02822091918c9dd44b01095e29bbe88d009b8460092a8e7832138646c192880b18ad683a088224201154681b0eb48420186c54ac1b00b1b783a31808851a4e0e80a0683d2c841301837151d0157ed33)))
(br 68
(br 108
(k 8 14 0x315054463aa20a815511d530a2250a8e9083947898492b0943c842e818a8025440235832329822288abe813150042ade158d5748477140514d1e263e82b11531d1743a7903e0587527140b3e0e974d4841f084941f07424158c1c008258c0104a2836033a8126a260882403210212b8b01db8611c888222f019f04451097512425178082b1991849a8e8060094cbf2105e2a81858c2213b511d15190a6792b0e4798f1301c84019643c048284c1c09878d8731e94cac530f396306c545d27eec0999b182a3325e7da4089c86c7d0220910e0ddc5974217900a1239632b1d27)
(k 9 14 0x1a98c391d3c54e0f898e4541d788ea1513026151b089c9384e571a8a55a2b8a62c13ba8d452c6128e439190e63c0e49dd46a29631d051a4565d318d20895977040f0181cba0081411391d9f00c131c8e8de1913974fc54590e87e2e8ee2800ae9f8263a32008263a0e6a1a80e1d11008920d01a922be20041c1b4e0680516630447414a484191182a1ca3c3f0e8a45444630fc1d80474641d00948aa892d4c0344c13038e888261491426c60be24262a088e8d85719064542c8d834a6c6024e0242bba8d44e3c19078244b289f80604a294b18750713864ee5d14d1eae07804d4030ec240b01291d05006070b09cc61e04c3c0e13e76224f808eb4822015b8022a01c2a760645404070cbbdd96e15630ecba0762a11008eb780e9d878269228808c85e248e82f510107353f0123a0d05e048e8381f070b3506f071d1103c150ba92121a044320d5780c541a81848e9d8533504653378454423248183f404a4874c3b0ac142113819139095856299a8043906b780a210426a023227130f0942793084ec318842c040c004158c05a98a8150107c120105004341a60fd010b00216ba05b48ac478182cd52484a4148245115210544a00c322a09a483212426a728ac61271e45634de43b3701ae819e5bb0ec031dae8293b690a4ac1fa14864d4844419024a4ae0c81a918c83b5d1a9490f28284a63114691a928145727192986f0921603290dea211bc80c641fa4f84f9290c50ccf8760329d307e98d74110c8949f14e9b48de6d8df9a72cf8c81603293521011d97))
(br 82
(k 9 14 0x71386a585107514324e360e43a4e069964e190f0482807148660c1141c7e96255101ad0070797813071393c34769603a2f19271b0643728938250fe9093c05e40f8e45b4f07138ec0b41c2b273901c5b0f514a47c07074a424142f05f064a151440fbf054dc724e361f80ec1db8b41d084fc5464129080aea0fc84b41c0725c749c0501906f225c8412908241544a406ec0c82a4e02a2d51011d0644b16938df18154b15c06474545a0242008a209c48d938014b12c5a1f272b8287f4130035a320183c364e9e660040f0e8a82a6e25531cca2bb01c010f80e12a35a0a3c801070c8deb484d401858090a8195805090a8e8391f0e4511d0d8a830818041539514188495bc048554401048831d15bb0e42a0900c0421008245fc19445476b4640843c943d298f8420509294041c01e7a0945019b82d037325c030482a883a0ec78361d1500c12288e96dd8b61b018746e510f43b1f5a048b61e10974745b0d9b2073901ec2211d2b79277f)
(k 9 13 0x965305727a2c68284f1255c0fc355ced2c5714828560183d3c445d3492e8d14ab93c04841cab811008e85494050060cb44f234ae0a4695c9d2c8d0aa9872150483f148755d24530e9d8290f0482d070b43aae24c74a524141c852927a5309c52070a64c293b1d111bc4e16a7c1c49298944b8eb49483a8d02c0e52ae02437612c9c130e8281b0e93a883a15011a456075a456de270fc3a0325ab9084e9f8d3301de5469982a03a586c150ea3446ec033788a1d46838060f1c91a46cf83a581e0302776331d0d23ade076ec1c448409068e42c87998edad1c8d88d330851a1b1c84276a0ce476ec449c1d468831d9f0a23ad20f844122714d1e2609c3cc509839085e0f24819831101c83190920c1951271d06c2a8e54474060c8364e09c74511b8b2b1505412038782a0aaa83227831d1640e048543b831d9f8dbb7f7d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch193 : ClosedState 0 238 (0x10000000050004000001000000000000000000000, 0x1010100a1118150010101010101010000000000) :=
(br 107
(br 140
(k 9 15 0x8804578940464ac089da02329e1d83bed0508ab84e2502646270d03a12250092b8691a59d851cf1cc7315c740c450183a3276be0a0354451108729ef2220a42c760357c4c2f088c65f256f0177032a21386401a92196f3b235f0108c829d80a271280b1803050880e9291814ed5e540881464256f0349c230046401275f00905008c9580a194f0df9e2b1bc329e0720a4ba9097da42af1603a4e02568ee0ed3af83dd900938beae0ac6660374c250104acfad34fb40d24bc95877a910ab8250301a420c823da4a029e24892b75302292aa2f02413490786ae821050cc9428a549401836d46ead4a944420a1e138b40a1208434558c8a21a4a02c7220288fbd17c64343195cbe0a0eccc940c28ab52ac6228ec9430c8926145864494611f228687810858c8be146b44494bd0c8324a1a020dcc6110c26e250d5d0943be79b86e250d6f04ac61e9bcdc1bd4984349c5117c84cf2f9984210b79d95663011917c372fcaab8e8265305306de8644c3d089dec9aa4d08a885f191b9086f398885206abdbef4252f8bf560d19014935)
(br 134
(k 9 15 0xa891b0084408c0bcebe5601422015f570c209378b44a3a0e606498240b031d5f0515215b08f25f3b1d1101415938be0b52118145ea22a9265f12360dc645f1108a371224809192484473a5178e84e05178d958535f06494bd2f0b017700a32064144402858db3b088e86c8c231ce068d056b05e1b938d845891cc1b00a28642c1b05842768903056309c8d0087a3a2287b12060aaf2a02e3424888946e144c22146eb8248dac058289405090143c050f2324a0209c4a2fad0f45e01791545e028bdb217de89405dc6d8c00f68250112445e4228281e1bd140494831b632b0040603b890503094058c250943c25018d5791021ab025451a6e2880d8c490eeba8d370fde803cb004a61d5106c3e6c9441d5d07634def73c1d878041b9380417aa805446c191b8e83249de8cb28b0884dd246b045441d3725ad0210f8294d8c1eb6e441d773795184428d0dc320c8126e2276014f4372b864ec0c611082137d31ce6e1907cef7aba1dc66342c568881232bd2b5f35)
(br 137
(k 9 16 0x84727f9f004d435130046600bfb486a57998a2217f2b0142b11034d4fe0284401b1bfd28362f5e4135f11003233b0d8262f9da7c46541139cdc1e9bde9a97a0060a3ba90254442461a457523c9088bfe2ae8c2629086c308842c362e9a4699f517f06c021a48c03637f005960688c84cc947f2f00d215d01a12837157ddc069fc4da41b12c681a0684c8425014699888770b1786e0d17cf825ad2f9ad2a666ade01422019f06c02560d8f210af8bc045a97e42095f0517a6e12af5e4008b4dc11ebdeaf88bb87a8d0844a17c8414ec3b918946b174eebe098eda48425006d289bbafc688808afc68d80a2f1a4940654210d8421080928d900a297c7a0ed1aed5698d7c84109197c2414099084a1dc58083b05a26eebf1a22661de34a239946b4210421183257901a1605bc805c68cef73c37068cf6d7c211297e54d40517894d2288dcd43308c4b4ac6318ee2b349745163a5cf0442608829846104a884a35015f17c0848c4b4a00884cd8e55fc64bd1fc36322348d053315261469b884d4330c8321bbd7f3d06e364581b199e9b8c86a295ddfc3784c84cd8c0c5f0bc6cbd0101b00dfb1998f26a17cf2c60dd145f190ddebf95938128080b1bda0428d050940409c688afbb817d8f54a93d003635f00fb4841422138143b2501330c2092300876010764a462200f64021b896341654234df3cd65e82c3b330226e3b8c8761e4f85c6af86e5f953557)
(br 139
(k 8 13 0x140c9aa48174ec948472094fe356b8b1e8725ede1b8843d7f0ec7f212506e92252b8261e908c9a842132f08c371fd8c46ba1b8ed35a79184a27bb9758e445f024dc0f5ff658c7f23192ac423d57050b09e3257094192255c1439014763202ab8884e372a09e0a162b864ecd4128e4361cd2ae8c64efe0ec84a922431c49e9d828764a2258c6a5d1b910f12411a48460b521b0641935064142f8dcfe891b1c93b986a910bf3e9b82925fcf40514427891b085241b3f9c9795836751ca4c35064144a44939b8190d89919120114f253b1cb789c891ae362610a241b4f3b198b026213504efe5a2888c16c4938d84e1fcec84943a898aa3a898eddc5747a289304c7c482889572249ce58c35168760a139dc27891b09a113717c6b1923258d33)
(k 9 14 0x2426a0fe76460a28814e4045151239330142289910d40434371fd8c230144b80514d4642c2706145019111864064dd14449419064012733064790cc02be4e6a0d45ad482805141bb080479a925910d06e117f392b05d33ddc146a160dc0b1286b595c04371180a1a058ed740666e32160892829b0e2a543308d789434d40506e024a44894355c3c0787c141a9d6023216448842f8c8441935092243c064cc147c344e344abfa34353f9354a1e05a22461a8467a22c2d235f111917a63890d6349ccc17a8a3402098256b0bc4ac6023f87601254f46d295251094051202501a5a744b181a1bd4944d45144ae8794a0346f5208a89a94a3544c9aeea763094d60dddcd4254f8d33910fe262ea34660d1c804943306832263787a32026a0f5741eeb89efa7f910f464140088c23197f1bce4bc2c45999fc6a2f85e1548f15fd740bc4d44394f0926a02de02f4d51551f4637f0500c886a178940425832ac6e630045f9e1e8057dfc643911ef20bdfef475078f766a433cbec6665e9e5fe2417ba86e7fa901272b1b)))))
(br 132
(br 98
(k 7 13 0x12110446e2e01c3a6e1a0255308868780f0d1141a2e2612818093b2984c773395c44765c03a37190f06f0daa6ac6404942f064045c108c848190117a734b0c848126e04c3c120c9cc0514830092868586b1bd681bd684af84a08ae61e2e2f80b5f7301571cc0209024dc1b848020f73450d0500f191717cde038b80e1e22178441cc5c668a250f0d4f)
(k 9 15 0xf22d09422de08af5da2d3c8b82e015e83a05112901e220d0440b0d174f05bdaae0f9642605c0575130141c242f088272b8084459098bcb82709d5c043c97879732717b51ea25cf0946ef60085a12478b4457c14741105e571722406d40105290050d898697a2b8bc4c5c1703414242f05a29192504a12c7d49ca118157dcd5c042ddc0257cd63213c4c5c058e846278c81928190503b039f1bc2ecefa0b81b5f2d0131daf8d81a788805130362d1367273300fb5780aae1e0284a17e63e8940f050064a3c80a17b70f5d00a3e2537842250b670022e5a8143d5f340299f34cc04b9a02ae5202c0a0583e1482c04120abeee3a8cc028485e068ea2d5f03446f24a0216ce01652020a4045c0b19a5289050f5704a162f99a787e44b8120a0252e0abeee014050d0f3d44617c15d417028be4a5202ae1186622088b8161b0d01433111f4fa59116a320b8689107068b2119cc1c7513171f05cf64e0741f2e7d034030f8cba8008c803772e99c8c2de49414cb99c7914bd8531285deccefa22012be210d0f89c2e0b816020f1640e3f3e338c5230884232bf82068673db98fba80e9cc45eca414128082e250467c110b94ec807c8868462e0dc8c4e2501b5073010b04411011d2244509bab043c1701e8a890129055795))
(br 137
(br 98
(k 8 12 0x272f45c670a44e0657250426e251103d27089b89434110f49c29138522210ab84827031845e32228944404611d84cde5702f08c995938688a109e95c090de4e7a6e108bcc2109e8c84a49908dc4413844dc4a1a2f2e0421e3186404947f128bc422e108fe2f108b8023212038bc121a160845c210122c533710848030f1cc4202ae01c240f730d02f96024dc3f84a8e799604a8d680937128840193bfcab1828322d064940bbfb98370504c64f20c8b5cc245e0389307eee7b6f073706e0d0700a2837c7809288809019485c3d1cc2407d8184cab2c808c8521703888010197e3c5f6b572149)
(br 108
(k 8 14 0x460c83c7318e548c5c629248c036301c4263190905924cb33ef22e0085e97b3e5606d840ecef22e4606997012d004016b9f192f042c60840c4916808c81b125bf044b81816ce0d9bd25e4248096919288f12f2812164576a02be1ca5f2b16b98012b678013995af8c817b52fb385a0679231e48f16817451663de65c0ac045abe01f3e0149803390bbb95823076779b53ede8f20ac065c609d6545a0ac64e1d41c0ec438aba3c93cb8de1693849ba9583be8358184f144e05b8aba27d9108764fa4cac1c140f4278aba30805bc359f67c14cac8de4792d074911)
(br 158
(k 7 9 0x25138fa2209c5c2208be81a0bb1829080f0ec243b57050177d3b110034eaf279f00157050441b0e4444a82b1ec96a22844144a024eea09c6c021291472211100363270344e1157052d)
(k 9 13 0x3217178de190b88cf8a4768c825ed17004191108c2224928bbc8a4ac1109464111716822520885a32295f004231708bcbd91e2d004a42ded57024610ec296123178fa4e36084340a485240c0bc0ce4130d0341c9c19118dc2916b184828252306ef605091cc3cb98f2ce46635e9395abd25cd90b5a84a19ef485245e908e67de4bd0158ca4bc5cbd092f2bd319080314d64109b9185f79bdb50dcbe0a4e148831b858523cc18dd24642f948b449792325c2d1485829030563253943194af821058f0ea7294c78490194af92ab8081bc7f297cf2038848f3980e6fca03afbe810c795f948f2f73cf75a03af861170981330834841c213f794923c6e732b81b8f6e6fb8229ad0070bbed6de8ba070c95d7abe0467b179705ef4210844a1291c1821170845a0f7a92f26f91177046212506c9c129189c1206908287b071f4844423032024e08524445f1c804118c85c84141c896a43d88b08be250109c19050890e0db827084bc5c2f138080d0b87804143900a46420141d1e016ac857c44108281b611e8849c2b15d7c47067c1f49c6c2f18c2401d48e7261b064e60e4e0a1382f052492808250106e24ce5cdf4251dd26720a0e22ea0ce4a461109d8c0c9c81901250b0840c809284a338e6ed170d39300cf839088a4bc80b050048c1700884bc01004149c1bab802004dc1c420a1158402211dc8a210749112995))))
(br 147
(br 98
(k 8 15 0x138697a190100e92221395c321f83c346b01c0400878680d3f49114505c9213c049232fe0389e3d5244432058ce2c80a48070129c353ef4fc7c1380527a583868325701426868583808ae038680d2b01c327e021bc1c45242981a920e1209e1e1a0bd3c5c029f84526bc0222e9e0524c59643f1bc2e09072442e0b028a5010ba78786a289e0ba480a4f0252465fc029241606070042e0380e2e529dc04340d7a97c14070691e2f5916a78110cc78b42e927e3ee617cf25a1705c0b1fa4ab82e12c5a173f4911012170b016020f0485c143f0fc7c2e164042e1e9e05a48c9081a9703409178845c19038322d0b9f8f858fe05a3ea39e3583e090ba8d68121f2b89c0f17950563)
(k 9 16 0x1c86878282e4e0480a1e17110fc4f6f0342e390b2f0144e069781b249a5fc463c0906422235e8b808be8141c720389e7e2e1a4206c0593cfc5cbc1c8721a1e1f821950f170482b18923f80b19010b9781a3f9c81a2e4e03c0d390bbe819390ba780ba3c84fd2444331580d3924b389209031242e0105e9c069c9259c21093f1ec3c14690ccfe5619a44fece088bf64451c872497f6101636244bc0a1f1205cbc392485c453c050149c1b1c9fcbc1b0281e174f2488c7846270041b13cfc5d225e0b804453380c247b0f056300409050fc3405089c81e2e43836e0b82f2e378fe1e108ba78236f08c4b0b90958462581a2e427e9206c7e2e1ccb8010e46c1b173f958023ba445cfc0d83644fe1f6a06ca919010e43e119121a1f0718c72362e11bf8580119068e40c8b3222100e1a727e2e9e5e158fc1e9101a56109fa445c0b8e4ac1efe4ef20085c491101a391100e3e020887c7e035dce45c4f0787d6b338229e3f220f844321c85dcdfcbc3348893077f01f121fc2ee60efa4e2547c2f1acce7b1f19c03a5e582fbba441d34158ba44bc34034720e5e068788812c341c02be8901f2a72aee60691e4e0105c7c4a8f978d63f87e54030cd4848024793832122fc163057506c0bba8010713c6dbc57032020d8b9785bb8490701dd4278db7c880e3984ec6ea06e95bc1e6f4bc2dfc05027630503014114f318d9985f0527818c357c1410ab842229218d7c108b87cbc1f114f913f2d))
(br 87
(br 157
(k 8 12 0x7e010483c01079640f3e07824015700e02090dc13b4072baf968025219c5c0241ebe021f12d5ed40ac5c35f49c033d47f0b8520ac60b8c8780e671598c1a4903c058c95c0edc0b2b80ac652024a0a4940f39008493f0041fac00924a44f249f82d050e479194f038b0020303cf8b40782924a4dc0f2ee912b070d1102e1e0305202090647c633c8b858ae078b806018c8485f5701ebe320212d64324ab18f8285a018b21e320fc2e1e03114f07e29592b8445592cf46709374935)
(k 9 15 0xb2390e4fc050f124723f8b811170f00a72b2030560205c221a568080b248085c6f116777004cefe0f3e0680219ef41b22920359c0e2e0085c338b80e02460d250462eb52705c174f0fc118041a560e9222f219a44fe24892010b0309f797f026441c3909e5749011672ba4802be0f227e5a0487cb21705c593f0d6ae069205c2c570507a6737490735093050101564256d44a8184414041c052d40a1e49815641608c041c5c774897a5e4881c440b2c8245905c5a7a6e111ad5cd524a40b3382d068de1f670b070114f6f05e96050b030060a110b87202844ec170285db82e1179169f8172f290d90d0c9244e251703c090b83704520a0761e0a0d62e5292232a1822d070bd2a06161e80b79670940b6e1e1e43449030f43cac078b822922c824051f0b8d6920b9253cbc27bcadc5f2796868163c8b41c0bc98143d9cfe44058244979024925a33cf83816490bc240c31d680508cfb581763950224a118bbc87bf8521e838057314805590642c0c0b071f00a0617838480e0c928e63d1705cae191ccd63e0a088653c3c058dc0b1902d5c0c2cc59ac5e398b5b67a520f80c0317c7dac1f2f3f49355d))
(k 9 14 0x122e068083e0dc055c14028c24f0d0f05c0ad3c3c34040c83a2c4927815641a3e6a034961e1b80f14b08c8087c949700c0d0f890392e050103c010bda97afac200c32578b2d40a6e1f869e8293d0dc3c009b8380e3303c0564249c01148271724892020e018ee36578b01e19a2c6c35014f0a40e920180416ac01c4e5714878750714808280e01493713c493f0d1101c859789c6c231784a01de4bc2c2f4f170061607c12be7e2f94828128e4bc4e36067071cbc97ad45c0300c5f4484912070fc105c03092905950bc060186cac2b090bc4e0b8f32a4a4484a89c1050f09c4a0183c120a4f3f9107c073040c5a12118461e4a0e65c01f04ac149dfc0787c9407078680d0f970bc1e3f8483b0f1f0b0240600f3b1f0481ec80f0184a895a9507c2d095107053501a034042cd41a86c164f0f0061a94cb89a14b085806754f0105c6a3e4a1fc3c0f01270f42e0b80c4d255127a1e4e0ac3c061b00c3673751ad2a73289a80fb2686a7a52023a92a51350f4a43a8d4532ae62d4a39e13af968f8067501cd401290fc0603ba8a26a4a8d4a6a4449485206072d09054563))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch209 : ClosedState 0 238 (0x10000000050004000000000000000000000000000, 0x1010100a1118150011101010101010000000000) :=
(br 108
(br 76
(br 164
(k 8 12 0xbc024f4f80e9f6719d22178392622cf93c411c86c549cac1586e0e4e0b41c1599c1d14840302c1e0e0786c721e67cea0e56b6608b42d0706c2e0702e4207272b00f11550b4053c4c13072de060186c399c86c9cac410786c014f0ad9e44574c071381e96a7c9f6b1159c1c84338180b07b383ad97607a789e6803150060ca446c548c16be80e098da78670305a4103390f4ce362a4e0f8a633930130f01ce6a4231b07cb42c1f0da781e1381853b3c88d8aadb185b15178ce460a8364e05aec5c1b0ba78984e6b0544eee0042c0b378ab38184f2313de427026ee672f750ce4211e297e7c171dcfa9f092d078d)
(br 68
(k 8 13 0x6b1d1240f0ecf8380120e5692f22fc757c03d9c84b517c1b670b8d00cd9b74f92e33cfbc8ea083a06c3aba2084d9c1e81613671b174de3abf8a0d8740e8de42c61be34a2415f031915231642e070642e263a86caee7c5de4742a84dac1305c2d9e3414ca23a322a5e0242a298bb182a49012161447454048ea4e280e848583a920e2372db249172305c02468482f1d02636ec9211a130b1b0de3351030271a17cf8c6663a2a326a5d98c31878765cfa1082f598d01121bb1d9f0072b13176327d1d1f6340ebeb1ba81d972f8070d874ac390ecbb180723c7486ede40e9183a97630971d1904c0f14c765d8eecd414ec666390304c1e3618d3e1b9a45f6333191d1527)
(br 200
(br 132
(k 7 12 0x5b8a130125b7617b58220e9196d7c0e91b385f03c6f760e0f821bb0f599f05a0e93ddbe8796704267031227a025a05d9cbc67078262eb61619c4c230b0cc17d58dc4616338d4ab1bdd86a1982cb57c74640dc363a7a0d89938bb7703c366a679115041033305c208648c5b082f246362a161381c59170f4f)
(k 9 16 0x1a837070dcacb24e03806072d0445a8a42079d42f138921a8b91958a60a65e27eb2cdd8225902c1e46bf1e5b8b4844c19c0c2c0b875131f0733ce44b1781813231b2b0162cdda9846216704c0e5e1eb62d8239119c2c6c2448c3c2f13cce46160619c5e061b03c5503046aa372233ce4364e562a004644e170644e02566ee7c0a97815bb21168160701c4c8d9c092888436010443a978d424020e1a8b92e350a80f5dcf9f42f15770546c9cac74098410b8b484b6162da4b385b0ea49a80b49c6a23731304ece08d24d4749719c2c1111a48469eb79e02c360f1305e160f210061f0b14c3d6c13886a43604968edde68261264421098384859210a891152301c670b89854bc910d83e0e595b0b0841b2304c422682c5eb60e098b92e0da78362a4e138390bad858420991846b6920186c1b2715770364e19d6c5c210bd6c1e7cac230845a058774f95a491838421587ace462e158170d95cf8562a1667c572e4e3af20a81b452ec550419c546c1b0a87ad81d2d1a83903016063eb608416a0af819063628aec1996af8e8a8c8f22d32c421f07ad8d45c1c85cac099a8780b9ed399c563a5dbe8061b07a7847ad87833410cce40c130ee1e5636198be321b06c4c4507804661b2b1d152763))
(k 9 15 0xb0792c4f7902cb40b87c02166a25cac1e07a7938170977927590f1e40b2d033c41c840f9a80e1581cdcb24e0560f973501e567d0cd3c9d8c01e9ef22d02e1f2e4e078890a28c2038f99a2b19818569f1a82f2b7901f344b90b1878072c8f8160631844421e8ab602292de0bddc2c4786c16ee1e0062d87b1bb9985db73a9e45d319a84e5d0242e0bad89d8f8c0385c97277905c1b038662eb62763772b09266024023216378421f008583816362984e361a8b96c3f344c13998de09c88413d026393ca7d74bc2c6c09b183d1785ae8cc0c09d040492390b6411cb18720b0e4bd740c612444e1798a46ba82139c878322a84c8c2ac8b18551e918bd746cac542fa0c72979f15f3ee13305e5f3e8d4647d1a8385e3517139580b249a92e16f3b58aa1305a4e1705f3e356f97bbcd0ce3515f3815270d40cdf8a918225abeba058cc2d0415f1915230842ab64b82c191502a3217bb3506a2d973e85f07958be662d3e8a93b198a03ec07dc9cb82605e16de118840b2f1723c9e5ddc410b821170b085242480482de03d8c6a4e3598c23351797cd106463905c3dcd979f05c1b2712e2e01f72e15270032ebbc60441eb623178b60e67cbc5c231080f151521e17976327772b791d02c7d09c6a23153d0880c8e8a82d7c6f24c2a3a0085c184c2e84e0997b383a0f35931adf40446c2ede0387a789e27806cef210dd85e1317023c535090792f670b42e19119a8085e68d6058559c0b80412160183a7a0c848a9a873a081a79990608e282e150546c1e090b084673ce297c1c0f03cd62ff1599f8d))))
(br 82
(br 68
(k 9 13 0xb9583c030b5d1e40629db8e817d447410475446f21031915082012891806191502c030ed38020f03c791d17970646f031521250048209858012520cb841031509482208043e20846a612160e0087c018087c121614474210315190840eaa84c2c108c256130f08cbb211d9717350240f0f95212ea2087c126a02c7c098d41c3a121e83d0b03294131e80ccc745464012566a7507024740fd83f52730f170506c72030e82b7904cd6ec09964061e00c85760c88a192b082e64579b73a9b209d38a613cd1dcacd4765c170783d8b018e81e05c4c6c19064ac76dc5314c72171314ca2191d757d04c0e1e8e81e0603c6c2b1db703c063d048550713024e6191d75024061b0ac061e1cc5c030f0642474d4141b0f4741d0554189098e4416f33031527)
(br 52
(k 9 15 0xd80159c7c020e0a8040c25118540236160546c410a8181b0192b3b7976d51bc0c0510c884e170d44e82053d0d4462709c4722024884e060716c4d9c3c1396c4c27378df76005dc641901eee4e0a894138657505bc0e5c5b1282e42150832e0503c55526f0d93b38e87a0133827750032216390304f2e3a0946a030b154026705cb626138e40c3c011086e51271d0fd8090f8042c0104819221c9384e478b898aa0133838784601828a24e3b520e8208e40e0c1d0748206424a13d9c118642503971d27026161443220818ecb9ab78b62440c94461288c0427b780a1e1d271bcd08a09c142e0b89d6c4c3c751a83d27145bc54741dc14541a8086a12390840a1315190d45b0e8e4549c396f03330840a9b8284a5b06c140786e441d0d8c8ac18b60516de409751a9222aa203eb6050a80a12a2be16c0a172128800f1b4f3c2f060d9bc5b25806460ebfee562c88a91245ac410116c0a13670f01415252d8168202904151913ec8184e13bc84eea2889c5474170281c01030fa152705414749f60041c12808322715030030982b581591010dc1527670f054790a938e87ec1f0486a025d8422745042661380c88780482b586a13a080818058f838010b0a818173502aa20b90ad817210500c9c3d9c2102a3203230242a0a2c80c9c76a41183c1d010a2062a3c8062a424a0e83b2e7d074549c2123f2c0082ecf2ea26ade2d89446118081e308e9386a1904c9c0be54ece0191151ba5)
(k 9 14 0x94a60562a06a24614c3c3a6a00c541e818f8740a92cf43c1b0787c4d1e8a958241406c3aa20ea0918420da88425a410754cd45903cce012b19c0c4d3088403cd1d256f04a0ccd62d0509082aa209086619b5828a8184a2308c04550d4b7062687a160a2a3602a3646410d467008d5740dc18a802424a086a4151b5b0848267806d62a1740c24143e44009296c72118043e095308c010748c94230787d6d7c2996c4c844103a9a210f0ce160f1f05752369684828381d009296c1cc041d093511a980ebc9181587823611d9706c2cd40f0e86d6e0c0d6b23c959292e6a1e1b88273228ade47484338f83c7a28848e7760511ca5879123e09f56b051712e050a8ce0a8184b67019e827d4dc0d54c1a8e82d584a2d014540dcc052e8361d018a80e1d0951074065306aa66e0d42515ab2dc180507d80602958aa8dd82090a683a25c74845c07491114ac3e5c2aa66e4ba8815878823b2e0e86c540f4f83790ea0e0a9d4ac5b168184a5b2583a5a075f4674b074065a4ff4d02a561d0572e4f0a87b084d3e958721d082012d03331f4f2029052c3cf405038732b1d095f27)))
(br 86
(k 9 13 0x51242e4612c1c442320c696b00cde0737110be460384e34cdc1cac45cc74370dc0f0e88dd803829b81e1d116b21003116b4889c5f0562377a62a0289f0705f3eb2e60557c8c4183a0737bb01d079f5f118d0144e0dc1c444b0440f0d91db80a7715ba84e2301c36231e2607c920613c8c250388879082f138c82b5f2316e03babb8ead61dcf83227cea6e0e56223a1289c2207c144ad60882c0dc44745e0e0147d667c0785c8c07828f81e229f1a314326e184ad1a06c06329e0e93af8419291a0a3209ebe0622d62b5a3b9a411db80eea560889c231709492064f839082f0e4124e320cda4835b9582e499f569180f379b80c10d5db8760c92e61270726e0e573e348dc077375111d05e3207c4a2708ddf08270145c0517838f80f0e8388cfc68461ac3606221288d1d1127cd246de27016361462c6b8d0300c11bba7cd2bb51177c230851233b9f8d1d191595)
(k 9 13 0x4b0962a8d3714c0f03a5ad8b615092a601c18e9231a2d9063a152e8ba338de72316c24b791b22008741c4e461b892151640f1a460cc0c1e075b4b01d0951608198a818330900c6a584680f289e3c66b4468385c0385c1d4921370665d87c884b314843c1c07908bad83e6281c6e03ada58c50bf28030387524dc91074250f070bad90806ab094dcb21d19815513152e13210551a0b4a468cc01048bc745b098120b8da5e50257c66b5ac0ac3a59c50389c0f038b908170380e038745d2484dc490aa3405e702ee60324d68363780a4e3a46805c91d0144c5e0c0a9cc17491d0142b1a1385f9d4c050a98a0e8b81d24050ab6c2773002131d49ad8f2307421056123a0a4788409118092bd314412198ac049f218b1d490663a02818a825e5066120a0980c05cf8e8ac68421197c74007948c4a5f8d0118584c683711848e82821131962c9080866120025603e528918ea480dc471a163608d44d65f0dd1a09c5998e8a2198418d19b7af818ad680201908ab124371656261504e019f00c2653cd0845e8b6723c37d30844e0900c5958e803410b8591d1642c040186c2c3d4f8e8a83a04c7454370b098dbb1995))))
(br 76
(br 90
(br 132
(k 9 14 0xe9484ad81e09410166f17a083a4e360984e208355c0d29930a4194111e950d570b01084b6570365e418093e12160343c121f0740f048b52a1a034b606908597c18120b5507042271d02c340786a783e2f5515c3e0e8425ede2d97590da5e2d0165e0593edc07f2cbdd45aee2bdd8750d07c0d6d07c1a425e17abca898b80e0f0f5bc3bb6cdf2eb50ddf4741b08c5c97278686f41030ef2eb53e8edb832068b92aae03276971d031063a7d1783cf80e03849861bdd8e968170f436540e9ea26d43d00876ec1183d0d21228ecb94888072c80c3c520765c1d074640f3e25c74090b0741a0907775f1643a0181c090889eee4c6f0f45e1e06504120664812a65dbcd3e77111d9705b39868781a172f18482418383a079f090b370270b878749e0b770070d0f106971d2701c3b038e8892e133e294535)
(br 137
(k 9 16 0xae12138d8ae270104209d9024dccb1b938375f848855c211c978b8002eba66e39cf2f93e249f8d9308845e5eb4071c97809b539ab410e5fbbe8b4442b84841271b084412b8486e1b949381b831c8a4bc5c272b86e212f0106efa2d1a407375b3045a42237609c6c149782993270101227453648409139b842292f1712ed3370523f3706a2897cb314dcbebb2111c300e1baec0d7d211106409108b8036f00c642e22047649c1100abdb8271b084ae0f4426e4e418e4bc5c699c84557208321f4349c1e9b8b90cb88cf80201cdc974501ce445d40b95e025e0b938cd971129950290c95f184f2e0fdbc09190ac5120cb93e981608a481e1485c24290b83444170893cba28e36682e27d3930242c08b094c2f048441d24290b89c0b89f640f138bc270951d302eaa0886452088bb09c61127cd973735)
(k 9 14 0x7a0e0d01c04654345e522e01cb40b17d24a40406809042f8081a3e6a12a1a2e0692e7a6a1493c049c0680e825dab8b8040b8b403561ac5c5a6e1481c3444840a43404951702402822793b1a281e034a424291381a1e1b512525e3616824530f03652072f11024cb03c3f8ad60aa3b090d81c2b2c81c3ddc590381e093fc30d06c83072f171340f049357c0183c1252078381e17838b9b8590bccd550b29038f80d0f1642903868f844290945355b0442e5704402172d00e5e2715c04048421f84b2c356cae5ab2c1b03ad87d510fc0f96425e2e0b8e603dcc35f4038696cbc5a22ee2d8220389cbc6c111e94c0f8396c059f85a0e425e2e01c2e5e5701bb00d858fcbc5c2111002170b2481b7d058015749d305e5edc2f05ec62e01c3445d6541b248191385c6f4c0f0b924027e16c0c89ddc3445170f973513)))
(br 114
(k 8 12 0x24419331b0085c1b084722e0a96a0833034887e0e2586606488a8d8422eb6078551e2d23c07b391e662a2dbb0b21e8f0a80e5a0207e42f229884b45c0d02e261e08a668206005d45a0e3c85b7e1142666be36964e00617215b0541086a580d9d646b4422e4e01b73132d8671a4e05c3c064222fa04496175b0231b1915006660b21a321f1a0ee92462d0b44600834663c11a4836221181ad81a0f0186c541dccc6c0d0348c15068c87c6af81e0a8231a360546c048d0441c1e404643fac0113ac82f854643c071dc3c490643f0cfc13844961f1a1a8a0357c19168980f0d1500c0b075b1f35)
(br 66
(k 9 14 0x12a330160f5d9109616750702c641b152ec0fc5464044b82e440a8c99a596a080e29026440241e1b22962d4960f410a8dad82d0106e5406fb83f078699de4137516a59ee75148b6ec390e83c1b8f4ce258687c88590f148952b1d019700c01999c807a09587a30cdc34fc370c8e80866891126626079c6665608267c6c33d1b152709252498543c77198e81203875561c924841d41112d042120a824490787e59092101a330f0fc330309414b04c0e1d084070ea9c980e1d37115b0299709078070919c3c1a961c83c331d1125c14cbb188414cb8e854049d5c05968230c968e8322d8d0761d068c8a92e1312a7947cb91e0c8351f2e460065cb4740687a091d19152701c0701e1aaeb6378364e2a16406de044f41a33910381eaf1a15c4e3a02714af1a5a02c00849d60d11971d0125d878223b2e049142e3406c741d45ab1b8a8ca081e08822831189c2474088781e1d0386616131a1f8de831446474549703412160ac1c7e920443c12078160e26b60092e220642c0b790918402168880e12923a30c027e0ac261a1e0dc642937864a2463a2a05865fb85878610b0103c3a220b6321612184121613158d7703c138340d110f9701a0216008521d114903c371d15455335)
(br 36
(k 9 14 0x741a4900e1a490c601d652c344b49910130b0a8c9765a14a48091a034a53e3a0ba0e1d0d830fc3a1683899d663056fa1a722e5e5d98c6b31c885e0fdac132f0904c121aae245accebb1e42dbb631acd924bcaed5c5d6c2d0741a5623c545ad60b8bb1d970741d391505a7e054047a52098ea4ab889082f16855552e118b5440dad82e0ac897c181b5b03683172f3901f2e2d0a80f9103a58392f168b909066300c1e2440c7e122588ad822832d034bb41a5ced912f006125a0e4f4b22c968b83a394b92444855d04171ccd2222585c0d11678721c8e81a432a56378b4362f0e476ec468745d9581e7c5a2ece07444790a808720ecb9688a5b03e342a9612e15917903a220c80dd90ab83a4783e211cd49bc391bbb0e40687c883a0207874524a958de2dbb1797072361712c391b1445dd45afa0084b331b004840cc4c332b1b39156327)
(k 9 14 0x170ecb82c2a31856fc0bb18f9a82a63118361c8722a0e8881d3709575b03c1701034444907a1a1e05d8c04010343c56fc0b8443c12450221e1484ad83d171843c221e67c070f091d03d379fa48b654868787a0911432c230b78e8a9b9aa9922170023217632b81e1e55c52122d18cf21f82c1e0e2483c04cfde4255d2c7916867c565ab5f416dd8ce1d0781a1d137957175b0340734b5803b58b6ec93348dc07cb7957112125417f73a82ef20c8a80e358669722b605c84b461bc8120843cbb3c84a59761f875e4456c0901c122e108896ab8a92ea58b40d0d81a0e5d8c8b6342a0789608878256c05848123786e0d2e340da598c3d048c8a9b9060c92c040d8c8a83a225f8078d4b169222feec031519510156337830945354111a1d1105404669116a108a9b85a211112e428d0aa5bc8bf054dc6400c68548d374b01d1107405e45903a5908198e8896dd81b4b3a81206a5812170e86eede412aa66712c343e440f0b52a3a021bc3c3a2f2e01a66722a43e443f0e808bf1cea9444b8315437a7419e81f96362ac60d81d46e78899e2e04c1367ad074ce0745d8f8c678d3307d5a56b181b4b3dc5c1b156791042ad1d0aa346c8685c1928ba8362ac72afa01cb31a0dc471a0b82e1d370fb1c98520f0b213001bf0d0ba287b181e07a085c1b1a0c8b4045dc3c933b8485cdc765c1918d442a43c34377e07896060d0f4121e824647454867198d3d1b37153527)))))
(br 90
(br 132
(k 9 12 0x50e6b24fa4c2905070520a066e00bb645070d44e290166a298283b986826549bcad05070120e0e9383e0e8bb78ff43b00a2e2627c520a0fb60d80d9f094d41c0da7c6a3a4e0094b98360ec36820907004a41b0093819189f2980901004a77616820e816f20fba9280f0b8254c4a0b83d0d0f084045f090a61225bb0b3505c061f02c040d074e63687c372c3c13ba8450f35149e82706ba8ee45351484828c87d1706c0c13178f41c0d14c5c0607090321a1289682190306e5e098154c050d070f01a4227e2c070d4525c945d88c1c2e3c8ca987d070ef2ef201e3276114141e7c930642e279735371d24c1d9717c1d97028c806014341c3b0381a4236cec0a1dcfa28ec18120f06e763a0283a994888050e868761281c3222044dce60a1e04c8c372f0261a1e0386e3a222e49825cd20e7c2c1d1047505128342c83297303d4494da8462504ae61a16019cc1427bb8f0157)
(br 137
(k 9 14 0x12c784919211d452c60a42e46572d4fa3214b1d395e2515e52c60a0bc4e2e10889c84a10892f229111144a39570e4271089473262a8e426160e64f6e048e64eea2905630fe83b0d845bc4984dcc7301918449c4907fadb004269246158a621bb11171044e4f8080f098b84e0242008493e7d0288801108242c0a1082524d464411246c2305e3692060ac5c7612042be10a98c82f3702c9242460210824219f0288948110dc2402a60285c29018f57d306c250b095242734c44010b9a622433e3180a118b044dc0b0422292f21dd7c1121b701e27050084a22ea00e2219bb353f0bc121103446058c92422088233e00859274c855e0642376630467d14a70c0f412320c8450d07b193849069789c82ae248633d0d0646e12520a09246de1248c0911869480323270924602938824921335b6c3196a221770919350e457d9032293bc31dc8a2515ce43be286b0832531ca082522c6e1ade608be1a4e60aec641907a49370d2921111241a848c80f37110262308424642f14c2413214904e39370dc8446a4048c8446e0d0dc4a1b8134906446b4848f6c129183242110844a6a30abc230c844840d399f6f1797)
(k 8 13 0x378064e071484a490103c0e11948b80ba49b82e0385d248cd424948fc061e8041a0e222c8dc27128c82b0f02c927e0f82402521a0340401271e45212ae0d4dc12808160186e590f9735190e52e1c8940c0e3f006c39f4b81a9252224201282520b84a5714808e42c078bcb80f03c127e2b8184e376e0343c020b8f80e00e49380607097503d0f270f4043e17ea424a4158d141101472490e63d5c5715c2c390f82b186f13868360d925bc4e124845c8c6f1381e078b90888220688c0a1fa49a8c82e14c6cbc05276301e1c85cfc14031fa4abe982b848181a3b0d2720d110d2220d170f9713)))
(br 98
(br 132
(k 8 13 0x252f83d128083422048225e6ea600a6e1bc740a1cc042c960c1105e2e151cc6f91090740e226ea646008b24e1b97c06071101d1106e3a12a60787a02110061d5f0941053371d1293cb8049b894bebb530cb250f00825042c1381e1d53371285d8ea98163d02c25057c543d0bc3c23090041e09450042a0041a33ad095f051902e0f049bece62fb78031cd643c04804df6731d094095f6f9702e0912f28debe1297eec2c5f050940080c3adebe2a03809370b19cad191d002324fb0160205848b20283986162ee602c940c85848338ecb96e1cc333e3a670b1700c191d156f230740e0a44e3a0384c5e4c208262e1e0dfdc7327dbeec765c1d151121)
(br 156
(k 9 13 0x3e63450b21124491913122456300a3222c02328a4213814371284e8ac619c5c910c84574089382232308ba290958230caf827630a602328a02cb2320888c5c844c3c10855241098d142a1e07d8c53249143e2a0dc322a1b88d24f11780908580163082170f05e16024256521b84aae230560b1301454640087c14152284e4a82c60dd24410dd24a441270926fbf0bb220580e484c4111192103002ae029b63712c19182502402be04d7c549c049b815095f0503ff5f128450464250dcc9252702b18231e42a32be0a84e308a84e8a7a24978153b158880f790a9dc24dc190892a982e114064e1b9cc5d8c058940a2e378a42fb6670024e06148262e924607964273d05386118b93e590180e48c337878b202151840292a60a802be0f13193348a3c8982fd1e6dcec792dd931637033764e5623ca44e190311211d)
(k 9 14 0x5711828491386e0a3a2f8264e1197c145464014dc4a3a0fc1e1d37128aa98a6092035a46548be08c569c0a3a559640ed691898261524ae8c80b09c0c540ad68bf76248241474ba6e420a83a1040d222b4e2982e0a8c908980b018a84213928e842338f8982b186e01ab8ab050760c8c1189203d260e2215849b8e80b2908c22573f1553092051300953025042c2f048280a923a0d8821e0143b41031448322178594853bb0697cfc54640b064522a098030dc884c549c130242c3f078aa983603036a21e3f01e4e17049582e0a8041e094509c5e0937016522b098f83f4158c0b0180b0aa98bc3c49002130b14c022e1e29844110c898e88a0485c92260c87c925e2983e231706446920211844741cac05814a939a4f2846054741501195f0926e23e70dc070b82ade22124bf16ab17cdc66ec02a8b19f876008387445208ec3a060185c3e118085803009d806010b02c23089d8e8a816009d81d370043a460e925243a60042c920f47c141154c2c3703c94010f80729094505630140bd2564490f863452e8085948051f0a20a1e058082e489165219bb493f08cc6248880a04a4a28792331ae839081e03c02a65d318588a0d114f42bd49d845af8c98c041b864845753493f15064c60a80b1708824925d98c554c0f0a8c6120a6e20c8c32632506f37bb2ec5d8c83d378cb18ad382204a17730c8591c183222e48cc14846d9248c111a66e8b19bb5f1dc3)))
(br 86
(k 9 14 0x488642f6e0f844670386ba828038f8e4ac9c00e174b0f0642e3e0384819012ea0e1a178b89828360786edc0181c360a03e1a5dd41b0b8178d85ce6dc0f0b80a038b9cba8993b185e158881209888220e4bc1211751905e119f03c121588ba8381e09178b828460d8c87222158564a01a562272e64580c0b816aedc45128e619390946dd58c9c74378384e510f0181a0b888984a2702e6e03111d092396702b25910449c25170f04e25170de270bd5888e808c8829226f2503b705c0501c3a2e5e01c3a2e4e0e42e1e09ce40c0d035bc69958b83c1c0ec35bcd934c726e0e2720c722286e1b2e2e3a233e420f8ea4a06c3e4e5b8884ad7c20b83e4e0740c2f0848a3a0e233e094222e0482e071f05678d0751a00c3a220180d111d6f234cf22420e80c46b598ccf222343c894681986024dd443d8d1d0378d6b288d8c8283a559a46c128e40c3a0280c26390e8db18361d0d2715)
(br 82
(br 93
(k 9 16 0x30e412118343c06878244c13c595c74390481d484103c5e7206e603e5c4e13832ce1c87c1301048bb867e043162e272b8e802271bab0094121002415d250128239190462f4105e161d01570303e0916404fc57030644e360186c229c86c9cae084fc5fdd2edc0d0b80f70d52070d4b0f05c4b57010642e3e018041e1cc251b0107ea934c33d2700f52120b80427ad03402095f01c2e271f12c3e19807264e2f3900c720f9713024010483802ae2f8068257caebc4a450cd26722c8f70c09bb8ae5c9c75d4010480901a083484451f0240f0f82436a209d143a0481602895d10402ae0607f404a29774c2287842032e560fd07c0248864345f94c3c3a4e0e806ba09d143d0e8c80ea4257ca4338d80c208190836208840c941087c2fa2885743fa52288120e9080321232995aa90dafa3ec09008a41fd605816058083cfc0b1b114ee559457c770c64390787a3a0f5143a198bce40c0bf5ca40187c881e1d131d43a7a364e0ed86720f0e45fab1d0761d0cce764450f43abe39a924c333989035715)
(k 8 13 0xa83e152317806d2c1e0b0e8557c1d244541d0aaf929185a8b9c94cbd0405a5c3c3a03c3b2e2e019041a1d15083220c94c04131c94c5cbc010061f220e8b85f1cc9822c885c3c3b2f8205c74be0b9c8be390b05e5333c88042c879763a2f2ef20cc0c010cc0e4401191525210e4bf29adc52ba1d01c721b0e42e1b1300c76ec0845e410bc94516c8687c88590f034a42b0a40c74040344c561e1d1484253bb17970e4208e4cc0c208343c12955040e441e8946f0d3f0e808914484d445104d7ead9618632be7a2f1b1527))
(k 6 10 0x5320872c6a091aa65e14c831a152312c1c898233e01844392f89ba8a63c5f018e8890657c0c549f095d452078746e89128a81e0119c0619155f8d05)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x10000000050004000000000000000000000000000, 0x1010100a1118140010100000000000000000000) :=
(br 72
(br 97
branch0
branch11)
(br 64
(br 107
branch39
branch57)
(br 56
branch84
(br 48
(br 108
branch114
branch124)
(br 40
branch156
(br 100
branch186
(br 84
branch193
branch209)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch236 : ClosedState 0 238 (0x10000042004001000000400000000000000000, 0x104b1118410010410000000000000000000) :=
(br 114
(k 9 16 0x1f2d1b6f08c1911bf87c4a008943e5a7e369fc3e5b8fe1fa73f32cc85a311947e46860280701dfc8c0a1201426742304d6d237909a0b2c5b48ca40431048627f1f91a7412b78237f129f80898308b9fedc298b80efe1265178119b894bc650167e15e5ff1169de41caf65234d02d4e1e48c232f0714d882f11d384cec06663c090990c2d5110c26f24c82eba5104cba1f796b10d4c00a9a3eb243099051f3b2f04d3753bc9e8059d5745d4304c31a799ab0ec260588f231308e669c3705c860b235d790103b5d005341700ccb884d9453178167a1e43f230b010bc023d05024b19d1066e7a32ac47605c1646f2028a2c99562009d8ab3d119669e64a40503e0ad63d0dcaf052f2c4861194e1605290107a014eba898010b0145e08c2c04fc3d0dc09052f00ba846009f9650d740c8407a0a8606016743ca64fcf484058b554299d231547a06e5a7a154b46d343f3b0644243031f0de1f3f148591f148281f4d432f02c86059bca4378f90c2182d7484fc1fcc90c21119485a210fc7c2902cfc8de53411cc89a6f0594f32520b4166e2502c84fec41b04621790590bc8f469e64fc0c8869caa4cb8949d8210b08c210b129485d214303019b02423608250c2d3e82e42109964c1b10c0c108bb2b482e7f0285b06460524332908b956fe04326861084828862180643090510c522e46d61fc1fc14304a9db825030f82eca5f88c2629018ca2e12aa148ea7e0f836daba10c243fbe1f8428629933d02cd736817d1694302e0543299d5b)
(br 138
(br 152
(k 9 15 0x4213084f43e0b4dc0b8bd540b3f23155a4043f2e554242f008620916c08022a178fe12038a8e2022bc0416895c60594811fb50071500eb8b78100b2b68010b1481674a2ae5c4150f96902059e989085e2e4b40438dc8127e0485a36ca46024e3020b514847de5341509a3e2613485940b908362a1087e0e120d9c4423e07d3596dc250f9b46502eda137211534c209036636a539961b1ba6b68aaa809b482c3161150480d9b8a824711f4d815100701098f4b4010b8bc2a0085462006042ae36a002474eda0c44c313d2161054020088a2a49909e948af109fcda26179022f230709b1062421ffcd622a328124214984160fac6dc1f09155319423090a2623f87c245554233685431194a4dc4a210622a3e5e3282517b2ac412b282b62e2c209a55e9528f8584674a947c24a503f4ae20a8c293268374a3e160e34a3e13e60943e0f85827cd7604ec1b5845432908ca3e120dac22a308f84a1765062763a5a479236d0f84aa8d2094c45aca058f83b32974d35e2a9d6cada518f84c082129049d409933d5b)
(br 134
(k 8 11 0x180b010245e0fc2c07c40b0f414c408594242336aa8427ab62a8427a23814423b8c4dcbc01a08ca0a21178e23c969180dca680a1720cdc5b1eb2816118471e3c90a68ea4d36886c405141fd392a3fb100417a987e426ef2298bc03a622884012a9b83d009bd38375500b6dc806ad0da7610a68028b561ead8766d109620daaa29181b0ec2cbc4d1346caf269d84d31035502ca7453d0b49a0dd8809b97f423db8bc1ae6f4e8ab13d0b431ad06ea6f2aa01e915)
(br 140
(k 7 11 0x108263b155d05c551517806e42d9e994250f8844c268081fdf1189995b4b4269084d791696c7c1e45a429a02298bc02005b43fb1c5dc1cc5a469b4ef2178f45517a6806e4b7134765e26aa80574542c1f00391bcdb9096e2db902379553f8aab60f20e0d646f2776e42ba0296c7a165e484fe1e8f8980707ced4c0ecc5fd54a73d1509)
(k 9 17 0x6d52ce898bc0201806593fae8ba1f42f623e85d029d21d10b6219d1ad3afb4a2602a0fdbeb83eca408545b65204170fad854ec812d8fa2a06aaba039020a03fb5540aeefa4c1dc096e40bbaab489b694e2a82379531ebb8cab7179096e557f05aa35b05e0a422a8a8f801d976a3b1502ed6b6b91c562328eda6068c172542e05b71786523195a6048414ced6c2a9d8a80a422e88cd3023fa20ecaab6178a36e4201c776e08ced5454212a8bee4359c4d3460a944b642518762a3f034a1946553b7178b61777cd2038ec8c543f85c8ee554df0aa063bb2f58772601ec40303aa9948c55098aa061e5462d052ab2b4c0b6a68483e0047c847761dc8211f1e405146b8bc03a65b803ae5393555e44d0ed54268f45e01373fd3b0ee45422812ff720f8ff72b60b87c016bbc87a0300ba82e012d2129c373f94e49838f97eca707d3406012105e3e0faa9d8aae876538ee4c3b610542c9087c3b0f8adb8f20f8a843725e048188d9d8a9640c46cec611d908fc080917dc8121d8fc086e0f88cec55553694a31696ca381077022a0a81f5b01c0a74150180eb846518025b72518b604230085a068107c12b6ba398b63b0eed23b9181ae80ff9ddd27487cef4a6e691dc77a501c6e7fe9234d15556d0b))))
(br 154
(br 139
(k 9 17 0x2750c41105ac31308c231415500f962110d72825e2a1ae2f214319486db025a87c57b5e98bcc7168a404331785ee3ae09417e20504b8e4302d78c25e3359015947f06dae820506c0aca309a682653307c12519b55a62aab6179042f61023d31acbfe3998a89460dc8d47a682aa2a2081405593285b1b9fc0bd2aa028c2651fc0aabd2661b9043738b28aa57b28297dc83f919484a72a85a18caae437a310e98d616816e42c994aa6f47d266027ccaf54b28250a8268c5a0b42a6e20829885a46aadb029a02a04aa2aa05b4091283125a315f46478874c6d51c080b725a038a23083eb84631551533018805b68c3e1980205b7212d18401564aae66219a7402424a2a946210fb58ae389881151553a3e05a46154d18a042116808584d18804dc31252e47c422a8627781128b92d1f108a9985c85988793723154af2a9342c04a4af538d6afd3146e493043a3533a02f8c3359010c4313381439b01f6652c8157f1fc0a3eaa2e5fc551f75194fe2dcca0a5e81014157f556d0432a0b4842afa239fc5e0126c2a7f0547f1bdc8faa8fec05be702021b9fc00f4c096cf115556d0b00411a04bc2f008fef8c81594302c18ad8542d3590f9841152f1e642020c56c2f1555c75d)
(br 97
(k 8 12 0x5c310942e42261881187d34af015745d1331d7b7027af3a861d85305115542430dba19482e1505c163e0421f6b4ea6c3377e343072d43236c18b5d7131fc5a168b852639888a132e817e3c68646026414d1fcc5acaf0b46226661cd344d3155151b081312528d022e4088e17b92d014206bc26624a171e4b6641f084944d07c94b44184c0a7db720caf13333c604c50c0285edc250baa9486681114235187d543313471545513086045c206ac4231131ad468f23102534d1f050965)
(k 9 15 0x877d74310c121f00cc95e0b0e22dd1430de862f0087e646c151547c16486dc6f0580a1842218434a2621cdcee389b2926c6c211301340988d8a89db90ce649d17226994d9982e37b8cce06bc108541c2d0c99098af0523148483881664af13b7005090bdcaab28168cc844c210a9642c90db8d7134dcea182a0acc83e164c85c243881f339be308c3e40bbeba18382d47b782e0b1f0a381311507c99810663f36408aa18dd3a882a02842155326cbf5c02896dc5e9b5908443150540b814850edc215786e215924c2a20816e536865e178242aaa4c936156f1bde404a455808aa20c08bc1c42eac04549b408bc10e066c54408aa89885323c068cfe2189b334089eb81989b6b78a36b05d6ae21b96bc87f154b5bc861bccc37810c45aaa2aa2462642ae20a989365a29804204c4e25e2d9bb504c02da29800da918145ee20096bc85a9b0266655152d605447c6c0502d130fe2605993300c781b9685a260533b902501710e2020a420268c118dccc125a0c45a66096bc82da86014c409d90b4dce333020b8b4058f05ce2358cc148411aa9cee544210085e0dee5548f16808459938886372d04c09182e0096902862985c10c082848fbcb2a69020f83e019b0b0f3811f0040140a68a8d8aa451544d0202883029aca1545e2a1084a263acdcee3811a6994042f008250b80a29085f7214c5e01d35c80d918c53554540a9784d55019b293b)))
(br 162
(br 139
(br 74
(k 8 12 0x14843e10bf83e7f7503e210102a2107c9b9fc10ba8422b2a0f42d01f30b4b61b88c5555b42c11c096c25164c4fa21750943e1566d026e5a3f86e7f55153316c0de3c1437232dc2f058090bc8421096cc5d40fa6c420a0f89b36029080969f9368126d02930141640a091f18009190a6cfc014d895d3815943046da15054dc1508e047e860a8027ef102a46624205463e6371fc7)
(k 9 15 0x8410ca8153f7f0284357e60fdfc43d6218864c1892862732d0057f0fdc96c247384a41eb1b988aaa83e0fba8aa02f9b685c9b8f83755057cdb42ce34302be637c73d0146e028f90c0284812ea2d21908f31f1b8a9782f129f8f21618ba8da1b1f8438e5a0c814429b2ca18081f4d0843eda17a1886010b4e26e05a15f305554ddb42c3c9085a160c6fc372d2f0420a378fc781094b6151fd2a4202a57943fb1c0be6236d02a621b9684a814c4943e1fbf83fca0579c09236d735509409b908d6c10dbba92605918fca759431f4422304d367e08cc55454028f82165370fcabd62a9197221592d33032048280a5a3e589361555329b85c8fba80ada0dc7c156d0b0da5b8fe67a1281911885e42c31750463205108b336860f8830bb90fc0faa8590e6c0b099ca795f8290968083f493084fe05e708443476391e2d05e507cfee539c46daaa38dd3be5c885b41fdba4232cbb846dae6661082410db954ca3e1d45ada0b0571fccf40f90c14951d45a4305211e63e2a5e4783205efbc862ea4d964468620c0a426fcd80a83b92d010429a0b4052a1605e01a7594304359a70144a1fe93304323950b48618a3c5a120a0590c05b4094877e321294fd62331094312f71c781cf))
(k 9 15 0x23c4b0332265341d978763eea362046d36408cd44b6861081f1703e2e256502e3e37321ad03a2b908e649b5c847329a86114542f0f8d846b708e045e1b88d350f1cc700e1b1505d94811fa1a88c77903e362ab2cc80e638d8a87e19604dc6523434d05436650bc42153f3b6d7110c7e55b1cdf631c4fac4310f1c8c21084cc5b06e0712c096e65940112819cda68f8d81f0cc026e232ca696d0c0d8013711a1d3e3b087e478867f8e0386c8665510f45e010048c25219723e3600bcc330091b282ab29b8131f0510c04fd341946d8e3287c5eac1bdf06c2e21e391adb6968019b08e0411f1a68216b11ad8231096c7c0fa39fc543d0a89a8658809687a109788646150ec7dc40ba0404155b0547910809c6012696d0c8c991d96c7dac1c214d8462126cbd3403dbad87f4d218ff6e2f24d5454071d89ba702e47713b2f1f0ec268b223a7792d29c21d5837a7792108c234d1dcdb5809f808cdc4ac25e26846b6861d8e731411504d81610bc5bccc09d8f8813b05502d65896808d85899b10a63321510fe4337e9ae28aad7ac4470b9fc861668ae421219fe647f0bb6f49180a172047a4cdb9d8f8157f16c7c109fc4c0e0547c7f130390d4c3fc796c512d90b5db83e212f16c3cdc96c2ada0eee42a5b45047721d88c55fd54131341f0390cb34e6b510da26b6664a85a4305165fdf4fc99046da029082117085020a3e9a409149921084298845e047cec09954668e3e8845c0c50c422635918a66b1f055b6509))
(br 74
(br 194
(k 7 12 0x12a460e650146ea23b2d84649fa82c9b0aa0818429b0a80f8a0489826039947e429b0a9d865050b51e5180a5a42261688413ab1508c3e331f9468736061266511a1e58120a31c873a09173f8df11aa80b1737dfccf4d6c1fa06dbc6d22a4c45d737a1821049263e23134d9f82a1964602379b0b03e269b08736032d8866f32a69fe49b00b26b7ea0a802379b0bdb79)
(k 9 15 0x2520923c4c198185203f109829af452101c6f08ceca4538aa666fd0b7d482062a086c719918195623295b0430b90b08249b05c84a4210a456c4085378f3a0a84846210a80336527607f14590f994142d12a3c9d518e5052d21130b4432307a3358f89084213310c446822a1886e1f2d0524305210848c2919d1cd81812151fcc717ab31c527f0a414c717930520a7f0145a7fbe218218281a6ca40bce8064329c7235b07e808c6dbc5937a18151340edc4301808932105c7c8608c4d36df3b8e164b145210dc540143fa47360a88446b652084234d5b00c12262187e6cfe9c039180e615900b6e2f00c07c4230132607f740a469ab6528fe7e26018248601d84078e1b948a886308873b8e019f8af2317804a66f6de457f581f1b219181b884b41c212d8cd948f4d96c55330024d8fd58dc4323a71b6114e7e330cac5212d828422ce2bf848c7194120a08e9c05140469a033655944af3b1537004b74617876024a0f4dc651d808ca3b0521299901087c14ca074d090243bdb03ec236518314d4d9285e3128c147c0dbc3298412043af5e07b6860752113a50ea42060463610a1b08426f21ce88620b7815375190c93214d03a7036436110e74375190c03a688621a6d79081ede38c761048376204bbd441b32ad84a21964c4432315e9a9b218624a5a0fe415e5a30546fd34d3ac7af328c221d384d64a3b121033381))
(k 9 16 0x5b4306c2cc4c121854244da18540c26c67ac21590aa2a00a28033646520245a711339c2f00cd8a6b7d60bc8a4201824e226018a4e336b214d4453009682a450908455154d8028a522285e551500e6dc48de4232c846012d08c16e22284c2f4d0900f82805b4b4a72a8f49b2680858aa4d16c768a13093f05443059883e5a008bc2f1f0bc0246e2361c40a9a1329c265508415238147cfe7a0a97807cc2f0b48603d601426e62f26c05647123804157f2303b90468605e3e251b18ea25b43045231b0b31004862db284a365a0148c4d026764d6d6509172c759086020b5bc6643050c4438f4e016e52a11886b266054871f943a8b7cc4326b1fac2d2180a8f4d0991b6818431b2c42503955c80b1ba5002461348c0db40591967a42510886461505c5e150d822aa584da46874e0c26d43234d0865e2508c540f1dc6040aa6c2c152d848425b4d8540c2da6c2a8cc8c540c0a9196426b403048b6032d0243103958131c03048154db782a9b1099969f82c9885824132d947361b946462a075a2984251030b61b8a846379b109f968151644cfc25e40d9682419168185a090c46e379181e88461850cc4610946c614337968430a90843610dc42666f2d03c781a706c3716c26152303054091348a132dab1b8a22d0491bc82d048385a5588c259409bd6635616864dc2d12a629a132303816dbb))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch250 : ClosedState 0 238 (0x10000042004000000000400000000000000000, 0x104b1118411010410000000000000000000) :=
(br 108
(br 139
(k 9 14 0x4f28d0be884a1052d82a5f15466d210442fa4d1650c090a8f40216025547521ac99ae819a1824143081ccc7a434372046fa2a1e44a3081c5415732308df6841510814b61096c0b420a85509870cda4210842686e41f34a1745d712311c308122ae23323a108cef1e83f5d5099a5ad8e969438162084aea8402da41587311420e414bef04c136901c4b411b40f9e95d00e47426610fcd427a17d061910c434b4109a1605a191ae80dc8330500e016d190dad2871540e6da123032be0a8cda50e03d0dc80a36918ba660c83b36ae9183b0641c56e42cb92144a15193946103b691d0f4c0ef84a0027e9e058fd7484211748c54331749e7e27efad8b62a8cc8c2511bed08a1191088c1911ef823870336d91efd0b6c0d886b250662cbcb58281225131cc3c90b58e6462a34833697300a87931bfa6d2d6795b0e6014d098050999b480aa6b9c3dc8330510c16029d6932c9099b581610d3417a6008840510f484ccda42100e0a214d0da42170f02154071099918a24390ad81203998434b01c24591990b58286f218a20709051a50a289266919151642433033d3afdb432181a1a3)
(br 114
(k 7 12 0x1f83785dc56e7f6229cfe6414008ea0f90440e650ca4a0332fb1e299ac35c7932864b11044f48f2649404358f40474ee24a0332ca424792c7a0d9281b1114c0e1243265c414dd0242604838de4d1b551c54c8e843f10c553f5d0f4c343a108c7e65995b)
(br 119
(k 8 14 0x508239dae8ab420e2a2aa3b8717542993e8a7462e89a13532e6aa2ea654e1c25aa94e85c41c548ca303c8bd1b5908a66b0a6770e03e411a9cc8ab460f420a2880e03b480f0f3205d430f46039330e09ab30e6508c1d4426542595187209b6a14ca8c1d2ca126574ca779061ced543281e64216f8656999510cad203efa59994228d2c773b07041a799873db909a9923108a21bea262761d87732220db622628e8544143b0762a160eedc511d8aa68a23685d082aa8a6994711b4e2ba773246194e9528b10ff4ae9dcc8b21da8d190c3826aea1c998f1107cab3287e3c0f9db6d43460a0ba3f32a321054a1df4c80af48f21587054f253a1df07155870f2a65a9e5c68665340b175b4dfa503f0f32760a9746d0bb1e719987b1230781)
(br 84
(k 8 14 0x12cb14c829463584b113d1a406648401c066402e6436d6348fc04940fd4d7425cc899551b691465d55174530b3f09a0e2881126a892c1d544b539987231501c2683aa80e21a88862183a5a98361a52c4c25cca1828c26b25a10178750d1837918440d9330e621115510a22a653b05422654b10ea1a3735501d4250d180e53c3cc9e8232589746be037202c8c1bb1358150b13430908b82e645cac42c3085cc8dae9d2a300b15518d996942e56a36a332d210c5116b32c29a460a54c8aa69183d08084ed463e309461183e555110d2a69d21840e214da53b150b04a465282cdf6d15a10c22a08861a53681f32bcf4918a22ebc90a681b2e82a1717cb0d883ef33b998781)
(k 9 14 0x10846b6b9408b62399143722877dd6b64097c995d132df81a1231b1620aa69d68405e04842dc087590c08b896acb93702aaa812399872641d945f4948f28c841121d08280710c22a20a21d4451a321811d4111d47f7c759904b0b89594ccd336812b2e999a18421d45c863f023144286653acca868d6c330144c432106ba3335b096aa137a4cee4055c96c21028ec435ba381172250299805a381017afb9510375502dca590240c794681175b99005a30166604b91bd425cccc0a882a762e46ba3b726554a308d473302b63603e9a61204554b2056c4c4d16d5428d1e9a175b81659987316902a0aa85f48c10c568d6c308a8cc26e1846be2a9be7e1b5d01b903e15190038ac7a69423c8bb323687612191843150f8056251c390c0942251556c6fa9c0543722e4040ec56e4b650ac46100cc943be470236146423e11a8c3db902310a6a88ee04561cc450830ccc38abe90e4221c34c3d190c090e1092d0c51298a90e071f5b6b0b)))))
(br 92
(br 144
(k 8 13 0x5214a580c0d8a514293b0c301f67603ee9c84a40e134b11024452907c063d08824142f1482e6d6c0492c1f5b0b62636168253606664db781b5126c9b1b4b1ca0a20a284c3317cdad84216e4db607d8ce6c0d0da40423b112d898da12ea00a6c2c008451536530e2588e055b12cb6660a513751102c240485a582f04d262209a5369d8499d849867ab70e238c518a3c186e4236862439a5c407da38552c9983893049646486dc140138a3169471a4156c479081083edb4d20f998db0e6e28887752100921f36d348432c90812590733058103a1)
(br 80
(k 8 12 0x5fa5a085121c25a45b29473880491a38ca34a1d42120a01942128204803049196d1ce2e6aa0290401a08178c210551c4d8540d0403052b1365a2081af8411b11c0a07426602c96e28702b4394824156c292842504f4259480c4b05821cd81851371194a09584d030dc46521c5b4411091c2687e532d9710b1587010b4120644305cb808140c1690441288a2410315370caaf31048664d030501cca2ed2019943e208c31b018580882151880315510162ae26e168660b7a5340c14ac0900a3e361b9d257b48e510b4f18281d086180cda561885808712119402622e04c025a03048280c544542c1203024026561b684d0901609511569002511571378781)
(br 152
(br 138
(k 8 13 0x651940b15810d2ca292f02d4e53949e8b5a729c2c2b53948080540ef80b4e1e80405a729103d652c98ca3b3e9194aa73eefb882df1aa8ca5e26c0b48160914b0c5b38ae81eb8888465e08dc4069d7c3d00852092f09a1609389a6048138a9cecdebc1e8714d010b195a40b7cd843d134042c012905502d3861942aaa20822e27a02d0441419c454069d14328894e0de9cb4117112c561bd3949e84b1d84978112eb88460999535a60426a9c2c3282d3456c302c1545a72901210a4117102215070444e04df2689aba1346cac02904e3be37a7010040941408378104d4b2904a0f7b0c69076c92317c815009b876130091d38115127e9de778aa04027ddf71550e2aa148aa12712f0146e3b0b4e257020aa93a92b1548b4e5d01656d)
(k 9 14 0x10a0c8f8111d06811b06c3f0d808028143106811b310b10216409969c2102a05b43690242224302c96020150c3e011b09adacbd25a0dc37a7205648425aab68fc050cd044b2d884da5e1b53476051e4762f02ca1201217511940e094b01c5554039952cf410a3822108bbc8ca2105c7cec654d8852cbc111e45c4d0582a0f978da214d111641137170702f059d8f8dc0b8841ef1351ce20362a0b82eca228d88a881b32eb82c7102507bc08b883604a0f7efa582e3286c148e0df7adaa82d084252cb604dc6861f1b1449607f656d94cc61829946516c96822141814a40840a960e3688594241941407108bbc80e5f80a86ca9b10a5b897882170280531388d96a2102421bf1786271108bb28421702862711b4d790126e0434f5e220442a8a431b518169015020111c4247c085e74c0b4b2881110bd842f40a18b75501055a910c1c3b54822b755016d1b0212f4d2a817a045c8417088bd0d841705c44010b8140081f15ea225e1e8425e96dacae2408048302a6c4307008d83d00888862136c0b2968154d1063c10454cb7e0f8414b238aa6aa8210147f8c11028826f4e7a25825a6918de4d479ba08085fa09c5b4421f2f292b))
(br 64
(k 9 16 0x7c65088257c141100c5f21e852c2504090a5a46118514acaf04db61c0b8fc138751194439fa88120e9600e8b4a5622e22584b036036d372b12c030589ada6f0e1a40ab6c3a588b88fa054a4065084a5a0f7896418a95207050962db2849360ab481b0ab68a759435d034133010caca407522e83828520968606baa14106c0e30958ba309588b885b867a2e8ac298710c56870965a0dc6c8616259de6e562280bc36d878329c4b1342db41fb6f4a1dc454368180661a29480b3a9b612cda16be288a94b1911f4a181ae88a0ab688a6d29874101087053110e22e2058e29a2a5940e0d81687860bb8b486d71877902c86028484d091102423436908e8443058218886e2a234d69046846c450242c16854a509374d01531388dd35b4168894a13430ea20243616082daca0f8db481888c2c1509a500917cd2b6c3804c388d09d8461534dc6c30042c1f21b280132b6c39882a1108647421948c850b888871121cdc5694110d997a5c4136161b371509a0e22431064391b6b289b0b2190e656d012d2b0140500a1805011f02c2d3303fe1f6d389b88f370cc143310c2c057c2187c14144b482208ab6862208a8d952071f3702d0a87cdc4d056d07eb480500a18023e01cca6e548b414050580b69585d159b80916b2b6c38419b96807951b4dc8e84058cc7c090a8b40a016d0da1f0509b2d330cc6c050a8f9bb4816b2b682a051f2b1366210a462d7137a1e90381)
(k 9 17 0x21919022a0c88c15210110236508b2570e08d1c421d8560287810b1545e1d8ad0f02d2620b60f95aaa38024205144ba6950802008395c09685e4d06e5e761363e8e0c91d04ac0aaa8bc410187290499580c1802114105c012882d331e804ac4484431a4565a2d8ca499e804aca40cd0d74d20bd0c3e560840e2b2fa1030503e00a18150b37832086e170885a1985c259413594dc0c84216903e37830042f37210526e8257de4d81223ca44484031482103978482800a1818421106404a42f02852221282be1e8bc02148527719574d21276054115f02a16ba02a22c936be0bd34038042a3e1617a188266ba09a125ed241816840c168413703149e8150b018d74d4994808028189ad20f8598979581f0bceeac0914c994233024bda56d1c034b81f0626e17a38a858150faa8ccb42f0bc841b9091c7c0cac210dd54370dc4206092f8721c3951c0a5e0623b9426841588eb666084540526d428e6201e8424bda6940dc54042e82f83a11b284a12b87136472f11c0d95a1cdc542c0aaa88e15a84860a5ed26206e2a1f55134419b9596cf45102cac04b44d0a8779b8a87d544111e214d53c38829b10c422a560253860f9)))))
(br 84
(br 102
(br 138
(k 9 15 0xbc21110444c02108bada0f8b41516b685b460b544c216838a21b83908370701c8744076db105aca611085528c5ac2b23b511635e6d0b42aa37707a54d090dc01450f8b53a0a8ec0601c12429b460a8065a1149aef469d6d0369b3b0464d984425537150462a12308847d36942c032682d036d00e130901c121848f7d34774a1b8240b136542e434605e09a5369d8a96d039da10942132d8454150b888daa109142125d34816092bc0b308847c1ba1a5368be412b284a1f508d8c4150880514108a8043e004b46c111183a8865230b84222f3d29a1089417450497413114a312da8858413090435e11d4b68be6c430d784a1f03e161084d784347d23280951186c6bc21144421249b08f813434a6f82e2f116d0464a528f82e8aa114a3e1601f64d528fa8427cc0fa87cc19584943e6de95d3b9905a8a0248e8401804ca5ada0162d0491854dc08d8594611525054611d81c268419465a917cb681343bf4a0084d012d32d2a4346518120321184210325146c28a0385ab2168bc0c2a82a0e9a12ee26926268bc8ea42285a154d23076db108a03914840042fd2ca4a0ad1a8584120bbd20e0aa1192d48be45ba4c464a01e9656d992b)
(br 122
(k 8 11 0x84213b061771876c8c2891859230b4d4313a4607c845123370423e2e10c8c372102a2cb082c8d34778e0e1440e5a13276c205c5732d25e3090c74a977c05a896ac2379916ac38e9a0395918d80e3b01d74956d0544a2d1d49a6e058c29ad2289842d076de90dc123d654868c75308ea4204a432ada68b4ce8070de0cb4072f24d2a06454dc84131741c0c8944c256110a4d17f983b6801f7065925952123c703)
(k 9 15 0xc21b038161142c6c68b79b4b20762059ae2f059b42535c1646a34e178da16495848d3409b6a46c2360b8545e0582aa205855340b0ad8918383210928425e0a8da5e008a2252103a684a2646078e15ec2656f07c0e123081c2cdb058616f06123450b1b0466e211281d8800968d81607463780e173a0ee74215881815230169d01919ba8c26bc40d3a43b61b8bc0a9b859a5268c2168a4605444069d21a7c76b1341b454b42c03a682c6501b6e78111b8386e086540c611b0bb107c21268482a1688534af0f97888220f978b2111b908b85e1ba680e2504842762eca09a462505c5e3ec2046861d8fb0858dcc8220a8445f824505ec236062c2462f046a216498dc5e3081c1b6b234d432ac460ec0e46210b0da4312b081c425e078eba28cd19d430442bd0c3e211105c5e034f325294686008442e1b85c11a29564a029b32ca07c021626a18439dd11bc3b0ba51ea0b0545a1705a8d38178f808442e128c201450bc7fa536646c6d002214305d1a740da44304842a545a512309370b8b10b05b4626d8a65b40409178b42a1b4b77c08d35b4009696484873208c02936d054bac20546e6d2309b1110024a0088c012d6d0153713416025a21a304a46054b25a03b94da46213705a2fa905a469a0362060130a2d371849412f48cf6d2ddf518254d2a85aa30b422172101d0c370085c95844305c842411118020092eb8233700a6802006fc44bc2fcbd45db66594110584a2f030110a83804b4992f6900ed20b08bd3be1144a43699905a2503b1231b2b)))
(br 107
(br 95
(k 7 11 0x1ac0d91b4a1c7c0304d236108c0c6291a38380326838dd083b29001072b08e1db45d438ac86c4431090e3ea128407abb71420e43d88da1f3b2310f7e210dac902dbf1161074309a61471861c691ba12b992643b3484206ba3480e074206c7d4203d5842076e2e81b3b01b4936076b0cb0703a123c7)
(k 9 16 0x30a29b9e8c74ca88a20e020d81f871446c10e79e71fca88af63a8df83aa8df53109e8f20ab0ea22b99012d214c20d8a444112102c523085169131dc386261035500b1b14b48165634962560ae8e1eb4a30565214c3d8b1de429135a4561346c4d0b879901251449637864ec0483d18521dc38c209071f00f8e1a66479c7512a40e960395a18266112c1e8411c965651897330e1354433420e0186c30934baa1c70701c96610497e25115110b580483d180e3e09a1c6112c241e854edca301dac11049828e22a8c1cac5180745b12b04a1f07f7e9401958a4093fb151c38360714b586f80762a2258395852076bd3ad0163fb10160e1b14b59d20d81e8da452896dbbe129b6c546561287c450f9d60329b6ef852149287e8a049ddb6c43081c2c13470ef20380e0f9b61c2c563f006560b02c067f62ba022a24b070dc4d1b09a221f075d0224d144627d145352c6c112583b4836a68d81236915341cac54a68241f36858da0b610da9a308240451535444d4b071d8960f824ec2fa461038626136a8bec3cc84d144242c4d308994d1585c384d511b1479602704a6792b09b96095102c511682d342bc9b32a24c89b4aa612960e19f828e1b25861c101c6e1c073086d0709df2d4cb6ba303a15523))
(br 103
(k 7 11 0x2c61402d88056d4d0daa2963c92c5c25e3a750c8c4c85d7c00e38033210ea3329a3e5a13c5117194b25a197d459514b9917f1c290962d45c714427a2a580a21d1544b487268cb7e7d25996b02e4b370df1c14a587a96a59b82e0bf52e4e64f4c703f5951194b20a268ac1e64438fc3b6599250115a96043ad4bc7294a5acd2870694bc7139d21)
(k 9 15 0xd6690142f5b8e00c2c56019f816072196e5f03c75d002764b0f20a4bb713d0e79258b9943d21a4c020393f4ac010ec140b4b0141d8581d2edc439d80e962e3f3231d741f9903d0a64c0243620090e64ac6f0ec9732258ef1c9d63a6496be0098e9a65a598e990c9d8f91cd90e1b13415e08b4241c30c198a2d317041c0a0601d2cb70b9d80c7c1f0862c86c7c16dc3250c8e0e03a6ca636461710c12871a46c1f08c241d2c01c3687b7ab00e12b27609ac9234304b4d23091a46c23872b990d210b6a58770e529b4056901c0a689a423bad29b714753690f98c20723039d04305b7021dab08391842691b67401486aedc692c8b9d80e3784686d21e9bc93439d4b0ec47050390a2d2190982830388e070501486dc611cd8a0e46078f4251897326382e43992f04b34e389ce8790351b1cca559aeb132d69e5143f046be69c71309e7621958ca1fa1f24268ff6d44538fd3d0e1647320204c8c99148f86218a79840c210878f5a0163e52d610f1da50f3a2ea6456309322392ca42c292647c29613b232f056063493c5613c5617966b291dc5658a79f82b05d19627ec70ad8e0af5c162f2913c567fa75a0b53a1621e8d3ac71f791342f13c2ca41369c2e1c05c380591d3a79fcc80cd84f308183fde06d0e46438f89e0609646264386c7e65ac4b0f8da1f8711c1361046da8701f6756921039d1270e3f13b0e30e3ac8761db08d80a21032fa125))))
(br 128
(br 80
(k 8 13 0x48536414c85a21964c418887ac215903815f10403050520b53006074b0f88c1418818469943410269617001fa9d4143bf2305215b16c06150065a020140c330585e748605ac0100c849d0084c9d04d6402424a004944129918a80643098860a4102642e60190c015340c4b11a1a0802df82d2e86028190b58413e82d0d4c03014421094e828a8615e4286273ab6d20b54c9d13a9646820546c1ac1c23970b1ac6b29cbb4a198a210432111b5828181610818f410baa4c054bb4a1cead8b6144140c65818a8ab49964776da181926339d2181a1)
(k 9 14 0x9b06c542f290945e1308c5e2a06119a4250c48c0d7419a74944e828a69d2331a104ea592cd83e010983b2592cd8462a4eab56c12cd8462a21adccb480590c966c23036430080c94b45469106861f0b03bef250f81adae89d0a918033307c31039d2510c43690ba861f0b0ba7a1352d540c1f1e862873ab743be0432531022ea34896178140d750dac8412904c410d2c45ae840380414994108682990868214d0e65a412fbd0c3e0182835f7a18860682bab62d89623154869d1141a1df7d0b53a004b446060180e032d04d033723af00b239d4516c060596c9bb6114c3ae4d106012d1185d3a18460512f9ae9c6b5b43230b0da33111b404131e9846c00d382d0cb412c780125190c40201c020bf36d17c94865a168940d85a18ecda4606ba00c642c584b113110a851152bc6e4383032d061b12d1b68616038c2076d030b6036d00cce748e841286bb11d8d9181d90dac8c2cdb04e86748308221b58da6b5d5098828b223c4a63765d0cc430aed841ab5d6b04a634242218840c6edb5dcdf0541b71a1b5ae9be418140ed6188c207836d13a626b21a123039581))
(k 8 15 0x10e0a02a0803439290842084cc0c216b042066f21b4a1c4c02c8c0ad687042664307c025205805109981b5a1c966cd36f81085a319b4b4304f584304818a64c4d8182c52090828a1343230074b5320826172110c12df2141210c537e8521930242120a19182b58450180621133314c8205108962588d0514af13436904c2287cf4a49b07b363e16569e416292b5b4261d6c0916c7c42015bc8620884cc0c199bc7c120660a578bada1802a54850c2606d216c4c165294ada130f0200c8c2bd52061bc86063e03a1c24143b024170e4a8860a06430202c7c123aa4d869724ccc0507f15a50c2f8138a8e0488c1f690503093a5091e80c2bc847ce3090b875ba1)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch271 : ClosedState 0 238 (0x10000142004000000000010000000000000000, 0x104b1118410010410400000000000000000) :=
(br 98
(k 9 14 0x45ec1fbd96825477781862168887a3ee20f8068201828098f845c41f053d104363c1f03b141f5510c1892818983e0707d54089f84a0626f6096d6861552c0d04458f50c892250c7c4b082d6da22cbad63d430f45d431f03055b0ec0e14837140d1480c96aa0940c4c430184329018ca081f0aa4a1f1303334418b297b0a704d51110709aa253321346c4d035d55006260ecf60319073d0ec2eb68940c13547340fd92d1425ccd18386b88a81f1b07d0c0d918967b538a9c671d38f94829150b44d3d96ca47d54368c87e3e7a028b14725944a41e8960ee22a1b36095844d2fd6cf68216c4d050944ce2a223f2c5125610951e15e9a0b7e820626db6c23d876a23db09485a2623ebc5b2eb6851612503005a8e486c6401eb93416d6098a2c262864603452031914630861e34143317b144060d0669e83b6894031475d0c64018ec26a1b08254d0186c4d44c5c45429d0c41297b1442635a3c1cb421b08514313054864d4789a430da1fb155110c2d377b07711181)
(br 90
(br 122
(k 8 12 0x5821ad8f85520c5b3466233a0b56c4a060d90c0e131042a0b46c4584330b0541325204665503ad8186209888115520c581320ba9873475218234b1207ebd4a04c8c1311eb094b606673a3f90442a13086461522c09968d88b082c09d28ea648f587341121c48a513339d01c0ab092843472a8660eb6076a13a315b0327445a9674947c3150316b1668194a0fe6ce8a9d87a098f624388a83813230f8550996888262a8f5c4546c5b04c542d8f87a1315d719823120987c099bfc0f54d6c41313b151541edb8988f9ce9163d4e85b0212998aa0950ab6288a9d85a27544544a2609b0a155b07f3036d)
(br 102
(k 8 15 0xf5460b8225a033013d1bc44b4dd475e0445d144a134a49d274a62c03058eb3b9a02c4a8a189f5be9d0c17004b4010ad18111713602a32daf004942d0442a360c20717168899aa7104cc56741129d92110129451344d29115264108d87340330861cd9d184959d298b13a465b0545a4d3e82d142d0db095e4167822417d6fa7431fc8148a804c420ce8025222045268594809b82b460a804944d22a744d2909a614e94c585120948eb3a1886d873405ad99e4d3e82d14519886d869d0ed405918541493a622a8a16206461514ab12901253b274863784c112d8390e9ca9669482503013032198d393a156145a06677604c0e220080232113d05451130542222809480c86621690d46255bf36d)
(k 9 14 0x1e5b51266a749d36c5a197c2d22d0c7c191f8011903064191b14796191f9d250b42d06282072744ed4298f53b9a098fe2db50c4e8986206018a604ed4db3a8647460189d8311250ea261102c45b580b462e7a05cda7a5216894131dc28186d050b53a26863eb6218291682d0c7c8b0c50c434580a088622ca47c1f0f216523f01259b13b060ce744c134a78d4e8604c0c459da30066601044b73a4a12b3a264e9d8f8060728c3e36a1a98c22901d0d461f3d036070996826250f819992a184ea8620984949538cce8ed41f3b0263e1e8c227ae333cc13018ec7e55b677341b1483b3141813538ecc4239e959d29c311314d06a7184d23ace89da89d9505b4e7eda8631504b61046d2c011941928a64700c2a84e54f130d2ce9d83629019064b335e72b3a696d1f8b02922db54cb11f9e830b6ebcee686143519b4252747e94a322c02da9a369fd389a26d38862a9284d3b1f8b0941dce8fd296e8b09bd2aa016d697915)))
(br 122
(k 8 14 0x9d034074e80c070df114c669d134701c6483a9807039d0794dc90186b88a8861510d2c0d4ed18be0d4ebea09180604c543e2744cc2065a06626069d0691851031553a26417d01f3b11c52b4b081ce835c4942182c3d21cea98868210c2c0619cec187a78a187c05a750d05f41893420862a6ba41c5a1b48af20d750c2c1f055158b3d1167544e299262873a1e98a620700b4bc5128252d31038ee0c4d1eaa81a3ad80b4ead8545896df4441890dc40b069f4610d80d289e4541dc5340b36d86c40b4ead91803ada8ce2e712968fa1defa76b620d84b4c4034a2c21303968a812b68981ac21b724b61b07230381)
(br 154
(k 8 11 0xf8861f7109a4b116b25503472508e01998471989ce912018f809280171118f12c218293a464a04c873a01719b0412a84c0d1c01710068e00845c4b44ea08062747cec1b018773a268e10d4c0ee95e675c48c54794c8cc4310d07bc132fd0e74130f831134310ca24ec48284d274c40c77ae862a618c5a750d05f42504a629612ce831130c49a2684a6226362a148f81320caa6b9544cc4943e0601620beb5ae80b12df5754c0500afaba6b89c588b7d9d43475b)
(k 9 14 0x22a24b27447e6b881981a3a3c944ca30764b6f008280090ca52c1fa33892cd81d836014b4104cdd00c66268e2a4647a6c144580c14431168606820173aa621a08060a12d04e34e82d68a605791045333460983b291504e240aa682a7b4600d345214d69364d05eda64034e8a62d0c0b0ec7a439d0678a4d03148fa3ad80215015e40096962460601d183103004060a0220f625b0c402065a07fd92b12d8b73a02c665a06208dca48ebca702e1516d88683b232dce801051e4153b5896c8ca5144ead80c118196ca40300a065b298b061008168246050327416b7b60624d051bc8de400968c20102d048c0a061484e91a0a2add3a1c0b5815059182a11009681636169341185ada180b2302cb40adfb68410b430301a188822a062183113034d969288f4d928c21281834548c03068288608d0686218f85816029f86243250178a4d1298a4d6b1f035b470188621f754703251040b1e082861f0b07c1f050239892c0ad6868206b600fb2d968885a021b0c49a05ada18256128836820b6da2521886d7e6463a8aa5a1eb69924a13ecd61e8c7cd0c040e05f447888943680c030d2510c1a462a0191e0b2d03422fa018060d0860e22fa0a84a060c2629a034305403431b23cf81715d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch278 : ClosedState 0 238 (0x10000042005000000000010000000000000000, 0x105b1118410010410400000000000000000) :=
(br 92
(br 139
(br 80
(k 6 11 0x3353807eaa8cd02d240a9440838a80200d2a69581582f8cdaa5551ea061c5f0548205551e8821304c14cc00fd7298a88a81604d48328855a52ba1)
(br 96
(k 7 11 0x532816021a812a232004ca19a1c9e353d370da7e28e785b0147f3da50e289e4869e20814a26ae6960f83e5bcf1b61c6f12c12ea9e0da3212260b7bce67902c553f19f38ea4308c2c05760c218b4040a058aa013f27d97e0b015cae60299b4a1c008fdd405434f014053d144bf05733531)
(k 9 17 0x24511bc5d3f4f3113c0e410c420828b60e969a0640b5251096be17d2cd50449d3882055d4f3f04c0f42378240b656960e18856969e414d1945f1aa885f5d1aa094e26825753cfc0483d0aa80a37a79040280a624b4f4d50c5b98048c86af52d87d2c1c2da581232821ca3505310d4d21880a3fce961d4c41285062090535194f3306216b2816a46486c8c050ec54c4851951046e21907810b4962880b43830b40382c7d2c1f8da168632beba02c6c6202c6c8c190642ac58aa4d5d5f4b1f2b1743202f24621b234f0107d0619001550399a58aa2ab687a010dc82129a048c4413d02aa20781086324111906312d010b01925acaf8368c882014b5f0545b024fb0024119004c447ce66ba22c3f05aa8aa613300b311581512a48151050ef2f8f4dcb61d4124d5f734b41350734b1040a6a9a2680aba86269f8ba135544b410c48f9ccd3c1342d542d87d0e2c5f934c41702328c23e1052c629a66d24084d2304aa8a24f0ea094f5501b2ab9a04b5860c40a896c34aa9925b333243702460f43d204b3c072b438a2051440ee26a0fd34de9e03d085b0fa58461f2856c30968dc1942620d8d49e2084c245493d94ac16b0d0b9c586f194b62c03a58b53451151345115058261c4101c820a0262c2a08dcd3544d403262de3795c58122618a6a78b62885b064742aa01c4c152b014d441968512d07a11943a824644c2d91d0a79984607d543f4d2d12c1b234f01a5)))
(br 114
(k 8 14 0x7329a18043d0c8489a2b2a8cc3315808024304e4896535b2310c6625886ba563e1885c55198f56c3314de4ea3946a0a628626b24622e94eaa331316c2daea9d4ca7334323164622ea852c794d0f4ba761210c145d070769a4314e5d431741c4d049ddba989a2b075054b15e182582a6d39e81a82a6846b62b331f05602c76ba963e0584c03c2a680b5d4323013f1342e1a8f4a6b60a69a36e2cec18aa95b784d2d8ad4d0c8c5302cec074191e0a2690d4cac7c1342c8c046c22873450d63d347c8212d1ede458486f2b0991e4b20a6c280fa5999a81f4b00a19188b332a4fc45841851a99c780747b9a5a6803fc7f6e963c8d4c45c4b09a963133435b65)
(br 119
(k 8 12 0x4081947f2462fd0ff8ba2090e461ff5906a8765311940e1a5962c1f5302c262c84cfc5907550ba0e873d0aab21657542099661c33070ff80a438d594c7ad2c13104132da10965a4083fe3d36ae847420f4dcd41c0f9684b31518265502a04b5a43700a3e9639a04c4d5940394c6503c0e98620ff1642d652a9ca35732980a61038b2075181a5874d0d20b1f0a629e487d74b72087a23427e0d446aa816504423c93bca60162aa302623d873b)
(k 9 15 0x10c8c43046a69a2a0c8864602204d440a68d45ba11b023424095c381a8aaa8861553083538f85574041aa845702011b07a53408ac3858164090240a8a68ec8b5b0ed523787c8615c32b1b12c560b82f168616c9bd22183fccc431d8ae0595a4c45082d4c7a408f61c1134b28265507c2a43534386cca0ec56366569a901605c386219e47029a362a39a04445340a18de1717c6ae6caa2088162a118441187d4d34110f9d8d8de4323c8622cac221844431507a348fb682d2c14ca181c90d9187a81114d07c7a813b015328db6846110ad2958382e0b25865310546c0a98858ca09aaa2a36610c4460d8a85d29580b88011b1921b2343003921b1106799b48626aca1fc3d381b088387103b9a05940a01c6201fe266f1b2306c7d4c8100859430f88d4c02b9863026a8779001c90aa1ab2b9887615318604023646438e23622a29a03e01435d0140513355087a0e0f4d59418899961c53038ba02162199465029887da52c189f8a325f783866259aa1c314383fc4d5f65054caa24386c866518862e706b61540e8aa1054de1f218551cd029adaca088da8665070ca074b0580e981b050a87c550db7984204aa9a2a0e0581c36021b62c0236984f5698104d6d8b08e041f6154029a7ecb4a20c0a2a808d8d2ca0f83ecbea0389aca15595a52c1b039068106c5f1f4d010bc32b2d))))
(br 102
(k 9 14 0x32918126508c123303372d0a25fa147c0c64610ac126165033052a4c25bee16c8c0a016a4c25ada06624787c164300c1f21886075203ea6120e0a0de0b1b039d96c0050c2a2ff02d427635314053112805b40c641b2ca793106c09368388a68c2010241c0f3615311a104c3d882a0580861008fe41982f2c0a6a014d5b4c4010060c640c0999407960c44ac306b65ad63583603329583d308a8514d0987055031501c2684653c8e5368d29aca56158170e5f1b5ac6109d0819884d0321ca2120ca566b6921c241ad48cc0cc414189d80a01004b4ac058f81d4c42cd45544072880400a1df8d235330a207150b0c6840c64690cc16a102d42f31ad42d262060d6d2832d651d4860b018fadd181f901606da0160e030fc806db9e036652da56900c2a0d90c046d01ccb4a5a3683665a5cf2b144a5150574a038a207790ecb107154d0914af20f86c542c018596258b6801d8a88a536f483a68486db1054070932803d8a6b0d29596c381b01c2461038181503192d024860994a3633d44db79074d00907a52b0a392311b61f91b368191d0812151440e32194940d946068509a060be75115310c242b9d44c40590d440b03191f3571)
(br 122
(k 7 12 0x6c540cc4cc40c550988968360581c362a0b4543f4b18a1875311290c1e9d81c5412c19680e21c1a581ad806018b2256101c2554070f24a3625a180e123145461250373324b6168d89e093f532300901aa8cc0384a991805c38a80e86288aa3d42838663d1847aab0606b74601c06c21458a0e12308c90daa83b98f2a62571)
(br 107
(k 9 14 0x82130306911132d0134d610aa1b1fae8553f039585831168db488212aa86407208863d19c50fc4c0d6c090d80c7e198aa36628de0b551981b480e012321f07024ef140978a120e02715ca06aa56461040c00c1968360314c2a8241f14ac01c3e12a70e463140c5301fad6d20380e06563080c170eb74606d4443a881dcc073d03f0ea6158080d95809281b0590da4288b151031446c0eaa1d81d4cac2b1742c51039f836268fc1dcc3cd880e039f8fa9c391b88b6098d87622ccdb4198996818860091f4b0d8554b03e716c360cd540b2d036b6d04c3113486a6010b0e73155096826606118550331093f5d08cb6154025a361884103a5b982eb6a5b581b4826aab684794c8c13058ecc6944794c8c2eaa98b6848530b01f53230ecc424fe1c1fe06c0e0c47a7e07c50f61c2c1451c334b230c88b2a80e413d39a58a2330e1201c5155470ec5b41066aa0e961044a8e3216d2c2d999184a32260da0ff4b0c83d07ed1c38183f3100c135440d840ee63d7135)
(br 97
(k 9 14 0x27b2832bdedd2c0c07c1cca9e328ca96065604edc4a0ba976e25bca79f8071f01caa118e955588fd2d740c2c0f426969e1b0636a250abee26d28564f2e9fa581ba822d94cda46b01da41fa58a646ba16032d6823084b6b41e9030f25d1fa5a7a1803553287e26348acbbde00796260fc1665219883f433292c1b596806348ac036b43006d6ca19862a5a0c0dac3d87cd02c0610cc512d040a062fb6b0cc3599b2b4a1c65163520603994a7a6560fd02c30d39b43141eda18170e155cca63d2b79a30860708fb20f4fc879626258c4134732dad94b403a588c071f0b0f3311cc5d47b73f0fc8c0b1344b3d3f1f004c3f6d60a620280a82074b430561e954fcdb334b654f0734d12a5843268cc5d3f733110c162588ccc4d058fcdb335f04a2d310948c650c49a8296aa1884b4ab103296253f134704c0b551040a7a08c0a266746328db09a3155470c57d2d04059880b071340e0b414bcb04131430624d5f4b056b033505a36d2c4b751a4cb41b59681804cda976ed21176e969e22da4b594cc0b61c7c20b59740c2c253149a3e0cda49e6b3122cba328b76b5d0d6098ccc5962da5b50c43b290e09995adb42ea187c2c21a58b4f219820a5a690cf3316b5d030e6967521818818963ed6435d12ca6f29e7e0ff)
(k 8 13 0x37a9b888b0f994088fa98f5c4142d51918654b0b4c467b4a1c9e7921cb48c1fe1988c073283f4f051f351c41fc39680601918312581d192806690b4061b41d2d7c259e4fe1c9e0a0c89e4602bc80fb58c4b402989280a32c640a5a253f01ccb19090313c01d89184a05314b3502d33030ca3493c6a06660d46dbc0f9680632134a0142d3ca98c53562048c52c2d12c4a6a0c8481b68f2588ba96796d064241910c5d353ca5a781682574642d05005553125033f07f8712d1280e4f51828e23cac4b408e94cade3308c667e9e6a0486b051947e96621a8a6012d0cc7e9e460ff8f13))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch289 : ClosedState 0 238 (0x10000042004000000000010000000000000000, 0x105b1119410010410400000000000000000) :=
(br 96
(br 115
(br 97
(k 8 12 0x13a2a27cc81761055327a162789e6932627140aa385ded0c0502a1e8581536e600a134a1990db5ad2c9d054cc1e5a695cc4183e40b0142695ad1c0c0b88e4bb71acb5344f01226a780d2edc4b2d3305502a5a6816b5a592cc8054d1140ef635914950d9429a5821b98182605098b19936830585a4da58960a063284c4d1d8284b5835848284326ed5cd2d3cfc550ec549d408582d6114c25b41e968263b0ee2c1dc59e849f853090a6138a1952c09534d9987)
(br 117
(k 8 12 0x662a2392c2c1914e66058094f3a96860c4542d610622d5d0b496d29a04cc4c2264354f4b0b5d731150ba3523155a4b534cc4cb493c2a1ed845500a696b792a4f4e9ec18e79ae6f33a71849e04ccd02d29a86361e896458865aba1ac4c3d71356d06b53ae8085886230c89453c588666058ec8602969e7e1e8644a005352c0f654644a134fcaa78934cd2cd46f128029a2a86e66c20091c0b1f9b9e89613028ba4d3f0598968372d152de157172c9a9626a047e155a4ccc4543d44881a745b09161fae69ccc8b225ec5dd3a24d4d2da01f67e331e816a9010da6219815d4303)
(br 107
(k 8 11 0x5b877162d0768a120b1a87b530873a21b495e430b174aab1094b0fc953db093a4ebda181fa39d92c248c1c3b32d069679106132d09a7616ba1d8434b41876608998b6bd8e640859a8867b063334e188a2289889a68eda46c36a586d4b09308163307184766e0810b02c6f14ec250d89876553d8666a27466d35a4595466ba4a8d60544c40c1a853a53b5500c553b03b685d26aa8d49d0c6042e84aa9d858b51a988531b8d545344d01d84136202d5471074b02c3161049dcc88a070ec0e120b3f87)
(k 9 17 0x7e4a170deda03cc81ab6d4b24fd0c05d441ac5802d2365a2504a9e19e36876d2d054d0127e1fae8121b1f9a84a9e0b94a130f62128331b0d4da865af6014367509a0a7e5a268f6ea289a8ea02c5804fc941d72c64240c02a6816093b02c86218086219b28ca3106c1706025a19ee6188096862120a060d99439db9f8b7459fa180a1b13594b4830386202161d81c29b9b284805e28140b83015066533e710cca83ef0e5cf05730b47e02ba85a164301034b10c0b831cf0b96a981b4b4142d04bca9b2a6812761d82ab8a982d73054d13a8622848382d4d1350c0500e0573710143982a6c58a6ab322a814cd952c37194b40741866ca961bc86139d0199b6dd0d2dcc140da40500a066e1d85a650d92d73050331003ec9a660609650cc7281b982a59a83d3f10646534314c092182a680b3700a1262533b02c120c424140c530d4334314cec1421828b54d0b0120c3110dcc140b3a90c040c22b78a6051d405341982a18d8433302c12435d024868a0e0386c9921934dc1b10cdc05062dc4d69991749a860953654b4f10c2e3280e19b2a78873a10e0c19013286d014d034b06e31010554d1b5314c4c329982c1b4319e13036d832d7bb9024430942c1200a12ca0c42c6f3c0b04b5ae8430dcc86d430626b05992e54a128a76b32369a059b4eda465086a23228876161281276ca626a062309348cec2c0d44c1aa69d828760d4c405534d23098710c199a84816368daba3543190626a0ccd654051d486d2134265d31356d250381))))
(br 101
(k 9 14 0x16c4d9685aba353107732189aa789a0cc648f6f311b0333f9b0fc269b5b0de960fd2e6d0241a648309c4936133f5b314303f30a1ad8956121c08779a81ff439b13686b6963a8b45135014052d014d4fc199a8163c8b1ad1c96b61dfe2961552c4c0a3593ca4594e80a66873610e54f30537e3309b4b686622db6672a014829a133cd75b4d604c40c13e648b6b0134b69278d43503333113c511d9886843034d4293784cec1a998a40cc60443148036b4096809a050c4f04d02d2663635a39881313d54c416818336d4cb487e434ca7f793221a653c5234b680c16c5e5852b71680e0dad2d6d947514994290d996641680d74155b40c031b69810ec990b0b40c61290fd0e6c4f1620361218980601b4c08c8f60317432faac53e3c3280cb4655d810d010021630948c2060ef2c6c208189b036f0d4fd0c14a588b9b4081816208ec6c810cc4d5540cd9028206ba2aa04761d8d8262aa0504332aa066c0da40300d0426052a302e26a621f826291fa381881898063f3b4b106b13b0626643131b5b0ec7d13008d4017b002f6521d962c213030d15)
(br 143
(br 97
(k 8 13 0x132049f8c2091fda996170c415b44d84d6a7e1fb6df8095325806890261235819fe286b234d081cf35ed9b6465c9b403369f87fb71662ba1685c2a1887eb983b502e7eda02f3b062e76d964731ad7b08c6504a982e2904dee0c5c8d9720a620d9953614c194c4ddadfa5a7844c5988d65304c31658b2fc2e09c5ce8fec6b299488b3122f8c18c5b299802989ec26d2c0a620bbdf186226c5b2998a6e48b4d8ca9a328265782fbeb658b04e6cc6640bc58967d0b97266148c60406ebc7deb318b656d69)
(k 9 17 0x6c0a4103408b92d2042d9b030b4829b7b010047b00c180580cfa36d24e8f4c51b7b0cc7a6a820d93a00d6803331b419b4b10201419683f0b5306c4d9046da46aa206da46a41969061e86d042d2c1e9c5020ccd69d6f35cde36973612e6c7d1b40a0818a812ad0d800968252c3d03f2ca582b98040c0140c24f500a063696d20f4e6966a13a82960980bddc8691740c06040e75a578d8199a744b204d2061692dec066c640646d654b051ec00a59ec4c4b1640c25964a69a72a64db169d33ccda40192f953c4b00e2c4b019983f4b019e9a82dc8823497e6a0a024d435415120c02348d5042e8d4cc140e046b4084ca236816ba09a269d04dc66636d24f4b134a72584ccc01293144b0ccda034e133f7b1b47a9d2ec04611ecd35e6612d6bc6bf0593fa715e978a66822d0b2962d050ba6936df8da5b020736208d6819b06c6e4d13a811b691aa888a198598a331b0ce6c020484d99b4a746c4d2c3d4e8160200cd83507c9b4134ddc8d87a3300803728b3f7b204334e82c8b1b40a08c23313461b5e3116ba7f36062a623d8cb5a3d9344fad1b01b531980534310d86219010312c66c90ca966201cca134b0a633654d20c62a5a0818db481700d38a6014d0040c009886d2d3c18899adc8071c426376a06ccc334ee2a0871070a2669dad0e2a39209988a7412744c6f5c9d018145a4cc4c6dbc29e486653313f150626a0d9bcb203632313551a70513135ae852992c820cc8db2b483602944c4d5344ab48d45d1ae483336b49746a6212a66d2351b038123))
(br 150
(k 8 12 0x1a868cc0d279f8350d296501af2589693a0d29090d4097901a8283595bc4f1704d68123a89e0335014b4c40d8fe2c2d1a999189a0626a9aca030d8f130ea2d331941332a785a067e1ac0cca52368b434b68cd94029b4d661896058b4f79169f8551e8968a9e13555a4a4256c2684c0a5a189a49e19a74b60b4ccaa5b4d1881a58068d45a9a7e0d53435134a52c0c4b69aaa26899681992290d592061b6f239b)
(br 157
(br 73
(k 8 13 0xaa522d691b204c4992647a2e00bb93d18ba9621ea58b57105a6ccc384675379627b269042c963623c14820b918de1b4b09736b927f8b11ed042c2ec221d036221e3c1617a73d08734a0a6d72966252020023ddd408aa0ecc405a428c09a9483320c82de40a6804c405ae8d4f46c1482d84268d8812aa69d804c45cac4a44b99162527e7b0e2a03646119dc78624c8d84d1e94a0a58837b04636314d2d65)
(br 91
(k 8 16 0xa584ca2684814c7b287613920a8041500a6852438a455844f1a84d8809328280536008d50e1a8ed9604608cb026b721323f3b87153121c2a9f848522d11c25956c3493e3c8f189a8522c49b1e16020d63d942923d345caa866829b31151b1029a3b258090298f05654d04729653bc90548710e7652c2028e20e13620a8ca9b0822a093b23c16ac0504ccb729b4b3102d3f1304addf84b29024ca2935132353314a79330e06a64350913d3206a04d5940123c2e1b0e2585d2a409a82e9e135961ca45f60260c0da2d4435278c26587798f19435094b10e4f1aa8815874b3d98f391e328252c288ecb628dca6cc4e39e4f12dec408d82c36b284bc90e204669a378ccc46c542692c095b65154de650ca964d011b9908275a5ba55502012969ad)
(k 9 14 0x328691a8a534031e43847ccb4b28353f00996fd2c293285219b2a76e40eda46a5302120cc5296810d225c3cc834dfa584b0b9b409480896328a41429810941194f604c0b729b4b2d0ec967b1a84b00bd8aa810ec05a438c0904d4a435104f4264c9b40445b08a641478aa9a520f4a4fcee1c9b0d4f7c6008556d7b3306af63bb939c81209a826b9871326f26aa89a669d408767b0169ad1b1505a7a0b4fcc4198a52c832d6506c551ec390e268f46dec0f6647f0e09a0c8236621acecc2554e90e7a522a015749e11c9676521031e09988289914b4a5b284ad85a11e9a7b6f3102e0a4da98de0b310a4b1878f010b462bf014ca3f5d065318135090b44c9ea98310920dec6a7e4a8044714c6202f6352920c3f30d88613b098f6026214803323f3d87150d)))
(br 73
(k 9 16 0x414b650469a0288d945d01d3c6d06c3d88234f3b194624393c5c439887a3165414b0106c6a0ba7a5a06d048321c872909fe6a827a96029884ebc8d46c8c0c8f2080da6b493c522a9a9183eb493d2c5c4d00c334d00c1b198e6aa9ad28721d06189cd35edb43106ccc7a6a5aca01b6d4b2d0ca0b2d07a8205750312c1e9685de61c06c2c8c2e9e1d41b294b0cc369e9f8364b4d2d02d3d4b177b01b903d6d149686f8f02d1e8241815725a621d88f291b4b40d94691a86a36148ed941a9bc5a6236d886a2d1b032300c5200db42d99046162d6b5d09a521dd2a64036d691320d94d8852058b5b40e1c0604b10f61ff589485169154a45a36b08d8b9028696d812d0d51e310ad35334e86b03621bca46f134ccb46c8c06cd7bcd65c8a4c52c0c279bc589185bc80b279f86e644f0820696349edbc18bd8b1234f0b291e5328106c0b031fae84d1b690fc965c98bd9680cd8523089662161483f4cd892e1cf420988d6810ab02529a209e8520b011b15ab9409888751611ad0e5cc0a09023585302d2359b0307a6a0c4ec0b154eda4710de77026a52133624d291f81a16186c47a068a47e5c85989dc3833690ec814d09a770e0f502626a52209a46a268c5729d009d858dd789a3b0a2e26a154ec3d35292c4766f0089d3b2a84b1daab78960262198ef3598aa85a029a0ed7471353d1b22cf2034fc4d188f55574106055436d2288e22098c09a81836499d8aa060186d340300d5562c22586c0d8ffcc24d3b051b9550331876d15)
(br 164
(br 59
(k 8 13 0x1bc141eada5bc854230a80a9e868083bc90761a7a12134b42a18808b6790a849f8e90b0487a188085413e6025e45a153f030120a2580a065a04a645a4602604359574098480120424eca4409185a4094854c43101414a5aaa68256c0c4b00a9b920281276148b40c014e3331eb94b3165690241a0caf31e196b49bb14b230b94b130a876521d91e054b65014e6155c9963782416040cc4d413476620d650993111a5831732d0b83266868489803090ca01019698806090fa62cad37208c173b6502c0c1d86a060a18ac48f65230ec061a13021540f62162a6121a274ec65aa81988a831991680c3f134bb31554e8a91e5339826ef29826e6aa29c0916139d095b87)
(k 9 14 0x12c023c81a230525848462a808d80979025d40c06cc9329608c310de7096520c11e0804c42e106e40094cda5814ca8693a04d366606294b1b666290e7330cc4d2d727d1b31157b052098140c0306b282a9b156e426037ce0666964604d3606149b606462c44c520981848c82a08c4c4d0f4ec8213151b014e602dc85509f38a8db050ac08181a08c1a271e00ccf4b0482dc83b0184c0b2989a813058a8f665230231704898fa2a1a4ea056c3520902351501617012e42612320560c628f25ad8013284e3c2a1a4fb1160d652c404068b8b1190684898832305c644a803c9099a8498c084b589191e0315402360489988af3c384b03008135552c0c2ab6018131b6f00f2c16c0c09b782901b99721551551b4b026de018f4d23002520aa966f13026de378ec734d55151bc046c750554bb929154e68115033109aaa054c4ec55131481c1904c73154098896b606123782532410a4b528dc8031e09a3dbc8f09230145ba2c4c01db998aa5296170a42ab9a58960531095b6569))
(k 8 14 0x21a829323f14904389a9a47e2aa3c170e2a760e33245a0c783505b90066d2c291aa0426824d414054dad4b9409a968184d9fa7a743507a31353f1482c0c25cca6c76025c848c8650920466872788ed23c812964da040cd43b2587feb402aaa81093b0240f24150a44da04d40d3414c0b0902136227455024dd586a060298b729b4b312326446150241352c4c129e7e0245a96062e42c093f1a42a3d04ccc3ad82d150489b23054159b3527948152902a761e826c6661c00c78c594290588f8109030d))))))))
(br 92
(br 103
(br 84
(k 9 15 0x24863b1ec1222c389843730a4127a0a057022e1e96b289622c38d20986e1c69114db0e770617e876d8f05c5af607c3716228a4f52d97bc292c9bc3e2661c4c9d087734d1d9eedc16bda2887731e9582881431021f1e9b968861f15502da2e1b63cf64c8310d87e2caada294bef65a903f13450fc2e861963c2ebe3497c6a2f82d21b2e7bd83f431ed944317cf6cb9210dec6a62439ec6a5f1b738b06d130acc8121750e26da7e368b46d17651a4ad05d7db46d5443af8520ba1bdce8761b48a763689c38438ac8c546c8702a21ec7a10dee059405dec7340a68ec6c1a46b334e7b65af2bcda204ecda7d991b6761d842ea681264b69f84d439d6d2da35990996526b6958ba25cc9e8871aa683b1f34a1c6b32430c28a43132ca2685555b4ae0434a1ce8393a2906e1f2d1b455ec2881b2dcf6d2b1335e38c560ad3cca289a8f1680e1b156d8701)
(k 9 14 0x478a4ba054a4ac2b144561c65438668615a1c7a0122c7a1361c063ca48f10da45f879d0a49d1ec381f8f07090e64380d38697297dcc029a0c704877308fcf6d012b2d0504320e870c6c1ed0c386e0d8f833e94303e3643156901a8daf82742a21f83eca2187c141b013101c2ab6b28c43e368da0e053d01f65438fdb404dcb4951f86102a18be1fc3197be2c4d1f9e8451507e635e0a9347f0e025220c4c831b01cccde07c543b4b290831734c5906057520ca46d07430a20bc1bad0cebd8f66f0faf6861847aeb421a46d1e804014d8722c7a6b1e10e6f218dc5a7426b690c432690f6e8a7a9652142b70a2d8299d1e9dc788b21c0eaa9dad10d6c072aa1cf52c25041537856ca0daf60e038085636bd829e8f621cec25f4288ad0c3b090540107f0e54a14290c19a290c3e2a0d9d40743179d7b830130e290d87c872fa84a11b511d542438481b1e9a8db0e52764384536c39495c789a30c1fad2164161c6a10ebc6a1b02612308b8eb4228564269b0ea209a0d8a94b48526a7a9f48a6d871d43742762a586d205db43e30a1b283b32b0fd4a422949b61cac2d0b90c331589a173ea182a171f037e6e1b0d08d9062b0b22e4eba8b6861c1f378b42a02a76a2054d297b3181))
(br 97
(k 9 15 0x4f02686a6137420600f142686f662062869e21a9886824628904540f90c1c0f90edc1f030cc2595360193a8614886db10c6d43de0f8527a14a1cea7c18a11f1e9428610c3f521b43eca43c3290293d0f4851edb8380e8f39b28f8071f329caf24e82e6d0d3c6502c7665c303e764307d953c254c02e1cf436914a594a11480b50a99d405a9cda7a19462bcdabee621e8cf414afa8d94860601994866d9cd3ad24f30ccaa3870cca6058a406e6018a76d7c0b214867f421282960c486048cb1e4d86c01b2b983d43db4b5f4f07c1f00c568c32a2a8c13c4ccae68662f628c541e84d5f73a3090064384f785206dcca33d1359486061480c29db095f4b413504351b29887c25898244ca5b289d3ac1a1a78b93a4f055039052c19135553b0ada4ed181822b9c28a32901a585d948309b1adfa78353f291040d2c17728e66a1a92e14bf53314310c61a5853c3432912c7a3da1ce89a0a429734e9ea5854a984d1adb80dcd3a96869e3e2590f462908a9e6210d041890c3e069e66619049e6186a824fdb3d0766521e193d4c20b4a1c294f9d0905)
(br 107
(br 115
(k 7 11 0x7626e040cdc4d81dc409534b2743b0120e96a60dc975261086960ee226836761b81c0b48961485296a60166129019bc0959360705226dc40c6463026a30cc403a989d3b199520ca6348a4073602c06da0e960070a3231357b)
(k 9 15 0x2b2bc26f68a4351086567b9b009453b0d80c0343186a6228a68143516914c0d93a768aa30f2a28dec7d13ae2f51ce8ded447107eda4301746aa337b9b4b09b05afdc4520e2aada3656096a70b02cad144b06cadb61c51016362945016374626c167e86f6020da521b8110e51aab982b68d54a307cb9b88061b0ec0b870535e131b4500e8c518dfa8070b02a26a20c1ac09c4c4ec031052c20818d896148fc0b1fb8809590269870620295002623d0f6752dec4134dec144c74e0481058fdc4d434a1c072a438e21eee95808e26b7eda2083d7101c3607662a271038135a312c1ea066c82064a81b414b69004ac0112c026629ca8fc7d1a6544b009fb6bd8331058a7af67107bb3026a86320a2625367b48630e0aa28a6c0e564580773554ec3b889d8741ad086a2609466cc52c3be6c4521a8856430771051314501d0e0410d4502d226c3a08d80a50d442290d44c604d48c0a262aa188085876120ec824080858d8a228c083d7140cd98a3ec0a08183b55298997485131c34d30cee040cd553641810320c00d0f15068228b88513126c82870236d2008863d06c5203061e8554d0594a987e26ea42ab680a58c252836da02160d802879e298aa1b017d711546d9b1ea9a0b290021637025605836a20320c091e805c6bc0b29e75140c47a03061547a76a6f2025443d6ea98315100b8be86209154823d0a46d340b2b18457858da4ed7aa988f434a68f46cec2aa88db3604a081c0c380252fbd041ecd8aaa2e200e6c82218821205876521b146aa0601fa803cf233151813537))
(br 105
(k 8 14 0x1ed943a8363d0b218190af6020669e29136660627a86750c550f65203428082901808daa19d4332d682f9a9984394a680806019989e7b9d4300d946c875090e1fbd822f79f9a9481b6182fd45434f08a4d78a9d0c2c0b0d8863527f994439d51819ea587a5115e5d26c08871ac0946e6830ff8f40c035694250b68d4a1873d4b091433a26c3d40aea189d4310c439d033e3435d3d4b030a4061b036c2bd94b782c326fc96067b430105903b9a74873d4b06e9e438d7249d3d0e6da1ea1ae81848c81665218ec434b006aa01c080b87010524f8521544a10090d2c3ff5a3280c86a109a164301c91346f3b0692927a68294d0113d0c43654b0529a259a49ede0ba029a1645a750219a05749d4f43031b23)
(br 102
(k 9 17 0x9184431b154c20701e6cf40dc1b28a203818480b032188703053326d4782d36560382c6d9b7b3d0873dd7b990e0b831b012d04d03650169e9583d857b290ca9a43030107a761341c0c24140acdd94654300622bd82af781cd8363da280737066e0d94c870dc86567b65171b2ca6a02c86870320d464380ccada4da19587a1982c2f4654817366ef6025a4390c061a8acf6579b44d4303a928d1e04e1c3751818490a86a23d8f75e1d8d50e138601a1c1d78c6f21e1948cada560a433a30ad0eda5a430bbd80829881230da4317b158d8439d04838363dce84d430ae3ca4548050c35038063c0c3b0184828f8158d6fc660a1710c28674f4b40a0298818660b00d0c6d02ca486f6053327a8511e520ba30f42e0b6d1bcc20b988f50cac6d058560b368bc38081742c6f05988d9d8171b02ca5ec01087866102c04a4ac152873621b08160e6e05014439b3502c040c7c643b019a42905c38865621886562881d08430fb48aa652298686148f9581609871bc07092190a1c5450d340b1a70cac7126cc4431b0a29b319d03a19521cca00c52de03a18a2030919486288487feb4030ecca036902d9e5605876130e01d09882bc31d85241a6cb40cca268c2062b431b0d276184a4ac7cdc1346c0616430b4436486c0d7c710f8531e0c4366e5a4305262228d8523e16560a592168da68451b1b42b45310b870106c4dc28ad0da1a88c8a23280f240b1485f9b28818d82b9b1f8f18665c500c290da28126e4351313523)
(k 8 12 0x3244d378d80666461cdde049b86686461989b01a69954409136564d818f8c86f22c1974998d9180e4780999376506c065500cce6c7d2d7d3c0ca6e5a960b9885f9b1884f62b28061480d544f339b4b04c3d9b191f7b137de511360629a9038ca4dc58620909a6e268fdcd95544cb29ea7886650484b654d9e87365007df363e5a1ec060981d367a3e32e2168a406278a3851e90c0d2c3d00e3d4b1c4ba0f5b466260632120482606731c4f421b9a881e94a1855d32bc556d21b881d487a459ec7a8609c30fc12030960339998996f3d434f3109e620241c1580cc40d90cc52d3ccc01d1801a18b413b26e7a0b84b3d9480c3f148962d6c81b8d48f6259eca70c0e478f61e86686035f4b4f731f05))))))
(br 84
(br 102
(br 90
(k 8 14 0xb82d149bd2d21286a8601d0ed80b010547c15a102d0b888551416a10705a6e069284a56ca0b8042237194370125022348bbc8d47ca69414889921b0f436351143036460353a29f51e889b81a10c5636464a0250ad2bcb482e058a9d8d47c0540f6e86546513b0bcea1158436550ed94a0b0884a117a865a51f956914a4365148171689594ad4201f178516f3c38be44d0d40216a10d2561685e841c1712b285a150045c010a87c2c15a187e900ff983d0a1c04a020765a500422310ff9b4beb68738096883651975a024a0a84d949a51fa42f3928f851011a98835150044a15030034a2b650da3)
(br 98
(k 7 10 0x1ced9128f814cd81e3c30cd8860e21a88c8a81512806128f8a3e715c916239c561c248626a2620b51eca0b1732b37478380984c38a4432944d6d0907559cfdea2221d859612b0da761e8c42c54288b584188a9d8489a0c826a884889d8f82a23c2e259904ac2163e36308160951094128f85cd8181f185e4310947cee64168c43443b68881a31252b65e9)
(k 9 16 0xc049940a85819b844b40443e65996102a6e0a8da88434c8883be8110da681f0a8182a134ecc23e3616089940b036d01c1f0386c2ec41108c3e1689a3b7d11070150888d350c088153b317d1f1b99cf00d9b40cdc43112d02a010f858070ba501c06da008621f51997d690040d812010d996941b32cc8b10332b69b89408a685d0cb4095958403510242a398b145218a888384a151886537128686e2202fa1b51e6e430223280b68008883a282286fa328360d8c83404940399416096d05f2070546d14860441a8a4300e1bb2f4b69680d8a8360265a50020636b2f492f3e79581532805b46d11028d8948acda09b5e150732cc88a28611e80d1826808d95e090f4540f4a535320362328243d1509a363d368095852268484db1a336819b8da0eca41504b690a79048fd28b5169b81b9945195922ad8b690a011f4d1e592228d8f23e160762a520909a5d1b0b01609648126204d8f3b68168c437329a4d8042d140902416760021609a54c8511500f4a68fe79180b158122bb10a26e0a82a163f4a004b42a058fd18bed9e008014d0b4cb4bec381e868c5f4151443430869684851530a651153b1f0c20256426a29a2b23016066a47d5169150a2253b1f1848628932c29a2b231b05a1a150f812648dc369a3495918386206c8c237dcb155b60b42a1ff1884d2d154546c3e1f91370a3e8a87a5ada3ed19b80e188badb1b239503a1)))
(br 107
(br 98
(k 8 13 0x32012e60d6c8c8381f071ce22738b032125a9e40dd184b0b1f733121c09e0bbcfc45541301362060704512899882513113f0d510863210dcc7caa0f83fb1193d13403611e86cd81f0c534130e1b0ba623f10f46268f848180d06e1f55510b1440d840d8890e1b1f8f816058621f098709a3108a891cfc36aa1f9e80b369161c64d49f869d836218c8c20300dcc7c1b01aa861193d0f43d3f2c4daa3030d9be9)
(k 9 15 0x7d0f86c7e03ea2011b6900d074521958368341d14af1320e53453d0d829450d82aa6a8898fc38620c4fd440d0385f901cfd452c317d1b4148fcf43716588f436f20526d4b0f2aa25869fa8d6a280fd45b62c6d9d4314407431844553291f7b1b47e2b06c07420fd45ec15a84f6da0b148a161035510c117b186867408934516f3b1454228bd89826610ec2661b1030d03b191bc446c0b2b40bb129064223656569e41d9490636220dea22bad0d7b01250361629a1837323f036036d4c8aac909aaa36e62581d4d3a06e641f534ee7b480186e6e2c3f0390d4c51838680b3f04a6db1031624b4512e8c1c1b40e9403b6a68daa87e034441c26aa8d8aa0d2514d0f3cac0ec0f32aa3f01a164e83447553b3100d993b03d888b291b07d9902c3ff5a0182cc415d49320e361d826627e2aa66c5b4145e554148fc079955ad136533b099889a29034fc2683ccd89169d007994d551b45009269b42d744da58ee641b024ee2c3b0241d4c290761266b085ce8fc384b310f8310da189436a58a72a3f1608ad4290388606a682db42aa8834fd2cfa0173a0d4ba3ad14c250f845841b4c4862514c7d2c3681a7f5a431288a8858b69f90c1de5ec032141c0764b08ad64838488701869e95283aa8614d8186d05aa83e48559b1541c6dcc4309a1c1e4f72b923d8f83a980e7b32462073a00c5507a504d15a383e481387310da123))
(k 9 18 0x18a2a24fc5a171449602486218da681a2d3f5d10c2d1f6911451538aa994d266c5b414534b47e1c43068153c1b0a20dad3f0fc8b4eb6a1bd8882e31024091722cb42d0b828f8a207d44b44401ec424b10bb628a893f0d017110f995bc5d4307c4d8907e9cba4487e942ea287ec4fc1721865a71f994f350ca0ca361f8b4ea88de2690f623ea64497c510fd4c023e26298f41a07d4c1f016904daf0709994021cca6a25486c047e1c071b59432b68095cc8295f238529e2383e5f5127c58de1f530ac87b13d4e82c5347ca45293ebd62de02278242287e1c0f80a79f8985f0fa893c0fa893e2ca63d06ccf1f06d4d1f87114656d2b0a40e148fa780cc82888ea0969ecb321d899654b1104e74130182e11650d0562265044a41b13cfc4c650229a3630844111b3d4961106b29583b5f044a44d348be450fd3b2a7cc80928452f8beca2204532a2051f00c1b06cec1fa789888261444c0ae63f160284c65993d02c98a89f932259bc448953c4cfc44063787e261e8e662094c53e659434d63c2308e4f4b030b4758701e95a1e145ada7e023bd0c3f0a923a684c9fea2891c0e4fb1030d12c7b07e86961f90cde06e61680b1480fbc9e96aa2393c00fbcc2e65a0ecfc3f03193d1f35013230ec7cfc310f64f1af986aa23e060983e520c446c20c48d3c0d54699d0ec1630948c2850322d321f43192b11d8c2165209f0b5a7e46024b3604c343b1b07c62308967985552149b310c43ec33a0d03a1)))
(k 9 18 0x34928140188ed600ccc86d210c6dec944c01676d6872300cd68705086061d92c43014cc0dac966c208820601b49288200c4ca62580d05a4104a6960247c82533b0b87231b4058cc6cc41a1046c414302506d88c4360606b78361603a1e283626208a6f30e46f62a0542c120b8150c050493686060980c6de6a18d80520a6d0c3e092900a5f23e688e1707eaec9b09826f2d31048e2182417376c02c2fb66d8fecbf0585f3466864181f0b4710c14a45f6d604d0c3e81fa79430a6163315bb0541f0ab08f41509861038595a6706868e1b50c1401d0c8c3e2ef604c06660cf140a01d2c828a13436903d1f0c40761ffa547611059a7a2a1629082163a9b73426130eb60296c430288266061696c030860a175b6b690b60b1f0b43b0982813175b098708ac91985a05131b1f45b068c4cc0c198d83454050cc360594816864a1982c5312ca8a8a6218ecc43d21a156c5c7dee042ab246206d88194c5301ed4b10386bd8f6821dac4060dc0cb431034543ef70207b8a83150488340e18cd0c1f1e82429e18cd0d2c2e0f4860947031843e090413d91ca7e7627a031843e0f9e88253090b875ba1))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch319 : ClosedState 0 238 (0x10000042004000000000000400000000000000, 0x104b1118410010410410000000000000000) :=
(br 108
(br 80
(k 8 12 0xb1b153726542320a87c431d66542d2b6015e44c8aaa8b60b3d00200b48aa841ac55a446b6361096c5b16e65a594c45321c0a7a23c2aa11b042308acca861ec4154a70eda02c2f0ea16b790853214c8c5542564181cca419955483109ead9686e1903ea6462ab283c83fc4c3d10832171083fe6407f8aa0fa9918a847430e121888c0c83fc0a2602dac6b02d55a455235b1045b3cb5809c508f2c189af4d05543503fcb6373d150316b0508c01c43c6d655695ba103)
(k 9 15 0x3287c46b68104c235b40d8807c988b41247846655b4f990646502c0c8402c840c540185ad83f2102a32019b67e435b6206ccb4e0482862420b442b7de0a8624232ad83e66404828b415190a1031910e0902c04b65a05a1c6776c405a8475695b0c451188cab65bde06cca5a5b0c80905054b65a8bbb3302d610641988a8d6420a8ac1550818c9282a2ad0809854fc0c150b0062a5602c6c132a81d08009f9087e2604cfc5503a14fb10ac1886d441b2b6927cc91856a1055219198858a14cf79167a5a08ec40c588588309b082e64430a9620742d63582a43530263604e2d0c4184cb59665a4532843d2983e70c1b01823032b04607421540c771304607427f62218461548cac77c5b4b2cca7ada389901314665cc7cb4215081819a109050046b06c045406c86036b150540464a1286c46510cc8e600c85ac1f2624a429445101d08054b62e67bc288d8241504cab4206e6012310e2a0a82a32d61b836465a0388c24058da84d3860163e09dd0da1207c461636378c2da06ee1acda074235812db0f620f5b41b5346d11d896876170e168c44d53a8b4ccc0be82318a68126d13c121b43cc8d64f049fd885a250b4240c2d0b4dc75168260369132d30e62264b451090b845173700c8632a1d573262d6420063107c8074a28ccb485101b485a033706d8b031f8db0e1d8e6011b01b498be8512d0162d1b019b93203316b150b40b5285b32d201a1c9e21b4842150864de400c1f2224ca0f969195b50e2c1b0cb165a058658b2d870cbb69e3a8364308462cb16d332d6b60ff))
(br 96
(br 97
(br 154
(k 9 14 0xc39d1b2a6848a66b85e750c030b44ca621cee38311b018189340e8d54a36533086ca5502e873a0266236098180a988d9a2a3035508662096533ad03643329d58efa368078eaa059b41f1090f1dac21f19941942416e6aa0d9940314606aa3ea8d95ccceb74c0181c18e9a46d7ae21b2db84d0b04c0626b28482a03c7552958e439d7904c0984c384a2b44b8e2a36108c24a09eb826892a8484a410b4842112899571c0c6b68a94da0485c5b8992847252d33651ac89024d6269f4c5941f23287b6507c9993a3093624050b412311365d1106358299245131f42f12cada188d631a7418f63113c7438b0318b04b166d55131841c6b05a31a30b4624a263614ed622c4caf22c4f1cc75c331ae2d37c6860da276e3305a09a3d90d76e30d342eaaf20b8731192d1534049086b0509a19888325b58fa624b16cb320242504b28991b43019881712821171f0fa3285c949a1fd05fbc314143d119465091950e3f4a0d84d0912b28128c62d950e640fc380c861289a8617656d6b81)
(k 9 14 0x4f4e9089d6b132969e8625b28d621968a946518ea42436b09012037d0243f2198a1c5aa1886212d7ba705af73a2199465610498e6b85d0e742521a240c028482a8a2112c3b5809198fc0932ccb5a788623a0cb447030493c15108873a09994244b41821c721ce87d25a1a0818122112c38254b10a7b5a3fe2c05c871c8628c4296151350c25b2884940c470b8489d157b016155102a1f0b6b28c6d0f8d7462fd0843e6d4d09870430b90810894fe2cf2994b6b4f9308309a1f58366521b0866098543f8e18a1ce82e0b9f8488b40989ba3089a043151d3916816d2d08b6d3f097708b43369882a1f10686421e8150998a0e2db4b441821c7132d9d7b0941f26584130fcf69c0982ecb16da5a14f327a1607dacda120844c3689848150fa285cec38313ca182117066ca09536967f16793ac651fa5ccb5a7d59460624c84aab68450b9d872d42a08717de9d0173b4662f6219e53c9d048662fd01cca6103686063284a685a1fa181b6104cc81b19b1d0e04c4210f93a554085830a28cada098b9902c1f093f87012169fc58863f0fe25e4090f81cca43994f6b23))
(br 117
(k 9 14 0x460703e467e07c6c81265023662c229dbc6625a1ce83f7940818108a8be6401109f80c34218b5841899a8e7e070b0cc3b0b1f8687e0c4cc2b2a2b4ce8c0cada702f1b2198896191881c0c0a8380c341b88c01790300c368db5dc07c8632060554c341906d18960312cdc1f07c0636460bc1c061ad66a0150333058fc594587e6686620c8c71f8663f438b39988dcb41ba8ccc063f0d02a33030e632372d01516998181516998bc6cef3f3106e160a8181553188dcfc35b5ecdb538df160c82d014e8f85ebf2988bd7268998a18012d0f61a1f150962a2f990666d4c8087c2c19096d63e860e054532652c7c2f0a91b586e3ca647cb475268a22684d2c2d0abd998258fa6cc83e51132e3334b0cded0cc46c23258964e8f9689a2a539a6816d0b06c81310f8d14722d02d6108c65454cc4b03e014737001474a998c86126e89b48b0d74e81d72c9998a181b4801b78bc64433101f07e9886c3b8fbc807691b8c50d2c118f8c10d69cfe2c3f037118f9fd3bc846258f89a4b0f43e31a73f996b00c4b062962d331b12c6e198bcc50c21258866225862ea2d1a8422f25cac583237793f7b4f)
(br 107
(k 9 16 0x516b298074603a59ec1792c1eac55218a23630818860912e641da410e05f49d0aa170e4e896163625884fa06d605a36d29d0e62f6935a1c0d1cdc0312c43030841b437ba7086218871dee743520440a89aa1db46d9d12e8c996b334c141c581667c5cebdf381322c24010b3f02c8b40928190212adb1681770ed6a66a2e743ec5b6bd8d46c0905836270f5600d0f5a21c068c07efbdac4ec3a39b8a553a28aa52a2c59e28335cdf4e00a2c4d0c55099173240a642e1c41288ecad0175e4d3b38c5533410dd460263a2d5a12a8e644d2c2187d46661990e2c4336946675af6361a6aa0d9544ccc1b9d1cc5f5a04c94093ea8882131b8b0dafa28866432b0206d26214c42a20389d1f5107d4c244129821e773eb412a262025542d0199807095314e8a0d89a1e768cad4e83112cf2a35ad28e0ad034d2194db429caab5a425d68a621959d12d462a914331bb50da9def00c87c1ad51317b1143104c7d0c31030f251c90d6c469058252a3e0e0cc873a21818a26a218a23e95691b2c4551f00e3b2a8f859621b0bc7cb10d87d3463330ed64604c6d3b0ec3b8b7d14cd408655067798b6bd9f82331c85448910836bcd191ddc6a9a3b05ea341d684ed1e6858cd6d3f7b070ec131db68263b990ec418c4a79af6164980109bb83b3d8998b69fc384a65b1443463705e0e1310fa809e5b14434605f5ad28eee04cb442373d030d)
(br 102
(k 9 14 0x15a1f0910c1f095104ea8849183403069b9081f23024341f10c8c01c7c8c25454c0314406860d80cd41db2813093a90c0c3b05e25d704c240cd4609d4261db40b3ace832849d944750614d334303693110c01b786f8b1ba1e8843168182d030dc703663a182cc4372d04812650d2540ca1862372dc703e50323705a02090d0701a76ca094c41a3705eea2d218c81b68ea99168420b03426761c3703325650943e366210e62127606cc41f0490e55441287c1ade0c8c50c5393427a23a8318b4395333cc07f6fc0fe887521319776d03697d01414564243517210b43e00cb4a65e0bc871410c7d4c5a01cf27a058f908b9b837128065a020902e7a421a329330e317bc2195ab1a4c7591b84b56066216824bf108955126a1e480987b10019a8490c8421ab310dc9d01826a0e8a65a44d1be9c066a863600a9a122182c6c43058241c1d858994d09871f236b)
(br 87
(k 9 16 0x42c314302c3525068181a6b071ac620cd644637144160cd6494c4a30d0307a5a231ec341c0dcb42318a18d43d02c7de5ac0d10cc5ecfe9c311ac1a2c8f276120688c621f4f3f02401048bc341c790c41b4618a18377921a781e280304ca81b4651d38439551b682f09352fc66048cd95a41b8f8c431034f0341f0300cd49e648f403318b08c04918349e7ef2d60a358b40b0902ed62d371461246328f41f1e8581612630e278a24f4b1e45c6912d642487328967b3d1ee74d24387e3305592d03d2d173721c6a0287cca20cfcca877b2d106a20fe0ded0cc4010f23e4f1702e1fb5a75e4244d538b5317b43230943d17048090732d18f27b2d0d4508a0526968a22e2281ca2120185af61164e8d56654254443006d6120a144c7038b35cb2219f544cc94c47b0629db5510149e2e460190c0cc0cc43f4f251ec9e2e28c0c530eb0f3af212323d80098bd9f87e4a3a8f67e2e0d65aa3030759531511347ef2121a26068ca620c41ada0f862cad30e1e496d2004c61e8c2781a267e01fd79231b83896b18702d4b3d00802d253ac8dc1a588123e468a06804ca06c381a25ab316b99)
(k 8 13 0x28d16ad4cb49645fab52a960a348d2594b1a51602ac8192896430485c0c4860a960104df8692da3043012d00cc49e4a3213d35460193eb44f1ac9e2d43518d9181909194622984df8126501d18064a1a279442d048185af613a8a050d96d58198193c9463a6554358493c0503330c4043104ce96ac85a63a6836de4305af603331bc2d4d10c047d0b5342d7b0199e98c736a694b3a3790c05e433008aa014d99691f))))))
(k 9 14 0x1a5e21929084b01ce81a033492d0817188343d0680dab0198d090821ab184420da1a880601c362a4351a1230cc208340c5f81b6bb80f59a773a43212748c108693a460742fb024d82300cda089d06d108fce89918a89d0a48636108a91c0bd84b6943a841f5300d0e425a8431e53007099981b24621af609a6c7a81d0828f63d9084b01b4a1c19b480646f62a05a1e6c2591d0a08198bf64c467588c6ceb01405214dc980a411091d3646520548c217596bd81200fbcd3d2926c2c09eb03e521b44c264c308242c8e1c0a8263610819988205108cc7199a284d0da40b8f88e2a668cc2c89348cceb119ded21f93ac4671a25a7145a8649854499d8483d14c270c2e1c09218426602714832110c120ad22303a15b1acc50d03484a10690c4b12c7e754c47cebd806035bc014b9b0c4d62a2741a97420aa0d99a771455ed04410cc84198a85336212d0d215030d2513242098548221310d61321030d6531e90a6ca49b0d3510c02dad0c842a1ad0c0720d0cb4042265af61e821754ba1d0ce92e10a6d0c211f29ab10c10d0ce84128485ac0c0fa9a0c3ca65ac84a64c2d14266062911cf29950b58f60580c8621a19d2304d411b0f8a62d18a744c09bda0c35a6a082650b58cca19d210308f0625dac84820db97a16b532fcfaa19d43695bc7a3)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch329 : ClosedState 0 238 (0x10000042004000000000000000000000000000, 0x104b1118410010410410400000000000000) :=
(br 108
(br 96
(k 8 13 0x1a9182ea1c182191a8a5818329aa1ce7694b10e35511950f1e33da60c8c2416a4b7521818de434c8b666cad287310860086c33658f00e0c8d3c0d4a296062588c242d82e5123834f7910c2a01d2c09b98c84810dc81a1c210a802760418f995cb2a584210dc8540da4c4191b8ca10ae40cc53df40a818241e8042c5ca1818b903095d054310b104118c5545426061886432b991849a86205572464b1d8484b65134654b0918a146e554540dcc03016947)
(br 152
(k 9 16 0x90ca46310ca78121056c15094b0150e410244b41371168232a7ad86da7825940b8731210a242152d83e153141f1ec390858261f4f054420709196b13c048160915193513c26189284484055ac2c1b22d0c6b04118c5b5a5b2b48429eb6008360b16c36a1693100f422b6d9a42405825545b33008fc2191633255b654f23470dcd20ec94460a88c2c2569310940a210460f620042165a73b0221092b295a7be843f78a836191180853b29a8ac0888c2b4f0e1a87b0e1643896232d8aa2eca77be8462a8a9951da4c4211d8f27e154a7336535026b2c5954413da7871443101c7d2c65476909064022d8f8aa14534b66623d929a024608d34235b16c5be35d013d618ac8dc7923a73f02ee601208f251012aa3300988aa33008f9183345c7874a399a185d6d953ee43492c5c2a191a49e3e0b85409191647cd41f07d3c1410a7888b14f439c659070d9184a0289464051088b59c6045846c2b07c2105690453d9404c38653714464144a3293d0e22d7160c4266109edeca0ed3d0e12460488a84438940d8fd44d4c4220d897422b01ca30e462a0c845ac0130ea107151a432a881e1c1b1841cca5611a7dc81707278283e090a9ab9aa84d25c393c560540b27909b8ab329098864d40706e7e9e0a0aee442227a088ca2b05636d2085953c940c856db234fb90171)
(br 160
(k 8 13 0x205c42c81019336b389aa84249e1c42ca14f1b11c50be91d3c6f204cc052dd0b58261504a15370ba564702e20616c019990b582d8940c840b06d3c15a85541533008191a384a23006e66b210a8360288c0e85f40ac0c8435046ee562ae3ee3e83610854b606354380742d604c2a06098122b0e00987231555003256b04a2a56020dc46162b1dc6a2b1b0077309878171a50469e0b606961e93c0642d61e804d61a96c13285545509998048c0c004946a21026035500c0313330091bba7a38a1031cc24a10e626669e6b7d0f4051289e22231321c9e353586a7a1593c0484250072b43aa918aa3d3515713f)
(k 9 14 0x3b01806fa538a29a3b01b8810b5805c415008ec312e89f42108a81be9284f0480c84048c40e843b05c4f3d359081342e20a0f83598a68486c048cd35940b1accc329b8ca8b2c98a6818d6041510b6b1906e161b016a206e22a6a1cc7a01711942404994026e314f0d4e20914e7e214f7902a6211198095f108d5cc0b2780a88010b1dc9e7e761080a04a0854dc39848142a62049060918be8860b1fa85c4640ee4278d263721a4c49e8e00c840cd0c85a5ad6c43a85e479031546681090231bc084be803048c815812046422fad600f0e2aa1028612b1e61d43720aa840c89a8415ac1cc7387231504407289180ee687b90940a30824153cb991d0aa84a130ac540a9b864852308dc808091110e30958a8c80d859580aa885815612b870b2c21b0241e848e05c42d5444235438b20ae2cb206e601312e46a0134a382a306e400dc8aa1d421cc95a4c412fa02a06fa0890812508840c14288a81202c663206426a0542ca104a43260610b4adb580331088309b958626a2aa10110a95a1d4372084ad420a01442288a81807151445901c590849ab982a0c908120a2508b580cb5832d24a0646e2a06e162a577202e20f9a5))))
(br 96
(br 114
(k 9 14 0x42e3502e371441b1301994d48c175b8f144062f2d8dc0301310142e008bc058be9c0a426e00cca6e5b0242e321b85ca24706f22d85e359b5c85e1b514359b231b452a70a66d72020d48c4e3c1729c0b9b0845f726e1bc5232b6919365e195b4520206d1b236f138f05c16db46c52174505c4c370ba8c1bcbd804d963c29210d26c106caf65f720190c4d018b38a8329213704c43050841aa2328a4ec0140913330d2595d431490a6c2921812430520cbee40cc4350de57998181d46aee660b035db906c3a873093533031300c036f0bca66c6654250c82e1a3100632028ca5e6e00437652f31b906286420942e02310c8010b87732ca1b1e065b4a18d98adbe886090b826594324a020081cca5e0d42f0d4c418a6b4ccb286c78861a85c0d3c94534773202cd417aea18187a2f0da8a11fcf5679990129210046e14802866218a294447361b802177905c6a8b04612aaa20a4c465009b9d8de17a18de00a1e88469b2903b971)
(br 138
(br 119
(k 8 13 0x3b152e4641c48e2aaa814e9196c8108c5434e709ad302412c4aa691513226324c8aa2a460f502529d2653a81695ba32e41351c0902821d84c161c44cd2aa2a00ee473ce898c93a38c080e3cc18f235512546271812540e38a88aaa81892d355502ca46259e4697d1a53a04da6068d6c312c464810abe8ca810d4548f3e89b886b686232ae4263a9962dcc118a8623b014b64a8cba89ce86d951c4d416518282898ca91817a35b81051190285de4fa1a4136d0da273af215054a6543484152d82ab4ad885cca308dc6049d2d89d3b038a8b62300c02e49d98c0869550c60419055c5473a26da28d6c26aa8a862232dc0858da2ab48aa231e8658b7371991f)
(k 9 15 0x2d898042580b88b113084f6021a478ca4a1d8a83e054b64b551311cfa2d928e69aca3280b483e6507c6be8b344c311182ee6cb160f89a269f4c454caaa0c52c21b108d344d650108c19118b83701250a262370a2aa462ac23e83eca35c4c4b0c4450fb9a6b2c5972118c455540aaa91e4b65016971021b11301771b1010ed941daa812d28271e1bbeb8d88a86cc93a13532e2025b0c33a2a288c4a57134c085b0c6e4545b01c08e2313d1c44cb88c8421531010042a030dd703e3111c080223b93a43691dc8dab6ba2dcc8e2a708db474b6a694a1df4a9e6426a8846e23b88cd263722aaa108620b908f8ba53a280ac8586e4785c34046aab6214d408180badaa82e7a1885e04254ca043594329290462231ec343111836640589acb3232a29080b23b902f6203810108406a3972421340702e26e5b1343734b09881dc0804c44700426b6a9605c4dc0edc6048c109e83195239d86d8825a6985441a1472c309329aa246e2295c4714a8ffc032ddf8236db931551529))
(br 98
(k 9 16 0x2c82a8c029554f164daca58180732a5848062594e288481c58b90482d2c5eb2e20f854aa10c083d1b12d0c259ea05940b9085584408f8542dc420816e40adcc082137dc814ef32855549b10854cc0969c541521815102b7225a6c2aaa3d05605c40c150e22a7a4d944712181204bca4dc0de047c134d9723790e6c7c09d1908bca38126c4b7303f4702a2064da04a4430b8067a0bc0840858386c3d40a2c4a063e4797b8819a883313032102103730132121aca8dc848c8a729c1ccc258aaa833025191c2123e6ca32382d588ef24d8ca9bb94b014263780a871602ee40b15550977247936332a473306605440c0ec55365e3285147150bcf61bafd2e6d550252055ef514b1568c5102955511547092307c12290a24b09650a2289b88e46522a09ae42a04b280a210a8da2602854d73689d181998421502a3638949979c1b32d2a109b4e3ce07160190403b900c844115373d0534604b88cc1b3281206aa1846c6f239c54e2a832261207163294e55290cc2182dc86609130359730822a5e1748b6d8b2ee6606559446ba2c461184bb81b683b28f39623b01846a2ee52368a34e0f8a21636048ed9436ceedaa7eb2c8180b2500d04a68c3706cca0a94826ac150d860f38dc54a5440aa889a0ba30defc0dc604c440848513da8c8c54511eca33611e6cbca3090145548ced1c8f18bd8a94862265c46f1bc8c4e3c38812766302ca2c425021474e138f9b1845e28ce336138f1b8a79b098ee8ea32315030d)
(br 90
(k 9 14 0x15410db4422a66184cc6c150590c1555084b90a82c8605d2b486e09a5b6b98372dd18b69b4308eb623918a99819060d28e2315552903e8a0f82e86b62596c4b23918a896150d8b64ab5c8d0c4e742f379061343026962f04d72de5c916259989a1b4817dc96c26ea4d816024da5d19725b0a74b339b4313a11b69360ba34b1cc5e8e2a06054863303058b69b08c54231316c439b0a88615138b004134b1bdc86e23a36d04c2d44c8c54450b16c411516c8b151189a1ce85e0982c543e89a182a13a30bc17720a865b922d3a2687a226f2443130bee45500d1b682632865b5435b10e6c2a2a84cfa178551ee45b004568ccda46c211964b2315096aa2a80cd8652fb92e4425b12e6c9b01a326c9b2f0d22a2fb9472931136164185e8e41858a80092d18a33ac784201251308c42a39b3c42634d186f8917894335191a38a819466f1084a046d2478f6f0b89b282341b28a7136c45f632b48086e011785c1745212bc7683154768e02c45738f1160c62022a0840c44a38a8aa47d38de5569019b290d)
(br 154
(br 97
(k 7 11 0x679885c32988252c4b790134b02ce809734ebc80905052122f03465182ab9a584b7302f469aca12104ca962181289cc8458d8944d0d9436a1c0e598be8522898866290910c4d151281555290362a0a8199465433114682131488a1307d559425cc150c71c86099d47)
(br 139
(k 9 13 0x1c4bc71051082119416e409038a80b19a1cda585212d0405195c47c5f721c6742ab98ab3aa22a0e22a1050d2c42a33617e8225104568c5192b88054310454e2fb026e218097d07db74317aedc83892e386612261493a87362fc5ee210efc274651bec08c84b710568c14b1ebc9b008589d154d8e62fb94b790050223a06fc1fa4d84c435d11c6d21a5dce78155cb88377151f29361452ee5e42e426542a8a8ed1c4b4191dc73ddcb940a6c2912d028615510545e4dae52c9b0ae7b88d918427d04dc5460aa39465d08e4a3ca8c244c0a4049413020842c231094cd8a3950951c214d9b8a97fc5d0f2a3091304616299b1f60411a8e542347204dc55dc342ca8ccc8b00ae84a12c943e92e38268c4c012740b01254cd0e6c6b9544c13a3013a338f388695239f62e7451a0a6dcc5e2a04d46714b28c152a28b140a41cae791c32a6d46714b028e60297a3f482f8310995f6e402dc86602b680a0a9b83f68c295cca815cb096542f128424115377d8131)
(k 9 17 0x14438e2183e37808d84301c7190038e00c19182405838685e2128c8e4600502b93711b8846120156f1b01594cc054d97837128159451ae4dd2a09a6c8265b51b81311bd120846f04c0d19025210826718f99650d0dc398048ee201594248c011090265c78e2048990b286bca686522d0286da2a8351f3263a551ede1085409190814371232741a8131d708642091710ccc330a6040e160a824ca8210c1309190deca0926d72860aa6089da8d8a989169b3c9829d0242a1b2a2750c2ae210ccc092e42a86e69d19412150d4723cf00a374307c51988a96a150568d0c6c6f0a83e151b02d166bcea1e3d38420f8861b153706fde23b98861514c09882050c16f2e23891f3c8c02e271e3881485943535440ad1886650a887364d8ca072101cca05b927db888a650910cca28c04a44e8050c425cb282e65e50422e00b2beb89b809827373a862900f72130919134ca19a750c2f1940426d729a511b55290caa23b8ca2f1b730553637015361b73e5136057301686655179065554ea8e7b88451545e1f990a83851b965092315e8b13023829c6fe6c6f0aa6c4d0c0aaa82a9b2a8094802579bc9a332750441379540454369d4662a4d21cd84d21cd8731f0bd0c16e4515aa3cb910dcc1473250a833152746687362636238131485f32e31e478a2aa130bdc4e50e6e2da0b72ca62960586c812048c79518682625918c1955198b6b28263acd8c24491889a5311505784e745e622a378e008e245210bee4118c5545408cbc2aa3868a8066ca300413a6590dc4d316581293b)))
(br 162
(k 9 15 0x66814326499179329a40ba8d9729b4088e95511f446b686118b641806e5023616623e92a625c9b4815163bc82e55503d64196d8e7d8b2c98ba89b11ca8a736dca04b706409b8019b4722c6681510fa28a078c6d898b2e512465ca0564c50c0c10808422e1ea6cbc996523c2163bc8faea061a2c4961991e212feb2c8c802de48464fa470d12d2a47231032a0351c1f10858234b0b95519956d79096471f096953eaab6ba833052d86642189f6050c0c5b0690c2da1a679425bc8b60d47e91ce9625bc9824333c8c1d9886ca8860d7d6d65090b94c849b52c99265948662218c8866e26594061a1781499166e52c1b1709403058ca2e966e2385e1f09612ca219b40ee4c4091783e3605818cf491e65988ab2c8f835cc0bb982e7a0d05c87026efa0951e2f1910c03eb310fb026e0dc70246d4cb298e062186c6d0307c2f03c71905e0d7910e0c0b0490d4410d46071c8c25b68094b99012ea0607e646c51258429b4081a183e13118468603c731cf71)
(k 9 15 0x3e91c792050c2aa2062919453855136d8b03148490220c0400c5e15010bc1c0f58da6510c0e2c00c7acb88e236902e23640b280c154da04a4368d9944da05b4e2061c45536145c604a401002048544b96e30357d6086e204e54b921b8b68d810a044313093eb68136d4082486e2ca1f69c3a90e55b4810a85e81092050dc40e2c6510c0c2181b1dc4812959310245231c288c50e9cda063e91cca1316b60872a473111c0c40ca82a8e1200734025460c0da6c3b4d22e498c08b61784d04a88ed5455368e523bc5e0108602c781b52e49b1788602f28e00ee4b53cc0c1843b906c8629638a812290a45554218d8de43184de2b8f02a2e2460c8c4fa4d8551c3c90a6c3181016c723157113438a05bcec239c53409b8b7bcb291e098c9f4154726c2a81710310646210aa6c049187662198120c23150545e559b47290d)))))))
(br 92
(br 144
(k 9 14 0x1c41211cd83612c84a4440926ca56c410a80bc0a1800d5ca8a8c82ab60cc6c6f291bc6f330ba18885e37054641785d0c83291171054153305f1686058ea6d38d850c309b50f6ceb1b998d801154782a162f29317b03e06308241f0544c6c2a8a82b360666519529b1f6f3247b258f89b330bad8f674847318b327475c756485b5133e31b0846f1bf462c9303ecde1450232312deb8ce6c0d0da471a18f6691f01f6d4b1d848460380f065e08d1d6c28ba964a96f0500e0a03814bc2aa38120a2391ad998830280b02620280b023e0281231475b6903a10da527b1bc8302d081886090180609190dc6f21a391a084304828862e1a424160d342066671b6c419ed2faee3694307ca51d6d3c030aa062a89848b616544440dd54b2222e285042a0f406823201443026204c82963b110a342238294282b612ea0ec5b16d0684247b188f6012dc9801a71d9b8aa462a16008b22cba888598b090f65bd72a82dc5a28d8ec49f188a93a70b152903121096987)
(br 152
(br 114
(k 7 11 0x23c7c134567a6e421e9cc0a62048762b1f193bc8c3108c044188594dc310868e4608594dd3404602535e004a43117cdd95b4071f3b0848e1d8086e36808e323430147c1c75a1843012320c8e2137652b2f0ca090acf4328f43d612b2f370bc43056865e8e4682218626a0ccfc83651703f0cd9425143d0fc2334b2a6ccc65194c507232f43475b)
(k 9 15 0x16c46238aa6a2ac38a8434114e6e5391c3808563508506239588e6aca29cdbdf0e0d8aa21351547a01870b1460a21c54e62195e43652f470bfbda4c40551c4d0aa0aa8f210a39787a01105bc4b022de6500a0df8694710801a308d4628afa58d28e829a1947a01418f1e4be10a39795845a38a82245a0b281121209e8564d08d0447150187104425f0f51c08a0887bcd4a4198889617088dc461f2f08682213f08eb61b8c4b65eca0965e0e23904475b65691b425a0866434e0b9544733650f4aa0dd0534a4d40732865ef8b0d28e1a505b5547b0e12238766e1880ee6960112c02155a46c118dd34a4ac1d86e2c26984121b5346c8c233bcdcc5541912c566e7a36836458b498640b37018712c190707c6c311716594172591801594c4469a08eca62234b690ebe734b28c213595a50c05036da023205cda328960ed28646565e3682465196dcbc0b8385e176508c6c12aa0b994f40bfe9a0107aaa2a808d8019302e6e00c780e01dde7656d0c201e7292b1940d82ecae7160ec241b88ce69a173eb6aa88b0ae4c84f426a28070d95535b46d1b5363c51150187112ad26592fc16288b83e45125d18e63b1581f3160963e15370246415165ccc4173c86e9603e544455406e43569a194dc37a34b08417652b3d3571))
(br 80
(k 9 13 0x1840f427b08e0e2a04a092eef025044b94a3852f60a82a3209642b23ee26a0f80cc2650f671353121c6aa1090546221dc46a14a0918120491adf785679054038fa59a809231c4122a5b470622af60a82a28a68186a1282e6aa10c543db4bbcc265311ec4623b4869470c5ec5409f788e511466cef32964840b2e6a06660626e0650a1c24520dc191b8182ef66ae21880905195c4d40298942121ab89b85327d27a1b90e0dc4736560611d0e7b37119486e01c2d0e377102cf68731150106a420261c3790efc51135420e120a19469e70310d44348a50ef55109413704d958086a2118bce21ec9b80a878503bf10e021b86a0669155101b858a9582e158700628858a9aa85c4640506c12290a65c0971352d5b20d80c53cfd63694212144d50e2a6e0d4840a17590a26e03f4f6528cc03a1e3024872e0a17693181)
(k 9 15 0x11440c523e8327d4105e6e42284bc225b470900195994bcdcb69e10a0c03053e815c1008765e8e620bd0cca0083e430098858a20047b2f4731030567b01290cce61757cbc2400c9a5e6e194bcc43310c2e5eb69fa60881102c7ad8060ac069e00a8909b8030919188124f043374f0708256208086e0a06fa0a8f4031593c04690493cbc1e80454159b9798812291103e663d17ada3f1802b482f69473111c249e2683751108580a5e2d86477375f0bc1b8560a5e6234ada38182b3d888d48e32c595435279e804a65c430482b8b328f48405818c83500988023207e02a21e804acdc5423804608240c14432b07b15b4a1b2865692c8b988010301493012b0b8c9782f431587e1222e207c3f32b695a840444602db0e6911c0a411042a561b554030e2151e844721d42aa3300a88182b1f8382586c8c6e560c2ee470eaa214ac87370110e2a1f06c010d8361656875091c094203b489b0a804ac642d50a0f42465e01e0c6e04d550732805b4ac01c26aa016d8711711f482712142a8e32c08aa0a222e3030e205f4e501da51c8171a109037150120c35213e8d28e00a8819c6970da1c2f0bc5415010b0bc770fa842b97e905e6f4e06106050d9951cbda4c4871a9a44110be8d28e120566e2a110dc2b3d888110fd5a4c0485d45645900cdd540304c59ab9832438210b2b371ed0e2b1101005030d9942ed27b1587b01828ac2f425ee20f9a5))))
(br 84
(br 103
(br 107
(k 8 14 0x1f8a694290122894c09181d84c84fc36c4230a484288386e3851430845e0bf1d321a1086b8695535448c1c3608fb13b211794b58513f02283e434fc534a00103c184507730954434fc3b0094d880728a185e533af60eca43f1cc5e3d4094d883629259141b458363f6daa80e1aa3321092626498380ec2290962f070dc7350fc290046c0d07154070d4ba50ec36008341e64290d86d931b45e1846d4d5181231b41554535142aa288ac2ee1a0f625608a1a7e08cc20955008261a11c081f090267e2b0d07cd286108c2554373d084041b514ac2dd444cfc340d00e9aa509148eedb036208a363b299d0342887e77163d0088f3ed88fdae1a4271a2c4d2b5380d3be935037160d0db822149651132555239987)
(k 9 16 0x9a460fec4234d05851ed629908f1c3da8ce87e1a960913a4f06d892c6a2e3a8041fa7a2c7a15a1cb14f0118ed6879d050f41ac73501a4b7507a01b16390f3a0a0fc358e6a263590615b28681a4f438616543958086b512790e4f8b1e8b132c380e9e020a06d74008eca53c06ae831129da7b28ca0d004070769e0103b2f3b69597814b9a881f73651462c36b29783765039e8261dc38762b28b28683b29038e62f06b2a7b1cd6663c0f4870d172b0942e22a79f9163d4302b170d115160129a505c171aa68040d0c2012e8695c3826c99e84f4d12809ee13d0e26ea258262ef21a7e08ad6b2499e84a0253621453c96194b2a22e2580f93ec7859293292b580b9dc389621d145913d95445dcc14a1ccb1e149950e4a22a5b5c591e1723c178705d94ac0714a59e90e2c5150e32914aca49e14a1c3b6525010ac30958b80e5d279f8561ad74a74f159289e49958bb287673a58b11f898563b652535c7a130ac76ca2f0e1b322582ed601c52967a14894046b2e8f2991e4962e0e1b8e12a3c2c9171d2c0ea8a978e432951e250b94b582629879d211bc12290a45ef6217d4ac09871b45e369845c229b4ac24363685604c35b45c11a6a94da130e344451448ab21ba517d83728918ac23871abb94d885117884a44186edb513e8b80e5ef60faea2917879d01b0a7908601d36148d44171786c28a6a1ae8de2f6d842522686c4d435d6b0a2861450c0f0a2f35c781))
(br 91
(br 107
(k 9 16 0x50826b4b59ec4d049844706cd9585530bbd08182abb81a9b420ad425084aa836934ab42ee1a960e26c16d23786d03552b0aa060981da6846c810070b9334f18da0d3f02c3608e9a163e02534260184c3cb083d0bbaac385e0d016291b811bc16058381636296b0346d1b7b0fc36b081a4236a041b3606018d88106a29b461048bd0212d34c21aee0e56358610940cac5209b6852093f5500e085444cfc3401a94ac0dd294812776d8187b1012961b26c471ba892ca45512c1c4d4d84c0e36d22a87626aa8d89a43072b06c0e14534262583b480d2a8395d08696b07c3f3b0ec263716228fc070944ec4343b0767d3081e14d647dd0377e8539cd39e34b58d28ea206a14368d8a28a9a67988a10f8384a5aac3cc80710b592c7b06e479b2b1ae841302e6e1c136588f36361cf14b5cb2583aa82b0cb5577a1470acc51dd3684cb4b070da339d2e2526c26ced1de4370d82d4496524d80686d203807431b02c52434b7b11676295627652043261db0d29b49be30ecdaaa170e1a41c877b1850e3081e24d207433a01c347910c0ea2068840e04af0352c9d06bc94a0d4ce7b482f01a0e034d08536522fb0362583a683b214d94ed84d0998544420dcdb4b58860d8d62f40912770d074d136079d134352c25068da260351ceedb0703a1c7)
(k 9 15 0x18f42064cb2806651525503a16f13a991bf06ac4700cd84ca68c44c2168d8ed251b1ddc0e852c13171e4a23b855c5229341e8424030d83611e7461c7038310b8a42da807826d8d25604a5cca740d21485dd0325e38382ba1286649929162daa11b035623bc703b994e92ca414a3932c2361aeac96a1c76f11d0a588ec647c2931ddc291f82c99070646db44f0c8f80cd9782e28c659979132a20a3c8bb581e665942b03470bb1c342189ce85203009b5cea88ac07c61480d0f6209b1c8729d3e64fc27ccb2808c201985ac5e1861c61030d00d138704cc237320c2061b8e098278e1b44c0e7684c921c9625b58f82901a39843f0a6653d540b37837a3ccb1ca4bca102e1ca1c71ad0e533a134170e2a88e9a0b0305eaa032c4c7d721cf74a1dac6642ca4288ef9276032642cfc066c9405958574205808f6091584a02ca15a843580858d8da1f50802611868494268085876130e2140c6b159eca417a142f0583958a404004ef4a160195805934051422b0805dc5652361494a0114928261ec434a18437b508290b87cb00f0a0261cf65201cdaf6866f3a0a6c465c28de0084ec60de412809bc1303a9c9a86a21085143a92684c0c1089425b1033445101f1a1ae8210b17a140b26ae80b012913485371084d435ddb6b1bc616da187d610b2e361431641d3413035842f0703a1c781))
(br 85
(br 102
(k 8 13 0x1ec7c170aa143d9aca50e4a02159acbc0d40dbc5d03e6e6a161b8064a561b9ac772b03e15373529006de0383417c98340cac353b94e88150b0d8308095c383b0d8a87c0b0d8094d29d6018689306819520e56876db100a9094815210b370a45c431785d4ad25282c2ef60a83e2e0f8542e1c8703d0ce8171303f96c21a5ac152b02e1c0405c3856430580804d475e1c5c840a484ec2102c54ac4d886fc16060b88487218a46e3e1590c310b155135a3084432c8082a148084ec44309a88012517818370b90b58060b908861081c0cbd741300c84cd1b6c4790186253a1a8eb82107a515042760390a42065e6a00e5e7603a1c7)
(k 9 14 0xfc266f0183f9b0110a0109908b85113018263b81d08480a3483b2901a7808794718e060a09ef28e3c82cc9098e25c528e1488405ac3b01b48a88e0f82b1c638380e9d638281d08050091c849b1741e8436808c26f1b4066c4703d0d2836808a8de01498020f37620d28636808391600b48dcc9583b9918e77422e5e038ac3e068998b1f0074a17091331c038485687320b89843998b31c591307c13324cc5b594649d8b1cb115cc8933b158b9e85600cfec4abc70ec07790b8ae64bc843712e033db58063f0d130e61215978f7261de15461a0e018761ba2c0c567a01c0cb12b2f2124c07cc581c09550a429bf05b5826048189909071f86a88a8033a90cf410d462c6f519e8f82b992a80601d18b18f2b1f9e8a3158181c851e9f868a893b110e64be6cd4308f84f43d88acb10d8fcec0405e747c51e58070a0226218861f9d809623563818990071de41a4071c0c4c841b6389d3b1f01d088513238260ec570ec78361034033521052d61db48160fc4ec61c21dabd8c2a358861a5992b011525))
(br 79
(k 9 16 0x438fc04ca09a58ca2e04d941387146de8709d08480d80c278ea3514586f0198544ca6e5903f63f04dbcca55054420901f3331613c14090b9331642b2e61131e0a00ccb1e172111e422a7a09b5e28b795e9f32328fc4c0b5887628b084e64448dea276133f150d3505cfa0181f8dd44d455541302a9b06159a513c76904c0b158731c07433a1f83b3784cfc1db085199138715013279acc88e13e645c85943494278289e022b12c014f6520c7b0108602562a4195201a39329e0a0341532560360c5921828bd085906d8843008dcccd97836871a97e6e59068b20d158a45906c3d2886a53d8d3423d82e430f3a01801212b00c165445c861c3706d080d808abd826d91964a0d610370b150683e0917512acb2426b460681a592106e861781ae8c22c97d081d84c55442c818bc1bd46a26e2a0d610946e592135c781)
(k 9 15 0x435a8d445c840aa6d2c4b07f33160b817091327ac909a9164785c8f4f590504ba1c5016074b2113c032100c9e2c83d082a04b101c42962e5e00b37d184e6d2c6f11c4d014b146c74d098993f2650e261352c260e4ea8c42d2a8ddc0c26843a8090eab16404590309a58ca12420a1062e476504c0542194040113256ca0ad3d0aa30347132161778c0c2696424a0148f2f8ad2c840380c140183e380e56152767e0717a14d978650118e03852181013328b90936650cba363838a3039b2654626966a009946f2689d01f1e840c084fec421994e89a584b21009baac9080932ca2e0a01402a79081932638a9322580f1e841c6f2840c4c9086199a1072b09a0e2e0866594bdcc340ac098715148162882ca4436905c290902c561e74150540cba0a886bad78e420ac9f320366d2c25a155609659d944030f4870d2b03486854b9b150a4120310c091d8fcc8061585ec432a5852652795ccb1cf41700c5412144a4078f02426a26c7c00e3cf484120df36024cb28063780e8424341406b2956853283602d361c5612e1c564f12da42b0565990100341d1b2814b2d4886a228ca343b6bd92632aac0bbde5d19ab08f80dc3d1b1cb106c0b291945e8dec060430c1a1417408fd089d51821a89840c53023e0ac0c2921bd80cd88e6106d0e431465796025581a81cb32c29611bd0d4401985545130a8c43c7819b35152537)))))
(br 80
(k 9 16 0x2a9b108010990883299b0df36820951c548c0a104a26e17108060b022182419819362585c84a64c14a38148c1080a214b430483302842960610e6ca64c210a51c430523db5b086212091851208316b0512c2e0521435b03e666f0620a5b0c4175b214381014460b8556c5b430cc5b431b4500a965b1022a18884940cde4095eb68626d2408c2433707c2a2124cd20b0ba1ad84325094dc130a9188606c942a24c47b671b4a1998118aa385834a1c18798320d0c8c4988f6cd2422eb6d604c0a175b0d286178108c198db48a9882601c0861099981c5435ec40848b60fc09262315048593605c860424c2c7c12b6524d8269b2508c5404c82120a0b22e62420b82c66079cd30e00c1a01c35ec4341231a4317b810033110c7c310981054b7c28de12061a0a04702c290c0c52c384c981600a07c68943231c6860138a8e0503695ba113a42130344720ce8a88e4103462424a00a741a0a2a8108981998260c5f50e756c1725c42057749b4b41230353610866060d8105204434113b024247016864d9049b830479b834090c9882214184d030523db2149a4307c4d032750c14155340c9735e750d040325d0c139d21695b6b01a06a0918814310da41050da67481035b086d6408183e030068934f2a1ce826a58ea4d85030d05a1084438116c829b059a743099a7436b1e9082da190c08582a2107a42261096c140512ea22a2d8c56259218103076b6414d816bf36dac7a42064b643025211d022a030d35c7)
(k 7 13 0x2cb486859691880a9081868c8a19d06462d24e804855081868281a194d83b01b48a9782f2ac9621a88ab580d9da11049d1522c3406b24272e056941fdc5cee789b41179ba9713b1e1906d3a435145898ab5801cec5d0b49180a01c1b5651210a43b288fe59e47020281a34ce84b0186c28114b1ad3a0686421b57cd702208062140c34146b811a476039da17d))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x10000042004000000000000000000000000000, 0x104b1118410010410000000000000000000) :=
(br 70
(br 96
branch236
branch250)
(br 64
(br 128
branch271
(br 108
branch278
branch289))
(br 58
branch319
branch329)))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false), (160, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, false), (82, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := OMA.Board238.result

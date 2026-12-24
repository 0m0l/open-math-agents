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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d3d1d0cecdcbc3baaa948e898882817f7e7d7c79787674706f6e6a68645e4823211f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100d225c9cfd458c4bb1ec7c6cc262024c5c8312822bd2d292bcab52fc12cbf272ac2b9c046b730bc353738b432af34364cbe96ad2e3d693aa652b33fb833426c3cb2b63ba860a9b05c9c4473a041394043ab9b67b18055a47aa3508c9d47ac4b4d84ae56633e4e5466a28a9092629f9765984f4aa59a5aa1617251869353455749755f77999e5b7b6ba759918b8f7183855d8d6d8795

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
private theorem branch0 : ClosedState 0 238 (0x10000142004000000010000000000000000000, 0x104b1118410010000000000000000000000) :=
(br 134
(k 9 14 0x50851378501e3382d08e84caf8f8da1f98e166e1d85b9067ab5109c27515d19c4e208ed085d8507d433708c86896d0464f7d5d27b94919d325d358f2648559c042e6653414672e482ba9270974ce41228fc228fd343ae620a4d088a3f03c3173063560b720792ade55828a8452f13dcc4614b42649d2a9a2649d2a221e4445ca6e38825c84e95132e4822307325a2e71c261fcaa18b9c71684c8cec1d1387c39a785a1d19218e60fa7d3d0af40ac5a92ce0f89c1d675d4507627193098e43b304e3b996f1257449a1410a5271d9b86e4c9b4b6ac67cc8ec430b84616a68293af85a1f134160fe78b49d76e4990264d6f5c968434cb7ca9f802e7a551c32044bd3c1781684ba2ed28a724d084d1913aebe886e65ce391849a790e94992789286565289a0ca1b9b1c8cb91ccfe9e226ea23605895265bc44ec111250c1b0521c8621b0a9c49410ce928a3f1da109e05b3a64e12859d320a3e07d260a4390c2c549b888d8324f0fd9d3220cce92872aa2579144310e85447e2895e3f255469c876f07d434128a4fa832892861c4122ae47406512023a5a124043f168aca8b95d338deb99911c908c1b89082be2d0e88ca94fe10877d4154a199c511726f114199bd0ba9e2e5742343876be244391be8da99c706f4faf33a64495d951f2729)
(br 139
(k 9 15 0x285c22be0f9b4b70f83ae938223f08e82549078c4205f241125515d56684e3175336e33a640ee22ff8c44c52fc9905b701c5dc51fc0b6ee20e8b9325d0034ae3751159272d254774a83a072d172bc058c80705c5db8fa5544cc21af82a4f5d00a320b9f83f0ce48fb5254b1432b2ba0e1190cbe2182c0a9e18ab75d18b122f160eda2cb8c426d05432b75d2d7b0210719bd9324e218cc8e08a56654433039ec7b052944326a54cd6a11d0c0a5ea2038f63e4eba1ac0e7f452a5260a0657402b8e0c47324e5a138272d27c4233956f5c82107084cc4ef67e228562d412a5442b0f815a6038862702b3a88664341cf0644d21816a44302a0b083f28904ccf20592a35814b7841442e545a8ecede4a80b95e12545a8e790b41d668421228de412c8b28b423fa885a7e528ac222d27bf1b1052a0621b4d08c6864171388d1dec0375772ee1571adf2a0b89c2f4311a45930bdf427a72309a277d2a442860ef67e0b8314d7d08a54591fbc87708a28f81923d29dc2283420c4310dda8c8510dd29dd1c47146949c0c5640b6f451388df94a3345862038cc5c84c53f95617b94d1ce6f4123dec01b518a28323f368b90199272d3b)
(br 133
(k 9 14 0xde46a2dee14a24ad086d7b254a49c0ce1e84f613948f821939b8fc0f888a4850f89dec3f1bbf0441103292663e14938218326692ee37420d8220de22be66760446d7b5f270761b19889f83714888149899844211b0a49f3c21886729099a4bbd0a3a083dc38fa5427a48ec9c0417a44640719d2a54077b1ac1f290b28a0c48e2b43411ba10532a11c328603b1d346d440f03e1f721b2e42f1b430fb729b0a2c80e951b1b2b2417b09eb203882439b6e53dec3c5906e9ef60641c6c6d8f6929e523e4eba12aa2855d2e4f67e06721a0a4bba56840d8870a3d86c9d74b909e4ef67e0e284cca1950d9721b2e436865c81b43084fa66f67f0a5e08407271b0cc9a2c866827b1ecfc44edb413a553c045249c0f85b901f423592a1f0a661ad3c24a353c670af66e088871f0fc872aa235d08f6284cd1c224d1b10c22873142237c38df2a2492b8a871f4f272917)
(br 141
(k 9 15 0xe87c1d2d0449ab207c5ab28a510b426ac8b5140fc64ea7bb71f0e36e388650ccf29d2689a54d511b0cc3aa95446c3f2e4d61b514d06c7614648b74d59b90756e0f2d14a9a1d0f948b945d295216acdb9723f1f1b0c73f790c81b06c6694a906724c959b71e43d35ec9c228787d0a1e572a20f886a34a111686ef6361686cf60faa9a5088d9127d2901b910ad4bd8f8f62d0f274f052515f86e2c8b22cbab3a29d8885ab90b4a21d88ac8672c88948ce4d076ce2292044112d590b3722d4909a7919d6432221f295d2708a5a2e9480896ac8a42d49124110f94ae938e8084e10c28b27b021277b3f7d124e62d152932d0b524578f9493e36976a5ec9cb93b8b41f7b1b4f0a21b1dbe82e5747efb0a86508ec3f8506d0a9e42661d8f6290d876fa0b4776eb24e221ed72fa5c93ca724836d915ac8baf609cb407c2aedcbeee85d850a5464c6d5c9d8ba0b5f4cc14938670a1bb900f0ac1f4efa4ef67e9a1987d11290842a5a166e40ac0564b40fcf94938337d850451a3bdc88a591fa35f46c745c010786454a4cb4509755e3e525f9b4ba0fcfbd8195d1746d2eac8ba925a1b4b4b1368c4321883cb575ec6d294d271642e549343ca92c85ca474079b84d0f03c4e32ba2e85c493c815a9498c9343cb61422ae4b45f2e4f6ba39cb4428caed487b3711e197b5f08ab9cf12232f6bb3e175640caea2c98f85a5f31c5a5496a32f6ba4e0c99cfa2e8b74c26d28b564770a4b516847f2acdc638caf84f0c8f89e843f89c2f85cf5d511b05)
(br 140
(k 8 13 0x7b5b866431725a9a1986c76144508a8b3308acd0817b1cce14b721c66864d1b510b451136e46c595c87ca4b70d8232d63a6bd93852148de865ce3a683a221d8371f4aa88b25107c4528b7cad087b3f1b87614cc291421d431ef1d341bd647e5a1d19c5d33d087e760ec9d2aa252220fc955d511747b3f0fd72329e9ccb614950c4b49516b3d08853f508b9732d3b337d1709c433b135cc4d0e83a464310ca10b5432a112702e61a11d672913446435fbd85abf2fcdc2d149385a168a49e545c938e3450442e451159ca684756404430f693791b06cf62887d671f19cfac73d9394c38ba0d9ee141f48dec524e2ea14b41ba14d0362d8502e0c934aca4592da11d05)
(k 9 16 0x3f855f89cbf429683a27074bc375f875cc277f1b1cd7e1fc289dec0a9bc3b427b8549ca43706cf63fbf0fc5b0a304366e0ddf8b4bd29270a41f159dc6c672da10fe27370dcb4593ddf8b267198fc290e74a5abf99e709f1cec1b064ed427b2157e2fdcc8907b9973bf19f39ddb90e1fdf82d0d9fc28ce894c85a1baf999d9c26d0dd4ace0d8a45a8733a16f2fd423a0d8ec50f18766e524e8e821993c290d914b726ac96e1d41a109a36a25c80a97a28c4b49b0a1fcb4821b8742cbf9685a4f7bb70fe9e1d07f4f371b18a629ba7bd8f85a1d209493ae8a11d85e366621504b452168a5149a0a46c742d1b82951054da1079c4a94c399d0b7934292c85215411da517460b799873114ccb4ed9437264660cd329e6e2d8506f992d149dbd81b3706e7f1b1d1b4a58906763bee2e096823afaf6245122724c7bd7d0dece29cdf3273a1d9ef53ca49c5c124545c0c82ace3a525108a3f7b0edf83a3397467492dc172ee4ac968b93f092ba327382496574b43b9213e2c559ca49ce31b89a2f9389a0b9396c487b4517c9efc6d268821b72564ce9927293b01))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch6 : ClosedState 0 238 (0x10000042004001000010000000000000000000, 0x105b1118410010000000000000000000000) :=
(br 138
(br 152
(br 115
(k 7 10 0x1fd3d6c9c2d09c271bd8522b69e1eba0786f732d064ec5c4d1381f671d07c5a138b41f47235b1e43e76020b807b71382f236f2d10c9a08cc403199843dbcec3b0c83e0207c1c9c469b8b4275d0f5b25)
(k 9 17 0x73e80793059580a0103968355b02e051ac49581e23808627508e9f926f1719c9314a1ee7927903d3d126a3382789b515807a524e243c14b53417076320f411f4ea0b8faad910ad0b4743191740a1e3e01f6ad188b80e5d0287969981e770144d51864d40f612286aee7382e1e39c3c140e3a80c49c64709c2c02d3d9e4df424c15340ad147d7e32e6d6234e37d171acd97e1aafc0ad60f80806a0589a54d7f0f01c564eb603cd41854bce1e0a03c14cc07ae8822e24c3c141c892dd663202a2c47268bb380968e82d2703ad613ad8b43c0fa1874470581e193b6f170de8e270b43c6f07c1f1d6b1688e0b191d8ba786b0c4b721862ad6f47e7170b43e058e8765d0ed1cc4ad1583b43310e95a162e32218ac5a4e16df45a170f4101d15b58b45c4e6083a5a2dc9e5a9a1e0a0c90c19730731d192d832732d89134e6890464ef34e169cc6996e48774f46064acf20503c4e028dd1f0c171e405232700a461f4e10ecd05f4d40c018289a10c0c9e6c379049c031f5b01fdd1ba66de8676038cc0f9d83e0f9b0ec6f19033666701039366733a543136de1d83d0c6b05314476f08c141387d6c1f9b43a5037d1bafa4d2d97e171d8c9ac59a1808b6019a806821eee16a0f07f8b6056d0149c8c02b680afe661744e05753dc3e059307062d60f136338a0c96e6f02be9181968860f12603b726847036f6b0640c88c0dbc23472dad25))
(br 134
(k 8 13 0x27268742b0ab382a4a00c2ac22fb6b628f2021685b527d05a03270ed1cd81363e32fa864d3b0ac3b369880a30c999c3c4d8b93462b5828188d03078060a358c44499d343cb5363ae603c744a1593805612d02a232501a89142d24c6b028185a3a1e3f806fa3f914ac7f2d27830ec08c9624fa3e0a9232543008f2564e09714790821f030a92b5804b4640c8180a0f1d735b)
(k 9 17 0x27814b5341cc5c0a5a660b5742d170da5a0a3a054465a03cb56c179fc0a5a1687998c2511444e266d85c416103112862950c4c610b819d8029181886738a286260784a8789f0ca50789ef76cc31ac4f5213de85b2ec206deb6498836e02ed637e71ac0dbc0787a173b6f1066d0c073594a6b3b08d263b1687ad8d67f10cff4a08c0cb414cdf44595a95370f03d5a07ca815ad6b171844b83cbc0dc55842ed60a83db80f608dd1501fba06d6c23d11c7dad188061e2ede00c2ed60a83939681af740dbc9a07e550c7a4a8b83107a1935dcec7701ece412d1bc860c584dc18b09386ea2fb361385b2e0f1e83e7d07c7d4b83cde54236092e018543dac0e5ac25fa5c2d208828a1eee08c7cee7d07e55456c6494238ef7e051d29c9f1f78e543709e6f4e2a0b8078bd3a680a0a879dc75cc0f1048b2e950c44e453d03c1de709c0a19c1495451d156109a621d1343a950f17592d0955943269d851a1d48172d59398ce8da7013128ca1819171d7d9b0ee5da911564064b5341e969dc94451d0474a9f95a7184ee0334b4ea24a84c131de72a428d98ca1bead8080f82818030f03c3a01be8b83a0f0500ac24a0945e54cc4d018031bd345e541188666c20cd3403198c246df2a4a76008940512998020782ac85901029e80fb72681e3a199f40f4505014794983d14941d094c40cc15cc3d7584bd3083987b083ba6ba1cdbc330ebe96439e1b0a28b9682d018e9b7be819342b169a66171be8e8b88b7d19cfac22d259b75)))
(br 114
(br 92
(k 9 16 0xd53c7d2a0f82eea35031f406330d4eae6952500f1fcf0cc074a144163e3b0663e1e2200cc6542505cc4030f2d00f7d0312a160781c385a368191e2f02e620f2d4a99bab783b058029e3e0b83c0c018c94a66078c5cc9400cc494032a871602c061141095033bcd0dd036a888e60380df45a170cc03b311410621687b6edc95170b5c22541c1903e53955266239a1d85cfcd3518b04a05818b851cf03c03c7a8d28da331100c111b40c2cac7c1301844b41707ada1618838163201cc4517f1395c3210511708a381e4a02e67628f033c3176d1598821159444c51751d866159480c5c1cc1e3cda632a0c22e563a8da2e62338cc061e5a9a05c0c1a81c940f1881d28ac17128d4065a0550f1e0a74cc2ce69806c20787dcdb4442b4b84a0b1864206046e607b70e6062eea0840c5939838a444c654dc1a8c262064e66a0223888f80e00a780615470eade9a0a46615a5111b605838a545acb6e1984ac5c4d10c66ea0b81802528b87c443c03029973d0880229611845dd47319ca4d4b4870b404910170e01db04c190b3d016020081c52eac262008c252031a722610b170a401038e159339498819011f11951d)
(br 117
(k 8 13 0xc655440c76b510bb78f8260c874676f17950b07d171d4a8621f19cb41f5113010a23e2d4a82e3a2561c2d0ec632a7a0f8632aa2087671d4d067190eca998bb783117098310bb7ca87a254cc5c7564076622b43028f8b433857529b2a0b82e56064c42e0b8fca8ba00b3968eb0ba81f18819009682898676b19c0047dcc57526199c1943d4be8795d3396b08e9a827b085eb32a0ce2f2a2d4d19c46a8dd5640add5ce15672d1042b338ccbac259171d11)
(k 9 15 0x108f8140c1d4420e031a8f85c94008580c00d85f41e67829a8e86243816750f21c0675111f0223a030223a0e12874870b950170e1110819078581df6b45c05006018583d4408f1e0197ed85ea2170e3e31c842601edf0e37815f431210303c47079882e3aeb4a05c841602edefa2103ad6b331265901094f4591100f1bb7be81883ccc5c8410998881821028663a7a114843a22078b84a0f1881e313d0744a339b5342536818e6028e80a730f33176f0c4030f12a8a051b474f4228781e421d1108a6f109880610814cc3c33368e8bac88b1b988661e01eda063301f3ec1250947331956f01e2b174d19c676b1fce707d9daccc47f08158f6702ed6660bb6ac8e82b6b09a2b1d17067261e0ac2ea0ea5c00c75ac670119c15840ad340a016a4ce3ac2e66a5a088c31a0d4dc03dccd50c423e04c16021aa3e7920db934440585ef48a423c8e63e6a2ff0167a0590819c7351840ca08620f59b70c7331f2c9088ee8da0312825036f0de21031abc80f219bc368cdbc840d0411044d42b45cc71121030442c7df422ac984172c89a110cc864a1f61184b45923cda456f0db1a1b8fb0ca9889a03294941f1118433452d0f753b)))
(br 98
(br 102
(k 8 15 0x10fca86e1f0dd740a3612a923cbeae9380a1743e2c053b8446c4e398443089ea5f48f17ca8f9284e186797d275d06b4787078285d05122fa47272c40a3e4d8a79f0f37250309c5f89c441f13caa384e11a8f7e3611ca86e45178f808580143c98fe9b5eb384a00422fe30cdb384ebb5208ac85fd29ac4ece0f89c9774c30cd1ca519a6c646b13864528cef51d9c278079cab2ac7f23f87cba056112b4a1f13deb381c1f25a90c22548f931a2689c1c0565f40fde90898031dc7708879b928238c818046b05352450534e0a76ea70e961c1904e945881b99289e03111f134292b2d402e797a384a17a781687230874a4395948f8931190e952e6e36018a42900c0314d4d2be8fe0330c8a6e56018dc3729112735)
(k 9 15 0xa0e1e4a6e310147c2f0176237ad0e61cc1ede17623a97ca8b8060acba4e1649c4705034907d490518807d286f5a2e2c45e422611dd48703051f336b0110cc0ec411371700c1b8899a382200c846e8e0197d43031d4061133172c4cf2f130dc730c80d0cd47c1980d1c4d0984690a1818bca82f3302a6e8b02b1e0a9b9899e951f070dc9543186fa42060e63e863735259b08652b59cd84372194a95470dd740410d34dc1926a1c8c0fd29982837111dd5a952fd2b1e4ac5a28d613694226e1b93ae84da53b802191f4ee9e3e2e93828bff711f2b1a177dc23639dc14dc4319c866e0650c2f90cac78f928383243935ac4e11e562f23d1efc042cc10f9ac0717d820515a18566b02ae8210711f04216b0299da802e3ae9dccf4d8429b278950c0b3a998f86621c5a3978429b33c2f3582dbcb217cdb3815d499cfb9e2b67d4ade594da1df898322503e05cf470028607d0cbd3c5d174499291d0cbc0f8282f8fa1d289a571e460878736268bae62b4937351b0322e0c9d419a6c650c4c1705c26de220282c05a4a6c678c829a80a6602e1c010acc4058c8ba1854b09664c144c7c0c9342c2237935d426ba80856750885686175ad344c0647c73494da19a83e438994a1b95ba86e10e339e3e6a0a36064220895632162e295366217130322e0b9366201134302226008665d75174d952540e26a540e10e542c222e2490e4d63ba828cf67014db028f8fa92866a5d2729))
(br 90
(k 9 13 0x744e22088771b0b014702d0ddb9b8524e4685a292b4d05a661b0aca4745c149592e5a773502e5a1b018172d0dba8972d1486cd4140cdac77b6168ec1d0b43df45c158f86c9518ed61b7d470ac1b95052561486e55f45c2c3d0d87a158745c954b8dbe898670a49c8a148b50403228364efa8e2099c1b6d19c826601be8b814c3b1df44c44110b46c290d8b45c330f42e521b12e3617339682bab780b1b05222104846c4c43350822235076290d85875f419ad46c3e148cc411b1a8eb583a07cd4a49c1d1abba380229c046c770fa41971b13007be99ed81eee06018741d1383c0f732d1267d24dce5c6c1b104ce3a526a0b9e4a8104457d2e365e045bc02350ec11270bc6d0420888372abe33e451a3a8e4a92abe018b401c6ca95818642071b2a1e61b4c3ee1b4e4436958c321958d1d179b)
(br 74
(br 162
(k 9 14 0x6c3b3dc6c5a2e16c5a3a138b654ad16a56dc18a68745c7d0c52e5a9505eb46c044aee9f42d1886c3e1d17394b67d011f40ef1a7f74768222139043e088b64e1f00654ac2d04e822222c0654c4951685a0b8047cb65608a54d6522d938e8622d0745eb5246d828762e16c7427d9352a56921cc1907ae968074f20ad81e7622062b4d62e2d31cad4aa18d83aade32b42d610b95a3616cb81bc90c47a1704d8d2b568da1be80836054bc025a0b57e5e6a80ad89a1d2d94888982d8893892111f074521047d6c19088044236560e83a375a0644e139bc44a4159387d6c198a45c26011b950b0c41d9517e0f0ed283a56d617e62198f888b51b8031e632a760984e09b78885631045be542b08801310f82611198bca8e9482213002d63a0e84d2b1e028620f17330ac953112a11730f5d2d75)
(br 154
(k 8 14 0x27c44fa168cc363b2111e194b8d8360a474b78c8f0c9d898176b0ccb43e8c9d8182d6398e23ba0871e3603d0ceddc19bb82dbace09866060e88beb08520b4c47dad3b017ad3315a25332d15a42113b030ec1b2b06eb42dbc3d02c030583dde1ca54b86407270dc4e2d0f0763e470c89efc441f06dcc560664a270d9b8ce3e220d8440e0881968bf1d02c6c1eee420584a0e8781faaee6a1384e2d0ff191c762188cd42d138441c5f93e3f0e270883c0df56c1b05a62662519c2719c87544411138e8836a886d5011d3504eb656b595a1cc64778c56b58b4b68e188df5a76060747c2716c7c44271f4743e0e90c6cac5b08e22033b03ace0ca181121331b770741d0650c47331bad0b49)
(k 9 13 0x24895290532a362dbd0064206c1d26b41f468e866199687842254ad5a9205aba92088856c0c04e532b0e1d8a4b6221d96c841d8a45cad6b1092a4e92169e1686c0d8ea48b603ceeb64249031cd8e1264cb5d41401e5a2e568dd38444202a5a953156a483b169885b5a0452a931a16c843c0c9512a2d0f170b476222545a620f610b4bf088e65a95314975250e65a3b05a358146e3cba2e90c6e8dc48ea77730b42682f746f1e4c2d0882d2b18b985a11751cc251687cec1d2977676104e3a1881ba51d7300c0f9cd9c741d2909b12731b2b01719e1c323a52ee0a974134c43ae6ce5a920f92ee61387cac2209cd65624dac74730f4b9685a1687bbad9a87a1705a663b148882919e1898fa199c6952d1d9c6c31b210705c0f85c5a663b148895a12bb85c170f8325a61948ec441c174e0adbf1b08b38ad1b430b52aad330131b2b036296719888331b14ca8375a160b4f416988b8253311756f0943b808459c26e385202fa0881100968c41d56f1b38980eb3c3844148ce1df467010b07c0f9495819bcb387608948cdf4c40b52a66ce1e1e4b52a0287df47d291d7561e9)))
(br 154
(br 58
(k 9 13 0x2e164382e16ce12a0c33171d82e13058d8260b0894be90604ccc5c767082c3b8b4cc4c6c841d86cce4212847038d90807238d8a49c0da38e80f771484216898d82f2e78331700c144a02ddd9c3b85d1806444dc4e2e199290e0bba066191d170280319199282e05064664b5209c291d1709c940306c52331305e57d6104a0f0b99847110c42e42760d8a4094146c53522b45cec4c210428e220c44e225213844423616de00e03252d0da8e0ce5c94440b5285f889b813a5158163601a1c2f1585888f826032d972109487088141f304b41e039cc44940c5293822271fdc63b1f16b08e3238f8221b0cc94b65c4df56c0d8442d0d938362d1d1706c3a0a3089c94251385c050f014cc0523ad84a0b8c4323990a39d8180e8d836ee0f86eb45c43199cc1b1496c4e220dd681d1b77470b49)
(br 50
(k 9 16 0x2a61c6a54cb813948b65c330774a8662438da07a91d7d0a4363e928440daf8bf1b14a945a6206c332d259705c5a108dd6d485f92a945a623ed69d836e1c223e1883e943e9ac5eb4cc7d108250785ccc44b46e9085a0f05eb5f4ec0c29022199b65c291dbea38297d5dcf01b87088b83b177dad0b6f02d1d0595a7d13010b417168fa776e0cfa41ede03d7436292719c6647098e88ac806019280306c01edbe85a38323303642037325cf0664a43884108b9883c0c274a00c264a0b866070cc0c94c4030f2d1642de1338324380c3ccc6d00ccdbc164de2fba43be9b82c86db51c9c36ea9ba66671ee13d533d99088cd81b0e939aa4a06474d4f70d6621d190300f25070cc3a160e83c3336974c43337936860f0ed281be83a03c941c430646c470c8e858d609462867606e60ec528e11db4babe338ec3c3a06f339b03a50213343a38941b5dcf110d48e1705d0300c3a6b82019d9883a330f8446a014cc315d088187968116327606006336f1f10c6c191d0b170d62d0325ad49)
(k 9 15 0xc29138704c045f179c62e221ce8cb2308670e116f058a519b789cb81904e37610b819284e01e4a176f0309c4e1cb30652e0f6f14619b7819b88e4e23362c82e160a61c59011317c5e250745c440b06c012d130a3e11bdb46c0e89948cc465c250585a2737d20da6cb61896831610bb1c0c7a16ea4060d8a4b616148de1603c7870ec171687825612952e0f9b370b4369b2f82503616f08f360f01938072d0d8a4744d8c83abfa50789d6c47742c8d844431189f4d96f74cc94270ad470ca189c6c2b46c530e3a6388858c20c55a2e053305e6c055b1cc43029986607a1cd89bdb0b85a168ecc585bcb64a0c41e5a3b03c4f360795a252d04a666d9b1db78740f5b110316c2ddf8d8a406d0c642702874271e85cad1b43590126c661b10c662180dbcc55a4a638889be9121b01e5a661b96c07ae9388862010c43c156116cfa2d272501e5a0b8885a088b938e86b2703c8621939285a0a138432c82e058337b0ee9365f0cc2d5d6109c5ab633821385a27250bf182e9b26e94316b294224e8e0b4946b473b030621b03c066d984449d7443138741bad1709c627309c448b35d6a385a48430a4363a0d8a49ecc10c6e327608746323659a8cfae64790ca5846d0b56e6e0322e0639928fa15d9a8c6d0c5184a86321474a86524f3613c051381875b40080dab1203ecdcc0d8742c3b037d43490b41b079fc2b0e8061e5ac2528ac2b2d6b0192d08ee8a523c186e32fa00df5249c270da271b2b9b5b35)))
(br 162
(br 50
(k 9 14 0x24938f44d8edbc3e221606e27dd1102c139687a486200e9a272d0f7d5d0ea3a88b38ea115d074950b01801eeb79363e23665681ead2101829950b09d6e0392a16420ec67955685b7874453c951683b0f0e8881116a68311699d684d2d1387c3c32536343e3a0e26e943b95174b4431d255b26f0f0300622ad0333633864a6542df45c2fab46c568d93467111b41b431d171f40f495d05a07edcdc452a33a3cda19c452a2d171d751cc368ec371a6a8f888375a4d876542c0413874a40f2d03b4a2d1b1261e1b0930f2d1d7501ed60ccba1e5a060a254c495569e8624d9372a2d1d568b95ac71b0c43a10cc43afa0d82e625a0b4522350c2b366205e6c76542d1346eb4040d9697c018062917a51bc425a37884532a6211c062e0a4c42917950f42e5a3aea13c76da134c44e3b384ad671bbf02a01312942f5a5a339746775269482e3383eff36291d1113)
(k 9 13 0x5c0a0d85a95270b4362703c569a135f4745c268782d0f1d0d8364e0a255741d076b41913ca8b8581e619391a0e958b84e1703c2d275d4f0ac26879681efa0a06921881e0a171240a170b42e054d2700f492d1344e2d171d4a8fa0e814b443ad4a8d82b1b09c36171d16c3b2a16148b456a18144e360ad8436b69706d5a3085c3605cae6e57a4448da3a172549a37921889c0a3d0b95a2b028da1be89808de150dcb6470103c790a8b55b01815490f6127004c57426874ac2726c7606de15170044e0c8b61d0116c9f544d13e384e5b1513111ac62270ac623600d2a0880c3c4d8195822331d7d1704e561b8524e220a49e54338b8e80803170ec361110ca4c45fa54c414958b97e3716046fcda10efc6c9c9505c56114acd8a4744c0eb58261d29074272b1b0575))
(br 58
(k 9 13 0x4a3d088753d089484a12c78dcb833170761b37250360e0a04c74130382e7bb80701028110d9089806130892ad8220b8ec189285c0a36028956c84138051c0761c42011b044a45c2c11439dc16d3c44271496e1f740bb78ec6f1b2d9089852128146c3b0846c522e0b82e7621c5ca4218a44c4388928146dbc0d86e522d171bc3e2692a6e362d2506c5a0ac2eace1282c1b1304cac2505836263e0d8871b130509c3a7b8da561f17037ee0d89c863e4a3980e363a84ca413019d4cc1584070940a368bb983e765182c02d1838d82e3868dd40e8b8141ca401ceb922e01c9b924a0b8f814ce9c3311805238b822253b05c0a36296703629170b02e1282998ec0c029985a171887cec33089480b14b390c0b330c63c6c4dbc1b0881e1b052540a198443c052d0f9280a16afc220f25030fe1f02895841988c0a4a0d8947e5c5f8f91c477f27135b7d)
(br 92
(k 7 12 0x138744c2d1d59c12a189c171d7d05c26250da2e2192bee1fb82e0c423198786e94220dc8e549408a1c111d67094219298875f44dbc1304e263a9284a1e3a8eb38a811168d8621d0452a168e0750c66670842a1f0e83819950b1708421f72547c2a398ccde1cd0c1ba2cc52edf46ea4a649bc2d056562c4e1682f2a111d13cd)
(k 9 16 0x533250cc53b6098668e251109421fb87c4c0a360747c1f0a81405732d0863e767b83997a18f82f36af874146c0519c741f71a1949a8ba1b0d4ba522e9985236822753317086371b10dcc17168da863a9b99928a51b149a977dc254dc4e1d052fa754315afa4aba998b8062d0ea863600d0dcc94133e8364aba1b8b42d1b1b4ce430eb984e52a1874a4d47c270626a6e2e8d5cc2533074ba35291506c1f29198371996cb8071b01ca4a509ca4d57c1d694cc3a99968782b08151100816874cfdc2a2e168cc36033a854940a0dd841b30c782995094b65c1343a0225a3750ea2e0425b2e752501e5a0a679a0742c250705c0c1d01805e10701426815b45c1f11732d011129b8847cec9508934171d07414a41d7245c1b80e9b924a0b8f80f2d05337d0b40c4b452fa0e3ebaae8066d8e80a4a14a6e3e76014bc056d0e83e11828a36d1da51b014a51d2938411829289a2702b682a620f1b474b4d69c170287611999282243844ad4abe8b85895568311b29870873167110a4312b45ccdf44c06c523ace19be82e4a988983a1b0500f08d2a54cc313b19c6c95d4130b46613250466612aad33170b06629310e82f5a26fa0a46605db0b4260cc5c759c33044625a1697c95311b2575cd0521b8706c5222438362911dd025032d044a5f4189683a312904a621d1b755d6f))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch27 : ClosedState 0 238 (0x10000042004000000010000000000000000000, 0x105b1118411010000000000000000000000) :=
(br 108
(br 97
(k 9 14 0x10a1b0b27b1ef5eccee2249019431b4a8bf2d0f7c26b832f6863695450106c66088227f1b1fccc84108fa330a860930a1b16dca68b8531c4a2422e7541bf28cd64b9639088c68289ba98864ce47707d2411ccd250409e7f368b5bd24cc3bc68732d494d1702f2a02ae1253c371be8c19b7a49dd04bf1b8cc72114f6de5b418d06628c44e6e4e70389e22c650cbc5e140650cbc7b6d17e9a0210cdb163f9dc334945411b05c17008d88e0111d04722df3b1c447c2c358447c6b889dc2d8c884d60f492ccee3e8deb9b32e4b6ee2217e47316f49454101e196f1bd340ca08410b6f110410c4ab1fb9b38d2e5dc840cabae40ca18847c26dc84d53066320f576f7d043621cc3e322f83d1dbd05245c43032864d22c9adf461bcdb38dcc6908330f08316321079572422272062c94442044b5ec2296bc87f1fcb5bc59011081fc4514b5ed04032384323af91f7242088a639208c80e0ca1bd8864316088067206ed41c00844c6fd147b01c0422b61085b08bde48022110deee436bd8da2fae0c49e477b1644f22c8a5b077bc916a8a5b01ded04bf05c04018b909b6457bb97db38d0045391bd808c8672621710c9efaf7920b5ec168cbebc8190089e193ebda18f64200ad8fc99162108f31bf178b5144d109169c7910c7d842f20c16198bd583647afcb516e416888056c2f064430da6832e20e5596db46d2b88a415b2d7b7713)
(br 98
(k 8 13 0x1880b499c8f82ec98190b0641d26c44937170920dc5c9339331f0cc1f19858920f2a05c846605442254ad345d240dac46816922e0980e03173105c26021978dd9c5d244319c6858f94677018cc21135f4ba034925b908b072507d09f4a92ba05811a5070114a5677294022119c689cabf89201602928e13046064432a0607492500e024982c4c099784206628392c68fad8fa73864a764ae53d24432d8b9494524c92ba0224893727bae4431988634c446af9726e24aebf8b68b23cb71a3e4a24a345b136fc042c044025eba1f4420e2e96cbc21bf0ba008856cbd7f671a2f85b2f7f0bc7c7f3eaec98335fad45f725b77131b)
(br 102
(k 9 13 0x74114ac04439dcac4e54250a67b20a4ae85efe1188e3a3b8660710ece3a928216178b93d97bb898d8164701c072995c8292ba0392c281b01e257d5706138bd928d9115fdec6c4e4c45164a6415d2546b228a928821ad0419532503082d6010d6651bd8574014a80d1c3c00d2a7b6b0fe846014725574915c1b7b0410f57005ed1c00c7b110f4100a289514e0c03ec88220f1914413ce6bfbd8d89802358181c8f07ab815cd2099a4157105141fe11464ca2b87c59866105734154527c1113417b25772d01602252e4131ac2dec7b0bc0e1d51cf8a6579504c1d5180858bfc1ed7403039284e7c032b82f137b470192500abcabec68278742c044a2b952a61c7351af6260e20bd0c6dec4c7b01cf64aaefb262b82c5715cf6162b8080300ab87b2bb785a0a380bb901c02ae004419f7183865410b7b5d0326b530931b5338d3ef60e0c85ad60c98ad606629acb31907166860213ee3b3077b5725491f)
(k 9 15 0x72a6c23d0ba47574905720a4ae8e4c40eae8d9461948a4d5d49110225a01c446c370dc1666084cc0c532e4661b210706c743700ee4071b086162b9bbdd9c68031642ee45a0e81c6e8c7b05e199bbd858367d0754c1b2107930560cdca693e411d2e453136e482458325eba3686438646e3390c7b374f036860e268f76e1649b6e6e661ac431b411a6ce41b91d0b00fc8759c1d0bb903a1682268b44d0eb5a98186e2c86e2d453313c0c036f066f6863d8ac3709ee65ade9aae922f0a3d8d60b8e6e42f1b843590650ede72f6165c808dc859c8968c17128a61657086370dc1743390b7b9300f3e930cc036f218dcb91d0b02eae65168710b85dcae82107254904c089c42ce4712d11c4385844e5eefc210650c191984f27c443dbe8cef8cd264207d192f854317124533d8e732c29263292861ee7d2a9334d7271bda49bae84138d2695104faf7c2299ed74dcb93da549293212e424af8ba5e4a9ba985e377b43250657e6f124065edf441495d0330a2e86160fa86f60cded1c6f14cf686162c886215308db509efa5e86f7261854d727b77131b1f))))
(br 140
(br 152
(k 9 15 0xf6223d8d81b07169ec224ebe13878071988a5544070e611075d254f66e2681c45164aeba665b0a088b42d438449c5d4a80e5b0a3a10c51278919c2d591cd443721bd8c82903f120e2295cb49e542883afc19d446d3b075f9b8ce33a883241c657407675927110227b195180ea3a72fcbf064b6e4295fa8b38291685a299527574d19c2b08dc9377e168ba13ec119f67b9115645d174b40f948b6555c9c74040eae80e175340c36a22e4ae3e5f95c070195d7545cc2ec280380c670aba4559114428ce7c9ace1361576e426938310b8061ebb0aae5a06c7c2695efc075d270af7f0af60a2144e5f0ec4e2bbf214765d2348517cc4eefdcc851dafc4417f829f672e9380f18b3914ecb6e45d03c8c919121907272d0460727955702e938c838cc598c80f8c83aeabbd9281d16c281d850741d850ceba4f12428edcc672e87385d72db90a423019069a35a7c0623046f203125a00ca83a9b01473890188cb614734a9dab86e291340d1215d46292ee4b982729955135)
(br 160
(k 9 17 0x53010981e9885cece4198b4a605c17332d398505a3600236a6524eba1761442ae82e722bd2a72d6662fc4c134aa14e4ec09af8052b4aae8d8134304c3e2e8d8292a4e52a2095330d80b86c740aba5b0a0f9d8fa35bd0eebea405158b4fe9c392b8330d8a5459c9508e8636270e8a60d9f97e2951132fc942d0537ea203c365a7e0a1483f1699c28358f9980a52a210c42f2098cc1312a18847cece794290d8a62927072f21c8f9d8761984e520e9cc6c143b429c9fef90a01c0573852d0e47e6b00a1e5a5499d44cc0514c9ca40f9ca0ea60e9f805a90bd9d446d773c09b47662e0f898158863e37466a09a995c2d0334a8fd49d9c92a5f298531b254cc1b1f1340b839ac741b01b1907730ce725733052d8500ea6168d8ae168023a075329275d0339986c160c03ccc360a0e0b8521b05a302752be1d8a43b04ca405330ec53475214b39c8a903d9ccc67298d92a7309c36a652baa2c20280b465f8b5142d0dc1b09dfa8b38863702829134a826051b5100f0d8662e5a0b0a0d80e299513f2a1894c4cb49d7409a54ec732e9525d134aa889533254ec03ccedc6c9b28a1d02998b96c29cac82fd08a272502fd6fc282df8761340b7e2d8539043bf08c8676022189a43469d8864e2604c9a760c42e6e54a6c29caf84d198281b050987d0bc5a0b0a674e098264d2b828bf057d2fc3310c9a05df8539a93f7b)
(br 168
(k 9 15 0x3f1ba880551bf0fc572c938a63f2b87e6a1f8286d5939852d0227e008d47e4e378144e4d0886a17134e65544a40bc28021b928d47c1f13de8270102ac85603934025a12806554c7e10c9b1a3502a88d8061c894dc25270442501a18c26e002e6955730a6c6857309a8ae4a1b984b272f20882235044e4232537039af919282561034305c4a35271f0a4222f81857033514c4d57252544a458dc0c895f8e6c70be632b1a9a72de761c894a21481d291721c060a25270e45f0940a563602b9c2852730dcbe85288356d27a509ebc252fc14725a05e14850da886d1b02e3a524e1fb9f1441482894293505a0a25d727c10dc5a292886e2d850367ebf05c3fd72d0512816b9c29ca683f1489a5a2e00c1b113708c061127350bf5e1b89cb4940329425064c6bc312d18f1ade9a17c94226e7277720b422360b2222d1b1d06e5f1f938b2531f8d86ea28e10dcc29b7a689a14a886e168a5342b168e8d80803431b8368d1b8b4529a14c7e363afa2e1b534862d056cd1b370442d158ddf8bfa9af06c1e5f09cbf0d9b84f822f8cf7e9a562fe36bee43085c655c940749ea40eb6836250e9b8775e10c1b371b44a4f52bf7207635727e148011f0d9ba887303573515e111f07c0c01d7ca8236bd2a07160c40c03113700c291111b5e512fcaa69d816db96e51370336ce24a2c88800802e622620892856312d4dbf399b)
(br 64
(k 9 14 0x17ee49f23bd83303bdca83a0ea9ae47f360445208bd8f6373e0da3871089486c1b7b3f03a2206c64db03074444c38818621890889c86f571c96e6f7b259bbf094720fccc369b0442ea5b918e7e5f1c84a11bf7b9f0dc367b0721982bd9fa6f04089fa6c393e846de08c667e0af68e1b875372b0a1987e019ccd8a413158d97e0f98736720986272be4d9f8867d2c866296f0953385395d8b02995310a47d7e3f450fc5f5f8980fd7b587e00e56be6ce4841b4285fb98ce14373e5f80c39330da382a882685018725f2504a66099f8277e5f96e130459cccaf0339210a37e17e2931130cc957c188211128cdd786225084457ce49b045ecfe2c18ae4111bc95eefc853f4500e22018ce5910889c872b903311b7b0af929b9d9723f01dec1b5c822f61c437720dbd9fdf8575d05ee43f1b0113fbf21bdc28ba55abefc5f21576e45f05695235d5f8d80521aacba26134231e17d35746c1885eac8b5d0176f5d4d9529510e4850d9f885031c8737e4208894366e578e41b4f91cfc741a9f86e4aa98fc6c0ed78fcf604484e6ff7c1a9f9723f1b0527e2bc0ce5440e8ac22261cebc941cd36bca21440c9a5610889cdfeacd8720c8dc86044e4857c571fd38af3914c17570d5442bcc654e57dbc2994472bec201d7e0faf2fd44af3f0452a1e8d4671088d787eaf510443ce66c09b790cc92b89b8fbef6088e50859cda223e044e42f0a268de941f1297e0e41312dfeaa682217ab31af045c7df7bb93bb3)
(k 8 12 0x37b9298fc29a684643375f14c7e15ae40c9e4b54c2f3f01134463f351d0a436b906dec0e8981b2b0aee4f64a1b444212500c3711134424a5673377e1f94c2b0eb38008ea9ae82f9192ab8531f898966c5f17c5c0a2f875742d3f02e0500574b52aa6362e4ae4aa980814a42ea680e4a1689bd938723d9f813451286736a680e4273721b54c7e098864af63c9c82d1a9285a08b69cdcaf82d01c44067e129e42d36dc9c879d84a3504b72760bf3907110fe6c391a872222695c5cb46421a684a16829184a0c82838d8062b9681c2db908c3796ab9a86e0d9f836471b4369a5a0a2e57c5d07173377e4a0225b9e6104da9890f4237f7272e6268435f134237e4a397b85)))))
(br 92
(br 152
(k 9 15 0x6e5b1f14416365c8b2161aae67d192dab8e80ff728d4c5b5110a275f0b41eb6821b46efa5303c4f5b2fa880f3706c6d1988af90a1b3b9aaa3115b410b00f03a30740485138030f0b42d59855b4157470366e430b920af8da148442ac945342fdca147441074bf0a2fa88181d6d1b80644564a766415f0b0dc3716a68755c5c6710daa0aefd9c84578dcb6cea227cdc33ea908bebf42a185a4e42ada08be15df8af5f3b0e6be16938625fbf0221eb6825f8fa6e13c0e3ebf5b510300080df6fc5b164d0325a0780df4dc4100d7efa18ad5010387dc503192d270ef1a16a25042885a1e06fab6ae4a0044eda0c4566e2249d7d0c05958070ab60646d0a1582b18a1ca97c27875f5b45a4e05b2a1b139585a1b138ea156c0307614a50acdf1d42b5ad85aa30521d00c3ab6fa95df27af5306c4e13d783a2684d05d2abc9cacdc270746d1b10dbe2527890054e6f51b9afdc837032680616a680b1702c64d63b0a0acdc2695af84a6faf134b49c0f894a3612b07f16e6938e84a6b30c2adab8be2946cbe12d79b9460d9ba34854a90a25c3af5b5135)
(br 80
(k 7 12 0xa27e09896fc25516761b3f051132b92dfa182381a2cec362d05a00c2cc42d1b13bf210472362cec367e2d0a27b1444cae4b7e9a001d1d7988af1f513503c3b573d8071a8cebd4494dc358a51129130042fb9002167e363a5f81312df86cac5f898d40d808a513bf5306cfcae3a11b5f2a14a6e4b7e128992f131b510b48e1ec1cc526ab841572d250f5b)
(br 168
(k 9 15 0x9e0bbf1d0b4163602d6c3a22144b22209c654c532146e271141045ae08ac81396e9c44fc1b91adab25306cfc1f46ad8085f06db4535ba50dc4e00ad88a08582d5308d5b1d01574712a1b4f428a6060d9b40e0c818b62c030041c078192a527e0db680303c296a6822088d9b8193f2e46d1f858d8e8b8223889a237e136fc192c87444310632a76044dc9b7ea60672289cc01088d9725109cb6432dc54372d8dd4934641908944732fc76328210dccbf254dc64e40c268b5bc1e9f6fcb72d07b7e0a8040e5a4e1d8558a6e03904fab61b8577e9a32ae4a018952a4a9d8955f1f8d8851687606321b1b45a4281b784a8c81895033b0da1c589f238f8324a358952a528c40222760c4442d08808d9b8893f07e16ae0dc0880b6dc8fc6c745710d72575f1f8035f172365c904a5532b8c9b8fc5c95c2bae475b4bf4a53be4e0d63b0a0aa944a1d2704e0c88c6cac0bc5a33130a821386c2d578e83a0e85ca90a42d7e0815d48270f8eca8c80a98afc92984e1b42a09f84a29094111b3715e5e2929c6a88a91d0ac5a2a10a27a91d0b575b35)
(br 64
(k 9 14 0x62210e9c836953d8529a0380c843a7e3d8011102262f69a15e0625310d80b7d08899087d08898edf83e0440672621284a084c4e446fc366e02c1b1d010841b429a9f89a0b3e8149ac1caa8826f6b60e4c4390f05c9a82c75b41d2e4d4dc7e3609a0e1d1a9fc280112d78447e21422760b410194182c4484e4250442deefc0d808368505a0836850d6554c0f898946b5e0d90a1d353f04ded6f7c0986a07821a86a061aada680ca196c4cbf4d0fcb63a2981858290020b2f5b0e8e4d624129094c1c908181921134391d530b730dc015b298b75e04b5e06a20ac3a260a464021d353f0dc35af289cca81d108312139bf05c02059a67682535c8e4dc0110842ce7e0566fce010782641210eb6807864ece41c98afcdc03c627672bf4d0fc0589896fc33b98075f988c9c90d788ea812d79c8067e12df8661d85c0c0b81c1876850d9783e3f066160c8380c0701889d9c87215e621b19018985701cf806764b7f1612a2e060d84c065e0030b1f1fe56bc510cc2c11070441128d78a32a06767203e22188440ce403250363202cc40c4a02d64444efc841100c4a838a40622253100c0ec1662722201dec224b7e128d9b8165702c01535c8fc6c0c80c22277e3a0580c851f889ec1b0751c0711010448303876544714cf6045ed042c7c3f0bd446c0f86c6487030a34a1b1648216237e26018ae5e006fa11bdabdf8424107255be5)
(k 8 13 0x222d1b1d428110e8d87f0a2e045cc5f192fc215fb9208be1b57efdec947207e53991101e1dc288a08e62d0fca32a42944442d0329f2aa62e0ba547616df92aa62fca20f3705c76bf210e889c8411c94464bf208e47351212503008fb8ec116dd5074045f41470dc218d86f2a298eaf92a7e0440236da2e06e369088818752a72161bc827e953d8595c85ea6089cdf958bf212e57e5c94c6d3452df847593db693af83b392652a7e2197f32bea2299b45a3f0ac59298da5e237e3a260452abe0e86d1d2957ee4268dd7c178c80474fc6c1682e7e9a5c8327e3b0a21806291bea86e004452a7e5f995135)))))
(br 152
(br 98
(k 9 14 0x42838467c850bb900f857302c456c272933c02032011382e7838ab198459c2c6c139486a361859d6e541b0074e01c6cb95793b3c485b8502c6dcc4fd3816ce2205c6227291fc4eb61a8cf45671b9517f8674ad5a0c4286e4c8e954f0a50a11928cf4f04efa4636953511c5b95030b68b25011a55b148fa118b2713f725b8529d263695070fe82737198a4024aa78862314a982b951f49f864285e3772b24286b850f0d64d19c2ee49c02ee4d64e0794e33c4b5c2a784e4a164a6d64289d347347050305e5b030a4365b2309c27952d8a41cf0e945b2b4a8da790a733ea981bd7673512a9e1352a9f1202cf92a1352b861fd7d2dc861495827291cc6c1425150448b5287f41b42b9dcb383982ea8e6089cee59c05022030b677d5304e0589056541ae144e1b4a87f413a55ac2729afc31168920c328b112701e9b0a1bb9590727c89a2796c8909c1eb6470a250029e23004a654432548c15dcc230a1656e553c1b0649f2a52160149c9a08e9ca6572c89c9a4a82e0587a695e4e9e226c5162b056b09f0a11d1afa42958789c0f955b03b3)
(br 95
(k 9 18 0x5783a5a648543f2a3e8fa3e844653444a69f53f4e0767c2dc28321e9acf720d9144db901e9f5e019b902a6c2be89a1b1889a1e5a05a5b0df18029b922f83d0b7238c653e3e220c50bb21f0acaac82d4f1f467891d01f826ebdccfc60f96e7c45042be146449c2a78323a062324a07a7874b405bc632fa164cfc69e6acf88a984a136cc0f87966624a321352b8a078ca784d0c87be87d2180f878c6cc64941f0bfab3e9ea627c1e9e44a7c450413f8c4f08a0af882053113c9a950f597b09a339bb3e4607b68830dcfabc74fa16afe1e5b72379f45a822186b251ac529e33a0c748c6b075fc1d292d533500fc126dc90a0d4b2be0f42dcd780a3c8f23a6198a99043701ca70b5e03d82a6b652a1c053593616e5f40c8381e1dc118a7ba7a99040eb62201cd63a0389a0abe20abcd662038143cb40c4f13c0cd2818759c4306c1c5b83a693c0cdc81ac90e1d0640d040714a0e364d19e1f83064d60e061190c36291d5316c0d8380c7c45a789e9f338641c1903b91f54c0796d3c5b27c6c1c0f8c832b6062d94a08883e0facca85bd91aa9e3e3ea9887431ab3e0e0a4323e6e8656c190f4f417b0b004461d10c0c1f20838162502c74060583a1907857d074a4428188503890fa46030ebc8891d29af1344d5308d6c05030d57c07015340662268040e7f27c8918a68287841071d2d01c011d0636e0f2d03a021f2930c0135004746f0f08c1607855b95014fa4ab793e3e90d3e6493e3e324a95070646f032863e9e162ccde9e10dbc94310785a2953054d7b57)
(br 102
(k 8 13 0xe2575c85695451140bb92b80e0b1a904a605dcf3d28e3913880f4a05dc81105ac816828a075cd2a0392ab8c81d0705ae412caab808b2008955c2ca784f0388866071b00a085bd84ab5846334a8d6064aae12832e21286d2ad6562947319710820e3601806a602abb58e85e01d146c41006c2a620a284f91d2b8632aed70a2094c255ccfede4102ab8aef6299ecae2989e1d4aabb9b8882533d8a5cd1bc0ed581fda5b32d45ff86215bc851982905855dac3cb4850d90a2242ca8065a428b40195a17251408c28065aa6572541e0b43d6416577b03b3e428b42d47031bafa59570cee642888071b7b0b4165)
(k 9 14 0x538d3e47410175f188317308e98c8860565530ad1467afdc88f0c91ce338c662c0b9967c8e0abe128148262f65c914b922809a8336f254f619b891c03ac80ea63508af68232861623446ab87d78ae0b950ae4a85a78ae19859783997858ae4f4d09ab23993d5e540c730cc57a5e7018382bbed78a6032b1060b57951d6b03a0e03074a7112321d6703d641c07d78ac1da52981a6916330e8061da50bb912a4a998742c106249a298ed2838d8577d08822ca086faae1e0389f6f218740a0387e78074bc65c4a5170886e430f0bb9019731cc321f56483134a050701c66872185ee6110b1b1f01eb20b83ee4171046c740e8b25319170a632e71b24c9a1e0a179bc532098845295340a1de7104a6ca2e1340ab20e8154c82d6105bc29b589e0e9a29841894714d34143c0c179ad143583c0dbc33b98e7722780d4d3439806a6416b1d3500a661d046de4d0e8c826e088f836bb713414c40312a06de0520c0e20cd5cc0a9a2680c0e3a2e09e068b6f11295c31066a4f7303a68656d19831e74d11c894d03050f572d85))))
(br 160
(k 9 14 0x26ca80781e320e572533053051305c174d952906a6e070e837350380efaa228872517d2a43a161e9f55ccc0b8c8740507427b0964154d5c1ade53436a6875ccd4b614071a86a07a909e1d1303a982a075701c0709a9ac8172554404ae16874d4170595c57351f02c6a07074b40581c75f54ca49c852882728ca9f404cf10a9e2502875cc3e8e8011d272d530147e16ac8861682a98a64e678ad8e198020e26948be55444ca900801730643a077d530b07c399689c3e8a5303b9e7e6b85ef20049a9e39b1c8c534ea26a36058d4056cf9e61352ca28fe270041c010b0167320cac6d0a270fe6b17a78d627299535511060b04e0f12969e9aab86a51036ca0d89546a402c0ea23601c14372781d46141b128fb98ca2bb0826351386c1f065aa62b807510a232ae4a870361312d48ca5aa6288a25628ca9a8ae03807534f10e3e298d898ae4a352b09413c3af27e6b2bbfba0e8140e352880d9583e271d0641b834f13027067306ca2320ea603226330f44e0f831fe9ee128f81e2505a9577d5b)
(k 9 16 0xc7158a6260316e2687982a60e6081889cee40183d5c7a079cc0f592e4b22605d655c041d17c3a26032b80e03818175f135939a99724101cdeb9531c9cc14dfc4c1929838ac29bfaf83d6444b416a54561d010882cae447554c29af8ac4c08a9858d8574ae48bce615cb4e6a62c904722f39982a622520594f534d0082b2dc221e3208894a94fa79e54c1cd91585311410b02d5fc905abf6e2f0a402af95d3c412c83a989bd8362d1e8362bb98051b0181e268745d5cb54c27398416f269681713838d88c2823044025e37058d82252a23d8950705d98162b0dc452a03843410b7b17c80710c2dedf4170952a3788b283c0712ade5e372bccdac018b82e17720382d2a058f8fc6e14038d8e40319c136f3e964cc52038d83385398b04c47030505e169501807720452a5e10cbc2c6c110a6fa110442c6c2ba689a232a5366a25c8161153289ec2b92aa20201a99eecc4110a4285b98454c0d8b2221772329f8a608ac81339a9d9a892a0f12a56262c861328da085bd8be4144a60c652897874510ca7e3a061eca33e3dca838a67b12ae23d8d874004a46d444c510300c02254a9ec0312a5403855157b37d5b8d))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x10000042004000000010000000000000000000, 0x104b1118410010000000000000000000000) :=
(br 128
branch0
(br 96
branch6
branch27))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch47 : ClosedState 0 238 (0x10000040284000010000000000000000000000, 0x104b3118410000000000000000000000000) :=
(br 102
(br 79
(k 9 14 0x220986862973589e1a1880a1f25cf809a87a113583d31258e23d050540a02ea1d414340360c440112c44544d640642cf49609888220b0988c341ac64d4230d890923d0b08444831e851aceac666cd427a84f4794d91869882f26cc4d410888d44c05046b09802c67560a0ccf72dacd4211100acb0c47cd404352784127c27321ad183e9f6618bfc788c4f389b869f86a016049d4cdac0b0a989a8c84b770569f2460c6446920a83e7e07cc464266a0202879195504c46e208c32aa3ca3405dc3f1044c4139906f2326a1aae064317724808711e828d56107cc53602ea2087c13cdc14056b3d104442c0a9882a0220d04712b0a888561511a58983e110fc46020fd976646a795c14891c51e6223411e4226117906621de74e24b235527c4641130d7b)
(br 109
(k 8 12 0x314f26871188a86e16321c2d1310724c3dc69b8a262167a1b86a711c41cc4761a4381c3306454d41f9229a76105552e3f1aee83155488c86bc8e20c45728b8c38982633350fc9118a9ae2762889f51209a8c84c36640c8583f97369dc34241456b2256090f865e8ed87722da24c3e0d4f0f6ea5709a686a1ac989a276ad6158ea489a8c81a144f7222b074f04c1a35b53101)
(k 9 14 0x68764200d259d90bc8963b01511e43b9d80bd8098707709190d13a773b01570acda6b2590e15c7eee023b868962212261e434991103406bca6444c44b88862973c86a889399198463c8c86ab8230d0880e110c4ae1af2f60e2620aa5c38821a0e2624b151113022ef07e8ea1389144221a1553c2b110716482088340ea342122f60d77508ee0ac8e59d8152cbd95c4f3a84119574901a7e57770629eb55108d2aa8bb8c4452c31176a27b038463b15544353d6a3e025e0a87c97090623e02369ac3e1ac244c013b01af209e1a6f32518098a08761369f22519222b4f0131132d6311f5102c2609c38261a1d8776a02097a3370d1621dd90fb58760b0a87426013119570dc9706897196b090087689096263b014112235848c851bc9d84c34131dcec055c6b2584c06bc8ee0276a20dc3425cef461a1212cacda027f1a0c8ae1a0c464544f13d443141110cc4b0c8a8448320e75462baa86bc826111e43e1a089063b0ef24343b335102abc8c8684d5c1322c34311141990ae51ef20c2b120d0340dcb3b0eea228907443b8c5453c5199cfc77512088a580aa7c38bd13d6b2ea2aa3e025e6a074152f034dcc457088d4311b835412f0d4b1447b55144d4822b9ec0b03834993c888bd04990355ca26a3a8340d01f68f374108544491e445ed3cc42f11834ae1ec1d546a1a81a4693104a27bd94f4b9102a5e8f0d42256244545796208229151a11841505e7f1e2b311f056460bd847c0a9796bc62b314b015d)))
(br 101
(br 139
(k 7 11 0x2f27c572b5f08d043dafa84a12789e4217f84ce44462a15c35512b2085187088a846088a9f83a1588c11152f5d9910c7b2b209425d1782aee173642aa23210833320686564152843a568622164bc2343108551c040e82e33b22362c01170a8893e2305c4682154709)
(br 134
(k 8 12 0x221ba0c342a0082a4f054bc3ac204879912f450125d1e4bc543c8f24e5e020261c023aae2789e1253c046780888ccbd459c68808544700824344ea1c5427585e4355c4f0685415a784f010a97aea8c984e4f1990675111e4513bcc868a2244a2ce8a57010cc222b869b8430100514821983402aebe7609922d3a799854220cd45ac2f025149c1105726178ad9f4422a799e22a2024680299cf0449e27610d3f)
(k 9 15 0x2f1f0e9bcccae0441119c0ba8ce3d9982f0dc592f2f8cc8888351c2897c1a289ec1e440d3da38a27b05ea2222886c0aea7847190ba3227311742179070761d98888683303a48355d046750922b206475042f689f80ab3978312f5d510a23223022494516492a2044928a51a1670bf262491c2e461203a4f2ca4a282e491248dec4f0449eb52f1cc5e46a798a8aeba94250918fc112884e113f6702223453d846d1278463c27688ee5124a78f2222884484111d672f04f68a48419115889459c0bed5464c3d8c53c9127235d071442347174763ca1c8c3b1182f2379492705e5f770b81d2f2ea48477711c5c5d17a4918d95d17a88cab85e3dae846ae2c95ddc2f2ea88a327959425f17a64ec443404110f422023b86222009d89d5db09dc8c34118684619e5c1ac30208dc605674d60d618131410446701042bb990d044990d26461670119c0867308085f0342178020e234bc0a97b0c0aea883d79008120bd7f74193c905843415048978a836cc640c80834ec19bcc5fa718ce91c0bd866150465e11cc8322309870330e064bc8e461a08e1c2379046ee172c4615d5119015755)))
(br 96
(br 114
(k 8 11 0x43988cc1db88073c273888c764b98b784e1d8178ab893f683a8f1e43f41194b89cc4590559c190559e3c0444310a25e592709c7a1886217ae93a8808013b1044210ac9888805710882210a79888a1f022421d310108c230164e3c410f8e811c4978a802c7a29f93a4838152d00b7a7637944c40293e937f18b8c380401244e2761d92e566222260511f19711c4a2279e98862378c8b9960dc151f1971274422e13cf413e3d44ab5eb88c98c0808e5e35fc51118cf1547828f8051d1083a388cb78b8861e85f9438a19742f19c5c264f8f6f318704210d6482322e08504215931110b)
(br 128
(k 8 13 0x4388c33b788a3e6614674420f9385849270684e0698888189089c2c0ac3e3ace3399ba8b8224d164928a398790a93834bd45753c2f0e85e4e388f46e620c8fc1088c5e24271b8324f21310b23c1204a39743504228cea2278ce3ab2ea0b974121382464433b05471bbc563d9c440410ee26588c5c748f2e88a5d191d868a25901750342ecf9384f270e3130ece0f4a21a2893851ed0a241bd0ff082a1f89711905c7127230b0511e626107a11970232e62de01a0fb8b08c8220d3b08f974519c8e5dcf25c2ece86b088a376f314101702b89148c5d2f0f4220f8c83402c20b8de8a5d315155)
(k 9 15 0xe210c445040ba081aaa0c4444c3a83584760bc22881c0505a480a138264d174501426a2ea02a26124c506f4130ba88153b01c9d14459c274484961310342e127240d039793a282209ba885457448922a24e029e831210bb224e221155448f08297435e44882e0a32139788a2786504c4053f09e7a08a0ae22c9045c4f311902e054508a0a7e1f8c5049d24151045c4c13ac8fc31550bc7e314102e1521131101119a782a330502ede268a19844330509826672ec1acba83d15426e22088d9818bca0ae86a38161d81ac2aa2c82708c5e9d1413a2859263b0d05244084645e24229da2435042c8b441bd0d034445e9097aea2e2612048625d510c412049d888413b024340d31104314302a123b59110c5442ea88b10648f13ca820e8421d2188856054d23ac8b898971228ab2468ec1d4e9184d042751e500a5a02938823f610ac4e3b110b4052707d1a2b315110427510c40a26a29f875259c24ac89d610881d3149410566227515d070240933b094e8a2e89a05671748f05c631ace92a207d9cba0f84c24092393c260a0b91c3e2f91c1345091d597501)))
(br 98
(br 114
(k 9 14 0xda02c7196020bc640bb6809d87a178f4e2320acaa0fd164f404c44d055c49c443893cc419cccbc7e59270fc051d9e89e6205e452eb38a85e0a4e9209cec211398888761f0ba67d1278f22b113103ece30cbd749c041c5e8bcec5a9c41438828cb580a2b1d988460a9682ad631870543895988889b2b1d82a5a358280898711907ae2fe0bc3f054bdac647c368c8325e2e07c64053d310d635b8e28e21713cc44f6b3d1b42f710fc232f1265ed63e3788605593119810bc7e1f02f05936b0196f2f170f4462e8b98c383d16536e2322c84f0b9e8c884c4442c0b8ecd66d2eeca340bb68288a3e0880426648ac3e0b42f27191dc0dd84e438447127ed0650e278907c2d2ec080b38711900a262e85b589c35c193376658d63ece03279e6683b710ec322e1e93f68029f9e9962f121ae1c0fb580ae232064bc7e3b27150bb964382e325e03312d67e3582e2e886da7a3262160c4650e26de1f832273b0143ece1c464448cb588a4e05dcf5eb88c87e2f2e8e37a4ece2a5190c2287f7a3ece02920b82c261104e240ec644cc4112a80899132d9b35)
(br 128
(k 9 16 0x161507c2a6f35087710b05002c2aa21c05190b00844112a8033f0602f540b890fa7f68160d04419c7032271589351cc451955044150f93809aa9e1c4644e0320ad6170b09c042782954367e3c19c0444193380376aa1587cef11359903eea3787d3c1f1d8e61f378b9ac1f0583e43c48a939a86b13d3aa9983b550ecd435170761a0a0c8626a059543135044045c550586229d54ec3416ac0c9a954c5014642c022a8680d551542e3b01112f07a19551a81dea8682e3b680cb68358f80834bd5438b38ce0fcc95404d4b41103f7a8d115bc0c89d9c313589c2c6b2ac8a4e662359c0524d4fc0b32c14138584e026a38b98c939809924e1a80262231713f96139180d713105ab05c6211f9662e69e02c9c2e0882e3109e491527ef07e835058b8140a9a93c4844858cc24938a9a954138582b884e550ac2715c18ab3e0a1a5e1543471152d5d)
(k 9 17 0x1c4540cb882bb475054266aae26cd4265a071190b0382826ea098884e11098622715351540705215d00e108882f57065b4ba1aaa05d2f27070193b6d2e86d3b570d051ac2f2709c7a9b91032d6054bc9ccc3b1889c4451955b4ba418ed5c34d5e427c194f9197554930bd541434190ac5a311ac6215108285e1c0b8bdbc7f10a6cac211d8a88810a7cbdbc56050d13077de9b136562b85b369f6f0289816958ecbc0a0b60cc52b126572f3bef07c2f0506426df3e9b0d04c9e028ff1c02e7805c5a73149f0b8efa5bcbcccd664270c44fda0549f2c13838d461551f0ce76089889e3e648623e67278f02a4207656278faa8687627158aa3e6b320c819b11705c7cb10387c9c0fe883e3227555705c2b84c5c769a6584c44551a83a95764640cab84d344d89888b94e592482d586a6caa846cdaa9888a069a9d89b1cd5c6a5519192b3658ed5d34222e0c9343b571a8761a0b460573ad88b875171f0f2ae1f55190c42e0d112f084aa18828769a1d8883b6916228bc34229355c1a351f00e0d114688621451145e3e623683558ecb585627ec988281f3532d5c1ab58280e431461a078f05e92ae8a4e7e0112f6d0bc9fb22e038aa3c85484bd96621e4571a856240e3c869793ae80c66e64afe60fa6d545d81aaada5700e1586b68aaafae10954550d055ac7cbc2b0d4bd6b1f06bb20fc1c6af21d8fb686a06477aa6187e7c1f6ae8a01fa8909c1c5510869782b0d0d40e2191d75d2d01)))
(br 97
(br 114
(k 8 11 0x1909c37b88c8427a660b812e5085ecf4048d09d04272f1045c554c9642ca69e7542b0ae58088802b887e924e1c484893680589717b0e28f19af939e85d99f447e9202209e44e5d8aa7a41314f25e4f7b1a31e6ab699c04441c218868221829c22ae203d82de82a7b2f1971211340471062e2821511130643787c65c49d08a3e0519170491264dc464540546f0571191333c910b9c536311911114be498a8449ccf28d25364de59a2192785c4e2fcdd88055f228e5bbcf2ecbba34917e6cf418deb8c49452f9546d171f0135)
(br 149
(k 9 14 0xf6bf220c8be7b4d032a74d15cdaf6aaee20879270b5dd5c411220d5f571fc69a89e0d0827b1e5a219575f9109e577b06bb86a8f164c23557272f05a20812f626abc886157275f0505715c134341190ad35b46d09a2635430823202938566282a6abaf8b80e351f9b2034bc9d7c13a28fc275f8f1147a9585d7d0c06979047f32234f4454d0389a3c8ac0aee169a91a2b209e444341a84504f7222c822822eda1047f1a28c441a5f11213150696a287b91068284eb87e570fd1457350bc6d2f8b87e2d452b15c2d451124e5e2a05cae7bbd01cae2295cd4b4271a964177b05c4eaebe139f82e580ca9d35dcf606830abaf93978575f0b5ec2f16812575f6101c2d5715c126d0d7715c0e928a2297ccb0344ebec201d15240d77050c2e34113d468a178672f453f26c9e6893c4e8621abaf8322d27879272774432aeaa6a3a88a6a0c89d5c6887389588c9355d7c752b8d45e9a822f9b99555c64574d6d171f)
(k 9 13 0x1d41a46110717513038e222ce3d8137b935f04c13069a968923501473350d5701c220d044dd114f4454f8bc6435540fcf67a0e178dcda1784ebe6ddd0c4f6322b9f868282f2707e2f87d5c9c544f1108a5a3f00b8e63aab68aa51954648393570d3579044412a83d412b8af7a3f050d0050d3103b8c814dc132d032e6792f0d5719e6102869f9acc83517d8e262207719570b43e8aaa3687c37b687c3f21043e8a5a11350b1772b0b4222341130f4320f922da9a0a1a123898e1a0f6e23d11170f4321505e3222178325a1a310cc178c8885e16b1d14341b8685cc5041c4bc64208c8bc2e220790fc8cb685a31451786bdaa81918e5f178cb885c2f1057c9ccc2fb889c2e1397889a80b46fc223710e26e6232228e2452d2f9388a590f47905f196d3d7b550d0581)))
(br 95
(br 90
(k 8 13 0x248343f0207c7a160d47024498102502ba088351d04072b91c2e81a1f2f5703f1e0ec23d0831e151101197ae8383e9f478f2071147c8d5d2404108e26b08cbd244fb88bdec1ce407d84041180a487b0ba332f4939008384222a48f41216478d67a1a0a07c0402d89c60c05014346f20505c40e903960533059321a0e808fcf86f32d2764cb791c5041c8cdac4727c66d7960a7a3583e8e2281f6b389c83ec2f0bd7167392d33c67a3a05bc2e8ccbd272c224e466d6179ac2f47cb0665e1845f664547008d645391f051535)
(br 114
(k 7 12 0x7107c02463109b220a82ae25e31110e3be330088c3d9248c62092e31e3eba0282af20a99804052082a0eb3846208e8462abb12738553e6692112f0700a661e8885a22f680a098915112d64502a5b621f0100e8c8f9984443a48710fa48441f7919150f2338ad88171d338f809785e710b53d0fb597c042ed7cbb9e0248644dd90ecf7a922b2607c04013d3135)
(br 122
(k 7 11 0x1bc3e1603e335f4707911cb239120d039787d753c488580e0d03605124617974c5040cab8ba0355cbde42b97c235d0d4702e3211868485e17e9c8c6302aa2b97c070a8c432ba0a8233d0724c35e406ab8cc332baf8712f05e160d5f5d4717c0b0e25ecb5f5d8117c23450905)
(k 9 15 0x33838541f61054440d024c2028e07c02ea2e16824c20d0041c14190064c1122a5f1e3304d38011f0ce5e2a024641a3317c041584d40be0411658cc1a24ccd7d1c4711c0d812f5d4f0ba0e3a81f242e83bc8ce2a02248be02248242c005741c34470057412ea1c41a17020ab20387c0b03a2407012f00b2f47102e21f5d02f81048ac483d0bc1509b10747cd4046417b8a244701d12ba1a47814915d01230028f0d664bc8f23cbd748f2e8f98a080e7901c6a020681c46818f06a16070886af25889279208386a3e0205524893887fb4718f81670446a0d6c449711c47d1302664780407cd4cde43c80e03be33235f00175124020e009ab39684602904bc350160d2f0382e58923506891230700f239208c1c1a5e184bc7c0435020a1cbdc43ecf9e058441ab20d47444a097a4c0ae97a014837ace015d4160f504348c2514090125d02af25ec2aa049c4c20a0820561091704687057506f30ce9183cce91aa84fac93ec3260a1a3c88cb2050249147ae846be1694e4702afde8891508d7cbc5511d742391af8fb083a0907cbc320287c8c5c0409033476727c660b19410668e0581e4c07230501c470eb389a0fcfa0c4717190bc1f02c49120e4602923c8f23c82464cc8327e1c3419a3887930c84858790b4142f0b8fb389f79048ec84c185ec4178905c7c64042c43e02098710ece154bc2f1f79190cea96193153557))))
(k 7 10 0xe4ee5f04c46da27c8c353f4705461931184cb461016f7260e64c32688da321de0d344c06440c2026a0e7642c642fc88ea578d0eaae05bdb0c9801573443233750f50e190b230ea235b405344c5c3723d1c010d55cb318555ee4c192685763b0a39f883b5130d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch67 : ClosedState 0 238 (0x10000044084000010000000000000000000000, 0x104b3318410000000000000000000000000) :=
(br 103
(k 9 16 0x258aa39946f10326578d0bca62a6e0882c2f9142dbc29c888c542416c445b0f258a86e5b03cfc3681eb657f122b783687e88372d8c89327222591c6896371f996ab5b150b11cca11aae8e15e35941524e3604dc5d3c310484611846329d82fb08aa3c48486846368240917a38122e16d1c12a61e91c48612f1b9885a086f02f794b04eb817099d1502a130e0dc543b3f88e794b23104410828a7631d276e239ebc9185e12c65261d9ea28a848684b0a83cbc0ba345a2a620483409153b0860d3b0352c71228425e2d0f0e35697025568e1b83c960d8d05a1e0945153f815510e3d090252c2db2a042309206342c6d0252c3fc18878322954248c204bc2e3699427c4419b42514812078e342dbc048da2d03424ecf4092308e23996257c2332ad87a068f4911789090b410bc8e0eb285a6505e5b02761fa585a270b85a7a1145ec4488d7896b2f35d868e639123244b59b65a08c18ed14345f1981ad6963585c44a4f7d159424544c0687115573b03d6c23470ec0f5b03c43358a9bb282fc88681ae61125e5f570994618514bc415f0d2309250ec219d8880920c4a4c54129e8da230da098911a09d85a03312865e09e2429c89e848a8983704874f448848dc443707a3aa62317019c886646872f711b412cb6b00ae5a18ccbc5f0917890f446cb08f2471084f411b88f72634212c8320664785023dc90128b762b2615671232f368438d2ad963f8f37310b39)
(br 102
(br 149
(k 9 17 0xfc659d92c5a2503d1c540b0bcfc253b1f0071f16e58263b6d02c613f4705075613b8329d92c5a2a1ff10ac4f168a87f2cbcbd01e4b150fb081e078a87f2d1c03e0fba8353cbc772d3b0ac611f0905a9e070f2518416b08618f1b45a1fe3960b660650f97929d8da230e828051da7896461a1e832159642ba7934f2441924ca68e0a3a3f92c8c2c110288c4f12a986d050c2774f08869d8380db10745eca3b11d2c2b359b4144e340245aa7122302f51a98484751a9864745ba0cb70ea0f94b7a347230b07c222992e5a0a08752a3530b48c941c1fc76ef123b8460cb75908611855645f2028da1216838761dbb82a433d08d880e97cb5241874048b43a7a02894ee2487aa26cf47f048eddc776525d989a08279d89e474e1d9087a0ecf68c4f1187e3b3da707a7e3b9d908683b2525cef46aeaa1846b053f0c2fe05132442a18a44168751d84172c234925e9e1d0fc47a3b0828f8d55904c0f521185fe211a3db87e23099e8bb23494b5d)
(br 93
(k 7 10 0xd258a81a23a5d981e11d84342601c3c6511d8465770db30503c0e098611f02856260f664a20c2c073b07a0e26054341e93646150d4708e1a0a0ec4c911b43c26230725894109405118561c2335844232525898208844c0a0844c77192f1508e25a338d365a461a14e225e068287a13250755)
(k 9 15 0x681a4696468234b18a4858968912c8c62044c41d041d92c343f8b4767a054ec841d541742a3a0799ba8923d07c0f76634dc642c191d8dc343d1341a62179d83828234b0620e8205e962a0bcec234b0d0ba17922ba1b3a0f62462820bcec62420eaa0c84f2f168a85a1e4a0a874592ed85744b0b42d711512c74330534f168f85ae22a4aae14c6d3b4f0d09e3a94dc52c2d258547e2eba88230d9a9878972d08ca63b713d13c31298edc4341c15e42ab982a93e4475231513c3c97918680d119789a5811ae8a8943c1559846330556419ddb0ae86608dc446dba99270e2aae14c29cfc7a7868281e07ef4c20fe5d9830c88961a322303c491ba5c9c68da8d15c6292ba258981dc653c341b9acf46b872249e1a118cc2329a4cdd2e3424e345db092574cb469857b669e1e0a07a329e4881426238312c1e530344c47121788c871d31410b4701e4a05e16321c41cec260a0ac3b258a89813c54bcec1e1b83928377101f96bd2f05b3126160cc3b0e11cbc0bc9e33b2248f51cdc2c1d93cdc343d1c496760dd3ce2a60e0a028119b9d868a60e4a0e81c96039565e7637cbc144e34068767a250701425a781ecc4c1eb889453118da47050b12c0a179d868960501a5e7627121185e07d5819278782858a64914c224a0e1d9b45e6acb87605ab13314165)))
(br 101
(br 93
(k 8 11 0x2988d8e1d0ad7c2c20c8c64540b119220d11c0e23869180d4753894124c158581f44248e83557524755c3d075240ea4ae8be1d170b1908c11b086a38092619854642f2f9185e611f82a47022d48a7a138f48401230724c4496e618393079c7611915038e73c8c88a3d5e4bc9c8e461aaa0a8ca5603867642b4705446118571c231588b19ed994557c3d1d0ac8217912d63315072713)
(br 84
(k 8 11 0x541a0143e0f610b11a494f01d040d5523014050689e5523891540a1911ab8ae1d00d2bceaa91c8bc803cdc645da4918589e3c91868118a97898260981a06bc9197afa383a10c141c0b038353c1255cea3a828e8c80e1d132a42e02eed24a95d926248c0405855842f188e2be0550422504cc2c370d61192d40d2f0e8831e005d41a3ab3c557c150f312314102d640bbb612317c0588d042a660c8c5153309c8c0c6742f1a9e5e468ac3d5d97c141e90e3504744c0d08ca710998461a0c33a463aaa0bc3a5615133f81)
(k 9 16 0x230014523550ca6608d943a8c808e8b8160042c7438d98e23aa6159c48c14015042c1a5702cae3a0142c1a57016814f02c14aa662b954764c0d0e886570083a982e2ba381a035555de489010b31a5523c66830246c2039020d03c784607430549d23038934f7533194328ba78a62301114450d11807b3530508f0e1913af2012355572f0192f433a80a00954174f2f5704e1555d3cbc340f596243d0423d89795508ba24f0107c01b50f4432bbc9949c5890caef2e20a0e761182a660e84e1d00a9e272f430bc0a0e8bcac8aae014f42e66ca074648e0246814d14102a052c80282865e014831e005050c74154bc422a118551282670226061198d0b1995c0b410cc4f08c9eae2a4090449c6a7858b80e4704618a18a819230d08cce05542f81ac3260595c668e058072bf89048c575313dac07069db28191d832862a1271e9e160c91e9e1b020a6e06a4c0c8a93a460d570b52293c48342724ab8280d230e81cae2280d452ff10ac074516a860a7a1182282a18380a08f25155d24041189d230d0e8cc109988c1a5eaa198740845f686232f13813f)))
(br 97
(br 93
(k 8 15 0xb43c220e038541916c48680e1901c309dd042a1a1f2d07c0f488381f070d1100e0d2b03454110345594191685a1a1f8b41c223e8a02068c71dc5434640d110b43d11004220e0f42a32038882a5f2d0d004010386802223e8aaa3b81a5e1699514071e80d4589007a5d10c81a5a11014105e41d28687b6a4888a1a5a05ec7a50d11151304c0e2f96a2d1306d229de97445a0e021b4452d070f114566d0acda0e20ddc3e3bb68562f36fa8c86828021900a2d625acf43d12744041c064b4d67a344322d411225a2a2f91414044c099e8dc0e218867a1f0f4560e022272448567917c142fa29547d5c2208c0be624b51ea180a085a2f2445abe0a26225cc10644565a7a1dcc23e0d62f1689a08162404453c82f8900a09365f2b230d25)
(k 9 16 0x821f0250157150644493c08c5250113088218a8144c2500ab85887c54050d2c43e58a243e4a0d01572f4f09c71193a8436511e2e2193c084a0226099544a0102f5509c08063c34170985e1a0682ace9792bc825594485e54928680ab9180a1184420a188c8f0c8289c082e1190d046b0b828462a4aeee9e1a32c3e174311016d0450d08aa84c0d09cf4141f3881a709081a06b885e912b93828abc82a15c544c7113841712b8682b28da5715d3c45194bc442281744221e845b477579135808383d070ae5e1a09c1c6d0d0503405eee9e1a28e34aa45076d0222a05196054f00f05494d124456bb50aca51f11074318461b52348a2797bb84fc94957010440aa18e24e8691aa8232b08c544e04fc070158d01dc784ae1a08c4f1557250c4311910c441a1c4641907a324d550d05813701c11b695c340ac08980e30869b4ae0206912550701c4c1fc34153683aabc85e1185554108a89c08891303856410a868410d0fb680d038fab80a281508cf2150bc7c055c94150c44e0f0708a0e6d01f9f61570123c011e8844e0414b4388c819418900818805b46e86223688c432987a460450c04ac1ae25b4219e9188602821188938a1978b45411da84e5e1391ee25a13c4f6b3d0867ae2da0a261b4a60fa49888a07edd7c2f0540b6e5371224bb219fa49383f49013851e20815b46d2d784014f6b07eda0ab47b4051fad454828267edb12e223c2bda7090e24713f273d244e2370211e9bf0831374338db6a46595904623683e86031e10dc44e013f110739))
(br 95
(br 93
(k 9 13 0x158289402ad6271282358d60e098a66b07e33902c150680a1726058341e82894720e4623c3447da838b507393f01406c181a2a0b27e8948f3096e7a0e268a0581c0d2308c2f0789023bc869181c1086865260681c8c5554448a80a97c4839c816869181c9430ae80f61470bc069794d857c5715c0e460f43417268a0b62058340e2308c5d078901c1a0a8c81b260a815b71e8687a0e46aa0a849232254c1ce40d0b43920a983928162087a23868aed8411596928560f62504458b40d6bb7174727a2a0e260340e61249f85d617f23c1e8e1c924130681d84ac6da3edc7a5e91207069794d857c89054341f84ed40f2f0702a3fb53d03526576102c0e928a0bae0ac2a260ac8c0e4a0502f5f894104a0682c0d2f05931128215928148c5f4589a280285624533d130542653073965)
(k 8 13 0x9894ca81102661d19432a198a67025e2a098941c2f0cc3a4f1715c4311ccaae562600f230681410b04c1649926860684ca6ae9e0c9031e460261a1184cf60d1e0e239e4ca660a1e4133ca28941c0bccd544a1e08c1c66570458f1581052d081130b00ceacbc8b02aa1e1e834ae2b816668e0a7e0581415078261605e7019330504f2f190e85a48cf308c414260e489fc224544a5e0553c0aaa93e441c3c2298454418cc548c2f359f8666e8386665838a8664415e40f026cb1193cbc491d0b016460165ec2660a8e08c540993c823113d24bc2c1f875542a978a82c3c0b0b4712f1302c2d134505815d054232d4432f08aba5a0c8f4cc4c148907a2a2631126445d7f0667e1989821b8c7a9889199785bdda29fa48be3f3d050739))
(k 8 15 0x3329866260982cda320cb648e23d8833151f1dd2e4995d84de1c08b6b1e0e4709707531191223132d1e42603827060ac9f8f418391e880b3f0fc74468e0f8cd28a6478991277a246d3d02cea3e3a3322025e80bd923c4d7c4745057375f6117047610cc2d23457508ca62d070f07a2b3f0820ea63082a599560ddc0ad2a5c17e0d84bc7cda1e82a3d83f51902b1ee11e4894109842791e9f838c2450031e7e1e8b2938f1383b517c5f830c8bc5f531543bc7a28ae2bc4a0d84fd1c3411a4ccc2308ccd5c1929868e64f9685fa9166617316805054c1c22486cabe118f4cc6111842333d2d1325))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch79 : ClosedState 0 238 (0x10000040084040010000000000000000000000, 0x104b7318410000000000000000000000000) :=
(br 138
(br 134
(k 9 14 0xe8c81b58373f29868de278180600e2d3c8d3c98adf061a760f33a3b330987115d29ac0c279d8740614d3c061ae696278a63a208981f6107c1a7e1587d4c2b20d044c24032984d2c1e43e9e1a1060c0cec04127069f871d12c4b06ef24a7666131623709c18275e4ee0c3a960b67c864a061da7c1dbc84e0c04c180dcc340ac7613830304c92730fc27063a020a12e4c6b190332f190ccaa4a198d6712d050cc359d53cbd2c6b1ae0c83a313a75c920c664c4f51a99bbc8870cc94146b3aa5a38325887c969e027120a5a020c8c56b0084a009acec66a4370165c976b6f05a8379065041f1b92d3e740c178b5621f0128c1bac45e33225887cb5ac96122a02ecea7a5c9844b5c28dc64890a862320668e1c331ba583741a786a388359e683e8991033466b87258850cb9a1c34240a7468e225ac1591190928ca3470243e323a03e333aa34f010b)
(br 119
(k 8 11 0x179ac2f613b8c8866b530752d2329b88772b02d1f2b61298772b130b430926346155a1230900c1214464ea4907f8090d551dca213dac8d43531c5d454158530bc67bc553cb1068181f0aa78ee32aa027614cdc021246123098ffc241c154340276131d43896c3918769f0e246ea018544d019450c3b1691a9b78763094404b7186cd4ccd08d75d564753300f2603a985d9d175d42d01234905)
(br 149
(k 9 14 0x7f08c773f0909f3a761da3403835fc531184916553bd10ec1f488492c308ac2497ea3224446fe4b1d8557912c5405955ac7d84288f862fe2a9d92cad3c1547d8456069d80d3b07041610d7f2d2f184560331ac201875ac512b1f05e069fbb95a0fc7e3584249614c471a4885a46f21f8ee4682fe8e08c1a1216966c22c92f4ea232e0c1601f948305d9e68b31aee561680c2d358492c54b32256e45bb82d65044c2d1444115a491a48a48f858922691c23791250584233a92545fce325cfc7903b08462b0a9e40ea2494b5d01c0ae9cfc76534f018461d88d3c55730e71da7c0c3baa46976a56431142125602c0c5ad6479ff2c5f6c201e442a20e3c1f153f2cce6a62c88f0646218d6235913b714c7623918aa0b6d0383f1dce9cc6b238bb963b59035100c4f018d14f0b234905)
(k 9 14 0x11ad6324b031190b25ae82385988ec4e80c4ec8a3858ca081185988069300cba46960a0123592d642c46b584f2f4b151302c1302a236fb719417666232806c2960aa6003514b5d0cc0603ae25b9b8a87951c18398853118477b661460c03235d4b057514611d3a742c0b4cae832821cc46124b9ccd612e468e96091555046960b024544c9d144e2753982c7327d247465339307492a6132e25a174aae3060b0ab3a66461305870b1c90f8a2de1608e03234b0519d470b5d0b7190b0199d0b2302c0e2582c8c0705ceaea0848ce978a191244bc8e9613a1f2f2d0333b42120c8320651c133a4616aa05812460484616de0598a4682264181ad3e0ce71e5a80c83b7373f13e0b59354de87735320c4c398189e598f33ac57101c06a306553b050d))))
(br 98
(br 135
(k 9 13 0xc41580898022e80426621884c1f016b0b0cb0f809a8e66587c0494ec6b0585aba35889531f968ecd4071d928c23f094ec043cb51ac249f9585662ba5082a124acfc151598ae808508c9585d211513076310eccee633bcc195267398a65eb3a4a79aa58085752c76e207762965603c1b06a14701c5309d0b683bab5086d2adc4ec3c389d9280f8319706191f00e078d60dc4ec340a88ca1197103c2a23470429e02f554a21192b4bed0ec20ec4ac2a478cb584f03b3832a62adacd429c891a563b214b0ac213b2509f6b8f1c4ec3429b88109272c2ea49f94ec5ac0ca787f068e20dacda126c5c4ec3e24294fe0c321cc23058d63f2c7c0783e4f8f6109f1f960ae0cfd1c59124bb762c93c2c58e580b15d8ad4fc2706d62c4acd60d756cb67bb3b0105)
(br 149
(k 8 12 0x3b0d0ec0a2603c5e48d0a38584708978760512cbc4d0c0d06b3f354b03414761a8538d0283e053b0d234561f064142db4595d8f21f6703c542e8a9a8624b1d8691a2b0ac21153123c2a2b1f0b2f4f064c7a392c55129d8680a4b0f8914dc7a789ea106542da0647cbd1c2c8c0d1d86a1e5a1d9768b2a978fe159ad2d743b050ac49d3aa8497f5d07c622a9d82a687915a447e317f14e7e5d19cbd2c0f979d888aaa10f897791ac6256ba5a1586d31052507)
(k 9 16 0xaa585e31258580f9781c840711550ce338ec3ccc0f03e4b49330b12c713d09a761e0e0a25854853f858b42f0920b9632dbc2a053b333502a084ea351521978133d06a5e2a66961689e220d5cc2a1bcbc5a734f0d0f01e9e1a9989f1cc3d3c34143100a321e0c8340fc6b588935b792665828c87a782a66160b4d41a9d4422a26078542a8291a050f4f0aa1e154bd2c8c341969e1eda0c9ac430653c3c0643d3c730c91869785d98118696a1997a93152f354b030b5968464f2f0d0f0cc108d4c47f1887c443fa78789e1a5e163a8961e92cd4cc065ac1e5e16075dd0c87978682c1a38150f1960a9787ae84fb8918967f0bcda1e660a05a12e7cbd1c3c0f2501e42aa238ec14cbc3c1f92cbced3c14340f0442ceea75d6440ec7f1a970bef4855448ba82a90b89e82f279085eea961785ee22c4acda713b0f0fca63b0d05070443b06f2f4f28cb43c342a8554b4f2f0e21e5a2a174bc0f3f1d86582854760f6f0ec3f1d87d3a482a0f553335791742f0bc3c940a12e0a7a151fc96462102a23a7bb5502f153b071152f4b07a9ea510c194f210f4cc144ccd1e43f7a0353c66960aa9e22106f34e41e4868ce1e9cf24cc3c13068ce1d8f42f0fa733053599)))
(br 90
(br 109
(k 9 14 0x961094c3c12248556d24a784bb09de9c929a4b9dc97550ac6306492d0112c3125bb8f4125a80e9a32c84b4b524d345b06168563a32022623dac613b9249e6d1b87824189b4644193e3ed40f189accb7708c9e1d4947010b01e5a0aa5a1e660f5ac961ad343c742592e44deb59560c9792e5a1e673202a1e8e8ceadac2d06e86161e8e1b9341e12048cb078c4d62a832d092560f218a641a3012472b07b38d635e592e0c7404d4b103cbc0d6c5356a4bcc91cdc5317ad6310f65c1939bbcc80f2f1b820d843cbdac8f07bb85e628e41a3c7653014f06d4f41808396a44a0d1c0d5356a6f2e0641507a39794ab53777090d0d42a0ef651e320a72e6e1dc846a492b0563bb14786b6ad69625cdc96258491ac193cdfb415968ee8e4bb685a0558a6a5598526c5ae243c473598a9e7311c5db091aee353706b62b56b830d09616731ac0faec0f419d611042133e592ddc15a589a4b67209ac18c95d8c8d60b5db38326741490103)
(br 79
(k 8 11 0x1ab98681ae26584c309687a9e309186bf82207cd4040180e881301230151197826551ac1b08e63d1188db115770d0907f1b9a2122234446121f01a5002fe118f9883ed613c7cee119883ed62788dfc83279b8892a97706c210634417341bb84868582d6b0e237b34132d62020186fa2cb0b0243a031b86fa23096802d9214572cd41e977251a79234f30bcc6ec790a908c28d08c569d5473024e64f8d0e7667f7900c54d40b0c40b8973410d0f)
(k 9 14 0x1de0c92519253c27a8e9c9222658d63e5a0f83e9eb513c442c3b5a93c3b3f9691e150c23e76221a048d10911344225387cb4041103e460216389dc2583e64020903c2b632e0ca7c2a0047c2b764c8250584344990882210d01c01f469c441bb08a73797085dc34241115856960f92e5cee031aaa025bc2581824ac3100a082a0a88d2c258a9624b41011ac1a008441b620c8452c24bc3b9d8229625818112c406941a4b098d130444f0d1852e0d090e2e696068581a3332c963a13c346732088489631030f03c762ad2d965600d2d0403048f8089603c2496ee1d83c960792c0c0f0907c0ebba58083ec4b0780c1f2580e880629cde0c01806753c37008ee13461b1a068d60d4b097bd6b068a956a3054220d550f0441a688352c21888f2410d0f9909e76158572c0b1f3441a96021fd8477f14b91a610543f2e1a125e6a0cc2a6b4b0aa2fb658782a1cd3c3c3471154f44f2a868441c4b8666a1786a588222504cc4f13d04343e64248580e1e08e94622b1f01f6265b5bf8621246be224b3cc4d11183584bcd608cba5808d60c42c2798839b84938988314f039b878023509356622484c0f35711841ad6036c46eb5974b035d)))
(br 146
(br 134
(k 9 15 0x80e744310c0dbc0280a020397a9264061bd3aa359a3a640f0281c482a018798966a3014112c1d07406920a010144327a6449030fdd03a86a3006640f168740c1fe5189605474c952a3011332e130e0bc243a430041346178610c06dec3014732185a1d89090182a050f9cc06a44f4c80c068a90e0a048583e240500c3cc41690ea54602839a054172603c4a9300a1922239ac541f12008366424051e5321e064c90e054342e249902d1c0b0911c050cbc130a80409008135b12448040cb40a80674e618a1e06929e0287f2684b9845c8b98088725848ce021602aa4996f3d26404a680d0c997300878eb083a16312d612b893227876441d470ac6b21b79c40cc43c0d18932016b1ac99712d002d63143264023a005ac0c144e9253c31015ac752c51b8a6c4f0ec881607927468625a780a0f1d4726c56c49789b3585d18199b26dac7424050793c3a0635a6c890e93dcc06341d8de01a487bc80b9126c04008781958d6910dd1c2d010de16b3a4818a93e2d2648e01431e47399008e892060b961b88e6b09016ac56c49320543d1cad0900a19780d00cc812050795a24828b1ad09158909f890f2241402065a23804063c80c025a4b0061500ced6a653c39a580343050242c02b98080300d58035a33a75bb321e3ac21fb)
(br 119
(k 7 11 0x50489e00acef218d9918a827d999d8433b0878085a008ca860a21c04244c1185ae67621c8c890ab59cc3c4f0510f12089a16fdd439184812021a284243b358a8620c6850c1bd084878190dd42762df316487120a4589f3bd999d64040c07815cc0f816ccce022cd860c59c55640cdd0907)
(k 9 15 0x2d14766674f0e9b62d070b4410ac5a1c340487c642c398680c0d018060d790f03c4b03150a3b3338a88b0f258181182b1766b21a119aa46d9ac8060c918f8b359150b01023a14b2cc3c0212c4b6f23013122a11687892f73008684b0306b15b7074f40d51a8464ef03ecdce24448342f19230f4741d50819880659919121d73010b41470761e99d1a960c497421d0b2b01d3d4b0584301809da089e2d12c0ca116848a86a808074b11cf43d01b302c96010e24b0304f1b395801002653d8912c12336600433660080c13c6ce2ab200c15818f4752c650192c44b592c1a122a0759406c4848624b030b6f13016076ec981649a30241a0339d481a00dac154f86c481a13316f12c1e2781c7904c4869121d1421d47650485812260c924490688e9671f30328e6b3889e9312063681a355642d1c030eb58081a085bc0c2786c39466f0beb8d23424eee6994ab1df34031cc1d8427874641e8981c010307ff583e44f0680ce75244893a20e88d1c212c81809890248e4648824ca3a50818c85d9849e55986239ed832ee01a4e69940b1ac0c260580c03059d403dd5939ed83a07099e689037101e0e05a381e1279a240c4702d64e602c203c961885b2832a583fcc0e81d2c1f1206921fb01d048c8981e1903a967034163c838151182c640c0d018369c43c0c1fe8711e0eb5a380c030bd1c642e2465068ca0e23859881673014105)))
(br 154
(br 83
(k 9 17 0xdd0d03cd41500a734f118680f2f26cdc351d0b1cc210752421118307910bc0b50b684197889766b45928381a858c8447404050a82c460a9c40b0161a46fe0689e161e5e004143d4389202160f1d4703a0517858a305128380e1d178980ea381e0a16028382f4b1d8e20a2756ca12c0ed587a38248441a0e6e1095692960689e07509089e1d0383342921eba086733b07a78153b07d081e05525ac1c943b2ad2cab278743cd40c08f74346a0b41571210dc7f0549089e4248281e9b370b1cc32094543705990d02a1e0b20d32711bb09ac8826118582508dd83816079d01d242d12474d449a101c3a960200834050a82c0d23b50a10b258161f56078461a710341e96c25e07a9216124141e6a3a8e03c079aead2d1c3b07956966a359427616803421e07892376b07250719d0d01dba221b92c84039b9569625965421e92ba061e844a10e9160fba2843a07ddcf5680f3602a4b287ec1301c16038881607051284c042b1060e05e1e32160a03928de2781c844d940588ed4429180a0d0348c2c265e0040fb3a4858ea381f2d52c1e8e2480e6e009ccec24d0879281f581092c2c2f0d4702c0e0a046373b07818e60e4a0181e5e1d054066e6a006761b8392841909241c144b02803371535e10340209e1a5e8e01c341403c0c6494050384a069201e9e5e1d1685a4ca79b9ab083a0741e164e838284637039289d4f0dcb43a6a7a1a85e17a586a3d0a82806053b1913bd)
(k 9 15 0x54229612cca0781a4896220e0bc1a1e1982c06079b4061a0a294660696321284c968792c348c4b01d944b02cc89606261a838999abc81e834141d9435128da24884a1197105033b00e420a82c02878941d2407178885e0684837069782f0d01848793e0900d4715034b06e6604868920a9a86e1b8aa7d840c1447014244912c440c0d2f0b190920a07924053d0883812251c4ee0a1a1ea64330ade9a9d812068569616070646a01908a807654c84a3281c3424f44c7f601e164204702a5855ac4312c1c4b590f03490050f330b40a3583c24544b024141e0d4619a97848a868471506b61490ad1d2c0eb5a44563885ad62a0a0290c47028a8781825bb83c84090d00a127a4280d0797a384897b58152f0d09350b19094095d812161fc96238945e12aa0bca147090b9d0d23096423892c710f051c4ee156d696369c4561e92125cc940c3bdd8e64a0caa869d8093d009073b11819b71500a7f1db280765090240b327a1a3286f3d0912c0a0b1d819088305034120692ecc2c064342454d44e240712ce60612c3a0e028d63e1ac148e960692088114b0ea484948a392222165e07c142d238788e054b0d6774b815b3610907c14d40ac1a844703c140c051d07491092f0b190b44a0f9421f11d2d840c9f0bedd060f92c644b030b2322446168ca4b11070ac77bb1dcb106c5928184b83353b11299b312c090e80e2d1ff9e8fe0900d2c5a465989b328492ea454128b434ec3d1185ac88435c192c01874e54383a9351301))
(br 162
(br 109
(k 8 13 0x3b098761ae2099886e7100c178c86a3b08622102c061e0584c046d1b8636a1b96358c46bcb0069232c0c0403c9b55d401ee9d435840d3a92403988ee445ecb9a018033b00c4c8410646168e0222402761780412261a1188e11808584606931a018e20181c176e65ee9080607058060b09db8472fcb0808a125ed806e20668e0101ed9c72c039c72d94198551c12030081201a1054010aa3a864d85d42ac551ccb65074040112d941c25a389e021612ce35635a472ccb11c96cb38d5aed848d65b281a4b38492f4980d7f07e5806099e925ac5a8091c3703c89882603ba842493a81879070186b881a3a8351c49babc81a11c3d2439834dc0f4775030ea034701615d)
(k 9 13 0x6a586715068ab4b030f01e7a46868443d49124189083cf43d08e34189eb786d982206160a8420f0b0681524d2dd5e40f0a8790f0d1ba1a2107a1e92108320f49b30b47047610f125ac1911a5896730f20e1a6206ba0c83b258aa7856db16838314f0b0ec15671102276230d01e11a58180fcd1e44b15677503d238d12536560c8c225889259c542d1c7f196ff223fb58060d00c1a3091a3a58f21509216034712c2a1a62ba02258241181a02fe4b0343d6b098d12c65049e896ea05888d6650b76c8e33ba88e04c6cd80958329e9d8427506a587a111943d090d0b6f0346519634ec110687ad61200c5f6230240e1a962a2601a46130900401033b00216a84244c359d8244304878040c3704a340266cf49256018a83d9876008a8021ba782a187143c025a060ec04010051c3c0115751525601e92062a0ece188060e559ad221d5e40be4925a2ac20681c0d03310f5d25))
(k 9 13 0x234b0783e0f0d05a0e0ec34442583c0d1c040b48c3c01278dc5a7609142121cc7c399880454ec16a84cc3c0c011b831d9468543c08eca34bb1f09072512c1e25076310487894f4cb418082d1bb084883e272c9135962e276421068ec202062ce0c20ecc1cc407398c200e0321b3711ec19d81206ec29e06321a0a0492c231ad2c0900bfc680d358488b25469d8a14701a8e710897a58a8023d5289e074c908020486c186b38c1854093d1b4d6713b190d67a660a26048138d4b24c7a4f01d091949c6878329300c038d024f4ec1da4dcc7a96044970901d88f43c19498771a039221dcc3b011f09e332d00406762389e239997a58c2970b55a19cbb5848ce398246403310244b8cc1c99b8a802098360c01431462d0e8c81266098ee0cf40104d01e2b381a31009dc1b981a330e9fc474b8485a1d01870535)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch97 : ClosedState 0 238 (0x10000040084000010000000000000000000000, 0x104b7318450000000000000000000000000) :=
(br 97
(br 138
(br 149
(k 9 16 0x138983e9a0343054ce9e048120f96a284c2d1040c1506a797bb85e3085f425887eb40c5c229dc4f01cee780a158fb08b54416cc8264d09a4b3f5681a184ee79f8ac2a9e6a0f8062f0beb4122d770bc5aa2026c49a6a1a84a3510c543fb1610514a12584e3e5e65a84751f250b12f6b0bd2c0907f40917b282b091f25770d627b12687cd57c179b406be2e3c82d77288f85a091555190054d0907cb43528634f21957c7c0a9e1553c5a2a1a9431a12d15042a0bcee17b0952a3355f0bc622e3e1aac2be0905037307c1f090bc3f5aa109a122d772899605584ca123ad0c580a0940a02e593997c4451e5421f25750864b4100c140286b2c2f02a5f89d5840d0960d4f0544b22434b14341032f22841db06882ca048f92bbaf8569395a9e5e6d36c465887cac11d892c3e5e3ad0818bac84e19cac3e410284e7fa20fc153432cd60a41611431a5892cd4ac0cb1139631a32a84033f114033fc92b01c2597c4806868316468611fad1749)
(k 9 15 0x2792dcc0c4b07082105ceb40c5c09cfca11ba5e28654b070d6651fa852c0c142f2782a0ccf8184e168be4ef24f039421657d2c0c1401b78de066cc2d04f1ac8a804e2ac8289a98ca0b26f50b2a78a85f4b1bc8d3787d3dcc0c3313849bd2f40345a14b00c5c15d46f16ab40a00a7e4eafa5bc8242182898736f5691a790dd046b3885dbc37b58d6be1bd7c5c7c64378157c2f82b58eae69606064cd5a2d0fc5a338860caaceb0816d182d38a60cd7c5b22def207c64240fc6f5f9d4b18413e75ac2ede32062a6a06a4943370d49212130b2a6750b2a64943031249f17d0cd4cc07f954c51c414b4651d4921906486051703a102e2f190de06eabe284920ff2a832955dc640fa8585d57c248c2ca98643a964325e1f4f1d432461c5e4cc388d4b2a6179ac6b1f19030062e179948d035300af2eb426288a5f1a9c414b4030d6beee218f2de2fa646b0332aca980a657529cde0c819a9b8a9286f191e45a1043f3237bca782fb7a168c8583090a95f6f1e43e278eabede32066a3898a6f4eaf98a6f1bd044c2d0484c9ce0fc81b79786f61165dc257c944b04932096f2644cb7f385e9617894ee1232aa4609838f226848614f0c235792684af89e5097c7559039f14c1c4f4c89a12508189e531aafb980601a8462a69e4ddc403510066e093583050d))
(br 149
(br 93
(k 9 18 0x1d6245a10cd4642d10493a21ca6838531ae0fbc5a0beb2ee2f82a685f772085a2a3226156340a2d0ac838d02a6868be1040abe261aa535f590d2500c0e5e8fcd44a039c8771ad880db12f81c727a1f8e606342c914647e357900c0184434bc2fcd83494111280c5a168681a018cf481ab28a0980c6a04aee1ab2a6099246a11392b043193543d435917d063694ce66c4c168ac2d124be042712060b5a2118f1f964451fa4873360e4480c25018441101dbac86a085a218c81305fb23991191225e0603d1413392d8907243190880f45244e4b4f417914b459030d15184396d0b522be3099e4930a094c7eee126d40707835b48f0c8d403e9208e4b514175c130940b4658806138904a11590d2f0380aac8981ce43b8384da50f6d44c4d0d02a8a228ace407069788c191a228e4ac088985e124be240c0e0d410442f0300c34562c190e5342c899d4940ee0611592f26e476400d042b6e0ac8215453d24486071640c462d7d94490b3c62cafa983d5320de97ae33900d2f4101a5e032094cac468ea4a05591ccb2a64ea05057d841c803844e75d643949e3234ac532085e8d595f650acf2053a4429d409840303a4a080e49390ea1f90b49a118f1d4643d068aaca2d081269744451ca68383445110032533d8504350d6c2837a309dcfc35f19c8ea0b542920614a927e0e038443c6a8b76228032fdb0bcee17b085e8a1a01ac25e16584ac94219ccb2060186b5af9020c8d5d2c20c81a227e39551f)
(br 75
(k 8 12 0x1c9587d3c209422f9c82a18980a0f1ac1e2843c5ec48105cac6205cac82050f891ac2b171f0be82511ccd8181f06b1a790f814353c170349ab150c6862114105c7c0d2f85c140dcc5f0184c4895aed4443018392b0711086260ac7c19a117ce40c5c0442f1e6703730260f818b86587c441c112885c1ad46c5120b8f8c819ccd8820511417a457c8aee5101cb703118f0225e05990d590fc394d0f93c6b0b8392b02bbec40b8647e823583c2e0b120287e569a229ac2b171f031141f5116f76721ae2c39bb3f0749)
(br 156
(k 7 11 0x2712a08720a264607c44510887c82320548226b20984a1a460f822289583ee61a9e5e598d4b36784a179b413981a250280d4102db8820517590ac824b0f82a1f731cc14fc5303e5e7341ad03073125b8cb3f770562a1f511dc7a51250d14c7a512083983151dc144c255b80f06a08940aee0687c4aa20614483060f882e60639352d)
(br 165
(k 8 16 0x12c54926a13b50514b1112c09cfc73620449caa171f190721f190fc724e926a1042a250ac6624288ca5899783f1ce880ad11040a264e1f8e4ee9a1447e179c9587c44052980a5697c7c1e7728a680a45116b43d289c9395aa11e43e5e09cbce44564ad1344e11279c97667279629a17888d622c781e112f27234824532c8a0b6a7e920e02f1f0283e514b54102e83422087eb40f35b442bcb1ac14fc110f8c4e45a83eb54b079fa8873364486b3f2f82f43622fa852c3112cd6be5685f422e3e32096ee25888462e56258a912b10392c46820bad414451285c5e3e35a2c56812240e0b946c4510ac5c7cbce4b71040a2f42b21a2961941106b41582a2bb10f97a84e42b0acb1258a87c6b10a0978b56b0500e4b0f97a288a6b393f4903)
(k 9 14 0x820513045524101a5e2588ac82f41ad2d42f11a10f49217889c839628903849bb0b8f8418302a0b8f9c83e825f5a00a4549a30565ab5829160c6b393f1cc8222ac8110bc19648407a28af5c74a28e409db80ac2078ba0ce845592247e19411ca4d08182f22868450d16445410a8144e2459208142293869185f050e4a21ca4e8824a087eb4591148202acb0af9388222acab54210924b75939110ac3e411051445138296839960b8f8c2028e72c1587e0c0a084544b412f77034968a7e2c504395d85c7eb403cbc8a150a2450f069588a0bae0e4540b9601473763e5a071e112ca5d85ec4bb164422e3e06108222759248381f2f1184db15a96a0889cbc228f9c96a2b05490705eee02b583e8a8b3981e6b00a2f770bc3eb5454b831dc4d02b588a152d4172c6b1f05eee6b0bd152d240cfc0560cd4352f118821c8572c29af45ce3391f03ad00a2f5911882590b2ea221fa483d08cb030ac0332cd41534031f1463f45124141c0fc72248d5172cac0303a0806284bc39c0924e624562c1f0a8154502b088a057707d444d3503e0622945d44f351900c038101fb74528baac80a1507207b69376408a23f07552d67)))))
(br 83
(k 8 14 0x758c8441b024084f1539818034f5303986b09253c41c7bd350d4191c50604712c8ca994f0d0e2ca0e0a2986b3206b289e27a1819286a9101c824503ad03465070e63215258935a0601fe6d20818b81a086de8b02aa3f81cca810420e15a581898653703e1520ef83e3738a18192d081b8a835cc0a8384115810d49e07034501b3200d322ae64a0541c086f44e64106f5c48a1089c082968204ddcc44358de9e234a6de86da2d118e21c6f4b4144c5324864252691a1a8453cdc22d08dc7dcc0c5b80cdc429eb986e712889a3d739b0b71f02d4ac84336a3d654c47a6c841e9533642e6549944eb2222f504271f490739)
(br 160
(k 9 13 0x1b8a1451a8486540823792508332d087a128a51057533065409989428b38a26609057502f16a8886a6f21690e042d1b84e4f0644e5b9e09c6e8692721c8a639428a639196b0643c24d4540fca2f2425a944a63c995c4659f9383f289d4a6f222b2a582d1fbc99445090f0514c154914c0ccbc54453f492714c1502a49e9c8385a6d065e4211e87a321201c853226a143d0a8c849f932a20fc732d8305b0607e65cd3c150548a3f8309350ca99370fe73992d0f4e62c91849282a9fcc8994f6d14c993f370963f793283807531344a594502a8fb08c8a5834d3f09050d0347a350f46a7e1fa886a720a6127a320c9d4139ca9ac82d04d38cef1024d51ac210a1a122669e04fc0bdc4b544a60cc8421670cc0919bb07a66086e25e35848cf29c8990486812ea535915205422d034240d3f2887a3589cd4e4408d621b89cb6902392d034532509190247e511c998168246b139ce2c080e3b914243409750275f3953590513)
(br 171
(br 139
(k 9 14 0x10239330e5b43906ad42286c289424f432c09d4510d230f4030a6127a320189609025dca67a13872420d07592044604a12049ca99eb7958a60cc42bea181194c52706918a60d0704385048c8650902434214243605642191932392d0d672da328346ab2836dc65358954c25bcf504031c82425818e4653584b79663589ce4670f43366329ac4e73c6b22859485229ac25d43f0b5441adbcf4e4488b464170c8127ade83021941c4c97969162d0535f22c89ae1424345419424f42f0486659390e27238818240492999650c16cc83596ae2db6e7212849e89627072110cca508540c6b138bee2720900c722845f250909ce4f4091c4d627049c8ab78ceb30e2ca6b2acbe4e72b2a6368246d04f7b54450b5426f41315648432b882f465c5b406d6194e25e2d273981062b8c0b683d25090d05)
(k 9 14 0x1385a3f0f0050f2d3d0e4512dd04725e1c4e414640b9388a17108782ea7109e80f10454bc64cc3306f17dcd4c2439ac9992ba8e609c733d25f2908966504a4807849e48554a13684265090f2426571124792132a58412caf8fca6492712265711f8333d29968452d090f0503ea25310a2a9216a4f05212d5c23304b284102908335f657127c5b84ad40aa4b8f0a149ed67a19952b221a9867628cf6e5e0bdac8a7e924e720e358d609732846b50a4a58712b378122d50c0878490bc55ace42b0bd94409c8389c83ece6dad620819418110d4c2985e0adaa4b59f88a210ad96852c19e8292d6a1114920a62a5e86e22296542534087ea103a4b681fe5bb996a140a280a8c882937a45712d0f05284a110465cc390e6046b53150de591044302135bcb2a6be108567165a10514c821988124a0a18b1713682d0878b853050e258ad5ad7c32b8d0871a10f430175f1688b42392099c84385057c20a485e84912d03e8a4109197325030beca0bcb6040c8a81c1939485cc0c15214f4772f10a190b50ade2b6e123683d0a8c832853f0908c09150122a324c90a121185464fc8108c2b32a25e1b5e42f810b4151bcf6142f104f44115195084a2aa846030e607420bcfe73992d0827a082bea620877412f158c919425f284be82e6124a0b24e329e5c41c192c8e31e09f71416f2ccc818992f264566b033f01cb1158bc41056c45ee20742365ac3d2653e44813cb88535903c1c38afb981b69222b00791036d09050d))
(br 182
(k 9 15 0xd250e6124f199a87525012e66a3e2345a08834244c99250dc5a409998e126a2a02542424c81299214089812337513c65071b424345184812666a0a13c4409194cc4903ccaea049e838e14c93cdc0e3284d3761090d050cc120c25b32090d250b4122f132424c9687a1110a112f0d09150191388e057c120a26b2478cc8f0540a6696ad0346607a10e22a1f2d02a4b070680d2d199280d6d168852d03ce75a666af2038266601cce8594038b7192335cf43407068294208d54349456958144c63d69542ab98f9a8a1250f41f15134328523028aa4a1a054343d6513e901c1a250144d6425140ab09dd560ae78220543e8a0f8612f228a8c868481a068481a461c43c223d330322a0a9cccc19069197c08238102423812b0225e0450a1a12118471a4c88cbe04544c67368926605e661e0cc7dce642d03da21c43cb499cb338109a110f01555610d09350b466071b4343d07a9e1a32c1383cbf3cccd664268384d37228684829f82f368ccd401a5e2a051300f2f0bc14ccd6640d0325e660348c4c2f3581046150d40899408a898389e89c2f0f3326434338cde5022a6a04c710d99252d51)
(br 39
(br 193
(k 9 14 0x258243306e281a333d094124b231d46a0645c0c551a83765391102494250d730e41c32a044aea0e5ccd473258882573258184a1ade408340fdcc0c126a01cf41932889c81ba19cc0c35390d41a0309251d4811c9a855811112c1e390dc940c12b992c00dccd44a121a10c25093d20423034b136f8d0427a0b4fc3c0e0c81c444503868660dc44090d73003710ccbcfc12114ccb43cd4350181c4e0ddcc0e2272018121a1781a0309190245a53288e4d495e481195022617c4c6a0625865408e44d0c1306849e81a2846a864b030f04b17128184b751312c348c12c4eb226138ca271139072b0ea079a998086725e321c88a229c8cb98b86a960e4bc5f090ea3508465092f5f7325030461208a06e66a04928685129924e41c7c1f84e726a0dc12791c9e85a090f070da394f1646d1b4e4419c968cb885929af8fc1eaf8862303b89c93819205657d2c2c8492898a65914e8430ac8bea66e21884ab653917d425084672368f8c8b81ba9b29d424a19cc84a12f8be42469c4dc652c38d0821590e286a6be0c8ca75590e286a66e4a284ac29a1b880eda1e06368dc0909e3201b99bb080639a781d4ca2184dc1598464246101e570673033f0d05)
(br 204
(k 9 18 0x994f032aa351c89424440c27e0c816eba043f2de8aaa229a89424344ca783f1cb781a653ba08489826350e44a2a8d426de072de6af2fe46a5998221a862cc9792d3c0c894f408865146b06121a3a83d265038a5a6a662286a5ea1034133e061e0c812138f48302260723e3707c2494251ca481806130dc662c8492ba80cc080c5915465b425154658b325e179147e374b003e5e3761193f07ade6387c65155441130c55bafac8b2528ca292848691839129687113069186e0d42f0239db331020d232780c1180dc410818f84a6ece0b3321383c4a664275264343f21ba6428964348c408e5c43e129b99e2978139907e0c9b9180cafa0944ce043f0857c6e06960c86e221a9143c1eb78643f1bc2119455506477591f8981f45350d091502671504a239353306f411902739790e20939072e26e323c8e4ccd437751510239048c8ca09166042739c501242391b4ccf44c231c2813a86e2a3a91b88c8371906e3275234b06e42751d48c1b908a928a12b389b43c0c4c9f83f99264ca6e28b6a78289bcb2423c83ca13857d047e15a88ccf9061b8c8a8187a3b86ec2320a8f44d8301ac89a104ab9e1bb08c9f84868287a11248223312c2292420450442aa0556404ac86898412c944840919812b27a12cd10f4128a4828b75916e2a92092e24224939e82113882cab22c88242278f113907)
(k 9 14 0x1185425a096a0f05330bc0a1a2083824845041e8420a283415069a96833250aa4612b9814340e70834150441ae69e178ad0f7f00f3f557301e7e0a666af202a4b41070268a08a09980509998260507a1651546a050682a2602896258caa81bd046496aa1a2f8b42d591323054820781e3d7f0f4221687b985f414b55104c51e92c544c1cdbd04270796896270b43cfcd4ce04231cccc2208871191289c9e2a179fc6f4eb982e270533350cc8123071332f15064333d05131c22a47855c4154d8ccb253055249c1089e3c441ce4711283420b88da1a1e1283c250e5941ee20b8947c3512868a86a08454211f054351f1917088bea13685e6a1a08471335f5092b9835e11980d41230cc541a879f83315a14b0441a131c83840a589442259027090b88c8e605784643504195314c91158108c83785c427dc465b50684368683cfce10a88c211a8645ce4140c0c9a8d1390702ab2261bd343527ce4267a071102203350fcda0a1e3c87c19150ee0fa2c19f86f23038b219151306f79150fc8a7a1171c9b37d1b99a8351903eee7e03a982868593d035cc730300cea0aca6456f0d232509)))
(k 9 14 0x39785c39999a8064a0cc250881b981ce40684a04061980c1201d19a8033301b62124a01cf4368ddcc0e220c8d494e63409496461a89472e6060644a463d3588135c51d4225517c5e6a39284724ae6660982f368991826121284c121a9c423023886a4a72662181a461a8124a3973038d6f0248606918960607a1107391287a2312c1c4d643900c95241107a462612c8c09a583d0c0dbcac08864cc0e0d01c1aa212c0c5f178b4cc0781a9866a26a3886427350181c0711390cc109d5c40c1a0243473031900c86018485a511cce4ccd495e4128ea0b83cd43911330e44a179b45c0dcc178e40c1a07e4e617dd41a124a4609c650bc9c44e41c7c1c800fb6b1939716d04a18593d2309434129e94209750b41383cfe64123589ce4d4cc3cb881e2729812ea048e4f564270f43ccc4b49071cc8623168bcbd08f64dc11d88e342109d41f196d172647e398e287421cc33b271374b0332197d08665a0f849b26e4a0325ee20425324865c6850c0e1e0dc644c9b824516d730d0305))))))))
(br 92
(br 98
(k 7 10 0x298c4c3cb0317196098e2d5538d7f0714d9637802718d07a018d130072dfc44d59b22b55a9859c3cb170067f159c6342bcb310b01c9186a39530980bf81a032a88903010034761250f2d)
(k 9 17 0x5aad368786e199b4475a1601ac21202c64620243e16475a021acbe12234ce02048040f809185d68b85a09034063201e1a07ad3105c036b5b43c00ba80c2b0709232510a175f1fcb46f07a6f02e36dc750385090252b00635fc15058da1d01171851a379871b6e0540e838d7709ad1301e5a1184eb40915a1611cc72f8b8a82a060d0d48e170b091905a13ac28e25090d2302c2e03968fe058bd6819139a80b11856dcee1a250913890b41a8c88c2d2c9af0665130906a120302c064611cee0a968481704db82e09435913ad0104a5a0a84c0f030ca032507ad314102c5a17c044713002168ae697cd4240740b2c818baf80f472d04c6a068471513146162397c54d40a875acbe2f12130a10cda1e2243c51c485a08160243a16b204875cc0437bf85a07091302d320821746120ce323a0e898236d048742c0409e29340104c0f4f00e2802ea3220a4818b8890d168f20328c6b16a8e24245422486de3a6684858120fb381d1704d189e0fb3b9809ad6a98fe6197cc32fa982b2f9254c1c1ae5f0cbe488559461994554c4c24048a812020b83709910b124010306ee20480859180e3f8191d171bc242c150181f4ea49cab20e07e8c0bceb98e26b0bb7865b751ac85f980915018d609070dafe19a32da2e0b9ac6b65090b891b4560acbf466a0b8242ce60242d64054c44805fc1654cac4736c691a00b6e68822b65091302b17012ac8d370731ad39))
(br 87
(br 93
(br 139
(k 7 12 0x27c4d1e8d4ac2b1ea087a008567a4a0a0347a8fad034d7896b07a1a9cc4938a8327505d1c916b644040c8a8a67ad627c041ca9804540280a696e5b8094c1c451c814a67a4e0f50415a020ec23d2b114c20a4a2b87fe34290a468201c46c23d2b0a64e1e9087a6185150d590f46b1920432351e9383d052533)
(k 9 17 0x3336c922a248385d9564404d60081c947c010141c028384a05330f00a4e1ce2404070048e0589014cc3c54410028aea0aa1c4a0e7122a1d015703d086a8700c6a43ab924835dac8080e4a5e9143c7d840180238c05255d749705054023d390048e05002928209c5449015708927358a89202726a0780c01a48d40439804740f3307e8021a80c3c012484e37d68bb3949352046b00c78d66a018826a1faea115890024a1246a2ad63e15cd4229a8a86a410a87869784a01828472f8280f1f0ad69a84a05590340680c661e0d41e5e47028ac480602821a87c8212828551ab589c350d150b2ea3507c0c04154cc3341350184aad0d0f4500c1a4184a2f019c63e560fcf808890f808add7006c43e6a2aaec2320684e612f07c946a078ac3e1a83a0e0a3980466398686649072f450943b925341d79010072527c0515d40701c1e4a1ab21a87c490704e6135150920e43924cc4a0aae1cc22aec54ce926a732607c943acf8cc145b89cba0e0f21fb72e86f18610f1382806018383c80f18692ac83301c08e342c4868060282224cc07998044aea008187500ac8590109c95241c105840962505bc0159e30618941850d45066752493807592489c3a83cf808775bf18b7618505f6e02550d0c33ee3224cc01248397c955c13b79c918617302a1a13c5ac830b98c2b2028e018c2021bf1454890f4741a15d32de61ad7300ce3669135a2a926a1fc73970f01c9c142cb08b2ae08dcc3405118c25901030c2823082964414907250541573055bc15b12d62715493953))
(br 109
(k 8 12 0x15c8a6111e8ab2072468a9200cae0199ed802036100c0307da2928a630a4d141e998388a24838082b0211574612499818782a0e87a53071255ef411ba854212c89c081e5d1d55c0c0303687fd1f7a322672e21c402389c88a352f4cf45711cc08a80220916043d20dc4e44c0783855322284c672e83803e5db9855c0423810f44571395915c1967e53890ce8a726a2a0fc468a2b9583a48452b8fc543f3d0f48c1e1a80e821a9f86aaf7a1e80f1e9f9acc83d35393327)
(k 9 13 0x1186b6c570ac5d230d6104cf46a2e8d4ae92164461a0688de406979749256a20e9e482144822671abac8ae93422f5c48e0198aae4a3901a8e11c9e03531f83c8c8bc06d6ae6a359cc28a80759d249caa131542ca2862a2751643575e413174511331068940c30c885d3d10585fc572b1868467228eaba0bf346d0ae3d14d73aaebfa88ae1067e3c5603e8a7ea2229741fa895905fd24041c15008712f3300401257505441228fc3ca2905fccc5d1e8ab122ea65963a4901351744a1159cba0217405244112998381a0c27e6702019641f83a48080e0301d19b9c0aa875730ceeab2028a4084900818c3028235dc4910081a060cd06058515742299834070100282165157466064b420c2310300d1574230387e531881a09d640a280f4ce0514fd541905406a63c97406408aaf2660cc65051419854bc0d018618133453f35850da990d056152f030541a0a88d260e1781ae808db4615d474c9322ea3b586aa815986f25e0ad75241c228bac2448560e5eb223975240c045d0bde473991241c1594c072f8902a5e490c808192824b3892ba2a2382a794c9785d4714d2732e61a0ac2b1215854048549031b6552f132032f3f3335510f)))
(br 77
(br 147
(k 9 16 0x1f9a8e4262507a493907ede1f0b0648a3f1281226248946a1e899c8a81e9a9f87e398f092161c9a9782938099384e0b2220c2c0a8e0ce2a17020d4144185a3a04fc0925e13270705e2e04281192f1f0b0da2f1921c6a8e1a93829ca880a03928d42604eea0a428240e4a11d02ba0f454244d64052380ef204d96140d5e5752c251a8961f670d44a5e0d42c7a628647a2a26128a01ef299350d44c15815132c814b01e6a20c2d1c15815104e6a0f4d51c14fe9c451161400c3cd544810157421dbc2c871a8ac29c80bc0a8ab44112d14794c80a0681510d40f9aa296482125e248941c0382d02399a926442e1a90f02375452454e59c0940c51350f15420849a8e4094706a7209171501539510d4728e2890a174bd44e45c2c09cbce41ca8858a2060a3213e0f2f4b2044703cbcd4248a9ca880a938961397cc85e27470f42a2739350922a0d6c4961e060a7e2142c961ce96190b6f01ce70b92296168207a126a0e4f483022a1a8f4960f6642f39270513890941513016792f8290279850f43abcaea584a13094512409015e502eab21552d9605829f8070650e1601c850e3d248ac2826050f4154907273904c0a02d1d028a084bc0aaa0282c03d24140b47830419782babca6415124b21702ba1247a0e0660467aec3859ca8c98054fd44ca3b882151709870a2174f128a20aea2083f411283856a3a789637a74647e82162584f0b4fc990623cf9f82a484e4b12c85ad1fa3837014fd2de40160c1531414fc2696061360c3a0f82a965e1788a16323f016154113093557)
(br 152
(br 98
(k 8 12 0x1607c2ace0580d1c0b11e96061587c1d14041060241abb391e478095d140c144093c2c228bf3c2bd2d583c17e780257ab05033500a00a325f021df9e8e178087a1585e0acf029e160703c07259895c4b079a867ab17667150797842674f0161767570505cab1067f620a10cac10959060a178ab382a32960206ba448ba178082e8a9794c153f1767e020a0603edaa60fc784eab115563e7e2ecfc3f5d07c2f2767150739)
(k 9 14 0x8203ab8e405a3894412b81978b202a5e060141054e407cbc2d5c64071156425572f4e64c2501d04a328c032f8902d5cd4bd0941ce54c1642409208fcb10f9c9a8448485c755c04390e85892273126a122a1741402aec08ba0292217b101ac8d6ab8f97a782baea383f0fb395c191eae808e81e8e808d4242c5d07eba4f928481220ae8cb4532d74fc04049764c09531043e4f8f0c45e49808e8567e19edc0267c5ea7120267c4b262a720e4e0e82c0e01c169e255900c0e03c0c16018398a081b98818254c650741607095707a0dd1e6282150739094060187853129b853350922406722a0dcd42e443502c2b5a20514aebb970a08a3f2b81ae87e5d03c0c02f1507e781ae988160302c647e01aeaba086e0b10a120b1d0ba62531cc1e153f033515c2095c179380d1404018e90403570754cd4240180e0c81874050479065055c2f278152f030934f0b00c16570650404746113e4c1d157644150ae9e163094c0c0b0040c4f0e80f0746402c206820e82c2f03450746103575d0742b8e808432b3bc5eb5150791e150861933e79580873370589e738357033f054b))
(k 9 15 0x4a5e10473120102e0a9a97ab8c8fc1a89624021aaba984a128d47c47159302c9a4705c0c1707928bec058c93401030d496442993406020c3128e4d019a8943447278dc162a93c1c3a0c4428215cfc626a0607407022780c041d278ae066a00d140b01806028203ac202ae320481c0113cd4743e2c95c564c4713cd54e4420a380c2f114fc6e10585753c1ba780cd43419278629f0d05357711d53c07a7869b8ae351d0046e191dc01353f03054b00e1d450d4090e8e6041d04854150127a0f0b06a08049a8a82ce4644703a6a655f3682e251bcbe1d350906d049e85c2c0e72a712129020306a08068aad1745335370f44f370f41ce4c4812c84a355303d910b039c812590d54c072046a3d0b398d16435530d4e4564c0a8487417533a834279b8748e0329cba0740d2f1929b785e5f0eb0849aabc2832428581c19188040c0ca16249e0f43312de278f81c02808c40db43540847429ca042c850c50a960b12c0a1a9e0de72810b6d0e41c0be295c050105c0a320392c4b1531035d02c0f9e60c0a1508f811f0b4f04f811c85b68720e20d2c1c858f8018305084830515033f51)))
(k 9 14 0x354b15c5c2c510f0571c8b858a21e320b84e2286aae06624e4a22e16284128a510f2f02c354b3f1262e048381237028f99c8c8b8122b8e41c8cc7942cb0e545c45dbc2c251a806255902f428a510fd90e416018b88a1e0442c1e40a845d441b9022e160f85244551124c572c858b86a1aa287848122c944bc3a82d3caa32279564c35112a755813f142ca090247f0226971a388dc0e0c8b86e058dc643c0b07c285e131fa581227cbc40cf9f84d2c09a852c1300c7232162e5084281249780b818d4bc16321f12438090b259a83f0712c4e3f05c919d190b49574100e4e38894dc01d7481a1174bc9c3c5d204725e568390b197125eba20832ae6f0a0061612624bd75446da1926e62b8e5022243c0cbc650186721390728767810ba11703c284ea3d930994ac719170ca5e05e247a321cc980e3d132700c45270fcd03c3d930f54a9f061b14500cdc5c641a8f43d07270189c88486a8104a8417d84e4740d0824a25e1b82e122b944bc64409453cab2611a518155204d4fc2383fc1ff04fb640e297a4417c09f9034209134b15)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch124 : ClosedState 0 238 (0x10000140084000000010000000000000000000, 0x104b3118410010000000000000000000000) :=
(br 97
(br 109
(k 8 12 0x2849a288c839434c9a831370c7841eb1b885f29272f48f45265ec0117c5ce4b41c9459c16b38be631ba19a8c8a81dc2fbd8dcca69b8daa106e7ad2521a6f884a21f4b3be217b05e842fb2b18de6922964897b2d086da1c58d9471264c4b4e44c71508ab4ca869cc228485a6f46316a8514079680d651974c158ca3d14bd64350ba88462d329ac211a8b81917dcc463e360b864e659013903)
(br 145
(k 8 13 0x273da84089780cfc4c93884524c83f672103124f62901a18086b3700f67c519c04673145342de211bcd3d28a2a5bcb7008024c90c459c2900c6c58d28a7ec631a841096a2886335108c212d7b1923185d1b52de0f5bc86d21188554884bd0decfc4c34a284e0190c6f335f510863307a6643696f3f3505c01630198ebb064e608b4b3a28e66e08c526b19314449680c66e699171533242817c945333d6f1c40cb88d27b112f10ae211630f43d08b483d7108bd9f9c28501802222e29444dd0c3d0b8cb9e1982e06de7b2139)
(k 9 16 0x1a429112847e06033231a50c5cfd42261a4fcd42ca85140f3f631a47f1b14434b996a145c189e8983ea146a2ee606720bc52225580f330ca3711018ca280622889fb187a1903642d20c8189a374c8fc44e42fa88d76f2482287818de66d27e0fc06de693935790b245630dd8e7e04dfc52015f0029a3188dbc2911019c8be3f0fce414bd8927b294ca7b6f3f0fce62c04c6b62c73f0db3e0b99af9525900c3f336f394d07b3f394517e8215f699146d91594e4419fa48391109a461fa189bdef83f148887e060865222030102945124fc443f0081b1866329ec442a595640ce43f08ac6329cac8be329c8fdbc1c8e24d325bcfc8dec4eac3daf86f333f2f48a1483cfd8c11bd98c4d06952213d3f13022f61e84594108d844fce4499bc330f3f35698d07e2285ca53f630dc6943351069a1898c2e8672520d18d3e2306a630f43030725a35b189a8528a18272f137141b137147a86134f4e48c4c2d0b22e1fa4818725907ec6350445273329a16938272694a391909d641926bd898c631c18bc595f1147f4218c5eb236bd9c888bea10a2b272068602560198a033906b631a998789a1101837030dcc507a6999a8c5170d8441b06c32de0da682f1b2103397309c2e139a834a435134441fa48722e4d03011f)))
(br 98
(br 117
(k 9 15 0x549d3c2189c2c5c2189c2d8c4d0549c046d33a640bb78015d494302e1619eba5e2a4e6a2e8be6a0f8c4541a3197c4305d9e8467678ce92ba160a13cce221327e22c619e641613c7c54d4490a89e1607e56170117417a1609888a18171102ede1f0b18c67218080fa78bd9c8617ae9a8a9380b8088a694220c64d419e1c50b38c8f8a9061a3842327870c43e32160b4a284141f270141f273506a3e1ad0e011f050495d2f0d47c9c54509423e2cae828688735b189e2e0da1d0c0a9787c9c06824964649ed6388349cbd7427170350e06a784635f085ea167191f050b9f09e4d1b1e42a4e09d9c671f47d27d29adbc3ef787c9c2c0fb3934af2faad42deea2e2189cab5087a9a4f8549dd40ac3844508fccede2e09267ef170a9385b18920558cfe4f83c82eadac2f1aeae1c547cab2ae947127b58bb78178fcf8676f225245c2f1bcfc495d1527353301b231f344da43b38b89f1f2ac5cd43586a4f1d5c4896b871f15066d11b13f146b3d0cc358fa782a460b82a3f50a2b3c38232798952bb228f8c858156f07a9e0acc4646b0cb88582c959885c450c9307ea4de114d1a24f0d63e32ce591a86b184339ab7c38047c54118db146b3d05c4f08f846f671f870e2d61eade61af0f5b4ba6239e3c46388f5af6b151f190b0539)
(k 8 12 0x1d44e13855b18e5bc4e2e1602e8616068281727c72ba0a06318028cae8ba9e0ac3e054f630b1340bc6574140d24492e8ab852789c86c619dbce45d0a8850647cbc173f0e285c519e1d8dbc172e98c9c2ccdac0225e032b43138061191a2e95a18236f332f131bc5627d0db46f333500c5904481acae95a18fe0fdfccc0cb390c1f332f05686dade7208cda160304c490b18a5606339640c835b424a183227232f0b064ea0d0165ed6073eba33974260191391978320d6d9f0b056915d0f81d08462f164438647c0c8f9791886da161c464159f43312d633d9c198f1f0339051b))
(br 96
(br 114
(k 8 12 0x67151704b8065632e20a108040cf3564010a8b20ac2ea2e5a08c131d52e460f8dc5632060a05dbc4539c0642108b8f846030c50c03212b032da0648c7c2e0a16363e82a05c761d9c074cea405c3e020a0649e020a8161c759d8415478cc0d918710de9c3b3b7817330ce020b998eac8320c8550c710646c171228f470b8df380dcbc38659dbc3d05e1c0fb888f1f1b19050b19cc2639d5641848ab256154326856151d1129)
(k 9 14 0x5a1b0cede5214855a51c7f1303c36022634e0f86e62c2521483c2ad2ba0184db60f0ceea2387c6e16520b46f9a5d1b1c43616b39be433a5bc1bc581e5a1b8d90e6803058d8c21ebad20a0799a33338a8140980c146c1566866617d03a3f82b0b39483a1505c141303d8c2e4781e172d0d82e6b4de815866de36011704e2e0d958582e17466065a0bb4878338bb7822f23185caca4008340b938594871249385c174fb0b482d2e97c9c03171b0501b0b0cede088e804a51c2607c2c690f0c41127218f29a52ba00c3c0d0344e16520685a1e16938e20d1381a1ebad202f6cbe02e444e086457d746c174d6402c6c0f6914c381984ed22a2e176672d690f05c07c7b485824939bc43b48eb394a785a1685da40545b8ad21e3380f150841f1ed2162eda4920645415111bc8f0b8ac2a3b0ece52c623c063601acec249290158f113bebb763142749156769050140ad9c44a42d0142319858d8863303422ce52de23c361602d8c3c05c1a1d870ac459ca405834e6ce1c436337604c1776420ad3d2139d42b0102b8b47b4826171b0b05c332d13c0b63690f017078363cb3432cd740c858359da4130598619031b0502c47233480d1b05c0205db06e62cd0140b805d4223bbece08bcf481a010880a01431bc114302c1a0a088eb38751733b129594502729470cc52c60d8a4662e0b8265a05c2c6c6309c5c19a792ece2252de0521b0b6703616fa0b836160631505efb394a2a484e1309d8c2e45693f))
(br 99
(k 9 15 0x2950c54fc050ac3a07456b20a020621d9c674f00a9eb2278062a1f3f0b05caf10a2e8a09c078a7e396b2ac5e0ba1f1f9ad587e5e1aa7b58784e3718a1f85596145c57d58ca5e1e114721cc982e271a06a495daf2298e67278de6a493f0438a10c39c8a9563713c72423ed616660983381924ac5c591a8046b008187139130500207dac37914ff14ccd42c829b22c9146ef21f9585d57ac82e28212b08414040c3c2641321c50fc02922e4285e22b599878e23d248dc720a2a5a228e42f0332f8b1944e5b8a2e05d141d3f1cb583a5900c2edd90e6b62b38a8c13582b8ace668a0cc0d44e662a5e5a0186a45330cc843ad67e1e1682603d740d640f032e201b589c4f3380c3d75147139050d642050cade211386b1387a1eba0ab22e8840296e49155dbb084154913c442b0f837b7158767043854459d3c3bb39089e6705422bb77d237f8462a78459ce15d594502e0f21042272b2145e2c45114ccbad67e1c61c7a110cade07ccc845ce42da4050e9840505c75a4270b8864d04e160abab23b85c6f3505c4e22088d40142a1f611d5da902e270b1742e271159af1bece6101505c04759d241705ac80a590223f85e1c759da40cac83e9e2d02b871a8459c923a3380501411151df5bb2c82e3ed2ba8a1c47c1d173905cd60a93867111d1c42e3d14a1615198e4d4268cf334a33116f0054e1382e2b0a8eb384e162282e15270ac2b011d35490ba99054d6941e859343b3e39693f29)
(br 103
(k 8 11 0x1681a273f1ac07636a5a424ae8925a8a168de6632b49c8350e99449212d10c32e2c583a652d693f043199793c113931486267ef62e0031b170d35f1a0a92f273305c72d22aba388866f1fc845c3f898198ab89c89e33177b09c27151b8de46855a443278cdec5e2c10d12df1e4791e66fe23c21085ec4e5e6610e948b1be3c840c5c6cfc2c1702a2e054cdac0840c432b10c56bc15276906a8a01934ac199cd1454b574171a86616645174f0b7b02f031709a2e45352d3f0f)
(k 9 16 0x1d4061a8fc0b82e0642ba018cc8a0bf9c2f830b833978c8cc0c84e42c1f9a8344391e17333917c119c859fb78ba394d2907b4f370bb062ecf8d26e521c85c899f10e178c9c918582dbd2c8b55d4505d1e22ad4175f5d3903050cc2a0107899130506a4582a5a0ad204404db050b94e19b78bb1569352900409b486c2c00a385ca423458260b1b16816520ab214816260982c198f948545c4c978152f8b046163608454b40d85854a415ed7c03c54b4360c69ca40f0d454054a77c420ad2054350f330446a52490222a0a9a82e210507c0a6d4d4542105a969af0cc52028d81e079980a360365e310eb394e7867290cc1f4f0b4903e160f8d4a403e5c6ce05c224fd098d6ec5402c7115069797653be210505c15051a87b4a28020f092025201a112f6494ec8008894bc811858d81a2785948f8059788da40b0681a23b51b1681a0c8341f9f0b2905590461602df49e520883de43f99821c65f4cc2ca4a78580b7d27948f805b2a784c54152483c460541e1606ad4be0587a780b9f0d9197844b488454b449068710d9787c9216520af6ba0d5ac690086a16a486ad20b44dec545c219785e6601f492f4f0d4dc1713c6a2a1f336b05cd90f978d8580a804d4b43cb32281a363d8749eba0122c6f0b348b8f21f0a912996f0020b19ec93e3e15490446f156935293f27))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch134 : ClosedState 0 238 (0x10000040084001000010000000000000000000, 0x105b3118410010000000000000000000000) :=
(br 114
(br 92
(k 9 12 0xe61b198023b0311c0623c5c53a6970b10c10c0c0437b6858b803c69887e5677161d82c0b0ec0eec171de68153342c5c15159dc581b030647c368cc2c25077f002064787a1f6d0b17c32104a01071626601066ea0103170da0380f341f61310da0236ba8027e567607c040d8090ea62603387aaa910e2653e102eb547a8b382e66ea529a0a444398a63c542952e222a06618ac1cde46e5c1c47088422e16398a43b03084560194de4216691ba63ab08f83811970a4da468561f61431931c0fa1e68036d0650f0c842cc4dc3d1887a0203d08b9988386d310b370840e37c381f39b080bf833750a89e1901808da6988402b2158c23e3207c84cc2c5c010044c2785cc4170c42e32a61621d8461112316f30c3b885a313d02319c8e1b34008fb08bba89123d2262378d05c62561511291d)
(br 117
(k 9 15 0x36050e92e1da68c63a220f83e0a0c4447404378fe0ae21b00afea2379886210e1dc431510c46d4c312885a36020b23a62222611e17710c8f8c6310b8e815478647c710c8d8c22e0a0759c36c7cfe51711445c130b98f38a20b988c8632ede438748f1c50c170510ee231014231f1bd1c5c779c3798cb8310b9b82e3a3883e36170519532342a0c4ac2a862216088220bc3802153d1d0f4360b8e83e1751050544f1105c518d19cac00a1c6717511f4d224fad50631a2b0a8023f5218a34561500401171f671d0678e24e3c515d07c2e67521340b8e9461c6421c745c36014f0660700f2be862806a5443b26ce0ac20d854151104c17010023e17510502a0b808220f1e28c4784110b9921f456703d050f8b998eac87a07d461c08d1662a208cc46c4c0c61dc418ae9e85d2321dc6ce2e3a0f4e221c7bb62e3a02a69c7c38f956671751336f75)
(k 9 16 0xa03aea0a0c8196fad088b26f210b170320a054022e00828181d7f0422a0118859011d1716415b083ab2e2164663a2e0aea5a04a623e1d63418ba8fb080327988875ab214cea01031718642379f91a044e19990a8a5dbd1c53023a611fa619cf29b8a18b28a10d44db01c8333718f00c7d374fbce37c199c8908f817a183e5d03212b0ac01859d3110bd1e3286198b206423e238c42243efa335a530cc0642de2e163089f118fa8811b3a3c672e260048f751f8bb1360e3c7d441c37158ea191f886331f51030047e0a2972f43118518f20c84cd1c019c4bc2f2310ee20648c66a31e0060e1456b066643223e368cc2100818b85828d859310c46c15d28c47e21ab44d21d28f888220886f3cb2423083e22188d87d3159010b47e084ac3f90cf5bcc44c1110ce605190ac17ad01cc4847d1842eda18a1808183e006156f1b40103b3a682e0ac25608c03736f5e83d39b7965140107d1a0e038963c376d6131753b)))
(br 107
(br 109
(k 9 16 0xb46f9a8d0ce66130b40c1f1b86b7866999680675069bb086e0d0b51a42d23496c7503e37756101d6cd2ce3096df416cd22383438fc6de8911f23cb469374505a265386e42061bb3c3433039a6bd8d0dc8a210d693f0ea263a8040c309b8682d05ca44c061b86de86e148980d1414898178d0313e6e1aa6560980c1a6923c2e019b8ccd39a6eae876b0bede80e030dc3424574845d0dd35914a0380ecc5fe0380e1bba2a41c190323cda1afaa66e94afa1183f1e349bcb9faf80317084663e2eaf83f2e23cdaee09ccc52010fa6603211711a678705d1a4223c66c2fa3f7a0ccba4e008b801cf8cc7c21008b97f4d6447a3820d24ccb507911f00c338f09ca45d142902947bd7700e309480e7c463e1128e196d08e322729004324336818ba988f9723c7c2f63ddd1c178393e5233270060243884fa5f6f34866030a6f5245cfc2c03e188d0d3788f9f019a616927e61a3c23244640c19009a642160d00c0e33755d08f4f0d00448a489183213300fd8f2248c21249997824e9c786722da168e0cc2c2f0a4341997823199794858431997839f8521481e441308471490b069a6cf072f5d2700c9f6ed0f3e233323c8f290d0270c9791819032236460c851e3c245f51c49272f330879f8f0ccbca42c0ffa444f128464e5e09a25a53a90642017d134be0b8d8f0727c5b19918fa5b91031f51)
(k 9 14 0x450b2454f31114311d6f48a54a9c68ea108c2eb7a45298f9283373095a44d218eae60f978184c045642723168984326884eba6189364d2295ac8b29b531f81808b8ee07c1c3f03451d4221789e1fc687dcc29d680818b8ad01cc47e9b8d0060256263786901de8f8033145004034353253b04ea20351d5a2601c464fb21457428aea3c68023e288139180d6c4202132b004470c908322c634561f111a63e4e08832fada8607d0c4714c8a32de27231f55a4511c3211430fa3e4e1f84c84cc2188810df54dbc648d010ba8dd3225648a219b54c9b3f2103170b056e2311380f858ca28039793a8814d0cea73371103e4e6f25d6c3418b4d64158ca282f27515d4f164218ac756f4f11064197d14c197d431bc53249f47c9c2c5c5b03eb6174b65e4e0e07d9cba4d14ca2b6ea02188a3ce1f944eb1a1f6349f678b19c220d4509b318f023622e0c4444d888094cad0c234ac5d345308b1e2b315b1329))
(br 135
(br 97
(k 8 14 0x668a82e2f928f821129886fad178d1f4170f051d41716c04ac108b8865b2516c047c432d99a8d2d908a8ee2f03ccc16f4630280f331701e07998b81e0ba6b208c0e0101e320ada1a6a4196f0329346249a7371a27c422e9b00401172b05c4a011f02bea180a988621e4a0782ada982f05cee864a02a98040b802436300494652425079cc078b87d0c1f5b058af45c3ccc15f461388de051718405177500443398046526355c3883d8c36878286d210840f02be998b9f80a2b80805171283c1a18ba8ea01570fc8c607928770f052c8867300ab8c80f11248346f2496c84110683c02b200ab8a8690f3f45)
(k 9 14 0x422482642162e1b28d37be8b8512bbeb1837c515d0c943c0da42758d5115c1751250dc10c96c45c3c140f0771953050441a06807aea78320f0549590940e8c8b86d1905536101c161242b210b1703b90a294d8c53250f0b21a1f90886a612856320f49058b6918c29b1894dc3694c08874acfc45b6a8b187801b31161e0650c3a560082c3b1afa03a03661886e160f0ebee99160862b1637e34da02df4dc67154c248877c013043ca6fa1b4ac3a1987c69f8866d13486fa1984205c5b6c6a88bcd8570392857492983a2995dbc6457750255719108a8fa15ae83a0eb1ab808b80ebe8b89466129146f2f074fa27e9cb28a02ae37854015905ee217450055d743c0781e42fa05c170f590ac590f455d0427d2c84a8a3e9f87998457527c04332514c9224892177d330f57052d032020084cc413cc5744a6e0c42d4500401495728ae91615e2c57333715c020a8396928783e0e8acb45d12419511f16808ae51032a23e2995cdc347d298378b168cd5c910fa8928578b114ae66308e2b2389854c7d571c4eedb452d0f055b))
(br 79
(k 9 14 0x4d939362208b188a5316d5c941d02642270ecd8a25701aa31a2895de56dfc2d0766c1443a6716198766cad0e968a8248a8e8131d9b0117051176f21c540fbb86e1885c844e0fc844e3e154969092531d098137dc3051c321004763428999b469c78cc745c270f85cd3592982e7e6f362889c0d139b85723545bdfc145bdfc4c1f14536fe02b6163bc833d5102e0ba8c3ab828a4938512f0bc385833252285c249283349054023a2eae5a114742321ccd4419928055c11a44042c8915c2bcb914ee1602e3d453c356c3d058941a128345b3d450f44a6d0559cb6a602e0bcd531f915dc3d0c89c3d1d4969050143a9b014342353c26de098a8883a0ecd808666903d38cb868456ef43a82e020a938e82a05034eadebe3a91e1a4308c2a4e3a804746f3c8556cc437af8438f52a6cc47504c4413011dd3590c52e0d074621385a48771124b48220682ad8011d044130880836d40f41a9e1300c798aca282e27066112706ed83702c78cd7c270880474fc270e80b2700474690682c1427068442ee3698fdbd9c3184dbc0d058287aa53a93613011d8f01f1709c8f17050b3c8050c0682f34fa09c74621fb5b5329)
(br 149
(k 9 14 0x15c3c132114a271d0743c0654c7436a88744c5e6c02868172b028983259248ee174d05c155cec02bf89d3607a293602c3d8425029e8fe3b77530761687b08769216915dd5c0f0287347a7bfa8ad83e270a63a2e0223a2f1e0b964175307c1d174509a05174da8b3802915447d6c3b168c22690c3ab22348d2b1d9b17130b44e1a523a95c05c0ac2aee60b84e0518c0a171d574900721a703e9ac204c5ca561051dcfc06b9a9805d9d8417a74d02ab825268155d24ec3b85c14531d05c171d05c163c2d0f85175170542e4e12422c6171d09cc206bb9241d075d45c5aa3c7c47ba8ba882b38510898851611743290bc4a050543e05670f4611307c45f4029682229028fcb847a29485e0508aea0d291f0e65e0982bfa881a1d88f6c02beb0823050949c621da2a4abadde823564745c0e8ba98c60b98c84074d5108d4d02de89a055904c0d732ca98058f1be0ec6049df63671f0ba28ee4902ab9d81f8d26cfaa63b924057d1240ea48fc68c271a4aeab8052eba8ba160283a88760383b1a3e8ab64d9757a05c7564158758c635d1c6131d174526cee2681d9b75175302e9a052d82e5b9b512991)
(k 9 14 0xfa0a5344e1d130ec5269050ea52ba1780e9498c68261514867291d170523a0f050c41e295d590ea0d0505cc605293481ab61480a21690356e36f4270b8174d0661e17053b1d40b4938c1efa2e8ba9201c7c6e1a0ab6ae00f5d056311a49051718e6c7f1d40e1f055b0b6ea2696c44173196e6ca54407b180a2e0784c01c443d8c248a8b8370d1dc178f212482b48160f03c3e0ab6088ea115d074a24e3702215ba8e8b9482a0782811631f1be292b18eb45ced141848a514f0f04e523889c690f15073690f1488b18a657053218aab9d8b62d0b54ca21e4a0cd14a6511d87107a294ca2b6138764aae0fcf4095bccf2ea614c7e1e92d214cdcb62f8fcec28b396ca43414078220f3b07a4e520e149c43f298888a19dcc743da4199a42d28ad8780d1519c86a60aab9d928532d05ae216878151f515b0ecb614938533b2d87838a63f1456c21d9d4ca43403cb4ee42491f84203e371486cb9dd9d4da4250cc9c255b07e1a76ae0b7a249140f2b81ea2b607514a2522294c519b15c078541c08838fa29d80e2689b07271129630375b0f07c672da995cec945917d4c128781a3e0781c1a1d7f5b01c1ba9869481e068da330f1f3b059179))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch144 : ClosedState 0 238 (0x10000040084000000010000000000000000000, 0x105b3118411010000000000000000000000) :=
(br 80
(br 108
(k 8 14 0x174d1b8072500c6e2ea60b86e058d47466468062a1b8923a3f5e1aa4c1d0102c0692a6328dd5dac17078dc0d43dcc74108dc540ea60b806070f4501e8a0a81cdc3987a6ab9686a0581712a600c5cfe8ad2c6489ac16245e4452b0100e1a8a8c625238d42a1eae3f8b1790048e03150f452d02c15856a55d956c00e3e9a0207d346e6a0f82e63150061f17cd0b6021081c681347c0ea4d6bc1b9a86b162c804131b124d2062ea6002b6260681e0124ad9a803358b0020083e92069a2eae06c071e3706c012b81958021900cae6af2528b522318b404bb0357642570315453b0559a8b249631f6b02c6c478bd1453966342a2600d24d4ec1a91e09978026b8606c1c35098021b078343836470b8d7f5b51)
(br 132
(k 9 14 0x1c947b188077b2d11a4214868b525d7b1b1e167e0a3e1edb445068031b051ec94dc032784c0d01828220d00b7b3203353f02f53ca434bd0d8281a0dbd929b82a1ee6414b4c42117b32108d40c1411018d44c9685a060a7e1e7603d1c1508416641a828ec0c0d5e43c0f0506a0782819da283b2522c760a1d814d54c1d8980683a41da9e87a381b91d6a229590878188d971b05014031ac11992380e0c3cd4fc02c6c4c238b4ca1e159d9287e9103c074f43cfd1c10e68c47e360af6b60050fa73d0ec3a4d1124c07058f81ec1a6407ca0a421343a5182c180cd45b32805058180b339a21c4385c56640b03cd6700699cd1e40b038d21c2e0b670a40a6b7a2d99435895e5339a3282a870583a2f9ace0283d0521c2e520b1dbd895300a3a01453be5b2b0223e1e5a83d1c148ecac3a1687bc83a0845c2c1e068a24c3c9a02c3d6c5b1d124932105052e2058a4442e618740a4381c0a23e9c4216b61f1a0220581c84ac1e068a1d83a1e45706b61e292f4030f05353f63)
(k 8 15 0x2ab68e170c256264a474290382e242d9580b6b01ca42e3a02c60064a6e0f1fc0f250fe02074a416a66ab6035016b245321a80948e8ce890b333ac90845e4020b19c02061ec75e23401019a85c1e7600c0b039081701038d60701c04a534009481606b656039340705ad87801290560e1e02b162b0117015b54701856338a80b58eb186cfc3f004160a51c4c0f255b7b1342b02c3c520701c5246a2c3ebd8c1a9d8520f633f0a4291b04c87059329129357f2bc46abdac2c010581c3c6b0566b3220cd6445d8d4acd6910129635b51)))
(br 152
(br 108
(k 9 14 0x30dbc2a162e0085425008388e013645636164e158d606004ac1c0195858172d00216070040dac1719c9da4558c05a1701032b00410c04c4011703153b046110a8b867156302aca1b174935b32b181164d6c76562bd747c041c171380e809398cac18acecac60e808a8012ed78f85ac80632809c7cbc461636215f40c5c270540e3596c2d94f20545c9e0a90c430b670760f0705be81b180e0545c1e064a058a3157902b270f858d8431718c761e066aa611cc62a1d8f21e662e81509c7dac07b183e9eb68e2782a17a5e63671a8fad80833352c5740f9a83e465e36161745b1f011743e360e358b61e058d84785404ecc42d858ec7c10c9a560b0a8864d1080b5821010849a3e108a9d8b81a88170b18c3c00c5d444e790c6060118c2c0e5602e470b039398c0b351f6b004030089c3c31878041cb400838ca0c808012d030f0c635270046a5609c64a6de00c0401b58058c015d1a8f85ad80e1687c0407dcc5c170f0b421a68b84d171f01033b57)
(br 132
(k 9 16 0x5ae8ec18875749c488e835e295818150b03e150b1d65630cb0a1b0a416118061e0b074a45c0382c370f8503e164eba9e0c40b0387938282903a0617666702af20a82d1c028781ae81d8d0ab280b1d03e032b5d4563590cb0a468d885150391a1f2ec542c2700c9b1546ad8786b0b6161e8e10b2cfb180e3181e2b17b305e34070781f26ba0d80e2905b58762e8382d94071482c9c272d8b71a1396d743e9c0f0382d1a4506501ae8783607a240c1c3d0f99406174e429e07816171382a0b0f470c6bab30b8635d0b87818295ead67c0390e945aa29767eec4303a7c846c142d878b627428665b0f1516c520f1d06e21878aa386c0b86c143b42912a75b0f03353f006795b09ca432c28163614846291d3141e069e2e0a81c65018580e32a268e7c5b44a782a071942c9a01c549c29058e889150382d6ecc73058540382c1e155b054163a0a93b280e2c8581b3b191a36d9803d559816878186d9d6c141b1d85a310505a061e4a0e85b44d98b6a3791510c430f19d462a066aa62eccb0a0a42c6c01c9d74179303c650d8b9175414888360e0164ebab253b34f03111c3d749c0a81e3af21882a0b0f475b01c19ad86610aeed4fc2c6c142701ef21b5b257b)
(br 140
(br 98
(k 8 13 0x3e666d051b19cae4d2346a07050109b1502ace0e0383e0a6602855e6444d1384d17294d8080a8e039361e0503630c65e82d588457af47c8e6307cc211c061b008f8c6f4159c14b18019d8a4c4fe2ac03038a6f724a5bb1f010031e471ac15872d556023e149882a289e151980c14854031480d780a15004a6f59cd56c35028072b0a4544f83842bb339982a34151662ab6f322038fe03958540ab60c96c9a520216c3c19e0c3d4f33054705c10912574d6b0aed60700ad8780f5b20cae0c80b5828180e2c8568dc913404333529002064f87a9e664faec316707051b5d)
(k 9 16 0x1476850676b1d0d63b078563004358a404740383e9e020081c0c0df05676b01038a4758c03b280e15746310a708eb18291941e7c0711ca53c1d188289fa75d81f32d2e480ada282e0041d03af6310a0284e0e22808eb1b281d11c293f875147c290e8a8081d07074222a0741c0c57cd8074493dfc7422958fe3a3e0787454058c189d9fc0077c7594310c47f1d0145055b670a40205007050d6520262004b43c9c3c80401032b1ac01af0f6300262489acca560082a0700b1878023c87862ca0a18c15793280c0fe80958c5156c13c0c3c2a01e9e061b07855d5900a5a428758c011a85262004a4741e0141e9e158021e5a0701c023ac603c2ae80f631e406650512823a7010560c8747c1f4701032020e83b1803118787602072506b18e6e49ba0391de82d982903b18943b0a48f0c9d9fcac7f064a4763e021d88c2d3fc791c931d054504f030f08e6501a79224732c988e65230503c1f1911d4e02d99180ae83a079981e0607c643ceaa8cec04d56d5c029686e0503c2387ca41e9e2500e6230878293ae82795ecc7f07a3852189acec1d7f450101f32ef83b329e8383a4f83abd981d01ecc9e6fa4daa039200ac803768a0a08c014f03a2802ae03dd9296625065df2b014741e2386cca629e27833aa02128140202894d501c95727c148881d3c191180ac84a01bb5d5b7b))
(br 92
(k 8 14 0x298fc5b510ec1e0a8754c7eca0ac74a23f011283a1bcfd3c1f8d8029e1d1703aa6079f8b60f510fc3f0f65054058c2c1b85816010f0b40f05846d8a884d512b0110c3a5328be9f8b885158382c0b0382ace1e078b656020441c16058561507338786b8b2d8b61e158e80d785181c3f054c039165b012b0022e3a0ac041ae0cbb07c15b0f3f0026b0b83e2c6b09eb1010387ada8b18075b2503054161d02d6c1501d780b1b0183a218ecac040302f54a6de0a847008e9482d6cfc6aa8cfc0b09e021b295b5135)
(br 138
(k 8 12 0x46661d0641e02cd40f8583e0e3a4e038cd440e94bcc88520503c0517949381e055b05c1e511380f195bb102c5b13948526a064a42927166d5195b1d91010270f1d05b1d0504e62520a31a055b0f0116c5101f66b71a078b327ef6f16c7c07b189cb351050b47016054f168050b808e8054f2cc9a3a2d0f05c0b2187c280b0785e0ad6a2008d601051ac02050614f0b218658c6b3f2140aa21eb6060786f0f8583e1e01c661e0af62d0740e9221d056b1687b18076b0d6162e358b43e14b60745c1f0fe365)
(k 9 15 0x281c1d350bc0e4f1580e621d0b0d63a00474d4010d46c2c9c01c040389e430c80b581958650b00a2b010700c9580b5818eb180b650fe370705c2c6c6b0d82a2e070a0d65b2b07b190a0f0281e0515650d6560f0c41e4e07ad8083e311fe146c26914040e05014020295e0a8651405ac153c8f20a0ad787b180e05002108cc14b40cbcb187ad82a055ac1c79314863183958543e140c0308e016b11ca49c850143c0ab5b289e0205402d606c603d3881d14149c27008141585f0c2f19451f1b00423b583d8c56418045465052942b7f455b0b592140091c74152383a020700a8e13c15942c008a80a1e229be211169404ac0d8dac0b89c748e521fc3e2b01c16d60582a1e4e0205a399437028012b07415ac65358781ad8008f9b2d6139ac142c3f83803178b85c28d9f80a03c15940508c04014741efa59655b0371f311b0cc0e05176fa11dbc3e9e01cc4473287829381f00f18026e8283fc6b22386c0376b616f60335b79008785b0109ccc48a7ccc6ca4292c86642bb02f2709f660ad6015840f8d5b470ce2102a78674f5b01056052304735c18299956526ca34431080432112b0429f43118cc14bc6c2c31958540f138285b2b1344a2905011fdae8d0c53e3f8c40431210465e9127051b0702c250502c89050f021010b0541c15856243cb117858e283c0f214f03cbe248329d3c33a7908082b5800b585816294ac040e0ac1cd70a1e1081e660ab60042c210ac21836b051b0351))))))
(br 160
(br 132
(k 9 16 0xa76311c14233181e660d839280bb286c4a4e02c1ecac60da5d6e1c02938ec340f41c16c60cde4360f0f41f1b072509c1d9ead81d632dbc91c1981c16b6360a423c81ec61b0143a25de48e2ab66a0683b5799c1484631740a94d7938ecb66a0540a7a0d02c0a4209c278525d6c54d51c2504c3b050d9906a1a974149c1a829d8561a8f96ef46ea4270ec07271308303ae8a49c760ab204e4bad8769d8c23d3828b60996c0b630da280fd75d8706c26914ec4e2625c6c143403add8c2341c6c4c03c9cf40b8b67a168e1980e8db52357c4546cb8d829080f028a434272d8a827050a40a1b32068551c291b353f0f419858e19f12838170a0f41c711e85c2d8c1e998311f828987a4f84c6c1cec841483d63051318d0a2a6a72058ec1d10c280f148b6163205c381d851949c5d3c1396d1c271d96d9410e347e761f8452b46ad858a46c4c1e8ca1eb64a02a33792a667c419cc81e8e7e0fde40d993b03f224b8847a8eb6034664e068f80b068fc686bc6afa5cfc310fc2d2eb6360a21c42160430513213b02d0e2185397b)
(br 108
(k 8 13 0x398d0a87c0687202b25a109982646808e4ec0d058843953004a6b2360f59532058d8ba8d1d8a6a70707428bf8b2511f4f07cba4e1602b62d8150096802362e3f85c012b2640239153b0b6288d928e42db284a361d86ce4842246ce54c1e9d82bcaea4a67ab609a723e36020e2d8655b0d8e54c1b07c8a22ac94d6c042c2d004ec2709a9c6c13968ec131325d27011b590d17c8071b2b8761b059c97a0581d469c1c8cc270f83e6e360e0dc7c393309c6c2c068f94407532b8e4ed84531d8253d03e4a3651298381e07575b7d)
(br 140
(br 102
(k 9 15 0xeaebac2029ecf457350661e0b4143d5d15cd45431938a6510f071847a3511407b0aeac8faa607c14ba0a9aab80af72215cf64b7af23d914a21a9447c4528ae8a23f8b43e03a89ed16f45101c3afe5d03551290cea20e3f4a16574070e8f85a0fa89eef67c04530523e131a803c78d47c357f051064f291e40a0ebaa27b1b0af662c9459c671ed145fa01d4cae2143d0d83a980f0512abd98f20e809459c150141c370e84e051283c880a8e6519c070eac80a2f296e3d288cab2004caafb3532cc6aaf460742b073d1a964651aab8572caec2902b3c1829674f1e4021b07515d0fe8ae0a81c07596302a07711ecf41457350660a1eccc3c5d15cd45427078f41c0a81e0c673302a0a452eac94c150396e25051062a6aae03a3e0af722074ae6b7af20e827bd8fed80e7b299e89e6a0205e8a17bd9d8c60a388f438a2ac81fb532b83b28051481d4c057b1bdf)
(k 9 12 0x1c8021c838ba529a0cc9a521288f5f39073701360c1ce574147b0f62a721b8d83a070788e650f6210e8b9c8a96c28332b8285a0081c6c0b8abd82e57808d4a57c009491400994b447009486d64331489e1981c15655d749c0ac288e1e3c80a8e35b280a72660b33e024705c0aca0a814e4b4138ba3b5e0ea38ce0bac83aa60205d5e3a7252c6008021f09c545c17043caa6576306307532b826f6fa00abcb272abd4cae04d35ee346a0c4dc07394cc84613da69c8332b9ec8a392d08b3922c2b187b270427266575f653b06cc61181c3620cce0a6672318ce72339381f579c829486600e021b05290840b9d83e524ebe0cc3b0d839081889948521b0706ccc14e79402948153959a318c0e09e2a3d050ce8d0523c1827070783d83057900af78f5ac14e4cc2689c277f0719c673319c1c0f60c3d39332a41f940d118cc834f83ac828d86c8d9384f03808670709e1a2c83cf80e6636548f561670043234cc31bde07593905295d51))
(k 9 15 0x2e0288a0a814fcae1e0ac2b18166303a8857170390e1608e3921510ca0e570593828654526544ae1e0e8162b81c3d8c22b28e6140500a4202a3c19e532109ca8b59981303d495c078395ccc0706ac82e6122964198288e650f576301c0e8a8b8ae450f852d03f1d350d4045701c6a022c95e4403564aebe8e4e138d42729cb20a1a2682a4e0501488010539512901c050b03ec24e850163e05c2a284d07058164e0147c0542807050b270d5902c01404420e108420a163e720280e0b853f0d479468f210c6bf8382606a686a4e52198a51a10958582119852593913072c2198c2da29034bf94b216068042f1b462e6420e0aa2360383616488040283cf4e2ca1b244df650dee8c2064146c2c0ebc804366a0daca28df650d805650d858166a0d994650d83be9f80a470a46c0a87836526a2380414c180a8d2f1b0b1e47d01084fa360ea208e65dd872642504ca4470bdd3500ce343c330565a97d575b))))
(br 168
(br 132
(k 9 16 0x8a0aa9ad8fc3e07ade1f0b0dc522a4e03c52a63f9b0230a14d0c0a54c7e2b324fae4286e0d9fcd87f08a1c3ca90b5b8d0850df4c381da71102207819d8064d1362614030dcda982a1bc3e16654c86e1c079d89c3a0a90a270b264a69c1b1d8b2af9b56988891a08c523a56118a47c4315534f170b68a2d81c5b0b3f01e0b4702d9447328171a18b6e2799e93f871647f3296d147e23c4d6d590a4768f1956d149b09cb7e245132de14bc91e3789c53322bae268160f5b8d3fa7111fc0e0b022f299290540e0b8582a0767c103d7916d96340f5ac1e17148a81c16d94f42ece254d8c23a29322da39f81b270624c93d7964eca95b04f6e2d9e82dc6cb8d9f868c63b06c9c0d81b4cd4d9eb85f1b8d3f2648e4cc582c0b1b5b53050769b9901e1e8681e22875b15a63650ec6fa514039e84699018681b0716c3c46a410c441790d7c8cec275680fc918456c3c3b2d8284e5b0183e360ea64a09d1c0d0ecc80c56c45cc290895e2a8e1b1cc0ea4052d85bbda710cb6d7c926d4e53ebdd876138143402868442a8e1be93f01e0758c761e5327a4e522209ca434c5218140c2187fa677910c0c554cd4191d885228a463429b8a845635699c2e1c1d8140c0bc587a1737028a80bb1c3836864298cdc0a16a618c760a0dc5f0563428c5171e9d8a9a885318628616268ca1e98a19d86e4d0573617630be624d3b291139)
(br 92
(k 9 15 0x1b8fc3591afe1ab61e2d84e5b0d290b6b2378548516c3e34fc2c430e87e4e03a16a60a9f94411a88a4531f85c6ad8081d28a380414d34a46c368a46c2c26875f4020d804fc4d09a027ea22c8023607b7a9818b81100c58dc3200dd41387808167a0082c010317004030ec056446bc650081e07b283d15010b05c0c0b1483a272db5c4d2dc6d38b10744fe256790a80889f806018041c074d0f2338083ada882a0f03806160f491112702d6c3d1d2905b14d98a8295b0701eca17120b83a06268740b5b5901d1728ba9480a9b18272d06cdc990080ebc00ced7c075b51250377915058c6270e8083a138ec7f5b01a90dc0c8a4050c3b058a49c011d01d0760ca7256c9902d1c0b1b10c3b149384e3a03d27e004a4234fcee2c0098c1b8d295b5101d1d80886271b96c541d0b190062a2d97c7e1b0b6f004360d9b8c65f1f93801631f8e87a31068540cd480932010dc383616b652a66a008541d8a9b80210602c6009cc94ec3b338a96d1459c04a534010f4226f8b9c39a523a0c4a414a180886371508900a98a79a3f291d350862f874a22a06d0c2b4d0e808b837150a611c118a18fa111bc9aea218dcd5cc430ad3404ec0c1d0f4008eac87a52a61f9b46d8b1b0b39)
(k 9 14 0xd8e4dc0b894ec572914c6c9c3193872008e4a41544009d9140040a325a2907c0a361aaf44d6d04e239f1bd79dd485a13948270942e9abe76af4e3180f194722ac61cc296872051b2a4a65706aaef21b01735570300c1715390e544ec572380f82a88d8a27252de21453632d18c8e13d4404a4010045c51051b04436030be4e0232b1814ec290282d15850171500968a58c1b06d0105295104405e5015b4ece564473296e3df32dc7b823c91eec23996dc251958c469c670741f6e3d1fc319d8f888080a01590cefe3197667051a8bb67011f510360a250094a857185a658bb3046154701d94025167532cc016cd4edca2355707cf37918c0aca1e8444a65310527608bf994b7088f8081b0082876053c80e9882b2822028ab20530e3e328058c4a01cc61d43b282a981d82bc80aca194fe1f03c9edc04148c802766aafbeb622964720b8456f1c9ab18010303a8806352142a1f228e5cc2983c0c53356f03564b414c02062e12838064300dbc350e50c7c230393858d80210d447218c23396f5302b4da70103114341b8680c1b0dd221b0d24417391510c4339d7886a60c9c81b79a9d805b299d4c5135053010a253013505bf80e0b004d55e530530107511f8d5bad)))
(br 64
(br 184
(br 92
(k 8 14 0x589a52128c47bdb0a235088181e2cec8b6d390a43506c22727601dfc0108c6cf60040cd41b089c9d81b2913d8e690317db00b00818b8016d1064f010302b1139073b8b3f0ac488889614388a322225207e510117017af004fcac53578fe14ec03d79443c1ace54cd21716c605cfc2103c2e655302c5272358021e17af052e2110782901173f631d094071494a252b07a0e5b8d40cd301e2cf622627229abc08959cb1825d301d4c7e15807cd31391b3703c131a9480f05b18fe29130527e14a89ac180f030a44c3291c0352169e18c3d010b0044c3f809a8e80d0086c4c0300d78ca850d8568507b1a98010dbf8712b07b19f9ec1c03c346a7e0780e0b0f43d8c6aa600f4f15477b695b)
(k 9 15 0xc726318c210281a8857011340a3951293d80b591f8620b0140e0285d48fc0590844e40b03bd8f85593434a437c58064216148847254858020d1085ed6060aa2361e86c01573d87f6103cd6061b5100e0d850ca7a1b0b01eca7e0382c1b137b0523613c842c0601852051b0d5117c81483dc40783b29f805148d81fc8281a883a0f09bd807b2b8984a2aefab600c035d511458c0e8b9742acba0a020bac20a0c855bce544a4015741481c37235fbd1cabea618574309b8a57ce47c0dfa6615d0517c191bd340aba52a2360dc42be2bcaebe2bd7caf574e2bce40bab836a24895e6272bede0734d6d2bafb09d8520700e6e055d4281c9baf84d5fdf3b7b7500c03513180b592280705acaf40b391f0ba16a23607c451703013d3590dd14a2363780711593901b008988a062e0b222726fae5e944ae6f07c0081a8914ae3761004229444c6d65f4ecaf00efe8a0680c0d0b5102500838f9641f0046a76ae07a8beadd680663ce4117b5f2e8be5d579ee1414ce40a88bdaf9d81eb2a98ca29de9147222c603a3e6a1ad48fe1f32a99ed6c229d8190ecd6f55e318eccaa60147c650b9dbdaf88f8511e45051b0d49a3702914ecfc299ed943e0d83402a98d43cfd6fc4592987b298d5bcfc3d2f4ad45075167e39110fd4d8c2fa691422d68b81b1cd69b8433931855943d2197c6f850d48a050f3f3bd769))
(br 108
(k 7 11 0x4206a21c81c031d63144470a242062e0387472d6660187901a982e8a3f9cb1b48161b86f7a0a66e299a4841c16723e08a217f071742d446c1acf4451104c160886c020ea2fe15c540d928a6021454df41c018bc3a02163eb61f40c0abc80d8c0b818fe36262180c8a038443eb6020188659070da861f01cce593711114040087c0c690704c0e03a921393b)
(br 132
(k 8 12 0x1ec0dc841c94211484216723d834235300c33018581c84142f8e84a6e1b8740b0e80c841b130a60d90859c9fc28019f8881b3f130ca299ec6d7c941ec6c941b019f828de12b98e61f99d52862237aa4f40d894795488af8227e427276108760f45042f20eb2a98221714e220f450e8148b07814398880cec84fc1bdb82905c38371505a9b78140b38871129d9e8650b1d88909cb18360148514a67b04a051f01ea60792b284f908784c1b053ff100b21228039082bd8f81e1301301908d829fcbad95e7b084061b3f0845b0eb383a5b03c030b213f630b6213f0b68ef6263d9281cc7aa7aa398450ece6e044c414c1cdc6d0c3715897189b8d87a368d8581fa93b21399b)
(k 9 15 0xc5ccc0301dac5202e06d75e149fb18050311c06019ac140b0870b01b5829c99800829c94a887e021393d839b80e030fc8730c84e4210cbd9f42c147c0e42c009c94c58be1accd840104c0e0bfc0c84e415446c17c9f45e0710a0eca03dc47d653f0fc119642c3a07657b1f4d604c03a73ec181d85456c0941cdc0a0dc2807029accc05c04723a52c600ebcba6303c358f558a380d85742d47abad6720a660841c3087a03039cae828d8133905d8303808da5d1b0023e310f4e6008f40ff45acae9c8294a8802579c8c6ca0726607210461b250620e726ebe76ea01806c62d90c940182ec64201ad80803212198cb62d948982e0510103178b1167e02cfd458c6e318fe0d9489adc180300c4cfc03371440b109fb1e381b5b0f6b64a046143d088054c3d00446bc29abd6d458c1c0b9f86b02202fe26b60885217012240c9e85c054c0885c06bc0f058a4fd8c743f838061f3f8fc7f6d0b1480e05642da162904297094c41cdc6c388f4a28b0f4746e0e1ac4c37112d6de1ac0386b2a616388d67a1129630a40090818660089821731643f2101030021143152221521078b0360e2dcc40c071480381cf95807b73111373b399b))))
(br 92
(k 8 13 0x18446a866d0522618c754ca209895ec353fd508e257b17d4407a398c99368b81629353f02c5273b21b43c020a4767e5135004220384e5236a643c291d530ec1e7e51631281b370443a521b5346e7672f21a81d5f171445f7b2503c06268dc4e4cafa99458c1b1697c0b8b094366e1d392b0744e109f8dc1b89c42448ea98427e0e6293d088e9cb181cc0276c716319b844a98e58c763c1d1ec9c6e1e84402516311c026f18c02427e0dcec088eb19ca183d08b4804288427e062e1d8a44c7b250023a09c291d8900a98fca2c6149163769399915)
(k 9 15 0x68643d0a03459015700501570f03c0781a281901576305c032b8783614b4451f95c2b80b181a13808e544a4112f8170b850561609c34a4018093e1a0aa2360382c1e07864544a02c0e1e0a01c3a161506c144dec1c8d80785d7514a602a2ee6ae0a9c9ecb45d0055c531b149be572ebd9382ea28e44283dcd5cb439296306ef605c0188dbc954cf6398f1ec72da76ea06a2ac60982a070680f612c80ab8570f15c5426c60d45c1b0a5a0b826548f22b59012705616a23604d64a200c22c6391146e6af205c0206008983403114b46e6a561c88a392d0046a37818b8a9dd681e1a964111a9c81d5f531705c1ec9003350f6f3c8350f14c6a2e2a7e0583c371483c5421a6444155317029117901e7a11155d0340e8585d3d077b1303c0e4a2980b038dbd88a0f57c2d0581c3ded741b2f83cfc149c018a4440d4f1ec4c4a35044a6298a7324a298e4078188a1a7e6af20444c4a168dcd453088f4e4ac112982d0d0a4444c03219a8223d4c87b3288a19c8a8a6019a8395303603a9351380e168dc727af6be0a7600b0aac9140b26454fc3cf474ac8fc0f1d84e52f2228e4ac63f2876304ed9784451fae827429f8e6645444450a42a053923cda0781664fcd41ade89c7202cf40b17088b222dbc4e1d9915650ed1e02b680615993f536369)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch169 : ClosedState 0 238 (0x10000040084001000000400000000000000000, 0x104b3118410010010000000000000000000) :=
(br 138
(br 97
(k 8 14 0x25017750306845130b8be1948a6e124a4604994250d02425650b8187808c0c5c2325530be652575156f01f0d9b918650d9981e06fa007b7be818b84b030d8988d0cadefa061525531dc2e308c8770bb08d8457709406fab2020b84f01070026307c5c6496060c92a4a1846012464a1a19d8418515dd640400b1859031719cee11805640490c8dbc954c6100cc603612464adeea03d8c020092a4a68960d1842d45115248b22d15dc040d00898927100c126e01825dc956c2307723091901979094771909230d0199d0959ddc2783fd199d3eb089d775b0155)
(br 107
(k 8 14 0x13c8d745309ab2464a1b89cde26e28255f0920656861d40dcc2d10c9a06022e035042e208a64a3e90c4c1c172284e5e0b8c94cc1274b27d0ff8864d170fb0601ac84e4d432b130101a5a031b80e0d2700c5c034105a03450b56c178693808b627438fa1a262f9341343ec23249451356a6d0f9b9ba1b87e1d6c948c24190de750d019185c298185e370d03859249b96cf23a80dbc8d3c030386e070d1bcb6468221815ae91c8d6c040710eb646024065686269612464460cc9c864900c86a62e2183492218122f00c862e920d1908eb62723410245303006b205e8e32595b0349c8c042c8188c23870062ea60386f7d230d130b)
(k 9 16 0x1042a2f2390e49651241587091241725824540902ede0ba0a48584a550f1909863710bc9c2f2518c4a0e488c23083aeeb249017f1641356575844d17474aaee0ea4846155743988e3d15844d2abb86853590388c2a23edc5e17aeb088a5d492715427071649224b78611955184924e464a121582bc515398922495808d920a3c0444aa9124e4d2314c89871509170ea0d5d02ae6020b894438aae8486624838042a5e0098c2e019cc4d24a74040112574551707c942584128a8040155006de550d2f191145937ae8063093812de4a7306504b7ae82f04b79286833128342402aa461cd8c0d250ba98796811d249c2c01a29dc0ec885606ba06a3a58ba139dc5a02094dc012d030f094490943ea75573ddcbc1f48259450110f3a7d55082490f25610904701ae868043084928dd250951524092080f2d010920d12de42d019105a1e06ba0492c059392d2402389dc351c0b40c3c03507743b9b465542494bf603c121a048087f0f04ac212fa078fe058f808124a931a0495d06696ab3a54bea384a3c8f2191feb2554a97d098723006154b1fcee1f5dd1c04070b43c0fbe88f1a124aa60fa3ebb80bf80615a3a58250344efec211d2c1a257709135b)))
(br 114
(br 97
(k 8 12 0x7124549aca1d41c7529370370b83671654310c040c371146eca0e19c44030ab7817674d752b07a2292968253d0646c15116509a022a59444371b07054de0b404150f88894256f450444a6e5181fa96106dbc929aea121d4025a06c1c751137ad0676f1512c36170df529a66048127a71135fc3d389689843170259429219b88865df005b439a699811259c594711743030f40cca5c464292088811bb015581)
(k 9 14 0x2581c110b21c87751502e120aa582e16323a898ea39c781d751844dfc1746647020644653011d1702e27230b71715017671502e46156f45268448bdbccc02178b243b3b08a9382498464a6023aea1356415164049c4a32ab43ad69384e55253d13092d2040086527237507a4e4d2183d00a289c8c4c240650c442b05646ba1714c40ae919b81809650ac2b455d134b01f4688a272f0984927235d14c46ca1207c44ea2f04a12460252d4cdc1c9103245091180c5c5aa282e662585c124608c5e04368b91ccaa6de0f91c122b0441f088c806464e86409655317430b1b05c6e0086e220e4386e22160e8ac1d138a89a008e8fba85d113785d370df0e209e42a23024e5e389842589d7473179b888336f18411811bc2a124e37aa461025259d34249684d00968023ec23aea0451c6e0761c5c2c640bc78823f85dbccc6f308480ea4ae8386f1b1e836321fc2ede1d870b12c0ba29985981054249c6737a687f169be2ece07cde2e661c492176f5d1d75230672719c3d096f15268b27282a0159a3032c2596702e463d6f1d0741125d1e4e1d370705c47431c41719089b87f7134c322e3a16a60a8110d84856451d4752d74717f0561d4ac750ee21b2d1329))
(br 146
(br 149
(k 8 12 0x1d0788e1273007c581a19340d733b009272b1d8562e0f504034302c0e032100e13090b93f28d8ce1317c67470d09c3d1d3a819218e89f29483d0b8789a054349c3a12048263e81a18090d01a682a07068961503213b1344d1390d7c752199c7411c744c24a40b1344e128d0f8ac2690cac26e487c269475791b5914a27090ec77469582a12b23b9488b13848d8737f09c131d29003db1d032293d2709470ec650f1dca58c368da9a0335606865600f6d7c3681878da01a1884034d090090309d98092b190242b13291d179b1371a1680d469cd85fc090242ddcbc093b9287715a58260d29053b609c4cf4ee1208cac12056eece0a8133766b2730b475b)
(k 9 16 0x9da41586806155b4b0276915088425b0d290133608c256c37b384e125b290150d092581806092cc0600d2c090d895b1121e88c9ecca41e9480d5b231b0b410741587d3c16b28245429328eb48da1d1b43a121b99437096906e41138494812118a412de0da29479d11d948b194305e86292103e8632848a49c6c2c0d8589e1bdf09a370e918458c8766c4b1b0b6d03a150643a6d0b1b43e6c55958da1e76258fa32979b42c6d0c235be6c11b78d80d9bc6b4823058da6df445cd816231b410903170120e0381d170b05c3a27194ce271507427c90744e2ab2339943d1d1384e170b6f099b0ac4b03044070d093b12c062587ade1d8f50413a5d1cee2a12b60ac8e0304a58120b818584109071b10c111d2d80695855dc3b0a8883a2e124f8475b2b22c5c6ca44c168a8370f148523a1387455a43b14842d21089c3b220e1a42c0e8443d0b27294702c1e1510c6088b6cd80e17079680e430a80e1e76ca1d8160702c1f36039df6816df03db43b43c1036312eb61a4b6061a57c6c1cfe0dc6c5c6506c068f00d0d7cec2d9b81a5b2d01c7606b4b283b6510cdc5a16ad81878762f8d873750ee461a3988c6c36e34176721b988da5340d034641f0de471b1e0321f0d233b0368c819181c6cdc070f24607692711c0f08cdc8e0ff0c103069183c0fba1b9e43e41875b0925))
(br 154
(br 139
(k 9 14 0xa81c034086c2c52748852e0340902408eac97a058a4061b215b03d16d021a122a1996c761b0716c361602434091111c5a3653da3fb03aca0301c460b88c2c6c4b1dc09021e806de42408125a058d9386629550a4747f7a60ec3b9b651646610ad8a43d0ecb64a1488d98291183090f41e84858a41e8ec841c6c2d918640d8581c7090c6454840c15168170b1b009156f1082e863082a3d6f553b81c109b2d9e8481276058a49b1db282a3d02a4e779b154ec521ead848685b19859941716cf4240705819080642e2715092d0128a173b818909c3a1710c32760f40727108560b84e563b0943e51b05c420885c74a40908a1236069d877025b812364e1dc2efa290ec460260c3bc57d1b4305c523ab21d93a12128122e048d82e1b7d431fc124e1490cd85ed487ae768a0f94770d874613b836779b09b37d5b01)
(br 97
(k 8 14 0x2f1903c3b878c998020a85dbc33812dee60b94aa888ca3292c360f490c7224b05b220918d943c36420d8dc966302554441107824c602564928a68a1826cf4f3aa6711210445ab6020e2d9122119502095906d021682a2212de0b42212b68a2502d12c48485e090bdbc5302aa1a0083c0700a28dc07e1004174b6d00f069245514242fab5cc232b5cdb44b20422e6660c81a2a25096f054e60700ab405c4abead7303f082e1925b688a2509054408b86c22e666422586c4a0b8324b122488c321b0143044020f1981e33255b03)
(k 9 14 0x90d924490106c224916c042c2a948452e89624244b2e8d804343703c1a0683c022a5a0043eac0686c24552902a5a1e2a876c40f1686c5529875d036290b01e66aa1d178102a4b4916c090d805268c490261c220789d6c418894889472488e2787084446c04ad80858b20262409015b02c6c79008470b1b290d044138a878b413a38d8220d0058376d1f3ccf6fae93948271507816361b94d88160789c540b8921e2a5a11c4e163608924de212a94c3c0978278781e122a258dd610f330c2661798454a41b11c1d5d1cce70a979b94888398bcb43c961e8540bcb4b62b121216d1c6e04a0554a4345b03a022e0b892218905a2e0d1502b160da1874b60212025146e175856d2c2f0490c5d0742a12012d00486099b05a4b5d024956c3c0c1ba284e090dae8272904a38091b4d836522e0b8060b84cd812362e91d6c1ec18ba170907a8e171b04eba4781299105c0b9980c27099b024660b818dbe86e290d024771ba2802030d912010915605744d8186c022ec20b84e328785df40109c1a12b609e04a41702f160f85d144efa1024313220d1b2f0b1916c090d8372d84886370256df40c942de6c3629270e81b2d13894fab609c6c2389c656c2c0bcd88636025dc369d5b03010f2030f1bcaa27090124e3c825566c0913812aa52058890b6f1b8090b271b024238482f471b0b3e8056c346f05c09451b8740c078246419335500c05dbd144e163605c86270b0e2323d55298123)))
(br 162
(br 74
(k 9 16 0x1a7505a290d03dd5e6440681c94240d1b1e43e0542434160543a5aea0200c081a048382c039689100878256c010220302521f90360e0d0120f790a4365622960241a5a0780412b60960977124eabab7622a5e0792c018d96c2c1f0e81500ba834aca4204a416011d0343d5a0198c2d012b03e290d8b404032509610122a048085281110ac12024b43c0c0dbe85c092d80858290d9096c4a1a5e3207806b61b12c521583c29815d4f00c0914ba8b8790b40c3c0d3a80d6f0656c191b03092516e120180b92c13921fb70b1b1d4a47d248120f0303e47c97519c9216b602461083cca2b412ee0796994041716c045b9689424009584a12caea0482dad0442a12021a18c0256068022a4b0f0544a12060880c218a4440603027624a040c89c1e6eb28883465210ec0e0e9484e1f0b4903c270f858a6053c088849208bcc891c1107818163b0643a150f65632b459a68f28d65092c41965022f26509018792b48520a9d85a009952c0108e531a15171d0eeb47716c0d29470ed944b0b9d40c1780d2c52c11b063773b1dca4118a4871e363b8b48eb6025603477012d148020d1b0362f1a1686c3b1481a011b770ec36063aad958221e908762314ba87a890d6f1d47a1488834159087a110b8bcb6ea628ea0bbbb380f2843662a120d8042d0d804246905c0d091b0b05a122b3b8113)
(br 50
(k 9 14 0x44a4165e0e834166d02d6c8c13858ce52d209c242f0f0241f365b052d20b0d24ebe124232225818d2ca1e1480d089492de4291f814f5d02215090e8108520fdd6f468881d048892455a4691f42436160c9a4079d9a48409751bd1a5d4f08c0f3b7d03171743c8363e15270120f0705854847f239756cbc05f642a124d012164e1d03c47095b1905c17211fd6cec0d824095d06c2c9c018b8e85a05a39756c8c040ad680e121943e0e04805d42d328a8795a0905a370b81878c80e1703601073a86e46ad818484e2d004370901ad87918211b96dd48b024dcb6067600887bcb3908120187a4b49285a29244012316cf4242e16c2496297505b23092585c0c084270c3a3fadc681b0b8587a1709218250d85c240d848ee05344b0b83617094f424093e9770c9c711e85c74238e88e3d0d84ade48523f8583b8b13af81629258e8363bad0f43d0f74486221e87ba2032102c465996cf4341d19d6dd42409da436164b1dc0b78bead0e8ca470bb341732c6811275d091513)
(br 42
(k 9 14 0x6e1b8741d012302c52d20083aea812dc421d03c430e808422a06108861d610b1906d0201037020f86c3a0206006366e008eba91840b7885d40112db47d00a18fa66067619e040ea4885029ed22e008020e9481d01259361e063210867910132802657505cea2f88804430a87819d867110529a1d4902e239e4ca220f672169630021e268dc2401878c81e00934240181c6cdc8c0082a86330dc240c5f0786e12ea7601ece420483d25a49429019950213602811732a189605c27241543016fa05c25d40b25c0b7c587a4082c8d09171dc058045c3606562042c0b32825027ade3b966062a420a43429110039b3b958067709010a40e012100d23090941c02fa0045e0534049e82a75408b85296024a44417024269b48e2d09179b0442e7729011d13)
(k 9 15 0x12c0b258164e5e05834da3aad9181a1493b482d0db2a040f06c2c640b0b4128101e09185b2b0781e3cc09390201a043d844b07b2a7ae81210c446c328880b0a875943692d226c52121bc446dd43b349d47503d753c1d1181e76fa0606c522214858270b06c0c8c37888fa06762689c291d6981170d222016d24e14baa38762e9ba220382d25a5944b0da5d9b0f26c0b07b481e762275036301c7623873219d8187636be039feb42d06f06b3982ba1969650ba17174b46e5bc5038768943030f01b23070dc30bead818463b1388eb6ea17775a424943b5682709c1df4272d9e848521502a3227090862e13b78d84d86c9c2c7615651112c52650ec96291b1bc0d9ea682a4e5b0902c276502a4e5b09890d0369613874b6121d96c2d848d918270e96c24541b06c12b61d297505a1b17086369634809271b0b156de77022616cac2b0b43de42a21852158d9385a7f2ead97829270ea36120182c5c2393a6c9b17cd03a2e5b02c6df40d8483a5b0f2d190068601a68feb6761d86c1e9482c0d848393803171d1745a2e91c2c07ae8188e5d755b230a45a0d0266c090242e521b136feb71a0da5d9bc3138740d939782e1b03294c20886e6d6cac13876ca1584a27099b3d11c090ecd8b865091344e5b2b1bc9074b675151301))))
(br 74
(br 194
(k 8 13 0x11284c242e5a08c0c2307098d807010ac4ca409159d85a1b148e6330484a011b149182e0cc24b446848960184958d8ee522604a042b048c836034b0a42b048c81f90ce290267da5a8ac138209d68061f3a80177ade53beb0f2760f80f3b79330241d1582404a4131291e02360a5d43ac8bc8e63c87ccc760f974a42456824ec2b0494808220d008db3b084b0885c2c1e0132704c5c03250691848ea030687968191181a261208c0c26963388c23171942e261636178810b1743404868871781552309948654092ed48f02e6511432b02f02030344b03650f05a26069d4942413ad3b6f)
(br 171
(k 8 12 0x26058a42ace9181a813b0f502034ec533a27d6278940ce040d095523034ec0d0b4767a26de08c761a12c123b0d5503c764a0689ad81b01eca1b69870f215c5154642a84c384a550a51c731484ab6121b9d0d0520b8ab4a48520b0984607b9aa816290b4d21f620de1d69170091503dccb4d2ab0f02ce4384a921a4762a0b09ca43b05b0ed21f03760585a1b24816b65e0680cec331496c296f13036523b0743c099487755194064a1f620bc682e0d94817810f876921)
(br 61
(k 7 11 0x52019d86501908f265676901169210220ce225242d2f2148ecb609e1c27210ce4222d2121d8c25239aec4210c3b4c0aa8095b01c6c0f049d80f8701c8f0900c3eec3b0386607018790b492852430242f7605c6cb669210ec871e8d8a4b79201852121db28122ede048691484ae99469171513)
(k 9 14 0x1946490b4f128eaa32a8124a4627894aa761567487204f5bc4c3c88869328243616920388c093b1e48e095b05c8e09297515422131cc9e148f8585a2915064261483d3ec6059c091281b04b4c380f69110124a920c80f255b11c12523b75016294f022d2295581bb1cc960d96c2c4f2a9485a1b13cce920383d6cbc2d0acde362582a12b6291301e324b24634ec1102c25071b0781f0b0442652094cc06110fb111c091732c684f0b204121f0ed24203c520b4f0ea9e2503502aa7606d3c093d13314766287855151543c243a924b41c0d898928143b485dd80f058de529e5502a52260a464bb038aa34ec090391e048a65c3bce0593e520460c3e1c0b0381b49081a13095a4763980d9132a04ec1f06848a82ac50661d690b605cc0d0a811691d090f02a1d65244ca1e09070841106bc8220d4725c6c08835541513091c413a1c547c2b2a86c094b3881048a81c40ba9480e0b89454bc2f048b61e0d96c2c6311c36814f2a948c81a090243c1106948aa0e0b42f22034081a122a7602c529e01d3d2407c3926ec0b038330f1482c0fce2ec1c0cc520c249f2905c390b48fec51a78944f1281aaa764e80b871eb78985e09078a4550b03cea193b04409870952408aac0b4dd81e0b154a41687eecbc0d848a44c0782456328d3b20c03958520f7902c1e3f761284c16cb81a8eab3a1993c3e0d0ccf5bda484038548e420382e11297500e5a3b6500d770b90924242903a340b1f1b00e42108880e2a948b607968a869d5e40f058a419878441aaa13054690f06c2c5529b18167f3ed))))
(k 9 14 0x1686c529b25c290d08c2d6c110d9fc2d93858a5a46f04608b98483e6cb601a6c08a386c06b60882b02d29eba26c2a11b784811cd84be809290fa23099b046de36160321e5a118d86f0f3b0309e224690b48b8113b1486c018486c523b170745201c9c6d741706c52bac21343a0e858c807c1d749c751d231dcd8117f08d1c058c8060b235d5b0100a9099ba8b60e0b8241a184b4360483d6c0c64024dc3775038d875099b03c03095b231121b9183666ea0dd84079986e12de5b033b08d090700c3d924eb7b49285a290525b5d4b1945b80d84d29b5d0909a2743848b869002fe099bc30e8097f5b8d01190c24f42e2689c6e6c81690f4064711a7a121b5bc9087270356c248b2d9d9023b0d812b6961942e099b205a4363f88e12b6160451c170917cba2f1756c6ca5bc0485c5a26c8e122d0be6c582108a1c249c3d0b802523a022128eb62a26338020421d876775170ed8c2d0d8ec942b0b4544c05c4a12660b8d82e52008ec361b82e634d0e949580a59dd45cc60d928f827191d8a4771b84e1d2d67156112e01470fa97158122a8e260dc5403848f92ad81f2509e132b18c4a3e42810323d279b83e9a05c2622254304c4ab607c9412ad86ce82e0a89c0d98220d0956c09959061b1f2105c1513816769bd)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch188 : ClosedState 0 238 (0x10000040084000000000400000000000000000, 0x104b3118411010010000000000000000000) :=
(br 92
(br 122
(k 9 15 0x2d8b6a6690245c60804ac04839d8b65909c9a1d2da9b4b180e88848820489852098493a380f2d084348793849280f4740429159b21e13844241c893287a12010b530a401c3a162903a7a1366a62600927024757ecda404e680eab6501c3a9e80815edd9904457ced8f5c5d0011d0874632804742c65075300411290045c6505c054c4c1580994ec23ce9469a174a475a58c23348465318c4ad2f2298117f13010164603f461d0b530e252260581105b187b4a3adc685225094240e858ec47082421d09086821d912421de52e808993226816291d8d07575a58c0b412825d2318d4c290b41d7f012cc12c49062d1281c05aa821226548c71a07aeb482509e6813094133574c56ddc1744a1246049d829471f43b3d0913012f228c248c522393aa3098710c39878a68c45a41484e0e620911163073b05b2b01cee5b15091300e561f0441f29470661d0f07a220d2918d3ad507790b65616ed45d2dbfbc84b4908623b0992928c248c2904988ec342e9e818ad94a385a5f039dc075b09134155)
(br 146
(k 9 14 0x3cbfb4c680692b61e23c9cb652078518a9cc245b290d16cbe04812118a47d6e8c2d042f8480d291b02c048683a171a0682ddd6c0406d7d040daf8be070e848162902a3a128f661343a1205a640395857956ddc0d8420e1d090121b071fc120b1d03a077f1483a120385d9adc68980b348d80da1818011f2906c6d148020677ae1340c52ee1d5f1cd320309a0210934a46cb40a84c83ae0d6163b1a0069a5a6935d7c6c245c05859a8c040ced7c5a4c81b46008be36861d11c8649272904436077462d006bf5e2cd53b924d29a2706b0645e242c4e3a126a04424090f074a409018581e691481eb6328249c291d0702684af89ad207b300f03ab0224235ad838ce14a696da634019162a0185b78ca4e5b26d181615049e40705c2a162d8781a4e089d03bcb660527b674609c24d49913829991d092d6475b69151bc09150642e52260d6b67a270b43c2487b281e2709071ac1e07b281d17090b8902a5b59148864d3b02a123b0240721268192b13c547419055668cf44300c84a34d054745c4d1e4740e8cd19aeb8760323a26070742cf4db0aeac2b1d178d02c5f0583a32730901301ac909343a2e0544c4885c563a6a5210c424d5f3b770163)
(br 154
(k 9 14 0x7a48b6022a80403d749c0f03c556d241c5d012b6ee14aa868156f138b6048a83c02060d06c1b6d16c0c4716c6ca401154b7121216428ba1616caca45b318065a1e09caa5b8301a255b2a9684b08c8154241c9407d1c4e16012eeb60602094ba4e00ba3472ec6812eeb64c847129684812320256ca554348c6d168ad8b13848c62b0b6141b13af8ff5bea064d404a1808840c2d00d8c058249d7c06cb5fc135b3a058a40601c0d1256aac050c29328043603db81615002c6091703210245283038520b036241bc10a4fe03a0c24160366b71a0050c0956908630b02c071680bf835928161b121681c1b8301095b770890b14a381129991dcb6039dc215b8909551315a09d73b8121a98eb4be18c0eadbc031a89403d8c1e240c8951a7713344326a4685cee350646a3656a48180a18008181d8c123baf8038099406c7560481e01031dc4eb4844e1598c79036657c110684a0d8909553b0760fb500756da00ead740701c842403d0c0c0e2d01c420581c9c24730183c0fab0241e4eba0480c078241c940f01ca5756c5d04c6a481daf9741286049096a2d1468e25095b7701a5216974075b9100d5b294728c5a0709c255bc1095531)
(br 162
(k 9 15 0x6d118dad23084e03230108c76691707a110081e1100819d82a11696300c07231d81e0d0acf422d24a334242d0b4d213920742dbc2d31876be3f8eeb4290ed94151580d7fa8152110c9a1d05484040c4c0ec5209018990809148544d6c1316e4f8ec2a0626420048c21012060226b60e0658c19032175a11ad8085b090195a04822fe0b5b01131d0035a3b1480e69091a4088044cd2c6279a4210705d6ed80bc2ae81105c044cd23b6302c775b560244c088044cd2c604c06b4740182c642501c160246024343d0a82c8403875fc121b01002fe09d30347f0110d789add9c68698f0341eda1888d6c02d6c8c043ab79343a2e0040c3a845bc9a766963a30041223896b413630122e158544c0a899a58c8400906c38d090b4122e5685f13039a424941900cec5680898ce4684b4b1a6808805fc4c190044cd2c63a0b83200c122a4216c24344c054844c078895a03f6a2484ed8c691da645b030765f039a534075b092508cad31084ecb315b062d0e8be427ecc54844c06bddc5696c2c07ab412322d824c42d85918083618a14b42d51874d2122e03c02063e81d0701b3b0859808181cec4789ada09b30545207676963002ce03d8c120c5620a9693c3d6c0c00cac0f8080c3c2a6215ab612460e2386c0f0303c0f274684b49291a1f09cb62a149064f0b09e16c23202c15072704e010b2b41e85075b230120f0307a1f4f0b0b6561f0a839889e250940bb70183e140f630a41201c169e250f27695d49)
(k 9 17 0xecd22f8b826691d8230244c1b6925ad0760b9682457375c03a8c3a123f9b4121a42496b44d07f01ad1d5d00dae858c82e808581c8c1b1661e8e256911c58bf8d842b309135b8d03c52171682c0a8155513e084813874f4242c521dc740955010a4125a6a0d05c0925094059ea1c7f0486c2aa9186f097a852021285c0206008240058c5c0e3414cc8255409024a409148540409ad77130750317084eac6049290600d357c2181d19a80313024942e269ac6863128d57c6310cd6b435097706ac61e83463149abc8632fe0cc81a2501a6b8212aa6d8f41317c0c5c43269a9b6269a85e34459329a0b9aaf85212ad770521a148c6be093555013b06a1d0ec0eb403ed874240901e066d84876b5dc29035293b01174172d14c881a071a85d150f42b460f2709553118c0925098041db1d181e171460f193495812129184c633b348ad983a518271212098ec04d4ad18c35ad3b2d9946928c0e1ab4ed8743589ad84c68634d06b5a3a5b029151334cc8463116c6329132b40f6317ca4ec0463268742531ad86951a684a135b04cd23b9210874635b150977a9af)))))
(br 108
(br 80
(k 9 16 0x134253712415cb43d842d0aed61158406398bc1f0ab0ab96878c85a2603cd410c6ac8fe3c87a2b4b1857370495712575343105466260781a0f156101c25054044c133c85435642518a4a29688213026b2128260249574d15c4a6e01c01e3d0456020d2f0dcc40c9285602c272ac4c20c8844195904048d134ac35644d146c579289a37579a91ab21581a2a269686c25594569090d25735004e20f6302401032bc2f81a09086a34964aec69bb60d4544318c85062c15088d21a089ad8cdc3700731bc856ec6a5761004362680e222d0959004b20481c0243414903c15130341ebb3504d65a514ec131d84a12e484a06899a6341300722c62a1204c3411024340b016704c1a1284a1a012322a033b76078ac3187805e4131521450c6250984a34009d802461d82a25090d0560083454244c06804242d15643c82212013b04afa012305a1e5d8481e010b514ec0c43804221911c0646121604807d11fe0d660205424764226820986e09bf8470182a023223a1c8c3cb40a8b40183274254987058c80716808948c158545495905f404230d1309162028b3b575b)
(br 102
(k 8 14 0xfaae411f3f8121b3101dbeab9047c57373fb181b0901cd20dab9b84e09312502c8203d840b1b575d00c360540f22c613856124a0104e32231dab8160f402463b0741450046963208c6eb462b9fc0f42611017f3b0044aaf06c07250760e0b0157ac9040d08c76021281a058ec0586743b7d571f069253fc8869256b0fa4a099f5a6b200847019d0040efaaec202202260544cd28e0de08ae67118ec25693745098d03c463389454452e87f0e8f8122d0e8ab38081f0106c124a009d84a2787c048c1c630543e020243e02321383e0246160fb04110e808091225e3e163209c120e620a8c60676820081f010d8241c030089403470f004330085a061e1b8244713b22ba3e16320398c0fc1809d84a004b3250759235749)
(k 9 13 0x1c81ba08e6347c1a9646b3969631a40b05e391b23098073969d7270eac6351c44e720049c6a6d8b46ec602711693739d70723e0f83503af0eb567262378d3b0128a61013831781c241f04b08d8160e584dcc300e623981c073a9cb09b84c68091904e4615c9c3c13a08314d08c1e4eae1a9c82712918c51424b4058dc7c07059380182c64030398a08621781f7d142717801272318ab8ce3508c1ce4246d25740498c661297472271147212361090e72d3be0244cd60a8ae1e3d01e4e0e49c8a1246132d05e372704525164e48c17ac8df3a261236048c604a121a09424c67b66b2118058dcec3844b272d3ae18c2c8e1d0065a2a3586c0f2d054450901e06018a96816365e321c86cc41741d642757024e40b02d641380ab80e7236460558c19c558d641501c27155939694965)))
(br 84
(br 132
(k 9 15 0x158980e4a35189761482c846a3e068f21f21024ca1b871a829790a8521b1f4925c1e1483a351687bc85e3c8543c25540f9484f1f0b0783ca261d9c090d43d62024526b0f762b024e06e1c05cedd8160f215b0846a0b8f46be60d644cb120784235910d50e12aa12217090790bb8291d00cac3307c2ace1292c62d82a4e0d81bce8d84c68120d4a41e278a93c080741e2a2f020f80b14a78a93d7d48637702413424362e0f00e0b4f658502c072527016ca0301c030b0f0ac1509456349026120ca43234845c2c1f0a1e43e520f85816264f02b20986e4a094dc1b81d3ca4163e03994260483c941787ca41be49063e16106163e1e01c241e4a920582a1f290541f0b0f0122a2702438f28710cf3033a0a4074e87bc852071f2155270c4aa2706c1c470d858252a807b12d790aa4e8e1eb61549425de43f22329b822271284838e2273282e27090b042aa23b882e3e520398a04645cc0ef205a38925965182f2074aac23e121ec6f64083149071490e810b01cca039b8bc494080705c8a280e6e3e1206e4a178d848218dc55240b0ac08bc280e148120e790a50a17848a8623e920982fa14bc5c6097848a8226ecd4225da482f67871529812739)
(br 139
(k 8 15 0x2e2a82b024e05d8c408bc282e2095c2306456049c24b4268212f0b171fc072f02e049c15a280282390bc0e4d8d032595701c1295904c21045602b3628aee2c8e482208e42e04245920504571cd580e3913c090777454b1b122089c401048bc690e11552bcae166bc05dd8c17aac41048e476341d771328257554b290ee65451560045c7634092442e52aa3880e29910bbbb18160911c15128424107095501217a085865091581270728a27194311b1c8827d2182eca391d8d03a138384aa8be4f08d17332ddb48d2fab0bc124e0088c56118f72401118aa7a823b0296f6388b24106ded2c2906dfc1d00c368a06a1d5d2ddc058a4961492d5c4b7b47555b)
(br 153
(br 102
(k 8 12 0x706c010b01c68061b07c04ee0683e02aa8a0080efa16bb8010708e4e0c9669e02162781c5a0692b20b44e032742c044691c06058dce9dc794caa86a081e0d83105a386d24aa4e13c8e790d80524aa96f60353c0e0080c07128d93a3e8527f05ce8dc68e22f5506c4a4880896293101df5247c0581c6c3ef39e49e23a14bd54128047fa8903a49390a018aa03710f2d57)
(k 9 16 0x60d0062ede8a4d0e8090d550123337ab8b23902ab20e0481f1207574903c17332c926049c24a386649392183aa49ca290203a283181410055d5400a044939751d02472008340104a29041787e74deaeaa2c8c9015701ce5242585f2f1f0e43ee39e06ac926049ca43902452f2024720e0b41194122a0e41c47328242c239942f090b6f15de45d9c8aa48792902a7920968487d79054fa120e0a86f0ace848099d790342b32aeaa1482c2a94bc93a0d2dc2d04c510675762b020e5146e01c4f0d790a938ca1c9b8010b005d4763459004bb390713c09f253e0c1d010b13c02ae9216e160d3702c415d8a93876040bece6017d0f2de7d0d09cfb020683a13a241a159d81410f2fa0342b06309c5e6740d0accabaaa5bd8268de34451ba48b852469245c031482ce47740a68160595816031745006624b8ea2798a4a92620e6e3e1c9dc398100c72073d80e0384a0d2fcf1043ec2008164d0d593dbb816178181d241c8580e0514268b24103128380fa4839c9b8480c524027206062ea72062067257496f00257cf309ec0106bb80e4181c2c572786272010349450340e2785c0cdd2c570382c1a20bd8725707c1c6f0f85a4833949c834410b81271b))
(br 83
(k 9 13 0x2cc0924490712454090081caa0ac087902018e7021f0a0d64412039c82f3743a49220b0f46a2a04a286e1f412baa80b3721c922b02048e41701012811c8b8881c2f0393c320083ec546c9b86a5948550905e370a84838911b8252502161c82aaa02a5f0222278e524a4268540eaa8101d243c13c2c27b283e4139074901c1aaa810742a1b8243a160d194b7b02c03fc562f030f69e1ed3c4b22468e6925e0e11c2f032b05e062e161a91c16171b948f8020b05a8a3c904849a0e0882c1087fc4a0e7a910e45c39888490187bc5b5b711b6a4a0e6e122781c0b0195cf60ad0ce6ac09018ee0e2b0441624818ba285e4f1c839278bdcc0cb71793c1cdd2c6c9101837071b00c030f13c4a0e0b4284e010dc96362386d0e270b03d0a0682258a41e2583df55c0b0391c07058da1ded24ee03817a38581d042921cbc0f25a78b55c010682191077b555b)
(br 167
(k 9 14 0x5b10a5a1398c045c030044ef61c81ca4a689c046c151346c812a8b78115272d090124e204830ea484bd827091b2d858c60300cac05c88e820df42c02229c818d83a0493c3a160d7b4b16cc607cb6aa812709cbe1d0909e390ea58aa2b8d4758c1ac08922f8023a3981c92718c9e2798c756e442b8d81255056049cb45b2586948c6274282c1f1382c1b851701b5b3189e5c1c6458c011c83eaa4e3a521025b3d8e7148f1b97428574915ca4005555c16f63a96318575509e1d57635b03e022385a05ec81205cc410a8aa4e0a80d6c571f012d0f06e3613bd81f1b148575501e4e92f70603c9cee8103d54b40796855004ce92ae3987d04a4551047d0087d5d25ec740dc692425db82ae60d8fc09c84b080d291142c0b8188a024487c1a16121222a1100474a416102f61b0b2243e52be44b0436092faf6588d858c11990249204930f125a2a1204883020a955025a1545416058895515817b0f27009408583c9c3917116451385c2c6c1705c541e5b0a10c02221f4ac177300818220d2f84f02488e47508c08e94827092023aea0023a920a9b4f2aaae0555435ed2c1255d2c162b4288e77154920b270f5b2f)
(k 9 12 0x541e2e094540e0387b18090f2707c4e488390a2e0689c2400aaa144e2b8f87968494d04402aa0883e023a15cee6e03aa8553540802923a9602e1d01238e47c9ca4571c84e822b8e47c42872126f1a1b92c3712d1425dc37024968702360040d770340f019d3aa28ee8507ac8398a4340380c3c067401058960f0349415b01e151702e810b20481410f0241e2a4e01c2261d24542481248781517852d07292489541b0207c0522249c82a370fc0da80105644724e2b0722c904736a4f0248849af20c08118100524e4752ca4390968b9e0fb0815a152cde34008341101a584bb81f1c9a86e048ad0a8a9642b990a8e920dd2c4b0441a4e521049c271f0b811b00a808010b47495900f0d3abc807ceaa9dc040b1b125651411052aa1a3c422aa7721004162146c3674078223a021b11c36010b49415b2f))))))
(br 80
(br 132
(k 9 13 0x3717011189b83928593d8568a26234cea64691a466e26a29284826a782a8d1311a864d2500c0353351e5023c90aaaf8171a8a82e9a40aa914b4450a69a5da29a83e452346a454d250543e1e434220890bdaa848f6088c4036b11427b98a54c34d4653d9323c848680684959e4f494dcec0f0988d09250f21e019d81e2b0448ef2150844c2b250945087092553045091302b993b11424943b10d3aa3090ec41bc8ac248555ed6c37092ce420582e250911c061280c1559090f45025079103d1c8d6504a8a55097b09a0e8a8880f1f210e6066a026940900c2c52423982c3d090f4511a1202a220f01c160692ce079e4730382c1e061083c2515640b2342401a6734268496e367c07250122a12838a416ce149aa98920a664f39a488fef2658d00f128f848760487bca290e7900ef242aaf7da01e3e4235084330a82c3d146722ac816074427a25793281d1599531223b0711e910b8e9487a650b8580e0b2d82155330f7b8963)
(k 9 15 0x4111d5c240933025d6185461d09450022e1a8640d4709572907d61054655c0709a02ae00822454055c3c64b42f03cb4150255c641513330bc260986a0a87c640514190b61c16b0835910a8c80ab94b181e0d6ccfe4d091e53218c526a020f0a4c7ac1b8b5e42d010b59e6109450421106bc85a1108c36642501c441a1280e220d6109410461519014cebc998ce095e67454d4090bc097d024648c790c948685e05c4abe31079681a8f8cb184a3982a321fcf0bd84240d5e5325a115e5323230a69480ab9d82b7f1d8b408c623b7911c54340da30343211129782a5a1204c2108836445a8c42c1e8efe0381a1e5a0841af2993b146069781e2407310841607884220e0d45094107611848c8fe2d02a32169184c261c830832d092305879518494868168c4791297848c8122d230a4122d025824b2f3b01575b01e461301c0aab8c84eab9681d464601d0442261207922250914887109489b18093d1e42f091109e2d791e90c833448e8c2d210102a0c8f504244c14988af790084b32be20852071105e8a5a118f49424343c9182d09054bc640a5368d3202ae76f6058a40d01a5e1608c0c162e2684d0d0342d144c240dc031d096b02612019b8d84709046022e5296082064342f117b550fa3119359a9b8264105eaaf60f8225e8a12218dc198980c843306aa80143109573c018b88226b208c12260342282064541a42aaf6be2c86e554104caaf602a1e1f09452d3b81))
(k 9 15 0x138de1509350c6271493aa30935530c71a21c2939888fe4212aaf607a377f6301c524e1bd5235299b87a350dce8362903d08c69b8586e2715a304d376f51845763555093909c0da349424216318d4ca37b18c2528c370e1111b0e116728d1aa61272ca31809254503d08a294cf6c746059140d8382dec068449d2145022cec512a984c680f470420b44e426e0e0dc9c5a1ef2788347a115d8f22b0f90976318ac3e437a1207837dbc38e622120b5e40709217b555b0421608e3c66522081334a68dce4240b875108b8244c37410dce46c558746f0126282aa46521182f17130da1d2393c1d1317317b4b0221181835f40230497b6ab130cc8600c5eac6e0c8459e1e83432116f554101b81a58c4131980dadbc6b6936d56089bac9c83714f0817ab0c42eaada0a82e3113164450decec1486cc40901236962604d2dec099a5346e04a58661b148521b8d409bb156927399704c452d04da42284bd82d07a26f633b4848099ebda59c87606e1d4908c26f696218dcece404c7472696b08bbe0989a371137c116915393b098d6581)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch206 : ClosedState 0 238 (0x10000140084000000000010000000000000000, 0x104b3118410010010400000000000000000) :=
(br 98
(br 117
(k 9 14 0x3f072623fd50e43119cfc351c9d8bf41a8e4c4393b1feaa289e072d62a66231d8113b170d472622bc2c22333fab1241fb89d84f248f432622a064ce92021e864170f4c53c3f8fc6272e2163386f350ce9241ac80856726218c6ade20c04ce927e17c0412c04c47e72762286002391f498ba461b45c7276ea02e0239639f809218087e7276229a0c832ce0fa785d4f59063a2048be3931193517c1214a6b5e093109e61675d151fc620909ece27acae8689e21892398707c2e8706a7b381c98e89c46b06a78b3aa5d930f4d11b1261c8c0e565ac772f8481b0d69f3f1e358a88c7c17827bc8313cf7546f2c9c988c85828418bc7c83316720c2f5d63b0876418bd9dbc4f1b4ba7a045cd9c00845cc044041abe7a762792c360127c340d199e918055f1b417b3826cc3662358c431f5bb809198d9357c7c18acc9a1b055d19a755)
(k 9 16 0x21954111d45c171e8a848fe092745c2c55898fc134304c7f3f554b13c722a84b4f0682ae80caa90c9e16da2682f5d23c6117ae8c82818324300c6a9a05465542409071192f0498c0531a7858b2672684b5d0722f5d190503491740b9169686552f0aa1f0b0aa162a8a848c81726154f425c898a2e160bcc62e1e848a8999b5826ae9a89a11390ce19115505f164e5344c1797e9d548c044267ede07232221a8ba3f3903062be3f049744d0c0346706ce1984ce6198348e9d552c124b3068607e8a12330c4493f43350cc333f086b2ba019748a122611812b20bcfe090647abab2860cc46be22848aba93f6f390dece0837d3307c8cfc2f08d7c269d542c01862860188e3c316d5f13e4f97a78921916449436d1a21959230b00d2597a788c4c10ce65e960e5b45f164e5840b15978c85e2790cb296262692c8c0d741186223d101abe3917f64642c430ba77188ac7bde2fd289a3d39831348c4c06ae83ebe06120a360f91e0163c0c0e724b226258880d0c2589825e4b79644b114315426463080b4e0c92d640db44d0884b551f0031f6b135d45ccd7c2480843130322a0119c35548c4d002674943030d4720110c071606b1c728a008de86096321a46aada088227226956de262182e734d3519c0c918ee7a52b9d3aa999f806035b401b18b17c8363802be6a004eabe729a04f258e0322203591644c6abe07d9cb20a96a4d1308e49ca2806c1bb81b005344c0c87c6c0c4d0186af8283f0d60d1b033aac74d5fa700da75f6f55093b))
(br 90
(br 97
(k 9 17 0x63388817030990812450b8083c04b98dc4219aa83ec078040c054659d3aaa460080945130ce4619c64218337550d012ca370d4778f1dc241708c4c6a669a1f4a5230e2463d0d370e7a2230dc66faeeaa1ab06ee5f02177d58b1b8ee198bd58ee63064961112c34dc6311b68110dcbe851b07b98463d17c6d2ccd57ae9c2b1b8563700629d100df438899184641be99a2d5803210c6132088b2af8522a9e80636098be0696722a81490c458c6a1189896110cc3d57242283ec1303d548c1f20066e96721b8ce8a22d582e055c4647a115541eb6f1dcbe0d60cda008357c06afeda681301ce8e209a58c8964d2a48286020986c58223e9a9b803c0c22016706c020d5f63a0a285f3317c24ee17be88619b98da022f00473a703e60d9c110dc12190dc701a3203c1a32116722422de0541a460c83ccc0f06c4cea0aab086f0650c544d1b8bc7266002674319d58436500978ce722212c1e6a6310cca2110c3c5c3390906860212dbcce72069218c6f0da3739a94311004016d0da3164cfb929a4637d4a3ec283d0db7a4ce7243bd5d4a1898c60c9356a460a834c6388dc8f847f259cc024e9f4a51bd3b1c8db4111089d3e89847250d55ec0e5c50a860b92c4c2d50d2c350f0327cf23d3258ea943110136e55052377142a18218852c36723790cd4aa6621812333d130391aa1a583c0c19b98aa7a1bf258ea9431107d8219a9552c229a878350f030d4d5549c94a7b5511086093d13d113421d59143d9ea68996e1b8d9c87ba734675548c2308c7709550d69)
(br 107
(k 8 12 0x4d42aa8725508655837d1105cbe06208680d34a68060c835547c8c2433032aa4621a0c719f8501f9f479988dfc03084f65e2e3b8de339058421695505c213d0f4362c2f8e5bc351f50524d28a1216089742e089a822721c8d5a4279b8342327c842c7ca4131a404b489a18a4390847a4369330dc0c030584c17db0c43f5605d0c16138b0d286399984c539e8d24216aba22a855191110c0c2ac185806332187a9e26fa218dcd10c8e2260c85aa9186e13024a73d9a49e1923550d4b)
(k 9 14 0x11170b02422b1454c531d942c5e1419428443d0586a5515b50924217eadaadf8a3e83a116124bfa58120b8218708e885816018cc17a21e1346e220d0b88b7118824179c46e0fb17068a8e2178dcc46f0c50caa06554dc4462c58b8586a10c54210b06aa9843e14089c8d48508aa85621d582203069b95ec755b3072421e8342208c7ccd544f37b50421a8f422aba24e8f48c1afe0066a0c93c7aab4e1a9541d7fc70e46e3f8ed4b081218c2c2b121d2d58a661aa7c391a8a98e226289a193e1e88821549e8987a2107ade2163084e43d10aa85e88362d2da471294d11bd3c845c710bb48863d268411ccb88603a2124740e9be5c03de3d26be8886a06ec83a43110194313c75a41a074041a23661b804d20d0dcc218e5c020d8b11c54b29021a0d344c222e045fc279090cac10c449f1633170b10e278b85839d111291a4891f53c86330b0f022720c8f462aa0d0749318a18265533170866204cd31efe10ce4dc630dd3c73689f50c7d10998b85805f6e2179d3eaa84319aa8a810998b8da49a2b18587c286f046726e210b10a4f1713c66c62a50c6f10859521e90999cb491613cf4f545a18e86605d3e2f14174e49d1e885a50c3afe262145c0649e6e2a218da1d3d1306d9833710342315b7192667b6a1a4cc1a0850c4c7d1e833d19d237f554b7b)))
(br 86
(k 9 15 0x1203c65260b89b1832110ee2a171e89a58774b214244b0c8391525872172607424c61ea5899980e9ca58410740a01394b318c8394b310c68e49a58641918d9d042d25ac1d1b8240485ac85d4f08412260dcba9e21abcba08623161226b2960482c15058cc330a80c243c2285acb183711059113585b183d4700c12860f4ccb72481909ac15055240adb90c462d2ce5a405855a421978cc1e85c4cd23a3488c5e3316e3d131d390ccd62bc5c72d26e04c14233487a17131d5d4b0142206e54964177c2e4c0e8b92c1e8442e86160d6418eae86b39433d051303c1bae8cc2da58dec015645937a081819056d44c22022324b59034301925ac8982c818b84504cc0c4b54bb7088189ab50899816b0756423892c140108c58181938898960611430969211332f39022030ad581a22dc4590d2581828672ac1525b4a18880a4b06232398892d9c06422b249ab34a1819c9b83da1808f67a20c8602061ed0c4464a28e41e6610a7a260088a1e0600888c817418debec734a284243249bd041c4146466065c47ade0459d243d693915630c61302ac89237888dd04110b222be8a1ac62261653444e404da5146f24a0805379e924d2113915093b)
(br 84
(k 9 15 0x1c86939032a8580b590c2aa820dc0d551934bd8424d39290230b5908c2fb0819c861293482dec148b03ad61b41026d645aa421876a45421886a43da6be14290d852016032f051b6109a1d350620f610f43d0b10c0c6c15a42902a6a6c8b8ee08534062e0ad35e0b826d605b481888c5f86fa0842c4c6c0c82cc42e1e868be0f435a4a418e1987a6360ab218449d36b034188584d0c492108c626e06411c4ce99d85546d0408b4849211b8923ad61246400b080cacb085988b2064293d0b3169050219787da42c2c9a42e2c1109a68dc19065643d0c885a410865643d0cb485828d9c84842051486c1d06c15842dc866a6e211fc740ad202669c321026031b34828293483d131b211ac521b3701a03058d82e9ac86659248b3a6184626e064ce9d61551b01933a7585543a5282248a44f1c42e3993cd6744f671dc2e4213cdc132104c060ab204c846b370a43e3a02ddc2e6b05a969af00ac2332c9240584c846e0be32389181828d86e0f8e9480980c3d0d85e1908325b85844066e08c4c230b1840c15a4e44f054a46602c152f4f050e81b05185fc8c5502830a1bf8e89864992260d09e2e2b3a04c1b3a42aa2a93c46131d13c4f0b13c462606d3c34131d05697b4b03d136b02c2252148421600d2c1e8580dac15a4431b866aa044a47433148c816172589a080ec9948d6275e105842902ba8440e8b8aa1e8ea5877210b1c4ee13cab4ea92c884f4144c02d38520f03c0b3d05a90161e591343a0f42c16a5840e948d64b055f697b63)
(br 80
(k 9 13 0x2c78cc06948d217d84d2060a6e3080ad2309a57c3714836292f405af6921154045c290aa3ad2189a57c7d2c1a9543506b4b6956349a8690d0d37a060a34833b08c87a22820c8421a117b55370020d1b467262107c9a4130280106e4a2ac8b2064218c8a846cd5504550b246298f0542611431a4220995465b5ed7cec2582c1e05bf8329305c4daccc112a865265200a2fd9302c41a68f4144310c2c5c4dec3d02f9b260f814840b0bac8b2078a40a55deb3a2887089484216057b690061134af8172fd595504ab09a053d10b495630aaa0de956108057c591083da5140040a9a71130d2b243117b3b630140ec4d346e148e852058346c17540184416c602c9b861d131060bc3056900886e3366c219d846d550402924a4550340c9887a1a520ad35e1884116482322086b082623c657cc46c59208d52ae798409869aa02868cacaf9d8053d0782618829082a0308b383d1303414051d0620a099060b05d5c359694509)
(br 97
(k 9 15 0x3241ab82260693422ab92de10b4819089e81b0906a12d60110a687f3684868038f06a62da18c5ccc150c8d47f36e782a356909c11540d01828d66a6e00c14020c80a1b8e0a908036d048ccd47c1f20244c2e4892e2c6e258122606ed636108045c0c1404c0b22123a8045c318662113db05eac0c8980c17041889822108040c5c0a961fb1a40300c22c60c8284600c17044c0880c2404064244c4d27c02060a1a0f90751163028090310c44047f048090dc113c945590841908aa80c8980d0c19898621b03211ac62aa0cc43823682442551f45cf10c41a24048655b3034061c20915024346632ab3ac20f42402025143419064020686b205624064327432660844c110540d147f600c5c1f45ab2741a08c341502436dc7a198d8c84555bd041107c6c1f4b04c66036b27403666ab3a82c20f432aa2a9a8d60fa58a8121b137043698a5898431b00a961b1f08ce66206de3584d4316e9a120206c6402061b8120222378da330642725d5643512c4c4b0d81803310151e362dc3606964201b5b49c822035348c112909a4b1718862028464d550d089b822c6188aa050d0894f0817134348c11290446232046aa1a134b6d062191512c36a59889a2e262a982375911437b)
(k 9 14 0xc14162902c0a08d34a77c0e40c39230514806064e48c2e3c7f11c6ae63485c55230b24c4d2a919499833393d872238c5ec8c1ea791c052a8421caa998d866477b1306a117303a26b2068cc0a2389bd802a788c4c1a8f5bc3d2133396902c461190c05031989826821548ca42900c028190acb4855230cc3a26099a410e4da4da31054f1b4668ef62e0158422018cc6c02874e41d02bdc98171c8e95419a0832274140c5533391b230031182ac83a0aaa93e0b0a82bd8aa0648c2a03050cc331b2139691f4b0a4f63d858218ccf422f6260a4160cc4d2cf47b1169016f62912c22d23e148330b7b096f626108dab225bdb48bb183224c269609a4daccc2c8e41d41610143d308d4e64c55029184705312904cde2a84c6a0f900f8c81828ea0d058143d02c7a0a324b1359011018c5146137aa8c8060caa9182ac18588c4d043508d542300a3e3216111ac4ce46c08aa8d43105043824980a6a00c14841f28a0a416c6059161d4b1307a148b86c841b19134e63d0d05590976e110646c6a0644c648c88ac96e015ccf41f1b21396909)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch216 : ClosedState 0 238 (0x10000040085000000000010000000000000000, 0x105b3118410010010400000000000000000) :=
(br 92
(br 114
(k 8 12 0x14c2750d4c9d21690444a6b0d223820f842e623085a44350886b21886e754c1cdc0e89859009180221133486e430c371e50e6a33a421d53077f036a63186d0c3d008e8430e8a2c6a6696b0a7160084ca63afe3490e110ca99b858234711c11d3aa62669c3210321b1295a68224485811310715ed62b1602c64064364aea46038d616115304b820d897cda407313709066036b026074198828908380183036bab2681a819122a076b00c7510842220e6316075b7311c4f4360e3a854353ab98ea210711373b)
(br 98
(k 8 14 0x3698d1c360393c0c0544cc415a304f1c1307016da3109d08483606d130b470d8311d81a27060a8368c13c702a27421316de0580436188ed8e13038486a5303026760ac5c623b030dd5813298583ca10d4267a098384826098581c6c35017a11953038b430541e31c25a1090398809032780aa3e6d081d4c070045c1b284542b0a83848981887c540c6f0a899d908767f050898bb698c0e021cc5c1e1b45c6a76061d8d8da83639ae8303bb84b46158622504c5db68425340d0781e03d1c06c1b0848c80b6d1fd7405a3808948c4f01c070b631fc126aa600e02fe01a8e0087a1aef060709135b)
(br 146
(k 8 15 0x746e0a8441a1e0e81e3e9ac76242c1b8743c0f112d62a1b9ac1d8ca335790441a130896b24464d4220d06b5e379b8820f482326ab6174609838c163034a31535690d31b858b86102a63a71627421205c3c16078fa163a318d44117a311c312380f058eb68245e842850c3a2e14756a1171511621218745c3ca10988ba1142fa3a2e163208450a1a78b81e10e0b18d5a40c2d9180ee2cc4ee0e26059a8e6269181250aadb42c5c6c5901f1703190354207398158b8181c6c84a350a683a82cf3058ac0c7c5c0b3f847131759398e8ee0fb583a357f01fe51c3946164e93c7f1d0b217461fb475b01)
(k 9 15 0x1b8b8160702c5ca10342e561a4f42e5b6d130340e1304656d24a121fc627a170243ad60e84c16da0203813348495802690682db425371b07421064740434b0c8401cc44c2e189ac5831349a894dc240623b73356f002091d9aa18348483c776e7103c76ee1882a263b348b9081e3a8045c740c23188fe260c8849a7604c84e62304c6b061ad182325098384206898423d250543d0d356909a9af1a66e0e8b80b3f8e898111503b18116312bc8ea0471e1d1b8b8a8320d0b471d4133b09e231a4464a6e0e0b81a26163602e0d8e118381669171d4191d842d222c6068864dc9045e1d0b68168f6e03534075790bb906075b130261df0da41c0cb481cea1b96c348c94240742c6475039881607231d9421d0840750a68741b5b2b084171d10612b68e21841a6e184906070e8eebddc4c0564024c70c31a100c1309d30ec1283989b815311d812230b1fc59a386c2c50e9848981719088761535036f02c188c817191d8081809250775607508089837048a82e091306c06013b354303c0a8b9421e621a655f7d9a7436e9d08b9d8363b0702403048a8043b1983899081a848a83c1601c940303809181b01c05fc211068e770109135b41))))
(br 102
(k 9 15 0x26d917801804d4edac025acbc763e05e02470b0ecd401137f0d26a0d4ecd2518bdb161054010160fd0d831308c251a86b4a386a0b0d60c3ba300d25231d83822250353a6ad26e120082cae0091836048a5238498e0c0e1d01130093d0786c842235690440389809220104424d4edfd144882c130114c1b01c044c2b0044cbd4403846441308809dbf9460948c260e03515a41307602349a81a275e0344cc2529d876828a08c763e9d74a5a8d8980806a69d81a266aae1d98c6c81b62766a14ab51b010f41b590d13518324c0d49898a60970d5cb15157978a25306d19a61c111845e020d804830d13144512b8c81a2617a8d4cd44e83719a353410b097700c0b1b1ac0da4c1c1b0bd35920824584373a160dd84e20dc1c010b1b2306c1b259303c07b0802ee9e0083b1ab8470f0d800858360e5e0d8071b01137f515d)
(br 97
(br 96
(k 7 11 0x36130848a062e0e4441a6e0360e1301cde1885d0c0d4c1c838721b1302639310545c0c842122808261b3a0243659071bc0c4501122010701b18717f08a020841c6c010311424c44c114044c10485cc37a18788602062efa0ce5911390062e39033b096444e4dc0304c24313906272095945b70265f59228e48404a28ae45a707ca6570c4073739024ae3945614d75)
(k 9 15 0x88660108c886a076b013044063cc135451b0033a9c836039c8260103458f0e400818e515b43d1b44c131341a6a06349cd79886609962663618ebc63430268ada0219abc8614f0469afab0c6398063f05147300a6818b8c6008d29a6a0d886378a6d3560094d340c5c0126873008181cc4036b391f1ac62034666a364983d3123c6c1c4784286363a98889c9b87245934d41cb58f84d357f00e121d613166a39310449a00566860a909340c5c1a8d80401038660135135d4e4390de735e620183603269a9563a80207b6723e0013a8f908e6014d03175f00e361a8275e060380cda7201c231e0e4d5b5fc368091e6d03170e462088c711357f0945510226e0d80e2c010888a062e0d81a320086e3622be1a86aa20666af2098d4240710826072ba680851229086a2895c05340c5ff4e0980c02011131ac184a2833048989a6aa201a6e6a8b1345d5c0304802009aa189d03214104c9310e7546322f86e9ee61bf2a9f5808b18041c1a0118345090bc125f025146c4d0113590120345a180d1a8f964595302e0235574d02bc1849a9b837bd456106c530303d0aa288806a6c60a8344226007535e0480d4c1bbc8da060945356977))
(k 9 16 0x7c2e0ae370e8fb0bb857615d631855e0c3270a6e77090062e03bf88b2f1884812031c8621ca9d58fa894200d8c3c137f11c1902c4c0c5c0bb0845171300f57288e585740dcc2323ac98b82e27421200c1eba0255ddc63288a277091908ec65115ca2c71f44a0e121443aea7326d6662380c118351c3503af298e46b3f85d8c0f0382c0b7f00c5c25094dc42134d44d250dc9ac2a61283437269a835129b82ea34d53bd0846e12a69aebc5921934421a83f43d1289a26622cb0a284bb8916318c111303c95fc25090428e298191623894dc470844c4a8a122e0488b2506de812108ba280f63024940b04916062ea73b42d2228dc16228dccc0b5d03a9cb0872626e018067f010e4171a8e50c2c1ac42308c4dd4c941b9ae7cb20dd4c21694339078f1fc6e348ea462e660b814e3d7c1cdddc3fa68089884a278955c72c20e6eba3e0b84c0081c61acb48981311838a6d24a9a0d2d7072537001b1830941c0731308068863c322625694500e6e22d8437d3590ef86d34101a160700401074d08c0e6eae1bb0c01e462c11839bb09cae848da0cd1e2f08c4d1089aebf838179ca18a61317bf85e033865e5943007ea197b7ae8580389a68071ca69aeb102cbc0e0442c0e7316ba042357f1301c72c13145095108f75391d4fa188eac23e4a10d1c2c04e2cc4039c894dc24031a4260ac6fab5303135d48c131154e22b0818088a0240716456f032fa0da0647539d430b17a11b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch224 : ClosedState 0 238 (0x10000040084001000000010000000000000000, 0x105b3119410010010400000000000000000) :=
(br 117
(br 114
(k 9 15 0xa258e92e050f4754c4f1c4627a1b97449314b0c46c842798862ba022e810b39f94c213b3705d1d9cecf0642419647a3a5531110630e0643a620208ec63b188c86296259fc22ced0cc54c2aa2c0afe31877112c4b5d1c5fc2acba573a2acae6cc54400885748e00886a6738ac84c46c470857430cb988aa1d10862a7362226075fc49829b86c0993e6c1311a5c139b6f0e9887f00b0e0f50c64ddc411a18146c23a1826470cb787a3a62a62387a13e7536a2621fc2a37871e8379b0f83e370519710c49d4b826539b471b2103f471b93662865508fca590c4e6539b21110b04c1321028741200a4f88c75c61dfc114980ea608874113b0f436a60d8764e3c064929687150493882c38e82a22ce064543b11093713c220ac12a21b6f19c1127838a2264221dc43380a4810c8842593395c1888f410fce92ce463a62088929626cad2e3624842158e8de6cc47ab8805131b0840ab21080a1d67490de6f4c8b108129a0482a886228952129a189fc3e3a2883e3a0905615d75)
(br 107
(k 9 13 0x11522262092613515d090133484a28b82789c88074f009e8160fc1fa3a9e89e96222e6210431172a88882550d371744f009a44437104a2ba1a2e81911170b0108096d044b2da8ae84304d8801114b002b24529a68b82a97b044ba1a5889c4c44cac1f88c34058350574073a8085315a69a4190b171846206b481a8251551f004d2084c43d21955a444488b65782114b656e20fa862f2b11a5898622b0ab2217d31065c09ac8fc136f032337d1f07a2219f9c7d432d8c8cd04842c212a8ed4f2a9b8f34faf8ac550b8f04255415d0822f970322329a084c2d6c351c6089834118044c1a9a2c8d90c858342b13515d144161d4172eba0048d7c7c6c858264f0ea01134d2b0014d1334af8b8b20914a421f9d65c1c191f824931f98aa64b825a534977107a4f6929da869b866691a4be17958687e0c8bcd23f2102e32a60d0b4705)
(br 93
(k 8 13 0x198a69a3a2e064dc378710e4d1d170511419065348a5d23828534d0148a323a0213421550429a17c645c1475a40c828825523989262318b640519019b11b2326fa68e2e166c93415a6826d2af8092c12c562cc544050049300d28ac8b454d08445190843a028e2e2611c040503e4155028c80a014d6110418a0aa80413644dc374505014212a98a39e826c986406584b74a9b2318aa89a1929828461fed4ac4d44345922d44192981d75311714cb61894c844d884c4350419144829b311d9a20d2f65da5540698855313b0117c8e510ce593ea2934411d1f554bfa154867d6134de82121c58754c475b1311)
(k 9 15 0x4c5d14088ea08429b00d1113311b822075a422c6044744c499b8262e0a04c75077f84051d474110449a1d754509a8b04c7445fc28aa82e45b7c4474c4710b80b414905caa226ece045fd6c3aa5c63521597c213169a08aaab02f2613334c62cb605515d12c7a1fc6f2e2d90862531dc888863871885d632a88b48ba0f8c43127585365b4128aa83706f2e3ec23d288286bc8150ac4322954c44c2f158ed2b48988dc53050b710622696084298ec7898132190926310c431218f190b0131f9085998b89e0514c541519ba8a617415a41fa1975c410c78b89e5510484c42cf410a5c325e4d8ab2e3390484c419109f82141530840e8dc7921cd08ade1d10c8a7955a421278642b0c45d0c430c522177d8313c861912c84544c1e83d594f310740760d64544dd4445b3c88c104c5cc552d9186306e202842552e989e829b3a78376710575bc05a0d9cba42189a482aa2984d6c44351c0ecd8e52c88963368613c59111d26ba83e1354422492b134a21d17a4161145644c5d140d0f85c1d1101d75178f04452828ba1af8b20381d171302e3a2282116262e48b1a8ae81728a6c64a92ca6c444f0684c5d1d80d8b670968626419a6515d02b16ce5e224219c67614da8aa8177509817cd05df45d0999e4421a0df52224de95888e988548ceb26233a98e87a154c44434212c82b590aa1818aca6d0c8f1d17134701))))
(br 107
(br 109
(br 133
(k 8 12 0xb6ca1c944032b5d16423571c84993118b638834bcc232a203469454bda93e3d118c8072591819fb69224bec92e0610a5cb2069255c973901a5ed9364644903515d00cd91965090e2975d07f2e0091af8f86600247a2258cb68a6236c8642429a188c8b090195389064020091a5b6818b856298fcd27a05cfc8925e1d1e329597a18d10c808321274432a617c38898f3680cf88f6f299c918d22f23c5c918308c0f9197c387e5720d3e2351493347)
(br 131
(k 8 12 0x15c4b9e8be767e1e8b2ea5a8b67a4b8ad35a449a689ae6ae6e17c7c3f471940ad452d74175e45d2b9f472f126ae510be767eda0d27e579718aaebe239588a97b5374f0d2ba3f17c7c2b958aebe760b6d29e25c569e7d190fc3f5f0ba6d692995cf87e5f2bb99b8185f3b0f401af9db6876ca2b94496ba0ed7c7ce13c85797710194e5934da9b83828c99a574039bda86d1b9e8c8693d17c32fa9583230c99a4d73a9d9bc1a68e60ca99a4193b0309)
(k 9 14 0xa63b4311ab843119b853d74baf86d1925c2ab68c94c8c25a40f91824225b48e1f2357010aa17230dc373f4987d65096748e1c3713c874990d9e7447654917b5225d7b527a490ba379706f2f7a0ed0cbd3d4517caa7e42d207c965e0bb6812de82584b20948d5cdc1467cbc2b9461c5107d5e747a468eea66218cc2f23194ec11e4abe662e0324a8a652d443119786f57185446139975d084c10ccf464d70cdf52e9a1822e8619a44f4464abe12262d47c10cb801a724a8b68232d4f5b476298764208e3c047c1d8053410c78d32e4a12be17cec12ca2d9647224c463eae178461197b6a881192978a26134cb84ae87a34bc8cc7524f083490cbb88be185d65c0fe9cd32f6a9e1f8ecd2490e4aeea9a278af2e2c95c24a65a8219f14d0c6d3d096916a9e552f91929b8383e37114b2be3697c4614a6e468a59090243ea2064beb22f846baa205c8d5df41705c2456369f8592b10c437d2c8b8985f1f0b9624b2b1642eda4605cac185b4fcae595f3b0107c2e4f848fa972f05c75cb9b9f83f22af824ec2b0cabe76171317a451fce9521b9fcbb490817c31452c00594ac654b3b0ba095969122b239122650b915642417aea88c8236d1b944fd24370dce4a22b0a2599f00848da5706424ec59130e22f164ad7457370de0c2c95cac5c8dd40c92c432b8245cac3f6d032232185b199f2b04632126e3482e092ba7c3eab9194a65436f5f5303)))
(br 97
(k 8 14 0x18a460184d0c129182b1657c628606021b8432b8084d7c010998838be019941731023752515c1202bfb6ab0620f16018ea9b110be464a6f52116be06a281a6e2284a6e4612198443113430aa17025157c13310116a22849b8aa455f09e218f44c844f75009883c782e65094dc01a188b228180958aa0132a2c3a99494dc4300dcc6d01455f0dc0b895cc60a18081988555f0e443130f49a0316099821f03154261a8a2740c2088c3554721180c94dc24640081d140103402fa00a4ab8452105c8b13650ae06230440621cf885f404550dcda8a1abe7e328aa6e0446d031700cdcac5aa28071301a016d45084023686aa9f806451701aaa6ebe09842011c84c3955071146e5a84f39374317c45176d03314b)
(br 101
(k 8 13 0x55690684309130042e15426be23e0cc48917090b047da886223d6d3f3280893e3cf4c4069f8e4dc1c210082f6219278b6712304828aa918685b2308d6a12160b61634c1848ea014f182011891612268622288315d0bbe9a4651b85d4c3e8b94c4c130b0ba096f2196c8c310b914425b01032b0346602ccc1985ad91816cac4d0c9f330aaba2a9981a335b232f2ac0d11945544be98230b515b055230b176d1a4221b4ba5b230d3747)
(br 133
(k 9 16 0x2880e62005740732e4249d104df436aea880fd28c7a18b68f16e44cc391c41b5606aa802298ba03120d5b2347154392a988318f1f4a2073ce83212dc89981ca9a1c1a2d8cb791a38b22a96d049111ab8e5747c391a432aa47032aa5b010d28e18ad41c892a262220847386ab073865b97329b65b51472f4315ca2131c9141304c728e860c9361aaa004298419d01890fcf8a3368eb6461190472131047213430c41343368260c84ce40c9884d457484b60656045544bb2a2826b6188ae5f18aa96c8a3e244c491228c63c1edb8d33e498080e0d082a9113d13972c49100c48aa4480886267a208222f5520c4c34662c240f51c84550105db11108e117d6d430aa19009b51c8c451541f2136a39998611344220f444662c2400c485720a486d04c5a9b789215cbc2b36d5826413ec5a9a18da098fada86249a4da5d2f019898b09210317)
(k 8 13 0x2b82131410444f1f444110d3f55073b7178825d4f313925ca64ba45a40ff98a4f21f98552ff9e989287e970030898a095d743a989c89e1a53c34611f9a445549710cc42b91af928f8ae1cd5ccc262f8625fdb0dcbc4d156a686560604446263688abe3107c9b13efab226532acab9b1908659132990859134d2b0301170343e8b882104dc5c640c132e89a62268ba1a1ff4f843133d044062e020f52262349b82f52a4574750098c7801932dc0262690847a272e0e154134d0d0dc1a0604d3409b165b431311134b6060256154bc03312f8a511019b8ea20832aa1a20818d22fba8be064a46309a41b9c86ebb062e8dc8a1b9765d545512af838c29724ca62315af91e2331011f09)))))
(br 102
(br 79
(k 9 13 0x250685e221445e022885e326929888461cc232e27a8978685828a98a2461a2889820a4b28d220a9cd853098882e97c880847cd9186a885bf8232500869151148c341184c949b099a434f40105323033492a482609de9044169a98266929cd8fa69451104dd3918681a260694cdb2f2944c0409cf8f4331cc731f030992ea54d869192a8848160240c163202416592b82aa21a5e008920c8cd3aa24a0b004491992ab91802158195101024a24a0613c6f03970493e15510d034030ec881aa216a61e92e4a2f65c342506a28462b1e894090d536905034230883442d2131a42334846d42f015a4711a445765c098884816693e9261334cbded480d09be84616a46ca169208ed413a609a2ac897048bc644608df44d045a8ad940900e5fac0a8ded52e09d353002da14c0424150aade5d230d01a0123298182a02a3233099727c7a237d13514b)
(k 9 15 0x11034049f0048c9424010d207090640c946128868281a0103441110941aa212aa068a21103522c2021601971032c8284991244460aae008e206592092209826da2f010da461303514b5d07a3488cb8ae5d124143c07868250682ab8220507c880d014955ef5e4111a4610d089046102c76230d575501a9a078b25325cfa9a1ac207a4828610d038921981c1a696105034aa764a12118ec2334ae81e0780f04a9952592995edc3584690ecd21a22c354dc429a58a61e920a1a434a49980f4919051d829cb828861f164a066e3894492059e857490f1a44457288220d0792d54071a44b530d057921c24ab8743c05146d4054d0d05ea213110924cb523298a261044a3362614c27362b924bd4f035341311610461308e3e941e09822c296a2da088ae4f1648222c20443d22a25e02fe2e86943039282505834a67a018342329abb88a65749050562c90514f401028822a228ea48132b11090059e964a60a6e04d041124a9af4ac2b08813098b454b0011eac8e2a60d0755c14158883ae226fe1b8ac3d08882928a0341ee200282fa220655d260c0f00657050560602259d0ac1e015c409111906643114b7d2d40203c06a65705498b3b65))
(br 132
(br 146
(k 8 11 0x1169602cdcca0442b161204a2c43049b8182a1d0621d66a181a78b8ca059b8ca03194066ede4d0f4e607058160f03210e62a0b1d63086120191c472f84ed80e0f8b09e01a18791e3b230438b0323c241cdc947f1fc6e91274069bb3deb08ec0c8a87a218c8589e1a8e1b86e1292d1c158de2c762e860dc341f7103d24378c89f1907c58560f3b176d0301a8e12af80f12cb9e924190066e1e0dc649a2c818686e5f25610940867ada161d19268328b03170905)
(k 9 14 0x1a11014840b0352cb54b8282f368e1087a1e90c4442264b843363b250760ce5c3cf41a25cf42e420a121842e0a128143425278886e050b80a7642060445cc62507ac6068453c4a6e4d0b30d4b9e8280a0060a2e3d2504a6e13c0c120a1b3a0f414113185c4b9e8662e0b06128973d0b828482e2745c140b82a74ec0c86f40b84a0d05470111e86a381092a48341424129881302322c6ca96084ca960f170419e86aa81a21130907a1a074120e81908b82c58650f1940f13d969c446bd3922030942674340306e09d70fc811098f194130281a5908126512c090521493b0123137c5e2c090842206760b92c0d050342206438340d07894f497110940a2e122583c2e259db287ec258151c110301421250958447098144a7a37a5c26251109c3e945014129b888250904a129a11424143404a23166e3b21024129b91c1204916ccd322b28889a12848686e3b0b824ca43ae048441284934341ee1812a9d3219b0940480c15a64204809e70cd9876ca8a92b20349d21550f56d3d24863b0b686828118b8a8310b8c87118e890858bd33075241a0a8e0e896c631c422686319a29e13336513c03db414344f01f4e0a9203c0fd1630c4764b0b8996e25a4837330ac0f3b6d170521033f))
(br 97
(br 135
(k 9 14 0x3f1b8c422c1434023a92af80907b68126e3a84a2b9b4120a1abe1283c250d22c126d268098b081a2500aca5612ce426399298825310ae0aca1ee23699437090dc4345082590a838262cc404c0a4296250940a1a128960231430041ada0983459011284afdb8090050d7c18c1d5802068c8622a0381a027f160389b211cdb431433910c94dc37a0a9c42164de82fa25baa28884a0515c6202012631604812628a399b8ca0907828c80f410084a6e22c94c454228282782959c802419c9880a159cb2a585610cac0401004ac442b4b0acda1e7e920928656004eaae1099af81e0043db462259b401570b2fa9b2f47e9286575639863432b8c4da022f8b0577315c043ea187b18e63f1b26296da8a04201b15f1649224a195cac1084602be10832ea012b043b13f0f6d0517)
(k 9 15 0x567f1d4223a8baf8550731094ae3f9b40500a252bb0af9b868622b83445755f9115c2503d0706ceaa8e20bd60795c551b41434370dc15d5845749bd7901c0701d8d14114441c842b01d7c140ba282e56154248463e2c112c925141cc59c18c5cac4b0baf8c41ee89342218ac862920e8609a055f18d14aac2178b84d0b8fd15255c1583e2c2f57cc5140a5506286590389e4d0d3d114963f49043594d1713c861fd2c7e0e22da0222863455906820a4a28141c0518c4c21098141f843181454029b868710b9198c4c0683dc46311002052b4907670a62988b78022f31ac857361fa6c689e9c422b2014ad241d0c4b0942e0388af83ccc4f06863094de2dc4751798c5c078281e320b83c0e7e92aeca01e660a570c4050f0aa051e92744a92c92534041c00534c46b9d57d3616467166d4d26d6a2aa6d34c4f44c02b98aa0507184047a5b88a2610455545f1b82841551671283130c2456d053d190142309906021b82b08aa419644cf5343418855318f0317561248ca280111ba834310c434f4572a4b2d70146efa1a26bab0af9286e188020d3aaf8dc2498a2c783d550bf166d10cc44c64010de210d22898a888489b3113662e225a989b213d07ba24d13564041f9952c120f4450ae2c063c1962c8621414b314906fae10d9465531049166d490cd88621086423e188dc4282922226c11652b09a7a1112848190f5be74ab2a80f173662263280e6e12c0711370920388b3b2958450102aca37110dc94245580e0945044de0c0480859b7248425911078b317539))
(br 92
(br 85
(k 8 13 0x91049987472010e612010d0551109008e41c3683d39090e85854909cc1d493907000c5874e41d9cc406a6812471c9b80159004e474058354472aa460314919c04e41c1885c1a398cc8d1c21390b3f0341d04304c5b78433773410b02c0b008e8b8730701d87074c5bc47730b395309a121d0736a1cb68221210d4c742c011c83680e1a68da090a28623844c329a6848081a010f4841e2c1109a2e11011d5911c7a253313)
(k 9 15 0xe40d009194cc61457428ae90832868f15419089c84319036d004a6239f8193d391d3104ab2412981929889c8a6c60959439a08940cc42a9884a63650c4c60b316624a060fca62225006538b1043e920f8f48b117331390700c2329a38e4c62c8ca088640d04aa0c87a420869e32225b83f2a67262166e189442609813331b8663a28b685a38116313422d86a2b22613c840ca8aa85b682682622b2196d044a63f2b026b28e3a020ccdc2310c1601130848601412984200802c6860062db4fcac730848245a19742cda62062a6461f8da430ca9858a6158232b23a19b5640474458323fb101238c46604233568b5d13409866ac1329c58088b4330c842db5440c5c00c03633f2b0a2aa6308251298f8087e2ac65161d17036d0058c88d04a7226514c7e066e01c16825501c044101c9594610dc4a9202cdcda2e06621e0c8161d5334c022607822720658426a2ba2c904722c8031741044e46401e98e54cdc37898020f411150be989ac80fdb298b9a379546f6591064031716a2a1713d3411239a66e983d33455bc4d4c17334ba025519a3201ad4544d440581e440705816226e72620b806321b91822308745d4c650446d45818b89958150b9880d129b918176f1308c6202fa7160045c744d643e9b8020d23188178b02fa6aa26820948c230598822267208834db6c9883a2e0982c227205e2c0d370e8e6420682a2205b5c5dbf4d4c0b1d3171318c5845e99899aa630c2c2a264211817b71355514709))
(k 8 13 0x7f15cdc028b8162b879b8c8053d0b92c370f9305c4c049bd288b859f816260141d17059f84e0d1c18c0f370b1718c0f37050440b1715d24bc3725814491bc92162e7e1e83a2e2600a0e133d03c5c2f0dc2e7e220141eae9306ca438ea1e1103c225e0f42e0a07ab896248b858c87515df45c2b9d45c570f0501eaeab262692c473a8b89848121b85c0b9b9783741090f1041092504217d170b144164241e6e2e0a0a20a1f4a232162e7e0a20a0906512162e2606095fc0a091fc0b3f2742249015d67c47154b39)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch244 : ClosedState 0 238 (0x10000040084000000000010000000000000000, 0x105b3119411010010400000000000000000) :=
(br 92
(br 103
(k 9 14 0x74060e96a1d6504c9206160751c690552373071b7f046119aeac698b0e818b8ca0c594075e0180662035548d0401c58064723510f5d04206aa874ca155b46c553282636b6d546c1dfc330e88e3603a465605a3818b8ca2b0aa36da76155b4ca36826a181d24acc5218b818220d058164303470f3f00e9ea980c1c1d3280c6501898060eb2b48a62e163c80cab458cd57c595e7bab6b653b0da6b79003959fae982076d0a782d6060ec7b696b651a42221818a610955a42d1c3d8c531441a060f5941f955b46dfc9f1e88c53098360d23348751c0a26589631aa98a631bd925a431874f40d8f3280c4dac2c01cacd603b6bc8073f128696b6365003a4844acfc12422567e5363030633f2985846059f94c0c3982c9ea60588c6085b1822aa7e05845eda51c3d6c059a45c23038425b6925021690edb8d60ad9ad8987a08da4d62e2ab04d4250b9b46906b5d4d7846119a45c191acec11696301c4d692503b6e0d9d40c070ead89ac9161184d54211b59a5d5502623475bc104c0721034150682e16323b8b04d9a0361a46128344f4d54b106c1c131461a8e6beb5b894102e0b8351c543d3790c9a1a8438f624d42d6e8c0686c4c1c631ab481e8d7598fab30b3d1307a166b12d6058b8ea9806b4aa9ae658b0e8551a85507a51107aaa1a172b0ac761a8db680bc102b4a220e8e68b0ed98b8151e908460b5502ca301fb067a34918aa35155b0d473f09)
(br 97
(k 9 15 0x289a89a0d40ea2aa021546afe156d406d600c0f16038a206d656004476a47838ab8301c07268646a0316060e22686212a94988561c44cf60a4646aaa620062c009aaaa8b69c8ca06e2db41b1c836352aa2ddc00aa80103818e4351c8040e3716daa201802da1e2a822350380e4236a687b0755010040eca154ca02113903c0f2cc9a2e860702f568b1240d151250484494d01032b3f10c0e7b07e72da006d6018bd7872030430317013f2b0d6f23687eee0265004c11dcda0701411ad4c2b369f8187b186a150f44caf2531cd2067700e697728c1aa886a693f77834d01b3f6d0068181c739ad6008343901c046cff5c07b6803131c8d5ac073480d693501ce4c6bcaf1a44c15038622272cb166d8db313d0d24a297704a19349e8a4d40681f35046d359dca303d7a88088d6bcc4af6b3900d83f0444c734868020d0070dd71b8b6d03546696dbb9faa8481b01928a527949c8060186338a950c29d2838a4e444149a8686c2308f1494ac3ad5f4a22294447326829a51101869a882294441ea684434fd54268d8184aba2e74a34b046c44e4110681a03349548c942408a086c1114c9a110d0d8d635a7882e6066a45954f64a15443708c29ee61ecaa9e52221163235730314c427510deccd6b2dc9e365293c8b2a9eedc447a298227b1fc507393137)
(br 107
(k 9 15 0x43144622995a788db4019184f6d1b988b8551cb48fc11a082169391541a7f2e2dd049e0e76e4f8b393849e2788aa8821f25311046d1a4dce437011370d20aa9f86d3f3114c2309ae8465309ad83971116720f484e63ed3aab69fa8bf8383128a18d2038a28f1a91d0d4dfc2b109560734ac80e8203a884604c840c10b488dfce5742381c514580e69556d7f3f07c6983f43f6a2988cd2da0301cdafeb61604e0c0e6900e26a205834d207588f53d653f02c2107009c8020441cf469176d1a401059c8aa3900c4c0241070e40e1f84cf594c40fe0d3e1f8b8e4443f030fa7e1faa822720e6e0aa8b390b034231315449390987e41898083a686e1fd18623f1347a5b135dc4e0cd2348fc19d441a7eaa0e22099a495fc392984a58877b14d0456ab706459c898391304c60909c955a42c1caa8aa03129b8d2b64656121c43eba1a8e5b41c43e563482db460989fd5a1807348d2530b3902cd22e099a4721204c3969c30d2723eba289c40598a39f9081cae9b5441a5dc4c24391a472125d2b4d01b46070c42406a781d745181db4ab04c629e075d510c408b4b69caa882392a8550d1c8c85193cd4340ea6146226a0d06a22127e28ca6352a92e2b39111746a550d6914c7207313716482511640d05a09446420858b24115544348c0586e1a0135530713551239f85120c46e2589c4adfc2b47135b29)
(br 99
(br 132
(k 8 12 0x3a523265110138642038a45b8185a48090b148b61d0f1341501c061eb605826df0401e3a5b150d67a0f0b4703d96254c0f015d288848a4018db091d0e6b6168e1fa27e148221e044a45d01c22561ef2166d67a1b8881d2a88948731106f6e2109fa2b6161e8e07411370b0dc3a08f4e7ab61ecaf60d6560e098449a08aa94837871e84210958dc442c47097cc47c10939)
(k 9 14 0x1d44402078445b010542201074100c0ea2092751137390a22a0dc02b23928848394d0e9483a1502b8e1d091820141185443c0c640108b3143a3256022e608191741808b10160a3878032b0045622051a5011c889485ac180906061e0e0074a56304adb6220ac0c5c031b6e651470f0b3f0720f444242c030581c3c048e42c0e5233a8c72158241962878185ba310e3d6f1090e519e837591143390b00c220f82024a31ace439ab6f024523a2a072561c9c49e7ad613dac3c1c28b583cca11cf42e121496e3d11d45ace42e240928d34359e85c741d0780fe2a18745c048424d2b0ac745d640c1587a031d6b13c1ef62796c3a520e518e4591c908b2a35b0b28e031d0b01531dc0314ce5447a288393d1d2682b51030102190958740c418b258c1a68b126c181958036b00cac74045c11359161d17134063d07134032688e3bde1ca0c3a22268563a3223916830c95eee516b5b01090031cb89588707405dc390a6fa8e7a1c80206199751d45ac1d0485919908040c5c2c513d8ee22145ac2e4187441a68b888484185ca67b1f945dd34591622e860bc182e3a22020a2d6a6720adc4026d83f712b0a8aa1d9111472913))
(br 102
(k 9 15 0xf600705a7a48440cfc79551a494418834f730d018f62a81ed386a79f94c1f966f69ed2168e1ed1c4f1a8940c3c80c444a6b07006a23713c3ac2068a202461ee8c020068c011d35531eda42c010041a8e523e0d27aaa1a948d2550f08cd2119a55429949ac883aca09e27b49b87b6907a3711069fda89ea2161548c3f08dbce69e2794c2c3ca981a7e069ed55a43d1c0f0867f46058830b06a391811a88683d0687c8c2d3c490fd3c9a1f4fc44550fc269a1151070442988d1c2c53350468e3ba68444c7405fc3d0a82a022501a2380a98020d3f350544c0108c0b0a9f8686711a88108427ab5470d3f550e541288c8020dc4415a880d28d5339551c34fcd4162565222239aaee02164a23f470d1dc6a516b138311c538a8528229cf554fc1480a98a6069f846531fa094e41550b0514706402220a47b921a08912c1010a43504fc010a61c87088d61ec88c8340216a66b4628882462683c1a19e9c44fc493692852a2c0c041a2c954944c1c3e9f81121dcc870b1acf40cea99d4602a60455e027e6a0fb061acfd284196694044423808f5ac4c74250946b5e015870461e08d068e1a7b4e0690aa81a6a7e1aca30d15536909)
(k 9 15 0x5c62915500eaa5189b562e2a89a2e3e02013b127b684d1329010b113ab0c2320642c4e2c0c03402aa461491c0701137f0431865642061617244a4c5741c40e8609909340c11109484d2913516da36a380122c2babb362a180fdc598b86420acda029a062e1a81eaa588080b0e6aa1eda059548c0b8599a3bf9f88f1643d196d0b04c55898a6168629908116d552902b29b6858551541c166235805b4a47c09a5587132901ea7988023d13084e543536d04caa52160e239927554c0225431b4e553186ba26389f909341f84c85541dfce4250187e390198e39134704d8e0711ce41301611011fc185d198983815839f81123f281d4c531339c32104c7229444130d3f04c7eba2487f47861f89453351744c07099cbfa68471906a01a303a98c407131ac91313900239a3298d6260998e2e3931af0b14718c18278e071ae6b46008448f31393f0041e1881a7e1bd4e672cdb898c23f09d8c1b1c0e0c8fc6b13189caec583f07a210b0f4346427661884dfc009f87e1a13b10c47e35a307e3111128387f8e1fb1c1321395509))))))
(br 84
(br 102
(br 90
(k 9 14 0x220d070281a3e856519d074b00ec64b1249a0a06845fc03be9441b0a1e148144b962ee561e14b62a2fe1f01c830eda8569e02c647f02c6a569e05836d44b9dcaa562362960201429712b1c4170a178a5017f02a881d2f0343afe028370ec180d370eb9bf8160d856102d063fa78c36109217a65ea2059860aee1e8e248442141c34dc51051c405214ac8e218148f07371ff858bb9c50a5600b0477054710c0e3b829bc1827d49044477211dd242c3c710dc3e1a89ea2619a5dc77492b1ff8971f042ee10a88fa1b885dc44774934cd4ae0c3b908ee921696062587d069b84f039b8073734cbc7ca41a6d45f3e8f00e020d234b0f4070680711e9b6a58d32f1f00c0701b080e0306e99b82cb810be8461ae230a5cdc170a1498647050d33d6d00e232b86e19c5fc0d13c0eda7f4b511b03e971b1581a22e146cdc370dc6c140d9b81b971f3d56a5abb81fb02c068292248895a5803088076a560181c4905373182203958d20771850fa248283f477cf03a562ff502cfa49d3470f65)
(br 98
(k 8 12 0x8e1b0182805a7a380d269613db44b030061b6d072301a6b0b0552c9718c520777011ac074b031fc259495852d63626077cf470d8fe40100106918960f93774ba3809a4dde7c01058022925899581697231bc32f1274e005fc5200c1ace006755c3c0d805b49d474b07c87f0043e743f808da0627c465e0964c55236d1b1b4234b97a3d38010181df5670c0bd06168e08f2e7d9313c0f3a020bc2c9302838d89d0f00414960752c200825a7842978792c8d1c05258a446361a01e5e8e0c93cc60d8344f012fb1032934f00526c62791a58580a4e8092430a58c84f4b23032c4961181a16108012b1197a5a38214b0304606434a5c4008a49e232f4b1b13b3)
(k 9 14 0x9e160086c1e4c15839184cd2088c2021b06c1d01350644606088026a4b8ac6c2c7c3e87a1b230fa4a0784b0a7a1b930724c461105e46051b0b0569605136508c260ca4c71088044c1949a4b180da3858469608e0303a4828230b0384d2cac35858d6119b83c2b282606c2f072b0442b1b24858f89603958119b83c28471b918446b1580106a3978d86e2f428022a06c8c1b06cacbd1d242d974d640b0e81c461301e92190440601136301692058c81b010681b019d10a0efa460592cfa26ca8224436160dc5636521285207058dc9805c38941a0147488012b21c921780acf4c6c8c290790e0ea48c207a4a3c984d8c42c984f370dc1c8c6b028985607b647f25e0dc1e43b88023753a6caae25814178d9481b2907ab92200888821d610bc6c0f814051b2f650b0740e178160a0141a0b8307f20b06978360e6e0742c0e96ca46258524b470d8160e98c141d4b65130141e124223e01cac051d0cc221ec607414710f0fbcc884b82892163e1ac96162a442161ec68e01c163e360910b4f4903c4b03e253c0f259d04a630fa765697b)))
(br 107
(br 98
(k 9 16 0x1553c111581a4230aa978068507e7a09928441f87a27864200363269a0bc840d00b0d8555fc1c1ab780e1785e032b4302b432f6f8b04c9300c04030389e1908426119dbd542c09958260084e4cbe074d0c25e6baf81c0444afe5e1783e1aa8623f1781c2fd7043060084cf6c62c241a8fc111a8041a271653aa8099f1e8552f1f89a26cf8988dfc27898622789888262a884bc34134d2bc3290fcc204f346d619701b4e10e260d6fc904d0e01a9d713f5219833750181ea44704c0c879455498319d3b80f279e0be7c66c34e1781cee0680eeb26b3860a13c65262790a0e26158854e6f3bd58c321538220d1ab7847c36155015a786978ea6608d274e59072442f2b118182a586b97c5954588021108c34bc195f550bc3080d8c5848920bc01b1090840e2c61275bd542c13034269a0085e1aaa55b89485e01988521081898161181806270a108421608e0c9e1aaa960982b1197e9846c20c8190b0fc0d240b098da06020260c732f0deae1fd3a786eb831ab02c0602d24ea465ee209f2b2f4f08c4c230b1065e178c8832f3f0ac4c75249181a582d984b491d4262905b780701c033e05804ad0c0b6f8b0524b49052e31601c121ff15807493f0a4064b858c81283a4c98b22786421d4920e15802078b09092fe751fc4ca5340103138a5b3a48239d0333a02738b27a422633a4c2f18984236f9d008336f2c90858c23f18674d304f0cb24211856420c8fc0fda5b3a48189a4f99c9f1ec988ccc2f0be4c2f2320d16620e308e24b19124b24606388b202199e8de592313750539)
(br 93
(k 9 16 0x13268833508c1cdc330584c0089866137583019870b0840c3311ba9785ea70049375610705021934d094dc231e88415a41597d3409eb8358689804fb8605b2c581183be894dc171881a756106eeb2665050569a1a40e4a6e1a40685978c82e9ac8621302631c32f9623d038358416492160d19658b084261182c220d2f03462be08c34220eaa20c64463108c620e6e821543202c4d2a81435864c620685229d6405344c3b955340b191f41a0b02c980d55029348c854b85380a6bb89d8c18650b00865830d10623c30644ac2aa0cc1ab5d10340c2325052f004460084ccb160644712438d4029a0082c461a06816321311d8856231f5521c131180834157c129b84311928283bac899d431494d075722c0a08c34dc069bac44d1b814aa1b9540ade1bb0cb8aa3702c15de0c772480d0356b8706aa009941b1609842490b1240c1a0a5e4e831553b93e3d8b1b8ee010682d383b80c1404372a81435848b1b9c24d3b89a03650549071164b9dc844c6a4e8498691d38d4973b90aa94e49868629730ddc8415a4fc1a615ad2e1d475935f15a689a290929a02448591e35a5c611feb9967d220f162dc11730f839b831499649769008ca920e4e89a192c808844c19498c211b7ce804971649d69d125c64842c188ca5cd90cc649ac265750539)
(br 101
(k 9 14 0x6959006620b89a08624e93ed249853f017261325cd34bce925a4e409b79a401af823098be74d64657b0ac625f11c622f05e8e46ca7223c4662069d39d2497c29fd58694f1a885610ad0aca006221586a4d3f4d6485064bc032318a080e0353da5ec428380ce407068441103834368bdcc0e14fcdc03836244f0581cc40841f940d6fd31dc0d279a46f2e0388cc46f1ae5f9e53a5c239d69853f0fc46118380e01d3c461ad2158c4be26f6aa09801109581821830b1841cd22f8be31650840380c04130d17c862eba6b23b81a5502c06de2a8ab4e05d4b08478dc3f642d32e1b42c0069cd270a4da8aa9e0e627e02c644f9f4314f0701cbe2ca4a742c8c5f084920e0d08c0e330b691c24f23198620e26f6084215f691c24626349ec11a7af837e10dd3cc41c112d33a4275248187b2321c42661c4841c21030b3905)
(k 8 13 0x1a00642d23ea49b8fa0d418e33e2a918aafe1615c57ab5f04aaa5e1a4ae6603370cc061980c3510c486f34aad897858b820978180312979fd5c06242065e17bf8082691af87b9703fe2f0fd540ff82f4f737b31370702f19410bcfc7205e92b219c325e23571f8214e979cd58321108c340ccd5bd5c973f9faa858ae3f1c81580ab9a47d1a8e42d0c391f831d31f81605989ce1908f60baf8ae692b4d21c1a02cd43c85633060c9186862309797c055c0ac34641086b4bdaa8f6570f69e4d0707e1f9a5ee5c34dca41c9d48cee2c487059780e7537611855c034dd84fc4f17816073f1ca551f90b4bdcb823d84048c653902c770bb4bdaf82f05ca42c1787fd222a89a4f7b370731051f))))
(br 117
(k 9 15 0x2f826825700e2a88b482226f60addc2b0e8b8088ea08135f0eab8050e89bdc88082b71074d235859e83a0eab84cd6024b9c441042d2f722228e0f6aa3d9246a0c888f7223a02188bcd21597c1a86854c6ac413daa8dd1c248dc3a6a24888314902a0718a490892751a8e8f9ca5801c4484aa62109545f4d17258c13057c0e620a3f95425898c6ac08898c403161c5d40bcc42c0e427906426310105910840895c584d3d04e1dfc6f044852c09b88020c8f4cc2f43858710cbaa1c0226d63981c2113cb22375130598829ca88aa371047ec600477134d2a82221801069d44d37245798b9c5a88020a84cc413170fcee18a886828ae1ac4c631615e512bec98834157c0535cee495901a11551dc2e3b8682d78c62485c770d053f69062136f01584d20427505311bc4c0b82b4d78010889a08190640b0e19d3405843149570442e248f42e0a04da422967e3a0e89a26c5a88693d1a4161331053909)
(br 122
(k 8 13 0xae008783a0a0b81c328b8580bab0040e3a1e1941c160a7e1e8421d0742eca160aca91d3d1c4489ac74f5941407414d67a110223a2e3f9344254912423a4882bb80898050f0432e5f0642b1cceebe1cd3474f4143b924140e038887c88d61ac2c14110840860cf4142c3d1c1b8742c37c59166e1d0f656904939008e8025aa5d3a7a49050680a008e83413ce4660a1993cdc65274e4742c640a8280a162a8748e1b87449039d415960c1f5d4744e8382955e403829523a550103a0e0b249c918aa0382eca3082b07369e9c4e4143d033662e218082171274f4e4744c1d0841d3d55184be0a1b92e388f4c33aaa3889d196102c2a7a4905470470e3d248dc0633a9e923aca16e166e2ccf442308847b3a490539694b)
(br 132
(k 9 13 0x3702a380d2c1cc470f3d054e84a1b874d5ac241af52422e770744e908d4920602a6ad61b875161b918b84c29a6d7358114ea7b28d73baa8481a110282a37875cc1acc6750cd40c0e8480ea52ebc0d02a2e630dd2c443d0688504c589653b19b88eb84d02414364c1080b2696ee0282c57a389e050332a58630302a2e4b65850155e1292b23f85c02c843ba21e1dd1c2b248182849108e82106842929e13074d49d19eee421583c4f214905034b01a0b154220b0687a38178b6505c1a2788444079ce74d41369c429e354903850d4221a8686e2e0d4dc3a30ad49d3be7acd552c77007a511022aa1d4b0743f458c973b84292134845c7711d8447bb9094e21490f083639bb092621770d05093f184620441c210b134399bb58864d108ce21491104bc7b988d346e4a130a4e9246ba5d261ece8278380e75270c84490842c22030240880f44470ac20581c06d66e066d67a49054b39)
(k 9 17 0x194066e1782c3f031711c17031fc0a72a20794408858151c05098fd940b0281b18519101c32039f888931fb980c5e2e006ae58a8b08bc3c240e5b412a215c02c60d53c06960ba1c6a0d164aefb0a2781c4f03988474f4284205032f22c0a72a2ce2580b0687614240eabb18062854f150597a38052aa780824211845e0a062742c4e82819ca88c8050ea590a12af001090d0126e05755903a8b8d614255c751a8ea0e9aa59c8028a82cc68e0593c04123a9ca8c9805898183787128ae83018b86e6a099e8489e0700a0657190c2af262bddc1703015d44d8c1c8d5846119014b2029cc981d650482a060e814e44d2c0502c2f4b0bc151c2f458480a81464150289c48182f353a87a264324c3d0a899090e030547a2627464264392c7b26ea0a72a2660e8fa060191dd3410bc1b858e81d5c0739090dc0a0e862370eb283a328740c650402998023a339a842a19cc74338ec9838373103394b194ae0dc0b018ea080e1d576163024178151c121617885259789663560c82818034322d9c030cf0a41a2cc41c8433998b26703053951496b))))))
(br 132
(br 80
(br 93
(k 9 17 0x251a8140d82858254d0284b3a0993a0a421b8749a3f93414d57c370e8141312892188682e181e89814058301426178649215901e0c9283414052920c16b6089526a051284d0d0d4444aaa760529a0d0512826151344a0a0d35026050d59930131a87a1a0a520981a4a2f828224d553b31af0223a2680c226a43852151110ecea7499ad287607a43115509c7874962680c031d052100c4a8f00c4a76018a7551a888956c3c051060a5567014aa4210677266a1a09414aa2a896743d0f1260a2935022039f0989f4e8182822aa42088262528d561c13129540a7a00c0f3e27f944c23c7bad5e0a1486d5eaa43d2016424186a4c4c1906c070182d2484498c60c3414028d893ae4ab3861491e4b1b1d94a4e834d44b215fbd4509a0ac38164fe8a44441d2da5b186e4d0e82ab66a01cdc5924a8d34b64a00c6ca52504273d5518681a4d0181a0328d34944d0190af81d4d3040c5c1886f444f8d8182e14988063632160aa607a4387e88210ca5866030f14e220e8852c5b0e87e8cfb18220d153a21e81c34844ca34e94622498681587344469c79384320fb03e961b06ef74411e0cf40e1a42aa0edcc5215444061e2583c1f61b9343d552d869a83d210d52e14a2a3e269b8cb0826520184d35a508a4d351913e9a2694908b93e4e8654c070187a0b03c19aa834d211b01c550380c8433019a96a5ab19e879260d81c847a6a80f3a03c985347ae28d34a3035f28c199d28ea49d51a4cd41eeaa745a9ec990c18323d0b5833d21550d053f)
(k 9 16 0x947b550592106846a6084cc210705bdc782821bd81118a1928380d55290bea67b08e3c660a6e10c109b998217b0841abe248842e3c14fc2a8146c028d9b8060633a863082829c7828daf8f88e1b9b4115f1b0dc531a8857c0c5c57898dd944f098264ea8cd44ea8d4c6a03cd5240f064ac0b03aa439c490e763c84140c0390c4c538889e230d0440e0d0f90aa8160580d4c2196bc24f072d4cc5f030cc2c840181c848f36a786828d9fa58650446c068281894028946c25033137044550d3282e11014340c1084554ca114d40a061e7e12e3c660fc84110342242f626828943f299abc8af19898664aca13c261112a18134141c84110948c43077b046071301c14363c00e1a7eaa0f43415b41104c47a289e7e0a4266361a94c130674e0a420154c6b46098679f8d82821050d0860aa603514d6740d7cec1b1d80792bdb280b1b00c36963282206035543cec13c2c1a1d0f124a9212a4342d4dc57060b0f030214b1bcb8d829fad893212c856044cd7d1407c796c110283ccdec25888552d85814f40f03c2c4b1481e0b063e07814fd1c7f054ec49128762911590141f291d87a2589530f43d438467c2155128663ef6148b61e23829fbc84b1da98213312c1eb67e198161e87adbdb28111092564128447c2e8a13d2407e88560f05213f01c1605530363))
(k 9 16 0xf63da38427b1b0667a108d8a6c272299ec199e896228e1b4667a72c62380c8a238aa0c8841405371b7b1f27c269883414052503f626829a8251b09414128d817a474899552c63239ba28221a8846c8f0d929ac08885552c8f0d894d66e00a6a9da9613909025a7108d4dc6d04415029a9b837217b1f5b026374b22c931b128481e8ce33114b079221316c65b0940f1baf4116714622519e8496d8d4c4b38466c618c4b462f69e4d6dec08858f628c462c371b4b22c21c8f2442361272ca1ba14c64b12696636500f5188b181e6a0602a6f0a218f6536f2295471088f4852ce42a85821390446607554b148d80480d2c1f6e27c24f40f03d5ba79f51888148f46c240906c44f6214b1310a06293502252850c429d188444211b091bc11379b91442967243946211114e220e5383642161bd463d5388444130882c6c21394b55d1009452dc38a62590c5309a339036f61c87a12259fc26370eaa4606c12425b06c3726914240a8483d6cd45b1b46e06e9fa74f10992469636638d4118c9061b9306cf69c072109550d06e0f5b04f1a9b8689e5310a5818530cc847b3d4b3906e7a06e322a6a01c667a1980cd43c370784caa0a83c6137b71065b84cabaa269bd38f283213d003799d0e79253a30649ac993350d0907c626d1b8058cd2db46e7a16ea43f9b67c6a849e87a2680e7caa1556d3cde9c342a50c1c0487d7cda1617cff1f060585e6d070fcf8c1091b52cf4330733a061e81d540496e0caa2da7869b9081bce9984c064d351b053f))
(br 122
(k 7 10 0xe49948dc1b81c14fc0d82ad80a0f884040e931f85205136304226110682a108381f91b681c210c9486bc81fd2e48344f18c940f94a6ab8865b53c98224202034ac07311f86e002461a0f4dc1343078f085b401575f1b3b)
(br 102
(k 8 14 0x158eca30908c263b04d46128441c250407804ec2f6680f9162334e41094bd848a12ae098ec13c31142f0844ebc1784e9f0c254408a581a13c9a660701c343cec2b0fa51b10f028b1510443cec288ad3c2b11057076a96021443c0642c3c1a0a8e0de94af47318084642d2c1e008f49a221d86d881633882321a53904468c4b0cc221e1196b061a5e6c94e9a11070911c6e1b40e379728a5837970db86a20a04c1a5e07091b3f)
(br 107
(k 9 14 0x1f2be170cc6e3e0da1aa70340e33210230d03c79b467d2be76679840c8f443622f51896195f20c02309489a19230d07c8486204dfd7c230113107371f0c43d03844070d5f3b334be0c4193b5f45094220d6109410fe46009480d293705e7319069821f013b1147dcd518bc250cafa9cb1033639a45334bcbf9e03e324d0106894252f11e095da3e337abec212ae2b9d6fe6d01f2573ae9d7cbd00e439a5f00f9a5f04c32972f82d384a881207058da0908c12160201df44b04a8888960bd2c1411a583783050d0963b0280aa31e1d8020ada0e0463e0a038cd2c2fac58c78020d22c6d1782cb8da0f9063d7c108384cc52c210091e5736869d9ae452c4be088341c7c2f2f81c14273c01c247c090581c020a18801088360c0e1206e13061b83deb380b0d03e1202ae08896090d41613f)
(k 9 17 0x10400abb18825709025444504d047e511e43f35a3b18a2126628904ae37318fc10838443f0af7a6e1a03845cc2f4341792c348cdcc63200a324a11071368fa5e1e7e3e84b3abe6a66f2038da8a511b4252f5709e11069781ada268441cfc03d7a322557630103f0dd12687e35111284a1173094cc2139c6e1b908697a6a57208c80fe697d4401d347a227e57022258f0c8540e35022255f03a280e3514607afbd5103c02255717fd380941a82be8a078339079c64342f2f81c44ff3c071a80e0f08367190d1e43e227e0461a32009280d3f0957ef55c250680e2282c212760f826c60c404eca32f8742417d84240489b18f201f2be0209a1a115f093b450c2120f8bc171847c64045e8c8120dd7a32f21a30430de8f8c8433c8560919d5518334e9a0276ae2b842108626a57eb790ec1a95f645e3395cefac231dd3986bd122f107caf7acc404af04c7762a32f81f18ac7341d9a8161393af0d423465fa7095129)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch269 : ClosedState 0 238 (0x10000040084000000000000400000000000000, 0x104b3118410010010410000000000000000) :=
(br 108
(br 80
(k 9 15 0x1613018b9441902e4c17136308e123f8a63e0a61babbe86e6a3ec2c60f8646312c999806e3ec2aec6510d403c995d8c059b84a9a4b588a0026b0f048cec82e09063370ef2b9a984c04a383707b181e6a3ec2184460614464d4071343c460dc7d855c0303a9a49684a0b04115a1858b8fea20533707250dc5c7c129b82609bfa2848d81e0545c0da4858561f421a8541b06958480f0469a123d250681d018789a126b523349e058559c5ca119c2494cd02d9c1d896310e170935536900e11630062e2080e2ac604822c66e038a2f20ddcd82010b424a22a1b8e60700d08060a83a4a0a2db8060055d8c4113004ae6a318a1170a1039580b181806d7d14044cc1009af282e07df58c37350446a5745610045183c0c5c032840eaec600346066a9209845033569430d42bb18a25703ccc83b334802926af2068040135034640195c040135a70ae0207490d41ad2562f8d61107806532b80b180103171f4d3b)
(br 96
(k 8 14 0x13858f8b8d8c61d5345cecd20d952d20058c2e138dc250bb08dbea980ba18dc0b271b10ced04251345c260b8192987a0854078b9591cb4058c61715676900ca0858b8ac2085a38db28131701e09190981e565a004ac6c034f4b41b3706d2181d18b9d815170120f150041204eb959680b2b1b0040ca6ba83401068ae3919791d47243153b610030b17039150080c2b00ab8b82a57018481cb401882162e2b238d80e110a8e20a809685610c0d044315173b49045ae12836741585422c6058ac2a2e25496945)
(k 9 13 0x930bd25ac1a8d6723e1abf9ae0e40c6a922e760bc763e7f5b0563b2d3fb3c13012321989968137f1b05c0d1a969deb8fe11e0e56152d0eeac171180e169a9deba480d95945fc1b9d85b56921580e12848412b9a824ecdc350046a563cab89282ffbeb68a34802058b8faa6268dce64c1f19932332d1b466d2c6008a91cc99986e0b8f9fc08c7c04088e47c1e3c1cc9998d938351f0a86ad2531a4e4098341f01a9036261bbea98021307c19938a9521fd75349cc981b89c56cc4d054dcd43705c9d04008d5e456218cc54111b4866a828a2688a4d17044dc19ba9389d53054d5a4e75ced7c0905e4c931307c660ac5d240b9780e9353198825707416032ba9a4b1b58c60901c0739ab8138b05d342433279315c662b84ca6c614c5c262b09d703a07412982087c3d8c4eae925a0344a56150558c2528c0aa4b3b1a9b480b2f1585e2e0ba6802178dc1c3312411a4ab97859388a03426564e1385c4aa7a9092821f00426252b19091b01b2bdf0077ddf1fc06cbc042c0f27522290e12ba9f64c230ca4ab81911ce8110e8082f0b1949415b65)))
(br 96
(br 132
(k 9 15 0xa40d4b0a51c069481a108427a4a76f21682408a58244c07b2b18678135c6717eb28ca8708a043c5c5b05cb4090d4703c8113044810f632196c2ecf604049686aa9d8a8522d2f83c109941e2e9e148ed1e4f1dd9c1701c3cb58c810524b3b00c1c1b40b39089807049e844815a87f5ae024f4221b63cbaa9581b024952433aef9c058dcb83c44250529d7949aa8680b1d8a41eaa07928520fb12101636058256c290796c38f83b824074e1e538ce3bd3cea489d1725c6c030f8100c4dc7036253305c4c9d0331e9ec484bb10c1501b9eed2412ce83cf4132680c1b1e8bec48704c703b3a922745c360da062e1f00c67152d0f81068560f0f813810d85a1b031721890537410b1862473f898238d90834140188e360a4b2e128441a04cac3e4186c060a42ee3181626169fc140589816c61702bbc081b9341943dd11b3056058f81a1b05036561f02bb9085ba79b8130b8aa187427869dc140b02c1a0a02c26561f034160aee4302cf52088341b8741143150ac1d218aa78b854c58963b0226064ca9a1d63086920a03454160500a0fc7035773a1d83c1ddb4341485e41d8382c330db2e0e0ccdaee1601db434146c871e40f0bb990e7415118fe7a1e85d391e4301e16db8e0ee661e07ccdaa164302aa7e0283752038a40501c97942502a19086d370e86e4d134291d4f170ca2a37268758c039b93494a91f82d9852258dc54153b8b81481c849a1d79074f21b87455958c06934240d0f03928069581e0d6114bc8731086848120a435e40b1b77056753)
(br 102
(br 74
(k 9 14 0x1894831238a8c20a988a40d3b1f11c2b310361a03837310b111f97550421d8116709751504497213a95898753b02a761e4a438342d0f908133d43d58650dec8160d2f09cb82538b28dc251f1c41eab4bd38ca128fe0ba8281e00e021e5606a8863c06acacc4042622a121282a381108c3408c23bb33b08bf404030388c94240129064460a3ea203c0c0b099e8090d85c386523f68160708f4a970c89ca4c444030d8162f1d816c11302c0e8731dd3945e0d8562287310547a272e42078ec1fc1016ca1d81c3b0d2d21c7e24118ec0c1b0708c2c041f2583c0d3b0040e0b06d587a058dcb98ce8a3311d812051882a1b8c52cec0c4e8c80955ce9885a48372ad2fba6491896760e0283c0f3103602460683c15d58c862374b3b030ec65044c6944df50425028f356017bb0e75095264c23029d4230d08c042b0a8120b1d8f8c82b0f808071f250f29f2305499d076f201e622dab4b95897091d8f8ea398181e01069d84c15f47501e0b36c3e1b9787095d64cdb095c4118689402373a0c41f231d808764a2748c1527242b1f43dba0041636611905455009587c7d24984148c2d6e84ae23c87d84011280a9692774e0ec710d8c8020d06c67267425d58914b2742c640380d2ced241d88c2697e501f7411d2c1e321303492766f97d4157)
(k 8 14 0x270d844c45a168a46d0b0441a01a12daa20482d5d547cbc019882a1b3701c5508cdc1b0ab1e039bb098848f928462f308ce03098063886c4d04ae5a0d807068946cbc0684a06fa57304ae82c26e0a028942602b883e050a802037645e1b050b0ac2a26ce04c960994ec8ac291f00c15f4090240bb23645615091312c0a0549c2cfa0284216aa712f511e43e4b0280091ed9c4051b55570243d149183d08848983d09149880a297141470162b0aa3866eea5cac2a261d81e3b15250348706437742b05fa07d5ee80311ec8bc272f9a03876061c5fc4df414490ac0a36ae01c972f0ec972f210e2561c694ecfefa261b42309818cd2c137f470621e0de2c5e713b2502c062f0ae4a0123049577100cacec3d0c884337d13054165))
(br 117
(br 152
(k 7 12 0x460a0642d4c158722ace19c7504410d867510103e62720e0f98c471089d3c2113982320a11c642710c64c5046c8122e0aa21605167090500ace022788e2b11c541923854011385c747c0090e2a4d090e944159ce5d514672084e36cad8c0b59cac360a1895656720e318141c50c0a32209099e8b27470b3f)
(k 9 15 0x810ce21813f02642557707539209c24353d5104a74604c7222054e40aea4384502aa1882b63029f90b3cb8114104cc605533b81b0b8b40e9888a08056705c11673975450dcfe0dcbc6420829180844515047262104721b31145dc2088bf8980a09c1a0a123b8086e7f395397e507505c81334f2058c97498240497178ea463b05cd1263b0cd1f6431c7824ac931f066167501cea463b057da905efe102012305770c418858359d154400e4e4d1081b0b058f02c3d18c2e1f0b81337d2041731815dc088858c1b0586e1a0b2ece7f4e0e413632b15442409984c13391c412a68e0140551089782226034140739537f03a26154bc8e8262077ae420221b210289837741d84c84131d1c41406918c49df4271540a463b18c080d470744c0d939c4154d7c00b18318259c4c144d0e8540e98a3966058e30ece0382c1afa0aa6ee0889c3b1586c4c159dc058c108827d270b09c351c01098471b0b036823bb3868285647393fcf05c052f033bea04744e72e23c82e3e006a41384a9829546ea0554171d0340221c082a0af82e150aa6276168281a5d80ac3aab3c08fa28822f958be552f0fa7e20402be82c61f4fc0490df42b3bb3a98b5389ba03be93afa0828e73c1709a07c04745d4c670990209052ec2b0f8159d441585a2a064747c0105673945750c4fe1fc6741552f0025607c56fa55773fb185607e3ddc2702435fc1b03fda710d3704e0d0dc6c0281a90040d09537d2a84082435fc1b069ba082876b8958563886c14dc7687d558f2b311c462277f399761))
(br 107
(br 109
(k 9 15 0x1b5942aeba057c7715604eb560659c26339fcb882298322992a0af803069782e262040c4a768a750da160315c1a07058060b192f06e3e460acb44e5c36b28fa076faca29eba0af87d5775104ae1304c061680c84fe5faf9401cae5e15899680d1c42cbd1c00a048c263b274a57d570da0309c24654d7c158981a03259d84b3b571b48e058560632a6ca09902010244c0681206324b3b410342b03099cd4ddc138ee3e1de2cd72f3b5f021330b4700c07fcf42c1d86b98cdb4ff3c411c8aefa02cae2e8a04881bb2754c018b8fa9d0941190827d034b00e5701ce8461705e1a76fa7ebe75064fa57064034ec6425045f06d294257c649682ee08c76da0a641011b45e1a76be7f9e01fa8f368acb48f771c5821540306a08fe980d6719df4439574c7d5cde5d84198fa06066fb2e5e018021675232acec018cc472ec352046168e0580c0580f648ddd441590e4f2e21e5d8452808faea0ab12670e4617c0455be869d4ed5c0390e210b0dc359c2f8192e0e239b4661617ccb9e97577d0ce6d09ada020e038cc191180858ae4701cdc3d0f53c3d2783b686aa9fd381f00c5e16321023e06288583eae46064960625ab9d8a25308c7653030cc06289194c2ddc0b02f190b410474310c0c2d4c3b1583323470cc4f0701a5abb280ef3db55c1185e668e3e9043dcf6d0b3f49)
(k 9 14 0x5e8a373b8721245d14c40baa8e4fc0e41d2c03170e42e13b24f89e1ca441c07211147213434b03d135f01d223d310912c4b9c8941cdc0304d2c130244218a18180886328483201108328606162e8239804d915c220d790848682960fd55d600a486608c66ab93b2118cc2a8664e5f9e1784e669282168e0aa1a339944c771544e455f010901301809080901806322686960ce65131ca18860904cbe06423680d410355c724609550b2b07eaa3917c3eb0cb9283a9255ccc4d0949286060aebe06022e2a8aa1841cdc97772f928e44930a28483f13a81412bafaa91408433272ae782327492f471c827231140ca297998a6105152442062e163e0181c8a0045c4a394d0fd5455128e4962a8e4fde417228e4ac130240c2f1c838dc0701832c212c1d2514010041c01024648a2614c92ca1b914640206861dcca3fcf211033a210699e08a041ac23217cef9e7eaa82095dc104aec2aa269545c03255f01c5706849430319451f3b))
(br 97
(br 152
(k 8 12 0x128140c0304a63034300607632112c020f0ac0c1504104062c005062c9403005345d5c2b0862ac62580c140325806091b8a8158b81a18174b0a9082b4b0ad46078a92c0c15047912d04019589e034b05576504b050713c1725828940c2502ba81519402960e0840a434b0120a21218a81a083e050a8012b0700a15070540207763c80e2581828662a42721290c1712856029a0063c330dc0d2c155c02ba89e060a92c020080f9150283e8606823a9c84b07086054b0357a345096db55a18843e8862141031702282168a80620c5a18010796806077d4d1082d7132856ef56c6018ab2b1110c8221813912c6893db4ca1e0ac21a08cc42da1e0600d2c1e0b8caab2b0157053f)
(k 9 17 0x83160571650cac60686702aa4082af9d41705c72e20ac5e04371020a028bb8b28aecd0942117007020a820160555deac0398c123f01c0609654100c32a0c5a1867150f80106ce9f47381410fa814143451946514caefa12a04170102435057c3d0ba28281b9287d57056500a393d31c392111085462e8aebca2a87c0b81d58751b466062e038731701c441e01036307c03108a928ca77196ac16a405c044a9a0681577015505c1a751f44565ab05570220cdf45606151703e2d3ea68858c7706377ab815506d0f01bb80f77ab053fa70c601928068100c3415c46203371416315c01a195c548b0422b80d0e2c55049401ed87a560e7022a018c80e168ca98faaee20aca1280604869cc14250044a9a318024aaaae2a902010050c0441e0607ed4480711018090902aac600716865525066191313a32060a9cc344b07804260d02b07c58c81f282a0bb872051b60a2b65056110037d2a9587b186d4b0683c070681941032b05773fcf05f1f43094720fdf4723e9a20464020d0055d540c8328215310b80d0fc81a432a8a86e92ab882550d0be04647d140d09d03410f0da2e2043c025a8a083033a01a0464570c806e6023685e413f1047d25090d5f050dc9a0544c09250070209608283cb3a68faa70cd9c155c24e0c540a0f8171ce515d41298d040bc4cc63912c53191fa086312a08e4562d0c0041e7ec60f928e5340d18e040d054055c72068ae02393f5500d019543db4250bcda1a104344a120052c030d3f5f154a66f81ea56d0da1a255f417705cf61))
(br 87
(k 9 15 0xce57c50392be28a83a09c78411d238adb45523ab808b8da032b82a030aa1a565e018ee3b85fbc72a093456308fcfab8087823aa868953e390ac0309ea8561f9f04ce4041ca281a310b908450d550c28a2b27150c28a1f0f090540f771c8e229b29147d228e585d417224e21e1845c1e12063b9c42e09ce58400d4c72e39e260a0e424031705c57631287831090b832530f4106171631c833c0c78eaae2e01d02ce0b98d5c3c30a2848a81a1e88c2a451548aa2770900c57048a8ba387e07584464b8843aa603834fde423299dc713f0c63ac282fe0681d017f0456101114345525090943ab0a2878f83a3908c2353750124a1854c3c1c1705c240c0f3887e61175705731c44e250384afe2a875822b8e609e2c08741f88dcd1c545c055149c0aa291c5c7f25090122e1545482c22f2044afe1558481631f0f0c28a0195c30a2ba8b80600c8c26120b8fa33bab0ab92875610c8ae463f0f053302e0bc5402250908c15140109c091d1527c140519c5484e40507e3e918299817078287e0b8c8890ca7cac4ece023aae0cc01571705c4a0109002561e208e4392b9181ea6079f828187e00a28022707c563f0f63114942b91827655309c2b0f3f050749)
(k 8 13 0x124bc1713154727e0b8120e1384e55170b05765631f48a57288b87ec81250d5c269624894220e488224b13cf8c66e07442ca0e90cae9239018131f90c08b858c24904e170204a04430305c2c643d0424b286ec2338169e1780c9424a050c4282239c902092042d54640b8dc94aa1d45cab060b9cc984e21841811c824852c253b9945c4c318e52c0b02c842085a48e20303ee04a22e7e2a1259439610128a511c85102e15ef41a0a488e091cc38581e01e826e4a06320b82eea25130924e0922a17270b0546e2b86e162eca3e8189617393f05)))))))
(br 80
(br 132
(br 99
(k 9 15 0x3c8f57615822774a02ce606399a8f50f3a025e42d870f209a75d9e878032b0761e297912c1e871f210447a2100c2151cc8160c8f41607344180c84110cc86059c032066e33730ac2a40824660a7a6b52148522d1d03c1629210061e0a0487a0aaa07824962912c14d4fc2100b3faa02cc806148060b339a0e934110a61c028acc80f359c0e9e9cc2a6aa601524058109a148e881519e82d39320f41606a403bc81605810166487341e8481e2903bc80bb70a536ec7902c0e3e0581e7c26428a0a40ef20aca3053da70a40a3c8390aabd9023cce896872111c2d7901417021e1e80a19c1a64840546442cf022389a058135a9016421d0921e0a0140f792140aa81d0f12c1e0a6a7e0e8144299074f299cd00a0e150582a3ace0a9aa9876148f814790a47c7f3887c17341dbc87617078f81e0a8a038213d0782aabdc48160489694048a82c0b1d9d12c1642048ec5a408277c0bcd0f07a2105c17039a07c859c39a686e2a6b5204c843a00ef242aa268123a6a7e1482c0f1323a520b0ac3f52058cc26439a0cc3c1f0b451cc1329557b93)
(k 9 17 0x1fc14cdc941c550b0f6aa520f629cd2ac78a62900e04dc330388cb48f00e1aaa7e0a0988a4a1342225069581a3e3f04a560841c7ded54350d41eda8f0c77c35108357c3d1099c431e81906b08a47bca1990e741e86d19ad48d519338290d0357c2e6aa65da647a212ed240c77eec070990a294e038348555ec0ca9803e52103d2403c1b9e5a8d90aa8970c8a85c33018787a9d5191e29bb0d353f050903a0dc12a6ce2e132a61b4641e927e670507c6e0680a42be0945001cea18fe1f1d1705f1f0304a28035f1b8a35d819f829aa582206bc81a3e068a82a111e479110690bd88a0481204bda28a898aa00d7cac4fa6914aa291f0fc5a2a2e0183e5a158f4dc6707d141f3daa849283106b34dc0f4096815df091261abe00c1286034ac3e528a9b8129340a6d482a934243455268b9f80343052220d019b9354cd42912c6ada1283625030da621a6e0780c0f812d063be108357c242f90a041b85c1b5f2117c342d1bc0e68421b8b6059c40824f40684a0534d6a4e71082e10afe685629670521a10cac0cd54cc50d92413810f4a30685a3781a92654c1b8684c8734204dc2d1284dd885140d824f40713c348555ec2100c3c0786c84bb13c8435540d4c83d5d868485f6b28d761a0f03353f053b))
(br 128
(k 9 12 0x2c3daa948230b0465a5f030501b053705ca4029b81b055f4106a521b3f4b0c4293f0a4b544ab1ec20c19a8ab7120c3424d581829b8da0de0cd403006298b830574e49ab173f0020d154873ca7109f88a170dc61030541154262a84c8437410a45c14868196d13057b5f154ab10554c24915426f68a2a803212aa0813018cc84545cab264c3520e20f551902171191305c23010781a0826f60a5a760fc1f4880878376109828329302c0b02d46acfc150080501032d4918a376b05486961687c3c170785409bea087e131f64dac2ccc01548551f1906ac2519302b160053433be8e958a97d338842c0f8ac74d4fca45f126ac19d59622d61a90c24943124841f16892fa354d00554fc0510c07aa84c0f0305ed00a32330711905138904c1f03088863287c14642181a480a09d85205088561f9308429086ca1f01113b0aa821d8d14143011fc278450c5c2c871acf4430105137b63)
(k 9 15 0xc8fc523083e053f00f87ab808260a03d5c410055d84050b83cfdccb40f0581400fb583053f2bb58130782969981905532098705a1d1f0ac611f19015729630240fb1814fc18ceb053f6b33026fe0fa9c25af0901bb23f0f2d08431c181c5ace1a8141363eb0008f83f266bb24381222261fe94094502414c69ca54429058460c41cdc072d41004160094ab81b868370d61053f0255f2b0347c128ac0a2601c44070d61410522f8b48c341917c5a46020092ab830af81c14fc2404dfc525a1683e05070260b4e12048260723fac14fd446c4f1686a0ff8afaac1a8357d84ab2acb4609586a0d150fafe78011b43c126a0a8b8110a9a81c02c60d83c26024640f333506e09190d053f0241f2d0fc5bd601c24025cc5201351f04a452d08a322d09150040db69f946070905a75107a0f0d9085a0900e091b21130420e223586e0a028dc2422424f446071b0d410430491854640f9e4cc25052f209191535013060260c091923064a43429094c60c9344b825614bc98216c48a84a18c94ac0913d8c5ac20c8a3a74d291f01573b06e0e03834a412af8621304c95fc93188947c0a4c4340a8c8f4420957c5b0e260a120082452050a50f260490e21290289b1946a72098c0a51a9c6341113542782d380812079698c0a42318f4221b00a32111280741028d84898f23d0127b3a0240425029ed1852129e8064c169b42d0384a28120a4236a643637168460709410d0122a1e674521a0c832a7991e4291fa301573b7b)))
(k 8 14 0x4a124b07dae5307b26f6c63d86a120684552353d8f8150fdb86cb70946c841089894f40a849aaa45b86c253d07c121bbb02c8515ee4c0383cb4470a86b3d0d8942256121a86c0d08842089b8d8382c1b4383491068882a6a123e06cb43e1186e7a150f848090f8390bdaaad80a0dd6cc602434060a0558c3d078fe120bae6a02a966e050961b05d73906a210503c0ac63f814e4318e444460d0f46a0f064bb4d0d05091fc07058f89e071e8666a6081a0b038f80e6e420a36aa7e04d8c050158cb4d2208dc5a0144cd2c6f6198d31e37148d41b149381b130a4361491636c254885a4e52c0e4d4ac4b1543cfe661e856221589c2b3f8e9a9480b1f0af440f2d69633f81))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch288 : ClosedState 0 238 (0x10000040085000000000000000000000000000, 0x104b3118410010010410400000000000000) :=
(br 96
(k 6 11 0x78ec289898c4a0edb4e584391b21520928791c0980b47531c87247419b11c0392a9b4bf88e0266c367256ca09c6cc60d97853697f02201633b5f)
(br 152
(k 8 13 0xe4ec47318a66a3f82a5d9d8f9cb58160e45400894b4ac2d1ca38486a9300436460398bf8627f168032d350fe2dbb393b4503c411c8488a08545156163056038e4562d440bce4540e8a83a09194985815054e64c1c9dac1381c27237f09c034988d443c45288e40e09544820626ab849680f84e46fe0e288a241270b0399311c78a2410055c72321236ba1ca140ebf83c9c410ac458b4650574690d7b26915390900b591c95e4c15115641539696365094630b33811879382c23075d02c07818ba0e623b4101e07251a8620c4ad34048c8c62d754405a08166aa60f9fc67118a60e123f815070186a0c802062715af6b3b399b)
(br 160
(k 8 13 0x1a41d86d38793d0d90809b700ac81b0d05b5da70105d01128384c8544a60c93b5f53391a41f138d82d450ac8aca04c590d2d04c2b511c8dae848ca2cae8780114ce57cefc465288330dc58661b272d866038d81e0b12adabae87a06bc87602094027a120ac2476360c855940b3f8093302d6c0702c1a07091b5d055977c1d96c042d1d96c240b0396c6d44ae8b3a16c04c6470cc7f3b390762d01056d63b168485a7f390ec0387a51012b7f0ac2a12b68a3f8c6453b036fe649d9caf818c1d6dfc25228e425940562d444e1cc28f2391447236164a2b61b017f009a8992724e662295c45328f4c27209804e6c1512d056a2109c8d8485728964b47904998f2012c95c01515b0f5d75)
(k 9 16 0x24a204eba450909cca0480300ec9855c150680d75443cb451116ba45091b14482049c8511c8488e1ec3361fd144e00835450a13827017f0fe2b5d1fd14246c1387574471583c9473364600256417f04eba651041520aca28480189cac1cb0a38480b6f19505fe6c0f49d040e3fa6c5d270b0822b5d0023d0c958323d4145091b1318c3927048272531811635918c158544c2b2509451cb2b4804bf86d031c824b514399b15e416309a219b390b5144501ce49d7cec413084a35af18c4a31a0b2866329866c271b0acfe00cc43d6c1948c32b6aeba0ec126202436561abc905fc091224e45849980e3f8ac2c3f8af0c246c0f3fadae8120c43c12b6850b682208ebfb2a280b54d1d5e419b06c760e9a93602c6c9c7682be348561b1313627471288e251b5309cc69b09c6d059420824a21d13858a22bb0878a2410e918093309c7f22c25466c2b84806c72b81d447f20938d89ae811d44b43c0d9784825091fc7f091b230242884968277f1fc3d00834ac246c4c650fe0f652704b4836868186c13093b45d79d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch292 : ClosedState 0 238 (0x10000040084001000000000000000000000000, 0x104b3119410010010410400000000000000) :=
(br 97
(k 9 15 0x12988727f094c5841c80a3600c143db418c0a06088820272c2567e2085a208540c942d854318b250661e16a2b020181c3d04aec600d04168385b41032b878282a0880a06218060a2b0272e24596c064b44c0e0e2339a060a0220f160481c710d81829c95b28ab03ce22b05cd16c0a40825548100c3c12c2650840f219962c2b07824140380c030f8b5b010244a6200a046208848018100655190f631c40f8b250340d008192212008121a748ac0c3c13019560417ad04d70045e260346c0ca0818284a6216c4c4a0041a65d705095304a65412682f003164a82b603c230919024a518441192f230d00aaab8022f0072b84406fa02c601a82060a06805543186d0305410ae02aa1e7eee1046c1b258962b9046d0c1fbb90808068d9f8278086abaa8823290604810fc82ca2200cafb602c60480c09db0c633650042a07164788c86030bc254c0d83315038b2aa081b00800a08ac5a1934090daaab9280486b0902e238bb800c24344b163b40cc6e2ca1dc046d031dc6c3881b28308186832034640c6c4a12a60d8360d1f49424caae00cca1a328b57d034b2cc7732be8021786aa8d9f812c1a7ec277010344a30a59c4251b4041a3f77030ee1a07d849424048127703068c80e0d01a580e031dc840301069f8d81b38898e2048d92c0c389b40c121b0206c860dab86d818681a36121299c580663716541055f)
(br 85
(k 9 15 0x723f098471c9f8810b1e89b785e3f0985e1c9fcf83d044b128f4ae130502509070055c0706a980e43ab84a266604e011d6101c250683d5e4c57038348c41029c46f51135d0b22602a989a03ccd543aae1093545dc973f2d004311194c24138748c31250024613a98fce41c090c47e550c47f8619492735312e12623f41471161d53390b0347a3b8082720d34771d012e80272560590c4e82209982093868198779cda0eb2a38e27216de2736008314711c2b238223a26820e23a0a0ea3a9b28121340e5602034261230d4482025e288aef22984ceb3141470a25301068ca06848982bb8560f03405809180b01134103413015701403834bde42b0acbc040d014bc6f1347515d5b0a2411742c2604d448222138f4631101435e6441889c2c209e8891e5d0c56c351c18a084eba208628e1354c1434268c61c2216c9a461a26120684408cb9842a869188e628202a8c08e20260ae30e0492f0eae8a72e0e4e72524887911248151c250918c260581335dc6d0f456260452d8c0f2565035220297d1c25028489a3c87c9c0f74c3416057407d34650f039280d47097250712e4a9a3c8c277730d0905531948e553f69)
(br 91
(k 9 15 0x5b0d8231b3495d74696300436722a89c28a0d1c020088222bab60465728cba384e13a08333f2baaaf8c2d3154b60724ab8e5746cbc3115d540d3496d1c1b0ae62b64a0d29a2baa92bb80bc8c946d7c062aa36823b85ec203402aa36ae395d091dc0185605c4774b9282aab905b4db389451cbab60382d144ae5f2e8e013a65e018e2167211e44e2aeba0246401230254c0242c0903d95125cfddc0b28a4ca603954fc1c45e1607510254c11cce1ca6015715c0b01a99ca0201c0a091af8d8ee23816ee5f5301b0d553f690515c7e25184e277051c46d0255d857400b0398a0aec8832232980cd8a63f690f015710d8c8360123054c4721587eee0fcad242726a88e497174118094c157c6c1c2f85f270d82a98fda41d14c150e2a82a87058110eba72082555d81056fa4d91a39880a5d18212464bc551c9c0644e5eba08d051c10ae9c8190bc39718725c511c905c67e3c33438472f388c91828d858be2ac08aa47af8d84f8ac463682ba3885140b8bb81204a04371ebe0a389dc231c52e5e31410ad3e2d91a98622b3f470d29)
(br 79
(br 117
(k 8 13 0x889c2c1a690981a06b8862693d0623a0ccbc9c457c09be80a158260c051080a1a179aee2d81402057367d3102868e20918938122d89cc4210bc9c690581d35d0ad2e5f04e0c8f556042eaa96c348c409996c11204cd7c2b2fae97822278151e908c8422216488ac463d0d3102f212d8d85e5b111341031cd04df482b63887108b3e983d08e984882b72e01a0a034142f35dc2722c3a050349e3c0d02cf44111095f5304c23088221b0b0444e5c2f04436160889ae9c88f3b9881b0517af81106cd8220d772b3f)
(k 9 16 0x1449c02a22ba4e531fb48515d104a2ee035452e4eb60a31e862a8e4cc272a8e45b2055624e20d23122660696c4e47b21241aae2f8ce495d51154fc97396f10c6621873c3c499cfa0c2a96e24272d8691a08d8860640c84aa164a639419e80474c6270844e531fb48ca97005dc5120cd89d6c2990872aa272d87213348c45e862ad0c0d2b8e5544e3b88336b646365600c2a0995494510d2d0db5557208136700c26faa2b62ab4846089884c3d0f42a2613a0a983d08899c8128356c8ca6458fa675b13519b0d24e138aa18c58624e820944e2673364d89c47e18562d45740d2a874d204c843a1095504a60ac85466c532b83129e696a97eb41026fa15894279aa2b6ee04c2722c4e621389a08138b51116a213011192741539b094a6d2be120a87a15130862baa918ee559020d0355d5574bc576997db46c22db5948b1088609275f05e4eba09cac2aa6d22085557208267d51971f40106aa905dc01989045a918041aae5a846130304c1a5ea2bab6961449c0a939f846531f8ae4a5a0245e2341034037703423035d5121c331f4bb0e012357056388eb280b4177535b0439199ab8ae531f8a62d63cfd3c34298fcf43f0a22b07e8518f15f397a193e190a292872f1f99828bbb8856976d1262b4bb50ee978923c5d89712f230b1b204711240d81d35d00d2bcd7719ce2770257d4c773f6905))
(br 73
(k 9 16 0x2994453018a8c80d0714461be905dc056409b1eee144a6ef3602b66915cbe650a336652f808d836960119b01310d81d19d4c33cda8bb849483617ca4511b2106c9c51016a60441d44aeeeb6044a25b2901a04690024b775b0909628908ae515b772f8d898095b204a411a58a4310b1b001775b0340206858dab8fd54bc328c4131626cc4968604807310f4d136020792d956c650481e5a03a2202084c60412520a48f00c642e2c14832110b31551b00203311dd2c29058d8221b01c061e09a5b2ada080f491944b015b1540214a1a01552da58134300554015b0b1b570424d03fc0c031184c24098683cb418808624d8104c24a410806134d01019134305e1203210b04ca429178033889a18064296360041b0094988088a44c6c0f038080213034b5b515d15c030020650c0cfc3e6c772e8067ed21dc515d910a3263f14428bba589808224128c094b180600d45742b8e81c06ca11e02877709102ee5d1dd4c7ed2408137701026023b86849481796c7177190b17c4606006cb82118a4060226034074a36b0819cd00d05dc0346424048c92c0d954c1301806033b216338980c25dc2f08c0c38b389aea8803a5006920106ae8069725b2ab8d8e22708c230309b280d83c640c268201e1b0303a920ecaa6008020187cfab8ca7e5a0a04e2988b284806008842c130242c06a20488621028580d946c09a58262f0852d44a413802363880197328d828a6010146ca44c1b032d39)
(k 9 16 0x1b46c53294a40ca9841978f1b095f00b6d1b651c4a203c129269c0b48438a3025e4e52ba1f87e514b17c1304ca40b19cbe2636a212ee0484a1b6d0fddc1cc0874032044c03532b8e65dc4b45d3ba4425012a2ba7a155dc3101262ae515d0f072161958c72962f8a2395d290ca4a5d0f03c7e12988362912424248487aee1b783915c7209c2c9b01515d0918c72960fd8c0902c26a2ba392903365288caaec6329287ec801c0cc4279f1b17c03a7c6cbc7204c04270da442c0da6cc41d3e01ff48b2989eae8482fcf978ca8163194e52c3105e368104af81d610044c0b038f4c574a40580c24848d19b0687594060eba2500c1220406ee65630314303250340932ab8c621804c4120600cc42d746425530f4110262104a2ba00c945728ae96826d9504aeba10c0c94c465105dc9334aeb187822010ba623197546045d3929028bbc09788177105958c72960af2e6513027611842203a8d289af82f09852494d98a095c273919c923917d3626a2ba122a2586c298790239712d00e1d0a83c265a00e0b5325cfcf4530f6d6500c13c78d83f3d0db294a0d00d5329349392e2881a07278f1b095f144531025e01b1a88061b3f7d2a8c6409686c4b1680c367e82ee0484f020483d940e85584048683a09078184e090b190b61b3d025022a26820341ec265570120113b0994e40bc1c6c2f29318272f09515d058b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch299 : ClosedState 0 238 (0x10000040084000000000000000000000000000, 0x104b3119411010010410400000000000000) :=
(br 92
(br 144
(k 9 15 0xa41211852093102615743b06677320101c24943524402321ac026a764389b184a1d908623b110360911c121b312106c120d824c4442c230ee640a8f4c476054b58e46121905f230b038d8362d9845b2316cc51ca43404abe76299907f5b31858b6528e0f50c0e2e8580d47291b21c322120c4e7a0f4941b1201d078262122682034221dbb8486c3b3500f0095bf89c3687c280e3606ac58e1d0384ae80f0703e6404416b656039d80801088582239be8384b181516c34241b025ccb604bb8857f0741a13ae318c706318086cc709c10b07f04ad8687a39f8125b1298c460ad8cfc09009d80e1185b473129041a38a81cfc472157c0e12e3918480208d7c24ec3414a38823b1bc772b0a8fa129ee483dc1415f2df1c3d1d0825b2712838489bd847074563e520f85816461382c0a8ac1c24977f3f02ac6038d62a12048a51c251e884319488958098706c85fc4c1f9ac240981c02d63f2b0441b0107e7d11224024e420de3889d05ecf4411107a8215211304e22330a85215bb01f29bb01355f3b39)
(br 152
(k 9 14 0x3a01968a241091f482279f482167e03a525a1d80c36018a43a0214a39f9a81e0ac820e124a09c3a52018120087a080f8b55a88c82bcac040c15071acab7732a09d85604e56024589c250447159f48216158762b010af559580b588e27959f4821e06004ec158091ca4d4fd8c078c80e328242c059881803310f8508c2a188082a1f0708c07310b270240f09c2c642b4589cc50422c244d29308c90a46238520842c0cac1495bb98a881b13874a401156c647306143a1e061380f4715d580118c3c4f9201909043113827470f3d4f004d631138d67a3a16022125d93cc606078120663012b22c4e820e7eba1382b273f03f5114c741dfc3fa8853273f85d271f1d0b4c6088d8463e532b2916415948559c4620854fe0e94cac1c2404b6812d60f82a0135004424d138380e45aac424d01032b3b39)
(br 80
(k 8 14 0x250210095898ed8c07ae97c3b04c76098ec058d0c1db19088e630d80e00b18948316a3848c647118062502c830347310f0160d2302c6a62049062d038089bfada08091b1d80b20ada383f94ad9aa983500d74120082401030a47d0387d8b19585216226520b16b583c360160d830e8481100959480b5d00c16821eb68e008244d35024560f633b3f0124a0ac2409250fe0f26425051c3f3faead83f3b05829470ac24048ed045d59958089b1bd83b3f2d82dc197e642420c84240684c84b414c07540489ccada382b3f02d80d584f29992b136303c2b0900c12764a1d8763f05652c6864d002fe0058cfe52b66a0487f5b231fdb21519c4a072b130a4c4048c609290070f635b2b3f5d51)
(k 9 15 0x13a157c6a2f8fd1c0f1d876be1384928470ac12be262c8bef676239fb187621392081329ac88e630046a7682318e48e1daf90a2c1daf8128e049287ec617c1ce49c131c94c7e3bca159acfe4732856be6105a092fa388e2b395307b29958be82121ecac5f41070735e4283a272b5f0b0569a1d29130225f149ac1ec607c29fc1d0480d410b074a41e8e7e00c124a1f9944d5f63194432689d7ce4ef54250763f6308c5f3b250300453290fc2939298a815809161c938a8487e5f054e4ec539226072c6760e949a81aaf9d8093f8b07e1580276be264e833202c06122904e8b0907b080483d1c9c3a460e82b167e144650384c58fe32894651281edc249c7b1d135d0b605256be36a613832290dd981a1b671856e3d0dbe9f8faf617c9cb6820044e26009d80e033f0ec0e0b1944dec489941c16030ec1613890ec273d014163076c60cc9c24b604821139daf96d046517c25ec941b1080f7f0f938e20395ad83a6b02a07098b16cacfc03848b6561f7b5d18c6305ac75e319fc5863af1f93800944ad8c1daf928be3f4704a06128fca2008a54c4e66ccd504e64de0241e7e2f9d9084a04898528e3b11cfc9d047b2889c3a2884e82c23d8748c210ca0709270ac078b510124ef62642944098b138d60f1d3f5dd79d))))
(br 84
(br 128
(br 98
(k 8 12 0x2c13848a82a3c854cc178c42d240b124549c094d6b0158b268131527092d1fc5624a5821979a84c720489f64492b0b1b184248a9064f2b313644499cbc54035e4bdfc9c3aec8eb260691a6948459785e32060c98c9e0bc640d2419d2417a391832121611a9c4f0488d9c4c5381788d3c7296ce0ca495818d8b20649e2ace13d9c346a8ac65261c919241924ac8272f278196b39670b2905)
(br 122
(k 8 15 0x5502c146205b4949162b052aa3e488beee0684c6c0fbb86cc4078a83616178688c5f0e9882a0d858b21ad3ce0660c59694901a3119650509104b70892449471511c11a3a080947150cc7c2c4902a232fa3e48827911c54bc0cc16fa5e31055a47ca40a5e5a4048a4644616348bc2f979826509b70a446e2119a524542df0424ca260a0a82c622a87144a38a918161f0cc9d155510cf2490582b4879380a0e804a4290e23a0aea11042270b1c48707405dc0e8c9c4328eb59e82898662ee1c225210858261e8582b4b18560a8342655a3826697f01a1519085a47d542f9182f5f048a83cfe054163213c55a47c9c118653d3889958ea691f1d0540d0587464238a82c8c2c8842c2ad22f8ca567f13054b)
(br 114
(k 8 11 0x1908a42308c712297c640c150a1a4441d6b1a4146b0ad340b8b02656058fa28190b051b09092230cc922489211b160b48a8485bc999c92d224cb2211c59da436260a0d64c461159c6a3e33802338a9a844bc0462c09470ce6a491f1569292709242054cc9c1e999cc740a02c26420be322303051b084150547c9c004d47c74a402c7c842305f0a0a6ecbe3e2a4e1199c260b0be32210305694b)
(k 9 16 0x85311185b8aaa8118aaa8d43c7101828c9685e233312c4e2309cbc62527399cca01e8e331502c523e10829384e3519d540a9603cac2793976675515856900f214540a325a1199871089398ca40284829028c8f8d852050463e10828482a148f8420a4e2799c42058561f15bb63690178c81828192315948132b14a2f488c8f8694d11236061a43c365a0a12025a452364a41e0d924d229050b40f330ccd24909148ac580f7902bf8230b09e16056901b2fdf0bd7c62523e4e17c560a018122a0b4902c930f3302a91438e80a32520270915158582715290f44e0a0487c3c81958420a1ed2c609c5410955ac36198a858352d0f8507ca2843108589e1e1acd216089a4a40842da43d8c2b04c0d2904da4852c6924896348588e53b22583c690bc44a5e40f058e249291f2719411878182c1a290190b313043c399347bce670d690b4521242c14c186b4938168c8d60f690304e521383c0f599eb48587a1eb489b18061e88c2ce4d3c341eb18583e06d2960ab2188c1030f0681ae605835649218834a411cbc2c358583ccc7f0283cb4238a88c3111e48448a88f04477108c34bc1182a2318e99797c2318a28f9493815491983a1f290cc430e9543c16818285630a387ca46409c2ccc4d8c1d1980692026fe67a609e8e0a8347d541f1d294b02f0321064178c91aa8160ac6446315529019230b06446060a02c260a1781a46524e069fc33cf88c7c0bc2c1785828c8190b0691c48231f310900c26044ac1f2f27826235f5502c2603054b1b41))))
(br 144
(br 122
(k 9 13 0x188282169290ac620511c3c2b02a5e0d8383652623eb6036fe0e11d7c10b48e8c4a41f4c8468e4788c6c620a0951c10998fe3af207de41c3c9c004fc1c23899a4a4074f5a4260a00501073f08ee60702b487b1811a39e436663747c5487008e8014f14856461a2f86c4c3d108620f08c7ada8e098461a36d208de4020c47c6c1d2c0106474011e8322a230d04b154706c7a0a260541a463d6380a42d2064bc330143e1b061d10c029ed382242d3ce0541f1d1902a7e1485464c7230d0342204e461b3a068471c0f088340d0f4767485a5e41e88d7c1189e3819829e80a860ac0b3a46d24a0fde42b029a20d9280a4e267a0d8d90d898fcf6743991be8017544cd215814fcf4648988df69c13814467a74a9df71c15814fc2b028544c8321b49080d231a2273d13410709)
(br 138
(k 8 11 0xea5802308fcd58c850901ec607c29690a3c90a8e96096ce258709330348706a3202c61dc2419048f8190120c351d2ca4034020a19802461608c342b1180948f82333066166a03e46324f010a437a7b9d2685230d4b2144a09804051587d0a1b0604cac46be069cc02429196848d816050784b07998a60c4c8fe4b010ee1e8e258d9f86a0d0c46a1b3e808947cbc0501a8e1e0083d8c068042c1b051f0da1e368c47c231880d6d0f470d4ad2d3c438041406cc81a8e010f2d5b)
(k 9 14 0x38481a214122a0d192d012322312c1e6a662f8c461630c4311f15a58be2d092903c621f1382518a14250f27470340d10f890e0d6100a0e2741494f44b0f4856f07938884b483e0a52c3d054d58cac7f16d2c2d06b26b601d8c4ed21e0f83e1e0a40ec64b2b91790b463139486213c5a6a772b5b010fe03c2938350b00256523e4285e31158fa58d866429685a1d2902309e1bf811978689625132b01c48b08bc347c6c159284ac733c383e770d8f434128f90b4848120396812660c45602118c45a12522149c7f01a5e561211816323e08dfc118692223071f4b1b09614856963e360f4543d1cc1e22fe06cbc06856eddcac378870c03908361a11bb1f0969e94502627049681213438c60911332648e0c84d8c1f0351d2c1e8341d11c1074c424a411af823290c41c31088342c7c5f0acbe03988fa5846038461b120387cc4246c0d15807c10f0441a62438360f02c0a29239886ce8452f0980e470d9890ada08fe07b188e122141f32470225e1d09330ac7f01cac3c1dcad2c1f320453b95b1c181e0b2f1b53c3b844ac2b0f0701031770b02863831b56a9e02c9c0d31015dcbc3d1d6c0509d0a1e0f41a0a0e88c1a051ddb4138e90a1af21e8e046ec0da70340a420f30e058f41e22de3c8860e43ba308561383842f27b3a068447fe73242a050700dbb9d0447a238143c85e75c0880e9656089a2420d1f03c1a0aee12d207cd6164b0ee420a07c2c1f05259893e231b407457f1fcda0348cbd2e143080d11d70020dd7457f294d95a88a225e3e58b5cb11263d0dd7078b091b3f)))
(br 152
(br 103
(k 7 12 0xd69f1e88c4f12839270e8391f938742764358942472032b070723a1c83821a8988187e0ad5d0c0380d4403039c90815918181d146c0843a567e118425672d29609c069e3502f1b450249c51210247764288324b576b07a7e512b8db7858d64b1ac24510f5126905e4e0e12498b708cbc9da52ce45469086231505a3869592bb28072d118fc3f69030f)
(br 98
(k 9 15 0x47018240104e022509134421e5a0159c4f213c85602886440461188fc5a1252042625223f0c241f83828570582a3811e182307052f1fbf801290188c4b38988eeb1044210281a597958d82d150786b06cbc2c1e4e1a9e5fc1486d0c3101c168392c0c4a498527e03864203c0e293f4d2b0670b6f00e62058c8d4033f2b052c6470080b010910c072103158b1aab2198559c4f20c02b2358a471258db38582f0c9622f3f6b05e563606004a400c044e7e7f1b070527c8052301427948882927028ab388403f2b4d290a414055c02a393c47630480a418bc2411cbc148c6c090320a3652160969e318629756258d81b0b13c02008da590934ac158583c2d158b0bc4b3f022a597958d8281d98356f07e0e2f12c0cac04c588e4e2a1485e6609ca42f1f8d838366b030509c29198285e150283896358281829270a4660a070140f0d640914a4c0600e2b167f01f5cbcd5019f9081589cfc5e5212cfc5e138a8382b4b03bb39)
(br 101
(k 9 15 0xd9a2027e188fd040900cace43d9a43c0a44202030040601b59c9f9582b391f857470fc6c72521f8212b39691fab01b031482a1101848f8724f6487c5e1113c2c278588c231b030544f07088c6310bc6c5d9cb481a180e111a5dc150581c223e0e402361cb4819095a281e0483d1c39178ca4731078f939263101c160390c020390c02fa067e08c0c10cd40cfda4044fc04d900844241a9f8bce4a40b0fc460e04f21d9b5404644f009fab9a5ec3f118f6699109cf6021ccd40e72fe0489e399a818067e0d4fc121a84e0107392901c13daa7d01572442c64390082cc9573f34bd8f8e8661c8e84f910091cca32804755c2b8fc33063291ccc31a3a78ca3a161061e0f221b1832d51e9e3181f6a3a392b3f030e43a8048c8a65571f8d8160d8383a0e858c8ca1972564ae460088432958842cb5002652b4f573f7b11c060d856068a03c212b033f11c36f6396905)
(k 9 15 0x109348a7f1487e11ab8284d573d8fc8a38914212f2902c3f0705312ac8a108ae45430b0d4d226ab914870b292b03e5e2b268b12f095a407179a4a53f7f0bc0b910fa0e233f1f45069458f07a16326bb643d413f8b0625a18b48361885e36161883a08c201d870f612f1163a4731570ca36720a81c59086332f0e858c85e39039186261697b24c326909b820e8562cc426b486903191b1a4691925450471d0b03842d234807692f0f0cb16367e0a121ec2f3f0b0470d42f0739291f0044185a08d2f6118d40e72fe3a0f60107d1cbc2c48854040a97a3c7c0b47291141511bd9a423978a42c0e0a623481f9122bce0e5e13e660a691069f191f87e693d0b05f1e029f8380a593d8e42f0b3485e208ce6939b707158b08cd21d0051146c1e3c0b038e97bf8724187411bd97858153902b4a38485a2380e0b0512b480b194106a05473f1e4ca039fd16121187402b484a3bd879388e00c1501412b8e80715104ae3a12148061585602523a088547b831ec06364055c742420818418b0eab878c802b5808ac1d0384805150140407894541c270789e0216b20a41e9a078290e0f1d5793006561089c790182878030b1481414bc81605032b00c4a270742715bb09450a4470b09c8a12138797689278e9a29d2cb2415eda40ab583d0ab58e8060583e52020091c07036b2b08a020f8d25614be8883a3ec5b582a4727091a4d6270e83a691f1ec1d6b2b0f02c608195816031d00e69092708e16570068ed209e168e13d5c83c1036b0f053f63))))
(br 80
(br 98
(k 8 14 0x3c9c42d0d9784d13178148526a8a5ef2fe1782f450904c030990a580919c0c842c06c2c6713022020e420055c26074d292b0f41ed90a4ac2d004a4562c0a98ca41e0d96a4f0d4bd2c3c854bc7e1e8e0e25262016070f3f630c4033f04cbc4e9a80b9d1a8080fe6c4044f033f09e11010d89e068ace0895607a781bc83f17bc8420601074b2b0010d958980123078460f790a5b1010d9597bfad8470c62f475b1485e179085ece36160ad7c463586cbc5b558365e7e0604b2b035b264122f80948d6128e2ce212b01a5efe362600406b60c404a47f1b0705)
(k 9 17 0x109fc3f2b88af652228fc2f8581c0581e75a5ec142b1f934231784cd24104c08896c41a5e692b032613484d073fa50d233223e8a0e81c1a4ac6c5a488fa280f05e421ad27e0587e0e12899a42309a08211f8c12f0c474315f328c8584a260f84a1b131f83d980e691085eb50957c8a65c908c260c80e3e62833af60a121984c2d056020929176563f80e051495bc803958781811129580fa5488f84b4a288b0eb08be0726998fe0f2d0029a06426023a52ae0162c0f331ac110900b039581207058f908743c108782b486909293f03c2b08a1d1f0f0560e0a7e0843a821481c025632804144c1f916ec210a41e0b1d02ceb4bdb186521028743606c7c3307ca4755c00c03c31495908659f1a88409290a47c740682b2103690d829f8560887c2406884ac2110cd47c0c04d8c04121f2906271488f82233818ced256368a96258561d07c482b0e89884639d011880c5040a208158c3e2c3c87bf86901cd3221284c040740e96266903632b4509363188784e8d4549d118c5043d1c09a1d2c1483c332613632b0342d012cc0e264383e4dfd5c1302c1e056903a230982b2bd80f6d18831058b0a40a306d40b069786901877040d05978287a3816148064701ec43d8c03808290ea380f04c409cc89eb1010d4350f106bb9d01027cc1a0908180fb5654b2b3f5b))
(br 160
(br 114
(k 8 12 0x1900a36295d866290b870cc362900a660294800e4828d85be8661b00aa2520a2d66601544289787c9ca4050f8d8385133148050f8adf576361610a0482f2ebb49083a2d02c6c4b690741d2729350140a8484e0a2887407144549c33a882b5998a213544328a93848120a5a025340919c1c9c3c87c1c8433a8828d81b090752c4d164156705510c91589074a2ce0a9fc0a1f07272975)
(br 138
(k 8 13 0x3a9f43a8a83f0c1342898c5b660aeae60ca0b0e07874510575330ea9a3a8d47404ba8121a0a521580e294d116ca9d0c583dd0a674346702496518375051b07c833268789a050d16e049459c83dd057559132058a40a191b12c1e1982b288e38b286e761c2906c2c0b0f1e44b8308f061b0b9d350cc3a12828a41efa038962a1fc0bce0704a0a4b79911451cca0948305071b755b)
(br 98
(k 8 12 0x4ca71642c59538380836290040ab2024e65b4e1a198a44b1b06d6c8400ad8164b1496c6cd40503ce65a04c0a12662922cfe05958960a36016072b010bc5636b73a1996c138e69a5a26814a42b5b01052561580e2cd78ac581e2905090c30297bf8010701c162c050a56cac6dd44b058a41b14bc8070d8a5341e5604275336b09cb4522a01e120590e75833cb5998120110964a4070cc0e42c71b050b496053f80b9d12c0aea8e12d3c00b38583626008384b1519c4c0eea56b61fd094090701c128682b25130901c3cb4009089c3c81c8414a4011282c0bdfc041c274e81207a70d02c526a008940163858020e03b1c07a70d051bd7)
(k 9 16 0x32a58ca3a8d4058c120283cfe07b1a143089848750942b9969be5f07a1442babc896038781f0aca028942607c0aeac21280aea12899e849986a1583d8c354b06a1e0286a1ec6f203d8c1f4b653c41a0287c84131284e0f12829e84b49ba0382c0f059ace90a039582b830f750fe3a8fef842751e4d43c0701c4a7a75054166a57220384e4f0b07c4f16959a86adf1880a1e13cd4add404214e20e560628b3d073487b2ad80525bf84b23488f8c40504b860383415fc2f488f848967985012d202868b64b1944a12260485958d81a34db8d2002b6563484a2813839a41b3a7d1a4f20ad619856b6ca7a3480780a2ad83a526a0f80a1f09428d8525b0d8ca1b0b068366a02826662900a26048680927108141c6c2109c0401355b9d3eef8050f048133d33024a4024143403e9c14f400f3d2709052112d0a6ad20031645828486b0a37ae7e029a41f02b5c0902a1205611496c4c5b0b010d2964d07c4a0126804b49182edc9c2916ed2961484828681e090122a7900f797f2d01c02524e1481c1e0cc3d8c9616e8a612d1484828056501e0c1503bc80f61015b7559))))
(br 176
(br 56
(k 9 13 0xca1200cad144e168e8036306c24a20a14414057901ec6dac21387b050946c2405015e40f25512f0944e3f89d450a1140d41270040aa252094124b2b428075101c1a824e2580580e7cac24032b81d44146c03894360a194152c0483d1c0f0382c149dec8c510290a030f42482570d40525513312c56851fc0a2b0909c051380a0805095710c4e12b78ac3ff381cc72505511b001410055d8c120179c0ea25211d7c3a3880a7ac606d7c2b1d4b014966101c05253d0ac19051b097b1303c1204cf46a66049484b1d078151301c1e1e868284bd800e1a0afea20d90103504011e8283c5848123f8bd2e146cfc129387f006ca569603c5606656304afe12958210d304941425144b00e15130f4791e8843414244708e7a0a1e108343635853f22c1c4ac752c32825141e959e4758c23a781e848a8981e4a4e4c91c3611d7c470f271c4214891cf58c6109c1e1988494f4539e8f23d0d1b09057b69)
(k 9 16 0x24c46604948160d1b18c8627028ca128486fcc250298b48c64b4286304f980a25098d624cc851583c0f0e81a3c9ac4c88567f258c23e020c8614b1f0307c56cab60e2972209290123e1089101994862462e24899425093d0fef207819ab4885271e4012b0578665050910afe4280cad2c0100216320682303014b1f1b07c8196300ac61a9399802009383a125201e2c1318908ca22808c414210c43145051f00f121488c0e024e360186cca4880ccb8203c64471201e0609c742c640d8f91808070580c360da28f80eca62b6820262c0a1fc0ad666049480132896068a00cd4ad6c07d140330c8205078b0912e146cfc632583a4b29025008fa181f8c60c5f38918f828d807096461979910fe038f905843f0c9a8081e0507c5696060ac62710bd848a3e229f8d8e215a0b2adab84e1fcca445f091ac637165014c61b0273d6086c1c262c229942409488070530475952c09b1b8809b2a58d9584b0784f220284b084b1d0740e0a4503a0a1883ad80acae23495c04828a434650b0d2963f071b1f7b))
(k 9 15 0x9c3a96288065a12144c61d2b290097b144a42c1b28818284e8b12c120f85006820ac22141e0b2708a612d0141a6108bd8f2251b0901a1e3c8946c0529512f0ea0d9f1c89c0309c35450a12c09259581b0a8a3f9383975051b09a270d15dd4a48c108a8120a3f84a0a9acfe4e12b20080d6f6380b4e0292a8856053900a1aae014240127411b06c9663034021790a89487f1d014052b07a563a962f8823a2b01d653d05630540a15b280a108f49c1c1e829284bd898050f22c2407a82131625c29fc41538a2458486828d8421c8423a12512909c27258e826d90a84827470f0f4361d07a1a1b0908e161e838782bd9f81e0503cc64b05424c9057b014121589c270ea58de791584e2a120a8c6091d038c609c7057b04a4e0fc558c15038c609c7050f3d0144e07a4e2a25114993f2647af60a122cc28680f3f18c99097b01ec61284e390ab20fe2c5f0485423a78781203a7c2812293927c91169)))))))
(br 80
(br 128
(k 9 15 0xa4d2238d20a960b4128b0e226035f053b016828c8182c26004e20a014040c227669630462d0517d2c2a8d87085e5f190b3044c06360a120264255330260a5ac600d0c1306703e0c040d8c84635504c0607e0c0407834bc241784c1a3209835c406be55954425a0a7682148b41f148e921304dd0c7a70d65a46900c05690144c842309814821a34822032b0d25f551a4147c646c240283cb41107c041f192914a0f908587a44c3844a43d0507c121ed2c6319be1249964ce5a498020286ac9ca42be04c2212ab03211092f04c4d098b222022a964357c330044c1a0680466aa5b920d260af84958290d008023201804d5e4630245519010a4d47c2118c5209012425aaa31804048680452148246554d3d22b760085515704bc24c1188330aaa9081308f2806b2020156419550d5f0140182886ac108a83466aa5a82768a0021302b68bc10aa801154357c14a4ec08a288a1d410113b0ada5143a2608cac3e044bc2120a29daa9326f8d5192f1be0fea8caf8584116682b3be5a85f83074ac7633aa26098ec068c9782137504657c438c8eaa80d5f2280d21556905090011d050cc02123b0a43287c04ec440537c0fd5450b041210ac742400a09d8fe210b07afe09051301405cd1d2b204dda287a6a90aab4b1bd8092d00c228096824ec188ed7cc60ed14250c090244c3b3531a681a00c6c764794af98c2f0041abe05e5f190b018346c5f29090551)
(br 132
(br 122
(k 8 10 0xbe7617c7e0a12108123a1f82b18050903ac60d829fa482f829d825029dad8f2591323e426a96524078169e4d8f343b0ac0f07645e4059583d1d8c1f0fcec6c471581e111f0988e0a029643b1580e3f764a128a00a1e8e03c7c3f90bc80a8ec62d842f2760f81f02c785e053f3b1b00e2208a1a752643846320985415879300e252b0a87e0a7b4e0f8561f02af8561f068260d053f03d03bc87d8c0d0bc0f6d3f05c3210955)
(k 9 15 0x2f9d82411c071e6dcd0ca222107cca92cec60ad8c0a41e3ec60d43cede4258f81e5f3b030ec3e2d842be96360345406885547c0d1082811129592c1524e447f7c0f0685605215b03408aa814857c244b00c3510964747937c7cac470f87b1892871ea743d0f74822870990e4a2482f583e0f8ae7c266faa8310c77fa414846324c2549055909c312c3cbfb1835790a9d80312c6d7c5a01c52560b01c3d8c7c53888212b4b13406119107c3c15131d22207c2bd21a039e4c1488f90aa81e1341a4606839580e31878f9284dda28092f96c922d8be779a0a2f96c15ad97cec4909251160a4b16cbe766aa616c42931303c49d10bcb58c06b554c178c65786420d8264c0dd280b531906c84210f490503b048892d8c262586c140191c1f096302878048881296158123e1ec615898091b03c920ac3e740c078186c2b0784e182908019581f9f09042060f8487b18420d13bb450c61e079d80b088343c050143d8d1c1124c34118561c15044ac0a7b4e344442b0f9062a9d0dbb00d089dbc83d038892c1a56688347c3d16a661e1e8682908482f049d83b29425147c0581386420a36aa0b61e760792c110697c5b0f3b0cc1a93059903c0360caa1eb68e1321e0a16c452d9d878431f4b0793b0d0edae1e3990d2c16741143cec434bbb03353f))
(br 122
(k 8 13 0xa40a3f03647055b04c931f03c0a7ec60fd325b2f3698c1b070da290d17c1c844ebc86c2501571e40216c04368a04aae020940b1e36be04526021786d0d051b3fc916c038653236be82760ec4c47028690e010682a411d89d884a190a8893546494040c8289819152748c34bc19004941d894f4129dd8832110f497044c2b064220a844bc4a76128286af8321e898e83f791a2251316a0a7e7a094f6740944c762d414fcf69c10c477426422182276231a2253d13410709)
(br 90
(k 8 14 0x3e4763028012387968054725824cc06878050d046050d5f0d422064bc0a1a1f32038340d5701a9e4d08864ac570387808070102091854bc0a321a0388849d817879d81597a5808834bc3cec0b3225815df43d8c27a0c325e27a0c32c696560a9625676038b41404071140a6312c225e08839580d08979d848c60441b622f0902c1a0a0b4d422028581205041612f190d0f475b0412f4b238072f848f80d6d0446092de407410d2f0bcc1305043e8a1276108f4368be12322247b0642162084fa7010701f5f4f2d41c3b090d051b)
(k 9 14 0xb69603cb58c168d8f81697cd5e4169883c6d21af80fa7b683ec629169a8086cec1587c6cb6158252b5b1d97876be1d1683e470085e10af88858158463e15193b07706168aad802231b0b4be521a12148b41b14a582b29630c62d2f948129784abe5603846be3e3612036af94838083e361682a0e0a82b821f5f093be918c0b0903ec6093318cb44508c5a3e0c4bc0e1781c140990856320d45091b0f2090d9082d048c8844c038d98c0709110b4120384607091b0d3b0f50e11012321a088641e8a0482c0545a12321b3a04dfc0f2d0c4f2760ec62c12f038158c844bc5a074509215b410b452118042911868940680423252f1157cac0108c947c242f8f88a14a384a58021847c0f2d7311c12660261c1582a2b1f1901296300200a39680208c04940681f0e5e128461e5a8e120a44c1e3508c04290d7f5b0544ebc9a83e4e8a5e43416bc825431f13d122a134323e258646af3aa27896740427918f206cc9a8a7036be5b9d4f06c944d2901c9012461500919230d413b57)))))
(k 9 14 0x25650946aa612c13128487eecb62584a126365450146319436fe0d82a28d4fc098142413824143e360498d943d0d8d4cab60068a898142410828da2932148d9a9f99a5d884632d82605128486e9d15ee4c2d238470da58247cf61383e47128142425a38961f1b304150f83e15e9bb094518c4712c6c7c06b780ad5210540a1fa702af25b86e1c433988e484bd80a06e1c429619a14b41fc8c2a356f108fe4bbb2701bb106f0496de110f423763c8148424e57c4287814a70afa4bb211e43e29c1cac44731e81dec871e9184291854bc0fdda28681a07884f4142425c288a2f7f01c1606918f8660496cf41ed3868666a21051b0d41b08c2a0bdd1ab780a42158564235bb393f550f63904d041cb482bf80a7f630960514a395e34a5bf938477b07ad223396c8f65d9c8f61188469bb39471502a32231ec36261e85a2a23473fa08621c84682521cb494a6098815470d7b083ae1ee08d82848d200a091b230a4096915450299f0163c45148b42d14828a8c855290520945097122284aa83203051b234118c690512c0a09498aad33e2a896058da4c5569058f11c321a5540a962af63e208e40f0128a411c8296807b1a2816138f46311091bc423d08a59cb481044c14be04c75b6729601e7a0a12498de410f4144c37858161d0f69637b6581))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x10000040084000000000000000000000000000, 0x104b3118410000000000000000000000000) :=
(br 88
(br 117
branch47
(br 122
branch67
(br 102
branch79
branch97)))
(br 76
(br 128
branch124
(br 96
branch134
branch144))
(br 70
(br 96
branch169
branch188)
(br 64
(br 128
branch206
(br 108
branch216
(br 96
branch224
branch244)))
(br 58
branch269
(br 108
branch288
(br 96
branch292
branch299)))))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, false), (76, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := OMA.Board238.result

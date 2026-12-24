import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cecdcbc9b4988e887f7e7d7c787674706f6e6a645e261f1e1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201002324cf2125205acc1dc3c8c6c7c52d22ca2abec127bdc42ec22c28bf29c02b37bbb62f4a3c4b31bca43632baafb53469773330b938916bb182397535413f44b8713b56b7ad8540b073aa3d79b33aa9a546a683abb2ac3e6549a14260a8a39f896cae5b817b435c9c4861964c6da759956799627a4d634f9784929a9b8b55876850459e9d865d66935153528a8f475fa2724e8d80548c909458a057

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
private theorem closed0 : ClosedState 0 238 (0x100000050004000000000000000000000000000, 0x100a1119144111111010000000000000000) :=
(br 90
(br 148
(br 48
(k 8 12 0x2aa941184633caa55d0b555f2a5811558e5b61c3943821464544473cb4a21db4a518e8ed743b69690f562852c398af28bd4a12d4b0a2965ca5732152db61ce57534428c80cc2b98a8128cab808a5c28ada87919ab053872d12f0a478bf5cb705c3ab84b10a170ee62ada18e59e542ae8192ac5e9a28534330aba960bd344b8117446728cc2eb8da36a68cb5597464da2ea5c2c39c90896550e896550c896138cae89a268ad2888320cabd58ae19157ca1d1561d4b3a02c85195501b25ac95e16965c85134b34a559c457a5875d3963)
(k 9 15 0x966b95526acd72a8e5ab190c626064841963851c496429c6cc2a9aba721740415d56325bc3c29085d5710eba720cb5d242a9ada0e8d749ab10e4255a4855b4d72a832872aae8bac62eb5c6d8721397309389850da86934935c5af296b0ee25590a4b439c9ae0a8e2730edaba08ad4ba87a54d0491db51543b560e8469409a1c4b855d10a16428caa8932cc2d29cb181911e324b853909239e56bd58d71925da89a136175c2dce70b1e1d1909a0cc2dbc3b690cb8222a9cc863a22846940875dc49655ab18d0e1184d4785d718d54e4872d4728bd375d242d50e9bb2e221c0554595a89a2c88e3c232fd712c4db739c390b6c08e2495aa9401156b573e552ae96a72872b50152aea5926089756a02aa064e56a0e49694b5093560c9cf2a95758c9c13d2857389ae9210eae499713aea6b684e4b9f5e63a25ed45ba1bcf2c65ad4bbe69327a535cb55d027cb195aa492e17eb9ae877121c87975d576d4518c872ab6863cb389069452804824eba215c44b8cae9b48731d2ab8a593214baa5632d4ba4e2a2226ad427191785bb68194bb68fc4e969a3c89d8f944b8e2c76a3a1c4ba874d21c0cb8b2d2e3a4363b11c4d7190650e816d57ab35c1321e157435d1e14136147f21c61e4db604e50bd0ea520ae91e43b5df5265310f26ba2e8aa28cb9d074ab871916cfa935d0ab1d78da214825d5958aa93a5d174658c47558e543d5ae94a7121d75b535cc4b528e30e4294a87a121d5d74551561c215761e4d145d2a80caec2aacaae6529764d8e5c728198f20954054aba4e721f9))
(br 78
(k 9 15 0x2ad141849c94847709c94e54d716d0976d451b3ba0743f2e56ea2b89361843abbdd7121b51dc2239378391149f94689c8d69b10a4c9d84df56449144201b55d1c4770330a4dab1345921976d1140222962154d19c4e02e224854157121b50036a156729a42de3b8ee725b196f6390aa2819269ce8861b50c8da179c9ca61ab4d9702f77b56709965b0d59ca6100da9399658da84b9ca68394db1ab6f5d4b1bc02008957433ad405c4115582a720da324b0a01134b2252f12dbc875c16202eeba0dac5bc138044d715d09dbce4250729a3dab82f4c24d5c049c00ab857613971d512432248ae02f622e6c490d8664c9c24d882232d60d9976296499de007bdc55f54740e2ae7212d34588fe422324fca1c92c08938cb08322b864e75c2705b7b0b75e4e367217443e527190e4590ed8a5b7d5811010e8d1d3d5003aa5892411151d71075320e8a8ee15d1044eeab2c4b7151d9705eeece96065aac22edc4741101075aa30a5962088d80cd8610eb88c21d4b174715701dd27b5631b472174045942974bddc611cd5956771dc2097986aec40fcbddc54590c9ce187214c5d3921454bddf44c30170a5e1d156c25a8643f28a2ad84f6411dc590c9cc2b1cb8b51d064e400977cc01284747f2598664ddd9cd535432bab50236a1cd588abac20894211b51b6df38906c49339ab1d1dc22b505339592c5dd6aba024e2b5577a1186574509749c965890b7a5d6b7708c5911d081f91ecbb3607e506c4044985845562ac6c74ef02c6c4bb17702c221d19c2a39270e52d64970544427ab19636f55)
(br 168
(k 9 17 0x528223a08446ac4da6804cb559dc9a923b935c4dd2144ad19b216d004bd2490825712489243bb6a294741cb59024214a729a08e93714d10c08880181249c4bd01702030aee1185a0b658e5341ca6e8aeb68d64d09a5e61210e41926f298576ac3d99c5f0a1ecceb14d7107fa41491dc92436a961b4729a36b584dab15c4d3958b6ad4231b56a9a1ff710721e49b394d4bab14b0b6a26914e60e5365db57415c769408d28e48c192582311259cd58575eee8bed45ab699ca50bc82daae0bdb4110649a9756735a118af6a15eaf327b6d0b2187046d614f555616b684d6ab999ce61447b950e8a096d405c4179f8470597da872ab1149ada20da87e524e51b4730e36ad4020fed4daab87dd01987ab2040b876d6b2acab023960bd51c918494b6ada872731695a82da5e43ae0ae234a1345e37aa15e142c866166d620d92f5474390327139111356297563b84556588ab575e9095693ba00803aaa50852cbed58c22b6aac1b118645d1c606c4444d92562026f905623c905ecbcb187772150242e190ad6175247785450ee191163390b21d43929460bdace6141d492acb525bb844a5259cb187716566b1390fc822771c82c7708c46c66c05cc8717874771c956396b1df558c1cc2839c340928473f076d525165c52ad47419519c94eb521c642fa3776755)
(br 58
(k 9 13 0x5d0e9ca09a5a11276137d581693a48eeab294857755968b22242da248de272e80825bd3442aa112c290da824996ba9ade52842de3a08c32728a127610fc32396f4d5dab2144288a69244d5085b5926c09084642a953575b4010030a0a94a6fa14d5d1dd2485175345911c090daa580a92db5344510a22456d6b08c2b8669474190652eac688e70222398332e3990e05a25a1c96c324d4b6d10a3206615b41d6586f997b214552c4b19d2da90804616954c135bc64851966f394d4bab0113bc28de9a96a5b50163922c28729a0fc2c22e61ad7a42168e5365db5761cd504a374a32c01991b10a322258a5897aa0d8364b08c2d28e8276f064449756124017b1d03a778f005ef543dbbaac991d1dc1b1d154b004dbcce5962234a52866110116484d552a693dab18610ed5896116f046c26f5d0b51d37975244b850946f2ea48de872ed8b5bb84612ed96af62ca1cb54911ae85b0b32fc2d60448f0c77b5854512c6f2aed5241b250a56f1b0334a0e5ad6444594b1dc236b0ac60b49625dade8b5491dcdeb58559126c4439c844ba5292dbc04b78478511b5230155)
(k 9 13 0x935c61c00b89275c1d55ad58c09adb0e43a5c2924d50eaac0ffdab197823ab096bada559b447b2d65282da5c28e90ed70ba9ab14bab1c50a269275c26c2a5b6855d8a681d672b85614558552cabd7490da4b852497da87e4216044e023196a021258e5c0da49387fc6b6c877675e8e5b30a6fb03959850e43a6bd59dc77b5490fcaa85a92d74e29a12eacaa26dab188526f484d4b2f0da7e1125b59083a55156d59c1906d4b4d851b5ac6aa684b6d6b7107556b56318c25c2bbaade8855512c4a236b14c1ad2d76ac5d388a54b6b174bdb5341d095deaa0892ead8c2af5dac5e21db4870cd5888851d1345e6bab3cc8521d4b062690a4d872f736d4b21390dad61c8d63a1caab18ba46ef14d6a3887b65a5b584b392f6d4d1bc855321c1125c28e817c38885d3ba5fcc42889ddcd2db412d1c770bc45b43b0b6a422a6a82590eb9c94a1c9dc5dd7d51748d4c63096872110a2ac74a3a38822324b0641163109c8089c92d8c3921d7022e2088b4640c889c872a1d34e52d76ac156a14b5d156bd0aa5b8a684b52b55358c5712d0a2a424289ac62b8854b15212fb51744a25bbcd72577044720d847bc4ac6aa4ffd1)))))
(br 86
(br 97
(br 78
(k 9 15 0x4613557164e721849d753e0bddd56038bd863093a04e7244f9540413aaa7c745d154445d2a9c8aac92ad16cb1d3259655ae9ce1855648bac9392f19356c22d62cf6cb1d9701161db2e853391e4b75625ad4762d964f37be04f5609e7d6a0209eac9922c9ed445c089e7c747f215677814b12c747b459383a0762c9e7c186ac9d740ebb8966e8748b6127abc99b430aac902364a9ef8c4e4bc3132f7cc90449619b5f31d15044720896a9f1d1ce18551c97cb85abb857313901064ab8b1d27412d53e390e794c90c4e4bcb50ae4f3e338624e7202649ca64bec099671971387255b88e24bb5af2d4ab2bcc453438115639c91d2976b2e4bb253e5792eac9e2c7714f72e87d9bcb14cbb922ec2db08e4395d2f3d8189f47fa3d862532fa7392dc463a1c9ecb71d4bcb9bdf1ec3daa9963be63115324aa1884629876647f3ee5d156313908c18d7a58ee5e28231ac463a119c8729611964eeab5ed309cd69f09fa42a3282648417293d59ca324323f907f3cb326286504c523dbec5b7cb1d436f)
(k 9 13 0x4d848c52a87e4620e8321d6f9bab1b0654a0cd58821bd05965d9b233bd3643a0aa8893e62d28866b231043952e2aa85e871550e3b560e09c44360db78ba32e943a22315ac1c8c6f13f8a0e129ee41ef115510c82088ee11295746c1d499b05e38a48ee28073d9c47411a51390da8081dcde36aa032663b6a620e54b4e2aad5cc1c542152861cb6f0bcba0e812fa1798a0bcb0498b79189b610e40c66d849c491dc91921ee6c5ec523392bc21611d6fab0446b269c8610e93d58f6de0f6df37460c694540ed5e2836559bd24a506dbe6d0554089dd565d8e89a4f366285ec5217d1758a0e16c4e227705e617913d5897ab388ab33211de932d8627022cb0ecdd19c20d84586279b4132cee4baacab491dc5156c58109d4a9a433a1dc611d3105e221d0715b54b))
(br 103
(k 8 13 0x54964d1bf241d379bea3110104c963bd8a27922ea7cde1bf1564068401c45740880cf9be3c38a682615c9205de5aa05df2a3796b167b16b464d77aecd93e09ac934075ac390eb57116b2abb8a020942a13a10c287a14d04c2b925a8773f1ded49b11a30230e268230e2fd1663fbc4d0fc0eb587072773f024ee26075aaee280fba982a0ba4b0e4b4d00f0f92257bc4fc59ee6cb514c4f3e6fc50236a5acf92a9b6f4102c4e5a84dbc75d193682ef115d012315622b50277bb5011dd6aab2d5ed2c252592a31810bd56db0ef6af737461b4730e268750eee4b83a8777b50963a14fae1eaf140380e730e01dc54a22064b23a87771dc074a92f8a191db51545)
(br 99
(k 9 14 0x64ae8423172575b4cb085bc011f4190a839088da86103a4db090e485e1d73ab02f52909c61c675d1868201e545418a6e041dc725f023b8e4bb0f0642e6da0072d5611f96e6eea51dc2726ddd8a02ba5598a3a0fc04db1d772ae0cab6121b53318a95ab156cb2ee2a55b4c51ac672b6a0cb6ba51dcdeba07444ee33b790da8258119825b532c5eee9225ed4234a32f1575b45d17686ae6c0749a01b5711bc9a0119db464b7d5ae898970eda92eda38974b5a5042e6da2210e4243e4d0d583a1956b5197361905b51cde58cb9b17a0988258ade37e486d87065c3e2be847cb003970e62de1f4cf966f32c8e236a2060c9a26c0ec58175c3881951889ed417b15f41cbe9ccc5beac846d09eac62ca827492ad1e6dbc32f15b4221ecfb2ade0209eac3d89eadbf24ab379d607ecb2f62cab7be9560e42ba461ddb42f09d843a75c3d583a771eeac15cbb51b427658cb6d4362dad2807432d454775595f6b8ae2073d7563baac4db585e670eda1398afa1398875bdefb141d310750e0107cdb52145)
(k 9 16 0x314ee1caac0e114e7156413d58a672ba778271d43007167c4c5d164bb922127c0890da895b55d012955600b68de6b04407f2a271137cdae80da998c910928da1091e27089bd76d4045280aac1c5ab887737806d43093992df56ba268610895112d48409d2b6a226f5d01232ac65aac1db411a510c2a00956620721b545190ee5d0c536425595662b6009c4049990a98314db5aace28ada05724020a84b362e805f48c390c88eac12822bb8e4bd3e1988d04531191715f4845327ca672108558a16007150d75b4fc5d0434a3a06486ac10dac7b8cf0e6d7420beb88ef2f2085d0114c864b3642da224f88b4a114e6ac5d17494111c442722a4675882d62bc042ae23142b92218878a02ba2990c833327c8c55b15173485b41c9514c8645712e87ecd2e88c6b1f999081bc8524745d6d0423a1088d29292a0e9c4298cc8a3a4262089141c544aae996089bd74113148aeee27e10c8a3099b5a7c62e68f6123f32c426f33085968a922980e8610a2b88e93e0858aa64322b888675a548207115d6d01b587))))
(br 82
(br 97
(br 78
(k 9 14 0x1925584d15397103ae3862c9ae3238e181d711dc721dc97d12d929b2e05f921d7700131c539670baab2316ae249895e89fab3553e023553e5f927e2c776c1caad3ec29a4e6a92d9262918d7c912d92b235eac8cc42308e7cbd3148f5459c9570b2e22309c04234bb512daa6492ce536042c808641d0e5649a961387472150c58b0245874733e4640a84ab17b153eb2190e53725bc2e8318f06474592fc97709c3a30874312f09f1726ac1d0749465d7a5cc462808ae3a4faa1325e61c96a83d8c55c049cc37589cce3b3e2688c21cdb153e4e2485e23175356c339224896230ccd8af8a3ac46033e3ade12214d5254b2d5aa1d07495c44b21725aab237872e23c88537ae9ca5829adb7aac298c4bc850739c900e72259787b3961d54d1aa392f35472c21d073a60e98a7342de308d537cd8733e6244e2c091844839caacb555a7d8475cf8e956254fb7a1467444b64893aa324e43aef4155d398f096c9390e75716140b7596a960966303aa3b8e557925e5ab24272282f3139d5157933ec21561549eb1252c15c9d275445a4bae7c2f0652e0e15d24b78a29cfe48e813ac86574628e92c4f6a34f0c69abc080e284ba7253abe293ea81deb15c9e7c0477124744b4d3ac644b6497826f59c83a9655e4e287209d640432c99f6fcd)
(k 8 13 0x2953e6f00854a516e7c44c94b2945ec50b8440ad2819a511039d52f354dec9c54b1d064570c8f6eb25ae82a0bcafafc24bc9391ae160091fae4bcd2cea83c286be5988025f67c6f151d11354599f0a9aa0bcc4e75c1c14281312f0bf5ce4316049a73aa179742d9784936c51d0823a3926dec4dcb0e5978a648e4bcc5bd2c8c574393e111d0749a87390441d43838c8729bc6403f28bcde46723945e0f93ae2685ef618a3181230c5cb6f4d3920da649c94bab09c059de7cc42bea8749f27070cba5596698a190714b967710f9a591d31db074f60ea499c2f0390a49af33ab8221d11cfbe862e58741d776719a3a38d5a4a58111e5dd2c4b118ba11eb26939d64b1c4044650f9bd63bb140e594bdb1d15b5))
(br 99
(br 83
(k 9 14 0x856d1132c921c846175c17eb8c9e985ab0c35619e3f851350a5ee665b3b6ae818eb9372c4d49134161d2fc9a05b2cc72c9c9798c29360c4e4bc6dbdb247d39c5ab324f6bade1b4e40ab68882f0ea15d627c9ab07ecb6d1850b56ba138c5cb13b39241115b5047629ca682c2f6285ec59513626c5275b02c740bd8a729b5624da84755873832f391ed923907c8721372e6c0b659065b392fdf0098b7d08a1285b4e42ca15b44417e4862238385f8a720e4bdb75c65a68cb05909d7be9cce4c4bccb35c9a177b11c01cb31c56f3145a65b39969211c4456d4490c4e409e2d84a7395356ae62d41f20e992b2b5dd3122dca87361c838497b0244f923e8fa621739c5ab810e43902462def61f58a1cf1cb262725a8730ada5e10267c57b0923a008629b37f156dedbc2c988c57d25536c5316f39cb19c676d1b40e2216dedbd749b759bc26ad6047b6f491ef02eb3acc4314937477241898a2f0242f59a20c9966336189788531394641dccc56f39ab87)
(k 9 16 0x113b8e4295661474c9ab03b8e039faacb36a0e42b0a1cd582f6e97455b421c5e2277214d6711d15b51b56a6703241ab0745e416d397d2d55621d745dab09a22ab43975b4e41344411872eb68812688da8a838872d60564fa0ee596d5a957060e5661604c46d1b4542c9cc283992ab19cabc96d090876d390a8abc91b471428e8a91241b680e2f853959d13373035cbd6405bcd5196bad735d0e5d8539072950e6f1d0541d295062f3900e2a230e058e75cc90e61d75b467089c5cb07d87891d490748511c33962f21ce60e222b6ab621c19d7ab05ce6dab52d417bbb6b390a6d29c3357921966f0eda996da55e4ac94a6f32cf649b510f0a4d6d214de87ab199b1345d4d8c8d738964199bb518b962f2eb6b383ab51bc652419378bada62866af244c65ea98ada6287462876d5b419ab4912eda4b866af241d0c6d5a872a572985341d316ac4d6d0d7a2132490e1d15b5891b412a4da96b0e0232c2f1db532c476580b6956429b404e4b5155935d6a5d23887b5cb0e6ac6d5582a0eb2d56936a2e89ee8cb1d174490ae5da8c287ab6b23c0ada8e9570e2d4741587dd0e4043988aac150085b8587395d071945))
(br 95
(k 9 15 0x27e15566ea7db44390e3a6f154fda872045b56a5aa48e504559b41db525008de6dd79f7d0e53e21db56a728767c94b5174e53e024f90e2688b68236a2a0e5596a4e6d2d42a9f1127dbc15c75bc11368230a139f19aaf6a022d4da5a5a8890f565ab7eb827ed4046d2ac236baefa10f56dab51b45d4fc2ad4041c8f0084b9be7e2d8447d386d559c8553f1635eac03ae9c92f3e4fb7bea08e29f0069c37dadb8b89c4ad86f8504575560ead4ab374fc12db3e3795611b52ac226f5d0e42233bad84bd1d2f4badf3e2607f0ede089970f6a038b637c3daae885112e8d70e5a8be4378884cf809564a8393e2b844bb1f0a0880e6b390b4ba119f01044da0aeda5b3e75d5873071267ce61c04ce6acab6b022391fd5cfb7eb918bf044267cc92acdab59f251ed9255cfeb93eab1b556b525074dab5019b01febb99af2f3e6d0d536808767c4424a7c9487d7ab070db2e176ac9cde2e8dad72ebb85d6beed5bd86fb532db4bace1be5c6f5d1af2eeb1749c13e3b7d5a481d77378c26fabc93acda1b44404111b6ad84eb338e95a1105c0ba3efd5b7cf89a18626d02efa3b95cc6d4249c6d4b55d133543a3950faf56376acd7094072db43f66aac5d6580997af6a5a974462e9c44aae2d47436e5b08b56157cd13e9065abda8090eab21ed75c186ad745db5136b15c72b502a22395d095b40450c2e2d5cc5574d50a872bbaf1e6596ad536ab822cb32f5cba72020044b9615c924a011cc56d4742e9c839d7ab1ae92758755c1d15b535cebab6d870745)
(k 9 14 0xd3230e55792d53686297924d64604eaf24e514cbc628c4bc8d6baa0af6ad6496d81193aa299c83139235a808629ad1c8d6a3598a460b78a263fc9ab6f01c0215558ba4614c46ba1c83b8ab214c740255b0cf898b26295e0e1ccf91807bd196ae46596d1e489570a8da35a3ac926d49f1641101d5c8ce42bc0d5ad79415c23136a03aee202cae5b0e94a72da5294a088e8221ce7c1ce48c3f0883f0887472e60eda2a007f7023ef5649392316c72dbae1881c18cfdf97a9fb51dd86b5d127c073908853310881117298b64d2249a17393442dcc1db4038883ada08912451debb5150e4c90fe7c03e28c4e48c0595cb4390e6bc1db41524889576db5d771196de168767c37e58c30716cf9c8b617b154c8a312259239070c40b18b88a6450e41d76fc02cfc5a088b584cc8b3629b0c5304565741c838b67c8db4124bc896b127153e126fcc462c48397b363a2b886f62baf5c4672bae857239f6db50187))))
(br 97
(br 87
(k 9 15 0x27cf6ee39044312a9ce1bac29ae8f6184c4f7965dd50467d6a4e32cf6620b2b87245b2c9d640b230cb79aa6f047ee8b3d9c67c67379ece21c95c9c3f23ae7c270fce69aac37589bd54f9549c93248f655499ca7c2509c3f336dfbfde4f9ec39070de62772ee583957354726fdf1aa13cf9bc2d6b3a03ad464d53784413839cae80b55354f64f93dabb8fe411044d53781d5c5729ae9c84e5577931701c3396e7c74070233e3a3208f674fccbb8443dae93daa185a93ab8320670c744f3e2ba7dd60236aae2bcf93bb8ae1966bac5d2b939c8aa9b1543b3e1ddec5b1d3932c2f39310755c04e4aae9f1d196f41027396a8387277550bc74d537a7cd5378de721ccfd09aa53a2cde725e6212754de14c9c3a2f9f0b1dc3a9fb50a73e6f5a8de09d74dea607391aecbaf0c59c4faa6a899279f13e49936f1d57c5)
(br 91
(k 8 15 0xeeab4f9e47735eaf244e558dfef0b8558aa613407575355e4a7cba72d51dc0764974e415cc4e754088e64d8b3e0bb16d4039cb24c5b50e756163c5a888150564d8aa64b9042a2990aaf8a0e7205d8af216f5f249312e0e2e4116caf57c5391ec82933241c9eaf94b56a8ae4964d58c9ef0b9c83913d5cf87205ce54c0c938ae735726c201287e7bc8212e287ed5cef208af8a724b84aaeab490a82ce2ab862c5490640b574b844826fe28ada92e1c82f54197709403f780e2a61e29cab892591cd5e48ce1882a164e6199eb479138dd75e2a9ab8eb791c8df934593d58b5054670c275b119f1d)
(br 89
(k 9 14 0x6489c27d52aca632c8263aa9f10554ba7203931f72eb2c7fe27c7ffde55a18ab174e77c8736c211e9f49cd0449fab1b1aa4e233dd8639c93242a97426492e0bd55a844279f154466aad52c4b0bce726849f23a2ab54720ee2a8536138e52455e4849ab272d592eb258e8aa03b439255c509f2f3115398b12c9f5aaac8b6124d163a4e18a625e115598aae722ab5556575af296a1cea8af92a7ee0552c629184672273156a1d4bd5cb810a6abc90976a25aaf247465a5ea8aaeb1552c170a9be2981c566c69cb8bd548175e2e49cc28150b05444579554c2f0150b8b5312e8657ab5bc922c8262e58c564c5b2d4c5703326c5c916e7eac417ba84224fd5aa9383155d6eac2f4298b16cb0bd561388f2c6c2702f158b6591d0a99c8c51fca144fa1b162d960564c155504eb6119f15a970b2b84e0ad792d6f144911b249649904466f7c45cd90c821505714ae19e50c4ae1cb262c23cb531d6f)
(br 83
(k 9 15 0xcbd504e173e115582be2fb9059672088c581087ee412e93d582be2c09cf28115564816cbd519c1562c09c97893172181caac224fbe55a1cdb080b2f0895caa13b26ac1c9782c13e29eecb2557d514c724593841391383882233e3a0aa4e1d3142a73421c9781d13a193e39c5ab0722e157b04449271244fe2ad8c4ae4f8c8e8ab1d2b9ca0816431ec55be21854394d05c58c21d1162a41390598956554f8c8ab272ac74895703a538b0bc5f7041390e89c321c9ec94129c92c826336338745593894a745989ce2e59926293aeb79aa9f08aacb555a7d9255aab54bc55a1b0857d514c4e119f1d08b2ead9ef24192b8163dab8ae9f1925188e98aaa339ec27c1737be4faad0c33c5a4f17dc67bda7d05962d865749dbc241c97aac9b37ce5929fef01c1cb09beac5c390e839936f1527c72ab729aa392f0e816af6fc50ab391543a3925b78dfef3602d56396102c72de2e1033e7205ce5bc55ec13d58ab5b39057d39f715be725e6aa7c740c938ae72032ae4e4f8e8ae738615d3e4e0927c742f55b94e56dbd04b518a4e4d8e93629e29cb7820989c87d39c505d840b188eeae5822ab045aa5e09eac22c216c9d92196f5dd1)
(k 8 13 0x1564e2a84f567223dd672558ba72370a1cb0992b50d9d73e3a0e65cae5d1dd54971055c740e8e4ae9feb648ebdb33c4157d30d93d5b78775564992976199ce5aa2727c618aaab2717390ba7392058e755846b8d8729606c9aeeaa1ed96c3aa6a9dc7393022acee963bbd85717bce48ae770c90201d5f0ccf92720e58756141392ce41b0ccf92e0b1acf72757d5117c217b6cc4163dab92ed525c5e03ab9cc28073bc28ce48e8273daa87b2a8aa2ba4a9bb9c8ef5525c6208858d8491b4b1d0e441658ae3a1055eacaa4e320c8320b14ca15527154a6720c8ec582e0e82c55ec4bbb82c4bbb82de4571d0bcae721c857934c8e8cc284d395dc96f25)))))
(br 91
(k 9 17 0x5473ca2b8e53ec29a2ab5c0407714e5ae1cae9dc0e93cf82ec5164e41762ebd5e48c26bc993e4b6b9546135caa03262e15134ee8f0af562eb5ce7943a1ca7caad7010aa08e5008b8ba825581d279f556be2c4815b517415b54faa8154faa855391567d8534392e830ac93b5eacd7184571d279fc92302ec5894798a3a09362b3bb964e53e150722bca08dd73ec29a1dd6a4fa68b93e5def1dd6a1caea7f140475822774f8e604390ae738ace03ae27c4d2ac5aae1f91183a3130e88272af443f3bfde1c9dd56559de142a81eaf94391547356c22e0ae5d93e50e8ae4a9956b509d74ce5a9752439506d4541d9f16a5dc51dd565d18ace15b56b1dcba2499ed404cb4b99c2a9a962493e775a80eb8ba0ecf8970c8ebb8c22714c5b9762ebd5e4a184a5920430b955c73a22e55a1b142a3bea8ab436280e2aba1adec2ebd9250c798e91e1dcb15b50eece309c89a491b56ace865a96a775d076af1409f2c111db5154b19c190a702b200bb9c8ce5589aee738a093e51911046b62c8c8e5741db515550861562cbb54ae3155c4e5314ce5740c8e964570aa4362ed95d9c534798a3b2f0a5d770b643c32bd2e11f94c22e0eb9714e4c527abc945)
(br 95
(k 8 11 0x337bc82022af252455e489fb5015d02e15c95510aba55248ba5524801852ec98b86f010050aba5524a089241158909aaa0df3e02ba460e956de0880841971dc6fc9ab4901c37bb83d8dcd8ee119f01b5394c913b09bead750c0098574729847708c2aa802d1022771cc78dae8b8ee65da8c2e5ab07713bdda81c27ab5d4303acbb51dd6aaa1556a154e6163c39e55d1545)
(k 9 15 0x335bfde26bbc5c6f410de120fc84d95cdc50853d9764c5c6f4162c486fbd26a250219c4e6f0fc80fcfbe69367589cdfefbfde50844394fa68771ca6ae8774d08c086b95fdc7f293ef171ed96853bd741ca7d37dc1bd76dd27138aa64f9bcba81778397b659745c390e5bd045dc51bcefdf2093f8a124610aeeb50e5debacd1702695f3615dd6a3b8e44ebb8a8a430416283f3120127d5640a990c47924549135927790c1ca9ad4db8a02ba3bc2e41177140413cf9dc4093d58ef62d08bd56df920df3e82c50a92408b6c2c4942115581155cf857dc825d003ee30c026292bef17422f6f1024e6fab2ee49183a13b78de0b8902736d0b5ce427215b455346f044bbde3384e6f39171bc721ca6872bb8a024297426974050bde36d57ee85095745c391df6c3937c597457254c559df24852e9c8ba0e726165c77672ac39f71b5930b0232447ee5a9dc773936c29ca138e405771414ce7dcc9850c997139cae8aa2aaac8c50a90a9ac9451645d0395d6f41177162417da865bdbb996da2737aea18ba175dc659b5750ccb155dc775dc5673149d1404559bf243dda96a50845bc049aaa05f978a891b5569a33aaf24672d49c043d8098aabc96f5d234b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch25 : ClosedState 0 238 (0x2100040804010000000000000000000000000, 0x124b1118400000000000000000000000000) :=
(br 134
(k 9 14 0x4e290bd4c2f7504675972e81791ae808474b37846139711cbaa6c61fc1c658b238feba4e02829b78c8ec9c533780a4ec613ba819030de5303651745b45b98cade45938280cdc68ba29036a4ca14819fc192e8325d1481a98ca04d8e5c523a098a5542704efe3229751c46f6909cdec609ba966750758dfc89290517014c60883263538503397631d0c64f4a458aa630522c25bc0ccdea505590c811378c808d29bccc1409b79e4225e015bc59a527550d046660cc158c19a98461419b18e81105a502331c580c8b1540c5c15bca4071540f4e0388e2955031bc1355094b0520e2e8a7341d0c8a64593aeb281301a984800d4c24a45d3991a4e318cdbd94330be7c341404841d65c7f191725ce613c5819274b87527737f070640e0bc85540c030915)
(br 143
(k 9 15 0x684f99ac8a9f473164341401d665ca64b2f06e1567458a6621d828e60d1b85e17cf86e76621b8e60d9f04c76de0a0cf435a1c4f4edb45c04011952e29b7c5a044b210f40a40b680ae61ac0ade9f371727cb22ad22585c034c4070504633737d210fe1994cda0a363f8660ae22eb2520e60a023f86567016d0029e5c45c02bc839985202299e402bcc999c0e329fc2905176d590068b8280cf82e0a8a5548b148d2199d8280b7a782e27bf854029fc1ca41328f5b4a4b9ea982e27bf87d072905d4c4f099a42e1c4170ab58989e0a0f2e6622de42f31cecc4568d8ecce0a0145c053f8394808d69912e2ad24b8020a29176f08c850dc4c09cb8c41b8997c083713170fa67188e32e262ad604e5c7307627023e908ae2b8e8e0e776425296c62383ced9982e6ed60cdac8e051b9f80b93f6492d61fd3c14f406bf80a3c89ecfb6662791a472348f6633a4ed88927bfb9af833173d6d19c933e9f81f4fc849ebe3d05cde2c358a17d3f9f99810855cd94fe7a099b988d21421b733f33298dc4f0c5162e7a0a1b8e6fa1fcf41537310fcfaa63e89f26ce298f4a10d9b8bb68088e3c829794b83815004dc4c0a2ed60c40ad2070272e6e988a41b05173d630543682a21477d1b42e157f731ac52638432e8e10c282a26c62391a1515c5c4c2fc2943620d0ce17a1016d374bc1)
(br 89
(br 108
(k 9 13 0xc431032182a4486b58de388e2aa220a38a9886170542e1a179c22e10c344594042480a9b1211e745e089b60468a240e6d948d4f902e60c814345c02fa20bc481b28a93806431b6643c9986601b2b69d8810321a58331b4f48752154683d139e4340c5ddc0302806ca81102e6015c2061a2e0cc220a651c2a7030d43292ecbb8510c2e668114a66a10d2041483a186d81890ab1a4fd29989f23c48abe86613b98550899867121a1989d17b582267122a0c444ee2909c52e6509430a08b585e368899869be31204d64e368b8ae88181a0b9986f1499834441414e98ec1988817330447e871a2ecec3b1ac4744045574f840c341730c22a60b844cc5594841794e29ea5fc711188cbc68369db2b381388828b63d2248ea64c548282aca139b63401b53120b262e068236b36d48d12a8a4cc49c486828386d578f65c6b02b789c139b684e332548545c13a5c936d21052660a0e1e9bc7f0a938663d6d3b034f)
(k 9 15 0x9e151b62f3d5287aa509044640401018631799b88027a520cc340305d2cf200d6c44c440808c838a7bc89e222182143d17d07133792585e220b90c340ca41c23822ba9e3188e9efe10836115d0102219c297804de4f29095291117d2a960b63e96cbc44a41094a5c282e6904212651102411658510c4296023f82e6901a53106b04576a53c96010f217a580d2f11850092a0ce54353ca40152bf83918a544a690a6f43044de09c17a98d99d2908958b0f23c94c4e660b88c483cb899926171195074f0441993d28c6436f01b129b088868b01d4a7bf84e2848c4371110cc5e1c4cc5ea60b84206a19788c29426908c45bc2dccc24c4654341d3ca41413999e4223889c5471066e2a6271c44e225208e5429034b0bc1994a982f0d0e2b601ae23f032f29110d6d208824bc4717bb8b64d04411032f294b850448d02938032715012229601b6c1705e1723050464b5b13818894b7821049382f1993b28662f0bcf20b86d3e66042d6062a4e1a0d84e8e974a0ce54b103328d21b328d2039e5c436660a09c1c1d8185d94553d540a939dc198a853374cc55a41be1703c7112900dde141f81c5f24b4df87a02654067e018392ad2662f8f42a331fc3d118bae8d902213b803070665f9b249f938e66700f12331517a100c311367e064e6783fa731711010231cd7dfe4c4714e1a0e3f8140f32a6034147f0cc164ca70283bc88d656700a522349dfc2a2e0380e1946c14a44d97f8c0da2415cc3bcb89ea5fc4dcc8ca38afa6cec1da551aca2e0715034f6d))
(br 71
(br 122
(k 8 13 0xd5d79138042a5fd8c0d5d16e033fb18a73308c3575e44e3f92a3985e243404140033dc10367c14043f9180239bf806520ac62345e1a0119473011493e4ac58682aea98016b02fa90d00ae8c6232913227012dca4210a71a468b87b271200b065434141c0f25333055d0aaa86501afee2015cc173d38c2a060276014fee617d949726d3a4efe1f998187354819e82fbf814fc1ecca9805731cd7265672bcce730a9f81808053fb98f4290ec995f7f014040dc704199d801b1c8caa0a521260ae65300ae63d3b25c07794991868990bb299e65031cc730194c7a520d05015d6d)
(br 115
(k 7 12 0x41431028430529070bc4eaa0bd54d213aa60d2f11005330d0a938620465ea6121380d14c9ccc843397a18280cf8358244d2c0902e073305270a40914808130291c53765f80d68121e8860e0a660244c148124e6619808297a9b18232900e667f630884d8842eca46178a4860cdcc231e98c66520d2105015d)
(k 9 17 0xc4bb82305c411d4df58c6e262e8e2071c7cf033bc16d053130252d8c6d7709a966d1c49622520280702b8842965201834298b87a53018ab881a0197dc52db70463089b41a5ad8c4d774b0fcda6300a26298a6da1ae20385f716d4bc18d8500321b88f4147107043631307f14b19750c15ecd92300f3a7b1eaa8aa00529a7437b18c1de4050120513710847b1eaa88cfe1194ae8ca68996dc6e05049fc52c6a604e7c148284d8c9c7f015a45211ae81711a064253a350c340681806055d29551103d05311c471432158c1c1eb180ae2a7822a801a1aabbb0413024092923634b2f10cc16302a863d31b282f13b04f424509af045f633718c9f6098c24c1318dc630918ca6154c4b05c975a0b92cbc099f11a31cd8c6092118cc594110b9bae9184331c59748500cc4bb9a0b8520d430abf8396e1784982e6398ca5309270a6ba520199c4e1949d828b731bc68b71b9791617730e6cace4f80c0e953b8068b038a6118d4a978682e8687fc0fd8ba1b2a5286138fa5231974c17d1489b1eb1b0595cc2702f231eae98ca4243d8be7c3dc12243f331eae869082815024fe051f4febe33730ce0d7726c2a3f199381862176c8fe65990540c0a7a7629a041e8cc148414c495a7a0fe8fe0573204dc5d740297c6e3d67214ba7135a4c053b2f8dc7a0610a3bcf0304215035f13acf3133d9cdc0b8062ace7b320880637b700d32be01a64f54c7f028fa09029982a055fdcd7c45a657c99075304da34557efc85054ef3c0c33c685ca115373fc16d01)))
(br 62
(br 179
(k 8 15 0xee3713006767700f05b43f25822a6218c6232594c15270472e231a0e3c8265d532453e152725aa978468881226a6468264206a18280d21014971a2e80a1a860c8a838468559ddc67019384eba24cfc028de342ace054ec960782da020093e63190429653231f4138d0c6260980908635343050977a3300a5e056449ced55bc691bc14010d211019f2e8bf1334b1a985d38bc80a9f2ea98441c9f55a510cfa9302a021f50c0d034b77154294b02a9a29196f0eee20281c2f11019f7511ce22a83fb881b69d82a28404015d1db69d41383b2773934583b731bea40c14fc4fba84d71008954fd4919b64c440335d233686d48520067dd427d4c231a08c986828ea0125d0ca99303074f)
(br 188
(k 8 16 0xde7514cea023f8220733db8077f730050cb78044cde342e8009b80f05b5731b02182de6f809d5f43452c3f60600822ea3a9f44c1437802da750309aaa528c804554f81c22660a1a420da4218302da02067f0eade0a46f1875057187f47f1d4fe0ae60deaa75033f8ea135546f19008a537aa80e3d5080999082868468c89954016d029b8b8774b609d4750508d82fe1f40a7f6312ddd821fb014030760607050104b0375776086a186f3acb82e1111aca469b898fe0e529bc1db793aa84d2775190320b8092dd5dc1fddc2705c06fe02764287f171f40c0705b454108a81a0b888036d3b65126177510ce20ba4c17073888942761a0a3a9b44f8ba4c44050340d716d3b7f4f)
(br 197
(k 9 15 0x89a4523214b88a5c3089a45234a0424047114ac68e4598c240ce949152b7c596e60af8224d9f8d19130a422c1044bc338a664d202086fed608a7cfc1d808fe0163916f10c9e10cbd4a4f7913c9c509c44c770689cecd202f604cd21fe0a7dbc9e4fb05c44f8893e7127e844cd2021bc4cd2c6a60a0a8a4192e8a42a030102a02fe0be5c013f8c8980214c222a0f62afa023229853045210dc4527f1c434bc2989c222e43a50847314be9fc994a8ba421a022dca49f088025dd30cc2201a10cd82e21a9e0a0e10ce2ee291c4f25327c764e268134d14b8888234eddcdc71034b2f05e170d04405279fa50762a9e35814044cc764e3206814a5bd547d304dc1c51ace05d1ae2aeee167b6473b1f40ae3830a0f45c499b8f59c670b83f270bb98e27a761f86e2eba33808c69f82acefa0dcfe4c730a8266e2f82020699429328e25d1d86828e21ce34739b389dbfa7b683e99c4c1517012580a0149ee35225886aa1a0c8aa680a00ca52c290fc229e32de0441408a79ddc4270884e263e81a151777019f75)
(k 8 16 0x11609787604dc5223f99348086901284fe4617c88c11921404fdbc21899a47f148b8322194a582f5293de40bb1b786737898de766901057b07d2f0b8889c0dc9c645b1782b782627b88ec54111a411056f2909a3b7714a5aa82e031c433936642e0202a554301a6a5bb80a278cb78aa08b88220545ddc067dd44c92c711c5ac7a2eae006ef0a20634123f8a8083881bfa79d89e018067e3f8dc5c057413c145c3fb98026f1a1d9c51a11ae67e024f03c16d12c027505e759704281013a8c802ba292145fa21b52cea01cd7d09676210193690a58da039a063044397130fae6020b8978d0ba7ba8864f290505c9b0b90dcdfcc1088b72e270145c7f31b050c754fa92a4fe3882f133a9fc754b6b9705b0160be8b9017f191fc7dc16d1507))))
(br 179
(br 53
(k 8 15 0x14cdb8201982628118c6dc1213040e0ff05b454c106f82db1a0202862e2551a60ab8b1838e207791a4235d069711311b1a987f0a8a6156914b88880988d13695371c10c63713284433b34828ba1123012f1c42990dc401845c67c013b2f0dae201777500ec6179742363532840554c4c5f0983b18084694690085f63608c84214b4e5e27e95a54c8c60c6846632114d0c1429750913b2f556f13215010febe3d3b065293f8041a3fd48ec140899805d479554d0ea053f0beda763a876da2218ce2f231a7d4c5311071915438e0b6833290569063537f3a8ec31a7d4cf20e3c80e5e17c98886f2969234f)
(k 9 17 0x5d1d98d821398c5336e08c8c63b60a04c12114cda2ad218e94de14baa04631b7048b698d1b5825329402757304908c60894b050ec4a5045bc4b08979171a3a8eae6528490919820cae8dac1155bcecc60392c52979269e223792e84273792d8c4f379d852ba465fd1b40d0082982029b40455a537876ea174c64f9753c1c9636888026f3a83d752a9b53cef3464c1318143b5506676dad2154ea06291cc1242319a4423e982a7171a0cdfcaa0ed7c66da670446353798383b7f2a9d40d3c148c6de0a14835d43b5543b1033019f0e201530e29edb822486602ba0093c27008384e4f751bd54da77724fb00432388de112308c067c469d49c272f08e4e110cace3381b6a79d85236a784602ba0280e10a591b1d68da305c4020f28603752a8ea4f6d3bb91543b6d69771dca563608c62301148ee6322c05831a304ec3701810bc3b75046941111812c6024206e5e022585ea6c62a8024b757760823111544696528603802a6359ddd4379daa982da2b7a0c82f1123022460200423528c88998420453dc43214c4e0e0bc9ea6188bc8c44067c21279fc0514a22465206eda7e17ee56223070660a1bb688c44057471008023217b1a32a6004849e0a0c8bd508cc84112f9426f1a12e84540408809c411194f6dc1053b114f044cbd0bc8d2cb10c8020a5280a02460ec61fb))
(br 53
(k 9 17 0x238a8a5a41a0454a52e207b0271c3198de523200d7cc63717cc65231848086318c24bd821702f7b6323982331a00b04976318c63a548b7c589871c10dc04110dc04bc0108d28c1191226e026982722c6de02686e24f10c14b1d287f634f790ecd202f63793d820444cd22960b88dec11a4bc7a0237a9413349794a4f3d6353050712f27b187b6304c52e20140c898a5c58e94634f7909e320bd4a2629635309e321493dc4442f9d8735f02ae8521912232a6c6021f90ae20c9740a023ca5d42110530a0682b8a7e0838f252838a69489a1a5e221d8343cd2a44a5bd541bbb881710ce0821491a634713d0851abe14caf826e026d8760fc76fee6be5302ee27a9eda0e29a220cb782971530226f5504f14a688b88050c369da7cf40880829794f9ddc40b9493c64cdd44fba8a60c88d280d550342a32de0e27a373b01a42815d013931d82b78084289a980e0b8982a4589a9d287610a041c65028546e2602028977b2989b7b18ea1d4edb433b28dc0a1db686600c5cf5d405dc0c9f8c309c2b89b4053680a21408341c028c4fc8117c85b44426021f832a6df82238dae238a7c717900cf45c03004c10d05070f4f63db78fe6538b69d849ba80a0ef217114fe7)
(k 7 12 0xaade5d154111901432de52ae908130882853138386219028b811ad89cc4467c298384622408849c19dc88c1a37175d01004ba009b45c331325bb846014041c0ddac0b622329417b102a371719331316226234b630b17101cda970a06e2662028380d05530be332106e7e1b9880c543d1b8bb680813056fc102a0107034190088828da117f4f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch40 : ClosedState 0 238 (0x2000040804010000000000000000000000000, 0x1124b1118400000000000000000000000000) :=
(br 144
(br 129
(k 9 15 0x5389b194e02089a12f632695d2c44a2d8c099a66ac69645809684b350055a142025eb65a4204c919b630968eb62b64d3e3b27a318c2f1f80b04098b58c631d9127e16e2cb405ec2c852c173019f84413691a5ec285cc2d97c98096908d20986511b1a8463009a965a56c291791382009656c067e820a08d8c23529173a31b068c4c0552846a52f6918c4d082934d0c938a31ac9b1899a644192c93613a327c0cfc630f65b13c98084724d8d6c1327a3004c2030c6261789c064c84b54c25ac81a11a5968a313258425a4e0bc6f0a51916a32d331652da4198468c6900c8e963300c962311594885c97a2cb903212d29550766908e858c499386822691f8d234d08456c27044fc2d844fdf4284b56deccc08998b627044d234ab8f634ad9697d09183348a4a9409e4cb42f69a1532844e3b1ec652f4896b18081a685ec7e021904cd25763c151)
(br 115
(k 7 12 0x178080120c4e9c2ca6b493988145756c5d8327070ba4e498009fc6d8c7f59a72f1fa9857898ae0e0322118230109c119489c0574288976f360092c51279305446512f637b1a4c60698c040302716c62a0e5a5182d4d55298469d519885a0d9885a008398091ce98cf85308c238331015d2f11)
(br 150
(k 8 12 0x380a83968a20380cc445643d11ae85a054234b595b690c414566856c1456cc40c11006026d5380622627a458920e24a98a6070a9440cb4bc510394c072bcc4044981eb4fe29a0413598c6bc04232bc1d2e44012589b3f9184d4c4b0a8382a0a80a896b18036d1889601e14a6e2b60d4a20e4b8426d9d5192ea2627b821e82458c7b5e02c1512a9020d0ec71c1164075a38806765e7a2c4268215376d77)
(br 157
(k 9 16 0x51011470418e9dec2300b6c184e24d740400aeb68db8200802e21383602c60046c1b5fb8e0ce8fe01590c6389d808026300cef05444990836591fc9d01530c636592727704c130525b504c1368c602a34e62189441c4033a5131c13f0a2fa24dc54c212888c1c7d00582da078300c0dd041406fa1b801417301b3b00b981b69f8368f5743d012108c7e7ab695e0ef04ba6780b99ea085223054527f4d0d22605c11b44696042e6da230f4476e39bf808da23029dce8da4b0036d01084b129235d12c463d3b83284060a63d2941108541400ca4f554329a4054a94a08024246b2008d276a26222189ec713dbc8318ddec05289ed780837554b0a73d1baa83d1b348086e034b19c96a7019b6014046ce27a76daee026c696015cc4e021181554499cc4e02a6318c6021992c271480918231119846034b55004e601af627019301a981a99948a65d31898c6962ea7c2da9ebca76e39d68c676020e421549cb62841d8c7b318e26353930020a55031505d5304d8f0c533c87663273304eb20280cec0cb1683a7276301512d)
(br 87
(br 185
(k 8 14 0x14c4600b46935306e23a304246b2623885931210728ad80e408346e62388fd4c031f86e62db8209c20b88d4a382110714ea33b09c1c112eb6c185d08ad80a072900ca67bc13f08400e8c23592888ad86918d3e0e664fa6805368d944ec9c690884d1134d1803ec14db3a2154e8c6c05089e6367151c1313d00c5d1489d8c033d8f63d93b1a885d5b0545206618a44e5989d4427156307071935b0fce25227532d1b40700db46e4e5884e260391944513d84e2912b26262d53254ad4b0b75aa6569383d080eae139db1c88491058e8c1e8693da3310a44e1690855ec14139980c019d9e891af13b1a88a3570dc673d1c40f040159c627a033b6d77)
(k 9 15 0x4099caf22298a22208c08356c3d066ba410712c0700e425aba462446cd22d06c5a112120829484fd189a3b1b289894e2e8ecc4a729cecba0f0624c8ca7630394cb45301c036d3b91271b46d0d0a61cc0c1cfcf704930a807461b98c2928c9c14c418e459c6713bd95e62a2339823b00a76c11b3d24cdc06daee04e44c1138033d3bb04691d86d3e01bb93d1922423389c54143717582c61b9c4360a08919b221328cac63712c5894888961488909183f08818841b898a8293fc231b873c13dab4f420888222b46c9c1bc13d9d07a113308ca60ee4c400f04fc38a4d6c7128d3a7a519fe08880524eb4ad1363910141302d1829a30324431c8822e2b626d749e4cb54c1ed794c44d0888353dc10c4a63ce0c624e18e094e18e088883568ed8e4401948665d5b0c7064e5a4216c9c3f2de084463914100c1893863827a2a0e1d8765d00e449c018de0c4e998ca9337311ee08313b2597231031646600c6f04028d9c4ecf419c182b826eeeda0fb))
(k 8 12 0x89b45408aca583d488554c831e42a5a96c61989638a99682338a98b2621680e6534acad889482d712586933146aee2244a371574b1c43676daee3680dadd4e8ca2e2039b52c1b01c62c601cfc63036223b03a301545c4f4368693136d1945c41b80db52ddf041384215c1050235d0b72648a0b189846bb19844a411c15318c69c10a49108a5908a72718d2c52820e2e8061da0bb83d29d186e0782da12d6448922b61744dfd4c4883a5b18c6319754c2e918880e96520380e6d590ec7a2083b19385127258034b0e291033b6d770da764b0a26d0329b88031bbd806daee1d98c072982a5103713dc1cf35))))))
(br 148
(br 131
(k 8 14 0x75290a4d403189049c21828a41b312f00d19208c6640d934f104a26d0283980cc40a22089018d00525cc89034840db4bc6d0da0600db59c10cc4db320511014f07f6d5f12c8c010da1a4200a893c0c9cec2902f6ba90280a6a29105fc9c188641fa01b2690fb69414a46b1384e0d98918360a0d48ca5fce44c84ca20db0ca39a7f8b1444f13818befe6230e8476392854c9e27190befe524c85ba153076df8da99488645a884ea9c5a0b39423b27050121409eb50584232f184c435294b6313c4f2906a46308bc6ac6261a905fc0d0067606918849c529194846294f110fe9a1fd349c02a4948fe0841fa2089dfc4d8ce41093846524f6d5d)
(br 134
(k 9 15 0x2a9054020a0720ea965c4ea44b898e6020ac60a92c6b1fc64530fe321a45415355b3e308e47f27c154d74044d19896018b08e5c534b92e267f008289713008c8a6393f8c2392854c05758d6c4b0c6760198dfde430a59e4732967cc673164a854159f0d27f034ec05e459318e29f015308c15069fd64013fb19c828a5068e2ea38bfac83b050d4a105076d67152872474e2646a9c464482bfb18c6972e014c6a63914c72637f184733908cf6a602ba5e00c23a74f8683a27ee405fc1060206be3c8cc29ae46c9a020b360b2a629d1a9af30a25cd153333c9a97235072535d05012114eb61d4ccff2e08e9de41d69c8cb71fe9c02d3b897a9a08fe7309af206004233553b7066793f9a8ba022e8020a35a50d5d69c5314c04f2539e4235300bf97872294eb2e009c82c5a1948209e88e9c3f9194e50a6bacb8fe323f8d4a4151a82b4a134a729410aba828a733124f4461042afe321980414ec528d44c967f0c8a4133f8d420898569450d78bc04158ca7294146a52948424491aa741109a89a831788d891495a4d8b41176335b0cae4841404010d4972d8a63429a7417f5d27)
(br 135
(br 97
(k 8 14 0x1dae72c82a321e4d4a469a84ff3a3fc48ba6a2626974851a84e03420a2e80419028aa8829410fec2a54d0ff162094978fe1492cd47fa5972300421152882a294e852b20aa8d4802132a4a473210bd04a34e0a6141514d283623010508c8b14cd85c11d2a0855fcc47d19caf4b0145452338a402b3998677b5d018b0a429db0d5745c7f12c847f290a667018b8d25cba25e34e7121194802291182a38d4898460a08e5dfe2c291ce5cba2f4a8608e945d0540a29850f4ba291c414045d148169624008297425c288ca4d4353880a2a1880a8ab8338092c667f8b0ff62579712c02258d22b5205cbd2efe6202f4220bfd88660cdc45d5c142b8285e794b90c2e417f291d)
(k 9 15 0x7a36119789901266950c710c8520d011aad89a2f2140b4a064f40523015ac8511a5c0b4a0ff0a4290501a02291049dd46b1a414013f9491d0885105d4a5c411cb8990119084d20a3aa149523291129c75052ec69855b07528ad8225f6e7f5f2a43a9482852fe4602f169353d6a5c510b889e98897171480a97148c4bc74110311101171d4534d4b81ac6919d42e225286b23494a02854ea422965c7f3127015a4431e94ac82fac9894a052940a2ad2269527f952149b4a2149a860a52e2029a452325084e43a504307734ff420a90e962dac513a87417670f69c597f3109a115b1910cfe520d2b6330345287420bcc4d20c45c5ece1345ca21a134c49c8c14067c1783484528424da7133f8267f31270d54a029b5246d59291fcc3350987b13d0828fe052f8f4c4a50bdb47aae04c29051eca74ab6142f7321e8285705a51743015d))
(br 139
(br 117
(k 8 12 0x278289e5d0660d4f18544c486368da920d828e9d8316127874511a862c24f1ec741fe0520a9e35d3042c24f21805314b8e8db186229055b415288280a6d3502a51316100652034c411298512eaeda22434153dc41b18d443a7f0c37e4c8fc6c7b6e8e8619931a883651033f988c6ba5f86c0d665c55c6dee8eb681b388b84f31110fcae5787654d21086c9b108e944c43f06ca2625c8c47471571573036420442e62a205f3454110ba78682a06c546951311a42a06d442a623a02a51697157670501)
(k 9 16 0x75053483ae1074e2ae218862efe0e8ab182e1d20ce238cfba8369fa52912a0a0162c2ba0805db4198db9480a01ac84601815c67dd43adb80c631d828aa7862290a46b0161566e2c6144b2633e6d862c77e188a22905c671c45e14167d5c164c45206c5c1b06a7854167d343fc587f17279889e00d0cb921988319f5717053b06cbf4f9648b0b93c6cc5740429005015d4f53086521fc5105310875e06020a6643a91829ce14db818ea0152c187f0116eeb3228ae45975052655b4a62019d54a862e0c4040d404333e0a48d6654010645b80989d8022929c6aeab3320c94e35010c48e94bb008860c8ecba0d80988bf4170345d2900989182a78880c565d4d219cbb06389755c045c1725c7417312e948660e92a0501c1cb82e4aa64c444992480c174b8e95cec055d4f6d0d456a5f4c41db02e0622b21a83fb0c58a6b52ec636c054d00c44041481a94278882accf81720808029e30b180261278182626ab4cc034aba034041980a193b01511b40a290bada1a9e1d43406d29d544191506a05592eaa46d0d0aa7c98a519278ba52c58689e2a2f062094415033f8368306d045d210cc9a3b150ccc63b510529cfe288540d840860ca2760080a4229597506c05594183659410c6368315164d24f8098d469402a0a033e2482a0606c0414ec0082ae84aa94369c53cb818520d05594f3127))
(br 146
(k 8 14 0x295e73068c976240198846ba423a9022de64b7dd0d014ba3173011725c731fce72f121722418b98b8080501b58ea02809180696425e071035955118a7598512c466a14c150a188b79518c691808067d53ba8206146b9ea5b70046aa573171fca508dfe9ca73fb9854ca80dc4965286226cab8828060525a9554a7448fe051aac9748edcbca40108985297105c01190363585294bc125cba29174522e0a425e279c363414150140468b88d446008294906791880595170db70b235069485938804a46b255c43414192c9c5d420aa5d441292a40a950d23a74f)
(k 9 15 0x13ca15909d744b065b7045d348a4022f05d1a4e46234a44b00432db8201a152117582531a4e060292a8d13c5e275928f082ca7ce82786ac93d0800c6a95e4259b407043f8140451a52709d3a5ee65b9cc4e5ba7852febe1b48473469484190b6e080d39854842cc694938180a414ff1af200c1669ca4fee75e1d9fc14bfb9ce97806148298483289da0a1485c82fe0208564a2ea4e0b32a52027952935ac8685975a916476ac94804950d054f23310a4712c988b213d7cc47f192e8ea8518954a6340c8fe35290057624292e8c4291883e57e643f988647f004966a532a13ca312358018d27055c4cc140c80418faa652ab2d64c8ff1a4e188531a2c9466444949fe55c78414421719761aead6b22c8bebb29ce8525d1893808febb2989c642901a2959064538312016142786a1564cdc461165d55a2cdd83229854ba12dc310d00a138c976245d5b834840106a0c4b350f2af56ba8f30a215025fb205c55564a634192e8a56e40903ce1a2e09c04199386a88620509c64540c010a403363a8045c423a804fe109a40d4f9700cfe62085d40d4f0510a01954d831b70d5cc8469170d40a9e52b2069fc2701485d4190283102acbaa7832310842e4f288280cf842508153c350153ca405015d235b))))))
(br 156
(br 129
(k 9 15 0x4e4f7513d541d92f04694f1d002a207504c1437d05e5f34b1b041f9a44113530fc41691d2880b281d01005f44b03b42021423a46c6266e1a5542727ba8ea319a5f4c1319a594694f12c3489b18a1b313da404dc75ae2c3189811a7ac82a0d46e4626c62e1d53cc63a875acec63608a22ad20eb6d22972e09ba62b437c18ba10109a0ba18dc0457488dc914d083426a35d8b18980ba18510ae09f9823b4210c74f6279f0637b01913b04c1195c6e3a022b83b2b80b047504609225e199d866579f0151027a60ed08c6ae2ad20a34b042345c04651d84c2ac61de0a889eaa0564476056442e019f866153b4f75244d21f8b9223a9fa78494d2760a98c8aa1dba8c61d938aa691da7c88c17d5713c1da8e09f8961a564769e1ac3723131a516174b631a437069d8b11ab186985374bc11d47)
(br 131
(k 8 15 0x372b81334abe3886720184c80ab9bb68d2031b8da5e3a86edaae962a8867210c7b3d0517c26ea0210c06ea219620d03554b4d04c1baa8a8a24f1443d1ecdc15dc4e02138431b80d55dd2c0bc05f40d624d265772746a9e0be2c016927b9af88c150d45e4e009462f8d5052ddc1a83fc35f014f036d3b1275a2f0d45e17a08dc9c28f18a68237390720a5206e0a32a8846208283502996dd26a35a28814bc6c46f18a6823d94c498bd4eb4dc4c28c864177138284ea276024b630c2a24f14835231058c46905845e6e2618ca4a21b851af14486377b6313390a21a0ec8d943711a783623296d5d)
(br 137
(br 104
(k 8 12 0x90a6122d1a030606a762a0d09c7226508833108615837b3b3480828f27118ce46b068d667825c8c6261e9c43dc1690f4f26d9c71c7b1ee09d8083493e466c611c4cec3b23a243bc13182a020b826828d69854b1d1341da0855849e389a440b8a689a0985624ed2d54131065eaa7101db92e70c5c2f131c466329797eaed2026d86a1d00e0ce25e1aaba5827c1a48332fd069219c2b48086a2f80802d6854bc16d)
(br 160
(k 8 11 0xeccd8205c2906a1bd8437b3b01032764c8f6271701004c11ec4e027609ccc022e1aa214aa8270f44e022e3d9e455271ecf227013b7509eb20115c192b53d6401c19907b6e41170ca2b9a8b8be9e2653c0117e309eca06595d44f1e89c050453d194434edb4b705e5f8510c2e761a1c4d44d1dd68f30a82082e24486a686b14d881a5f4d591e4c276aa0368c351d8b8192baf8ae3b35416d4b)
(k 9 15 0xdae2144da4e2e028270138a886b01388e8b70ac286457711c4d6b2dad23047428d6938410c8fae3ea3e8d54f1a35acc621a8a89e84350746b72130046aa29258994ae138c13515a1056d3b0aeea1f7847420a551bc21aabb6a582a69054418905482d2fa0a83b258ac49a4c100802da004edd53cd48d0da762a9b5a604a20d8da76694f06d991b4ecd29e82ca009941d49c05821a84c1ac102afa350111a9e0c93d0595b4ec2a9388272c109c9d388e8091a511953c5915c0455b5a415234e12ba083a3b2c9a455f4411e6da2a6a97b6be3e802ca151c413790d67113390ca3513010bc18c19c4cc15348d44d2c743928c1d1c89c5ccc1d410cca4331526cb3410a82fe3131ec4e76020a389e44e06cd619b8db9c82e2715072f6711385405458c1d1ee9c7b1704cea10594ede42b81a775e104ec74750ece84c81615e43ae216f5e5e5d1f45109db8141328a9c0a1a1a81454edec043aa0882be0a47b32808282ea20762c2e276e1c44c7b179f3905c41069d80d0d454ed4704458c6fa0b8a4d4743e85cec3b577513476aa96860e25ef61dba85b8558c5c7428855ec65553a93899af0b29f2653e775eea31934765d1a49a0167cecbb8e288549dec49978d2660171cec74043506c157b0100a02a234866013b1dc10047141b6ccc052a9c4bca30c932e2ae349066630874eb2eb23492a054c8d80105034d5c7040c88b4be08dfa89b651a9c66420b28ca36920bc660107e802651b053b6d3d)))
(k 9 15 0x2a3ad21ed8e9c311642b8c6dc2ac63a2e14a2ad200c3b8e0c45c033f33290291ba502a17a5c5ccc758d4c0dc562cba178053b8b430768657750c65e570d20a763a0dc3b510ed0c37158b0740fb2e4860a370ae1d43b70bf3162e6208b02a19d95ebc1493e28814ee2c055d437b0634fb28de2c9f13ed2760a291dc7002ed999362c651b8a41b4f828e80b852d252cfedc5988028b9faea98088b0abd837133480276328020a935114b162e01534011b9d8a989384e4c8622e5214b48173280a171d15e152f00dc55c045136cca62289c55c2ad27641994520da0c0575b4009882a05c1b15015306e17136362a02620a0c4ec0299b89162b8285d8d82984c40544329d8653b610a2ca2646cdc040b802336971576d0378b1882a0a7e690d9651bc58d9651b9882faf6d02b720a87edd17311b828d8ed0a80a31010b8d9a58c005ac01050a241056ddb0dc6118c05acbb0dc62020a31fd465492c415b46cec770428405d429a7b68da51144db4e28b28a200b6e18b85127074656d4f1ac173113db4046d3285e1d05291b074a26d05c6551279882e4f0294b485214ba8d2296d1187529434b03a9e2909e622910c1404260c81405290983a5106453316509a360a022e2943ae2191480a1482e0a4f1d05ca24f3101699f005368b808861eb694ae916052e8c40528cc80a2e988b8460b8e9620b988294802db89d52a9875041d3743041691d2f1381fd144a641944c42bcb8c457051db72086222dac74dc5c4c0b8dc37233106f160dc4e5c62291d4b6339))))
(br 160
(br 134
(k 9 15 0x6f4b6301a3239ae9bc044b009741705e848ede5227e94149993f4af226974210a82a21177302a760b8567c349929010ed3e008b8c62ade0a029fc02ae8083d63172ba175269f1eb993e1a4fb782808b83d5d122a31727a2e02008c6017115052f18c023f18c3228c0444f4b906b887a17ae87ac617b8821b926808284d0115e79a72f36c8ede4652a6164330565164ee1a1a8640a2858c22ca27c1b538658c148b06d3e0a1965730795b48c582f9f0527c76321ebb8680a88426f014331794ca517888321982b7909dc3421238763c98435dd2cc729825a6c6bc80d3d259c45f0fc96421c447c2210d8d1112c46a5bc83d5316c963f8d112f034028421a9a234a0474ef22cd689f792f18e17ad02eb646bceda7ccc8516c2dc2a5ac9725f23116f2955)
(br 141
(k 9 16 0xfebc430d7511a1a6f052e9025941903460474659289e84675b71bd78b21ea890c34c40d0a8da753f0050d754301aea13442890d0fdbc14ba6d011716c555d20db40d0541aaa37d1a1a1502baa18850aa2a7a15604368c150aa7acab241877464186e134f47ee63686d19476428b99024337144861aca021d60c118f5d496b2419445111ac92dcc551560ca21f92c7ab21a12d645484c4bc8320c2128d392c268c26f591d8c8de0a2aaa4191c0a1d82a419b19750fca71d4fd6441b080575b44d2ec76028309aea17db405645194475833b20c1b4106cea6d11d180a9f510108caa009546d37642088cda022a974750cf553d2f3ba3054815d83288552f11a2ac231db4045f1e81a152f75596500283289d8a2015d1b4021b57c152f75592131270352ca7dd47555154da53bad19f827a5002ba42015720213d2a08a52308c060c2ff81f6270970a118140405a51c402052c5567e6c0158c0d181978442cf8d28d1ab70a118feda021549b29c848ca33db73f978ca32a0884812fc842412dcbc4f4eeab262529aca99f0bd064288d64c4175656c7d0b8fab61beb2b71b0aa51e42312d656dbc538151a31b70f31a310d2f55085a71aac86a5908c7ede8201fa2c955bf7d460bd64c4552ca7c5916d55be3435d50ca457834f46c8a4c5c401052e20d9c4bc1bd1865a3731c47e399ea087a4202620a04e66468bc34426219b88c2320ca7a621eb987e0bcc4f4340544009f8718512cbc425e8150d328846c330688544ec329b8a29510b986e210dd9604a3144bc195e8423651cf0d01316dc1)
(br 129
(k 8 12 0x9618c33223f5328427a6b0464b29f086c60a50d66a43f05402867b3b0505c91150b6b2474b077224e0296440c89da78a725aca8c4eaca64a51708d0a594b4329550766a0d5ac0a3fe706a9a3f270d44f9fac87e4ba329027290b8ed643b1f8ca781a1512c1579c345c84192a41186978d61a9fcfac859a90baa8c71344286979574ebcfa96520db14eab3f5eb352118fd2e79411643be7154f4375)
(br 131
(k 7 12 0x29d32318c27f5d02a620aaa9d9383ea88a622efebc5e36c6139d8083f01b2eee0d4041ae1bf8c300d7b08c30cbfcba78890d86594fe0d1323f5f01273b0460d5fcec9c9ebada06a42da5692ee2850977106a68c276aa2b98606b0a5cedb5dc27634b)
(k 9 15 0xc44fa7ba8c627dd53e9c3ab884f759f17052388a2365e0168cb21d9746d3cc41d829449f75171d4ba1d8ba511b31610141f8d8ed441a9da7dd71c04a70025216534296300a78c27f00978fe309d4fe146bc04bc02bf8053e9c630c6011b4f993113cfd4c551753eb6830045e309d44105eb29efe26a5c7f2f1ba706c019f184ea309d47502a7bf93e8301a73b31271c45206c152f09b0a8846dcc047100221734b89c5d291b4f310502f30989d80d31010cc1b1d80b8a8e0800cc85ca4174f0c4834f970a49e138049f4e175d0533101051a95702906d48d98b8e09821666c669e0024e2652ec22fc12bce69729c9d3cc46c316082a2ca046aea011d572317f4f713b6d1c438a7cb8977175608ea26965549c068eaca290fe4e294f596d07b4f60cb89caa1492e2900e08974f596d1b0eb2e1d5e40582271b45536bc8eac138c1c4f53ea4210d6d971d4aa09f8352108698e82da4f4e7609c044f28e085225c645f308f4c4270c42fb8ba9fe5d3d64068a5c4038215d044f610510d61082fe9e508a24127b8bacb8824e76db320643d3db8ba8ea38806d4b8ba94bc87b292883d3c86ba808a382035441900ba8ea2955270052e609392e2913a0b68b81a42984792f590f22f308c302e240ac8f2610d4d2145e09d1d06c2761c40235290bc6a1a0bdac35afaa85f0a429c4cd64290692e27db0210d6b0c21aaa8e04389a920cb91240ac94b8a68790d06ae283970beaa4e76ea084a52e60a742e165d65c013a94a08829d4082b8dcd5c65c210d616d4b77)))))
(br 108
(br 168
(k 8 12 0x6f410443959310356f41022b23b310c4da18c0855052980a4645a1b78b90818ad8892205c64da4105d0c173111c312d22e602205262c9088846530fc5f192a92c55236f41038815556ca9171103f6b0fe7d6473208c8be994b0cc9925cb88222aade8652258a1029892e2594a09986d3b0043b6d990852c0842a026d25d78e26d15d2e5d8457a5e6401084cada760e95e97592e49b35214b12ca5057c1dcb8576182a775e29010e32e720a4ccaf14a68836dd78432e760a614353b574b4377)
(k 9 14 0x278bf321fd7c42154b5939059af035e44b275f77144da0fd94a229a786606d6811d280978bac839712c82e033e288a22e3f9b64cb88bb682e510cb065115273b3d17c2714918bf321329cfe961862723a79f03b6519a976e12c27ce1ddcbfafbb82f9d827132593c8e8c13c8c96b609d7cfd6433028a49e3ade0e402a59f09c210294eca2e3f5920caf011dc731d38b68b24e767a820763b8bf3b284b77298b2329d9ee6854aca454c91230ec7727d493e3b0344e9f5928b29ed384d2c9c92c1e9d8082f8f6bc96ef86164769e0c9c496ef2e0b9042caf8f4549dfd84013786f190a672b201991bcec009e8472352b78b86f411643941b134c3b25b082e392980859e11d99868de03fe21c3274b3c2379d86b28463bb88de76510e4de3b93c19b79486acd4d394e3d8aa153d172984f86898ec043b8a5c429591dc4ce40a42a91a7acd484c19a79db7828730100472b22bd2c59390b2724ca5cbbb81daca7b7bfa1810cbe96ee76198eebeb21057c578a41a86069ed38089710ce5c4773b10cbeb21391d4810ca5bc640d138085f2710c430a868833d27013b142a533092a5a7230a5a7273d25c3d276112e6fa50a48c4909e94f4be82178026f1701a023937d3a1acb2946008f454011bc52663d0a402461e8a8b8de16d64a4011c89cf4328049c37d39491a081938bb8a4023b9c8590cc332355296f43052d))
(k 8 12 0xbc013920ddc3a17b04d346022265e04f0c043a098c63a3687406045c348e804010be0c0092da475dc5411378221b4e4ee0fb12cda318c65d1339af23516476f17064c6379541c9bdad8da4690d30aee1a44d8d2c3bc28622634975b40604011dcdf0a3baa815f0ebc6981010640382da2ac2378221d378b89604d94010ec585ce4298762c2edec60765c133903b5e022a8763a96ee1dcde2604c6b653b03f8b6f011dc14318c6d770ec23820c8ec3bc1651dc222e82f9763391dc3b8226348231d63608855536982331d8ebba5805b3188da05608aa44311124436e088b98393494c4c63231235e5d6dc30141))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch69 : ClosedState 0 238 (0x2000040284010000000000000000000000000, 0x124b1918400000000000000000000000000) :=
(br 101
(k 9 16 0x3f8380a0f098a60e0b8e99858251d1fc1c070f03c3a0643e044d140e8fa081e028645305c740551330b01c191d01981278387a283f0e8f83d04340cb981e029441c7c2eccd44071d00e3a3216ae0f2a61a3c99806533f01d14330ccc62603ab81b01d6c32667e3e0668331005331b5321066363e158a61a194141a09c6c84cd442c18c2b06c4d3a086a0d511fc6663085142f4fa98c6532705fe850354c8524d4e647faf5b1b09cf20f61b26068aedcfe3d99ad866104a34e5e2dc981b0ccecfa98271ac7ccd8c275060b932151a28988a1fd6d043989ccc39c486a883878486a04a88123e028d4a20e044cc1a84898421306a880b93ca2660a0d0707e665890a1b66a6f2009cc424cd44848502c13ad89a21af31510d09e1396cc42d9893c7c0b53330424d3127853330b0d051b13c211b014fe108482c4c132b020ec88424af03310142d4c028d84c7c851fc312782de94c1d241700a667e3c817a93f988a2458b828587e174509256144c4344b892b62e5105071d3d0262b3103456ce09256213109124310d0720403048da0c0913e3226a6098bf193f10e0cac09b887a1aa205c643f0b988e82b06988863cb19282195caae41a05c0c27631319070b0240b24c644c1f50c4c1c0d0ca26323a2ec13193f0654c0e0c8e95a2812108640c04dc42409058ca9816095110c190b05c0d4f31071115)
(br 95
(br 132
(k 8 11 0x2fd883442961f4841a2a0a82ddb8a8582a861742a860e408661a06a589765151d1312a490684c04ef90a58214b0981d744b018244b0963a3f211ac4a26fa10e0c3a0e2a563e8cad2278383a260be4a333f0386841c9908fc241306884be071cc2fd08ac842c10be82efe3a96da08502260184c1d070d24c298fe042746499084926470181b4e1090346264093c1d7404812fa0d8bf422b9d214b0f)
(br 129
(k 8 11 0x6b3288fbf3315944934f93e12a614c2419b582e39dfaf818f89f198bb476315945f43eae0f94465098263fbf056b609ce8f81a182e333193a4ea19587e23c4e74bd2bc02699d17e26af3f9f5316c3e9acbf7e7e1f8263f254fce8f81a0ce4cbe26cf9f84d442c0d1282103104b65dafc0c8f533303f16215f17cd65d9ad7469a999b189826209094c035d94ccc0690842510b0faf9f81a35af44c425f4b0f)
(br 140
(k 9 15 0x78660a014868173070cada056909c4c0789eda51c31441c13b105c172782806a2221a0bee20e2ecdae22603807036d01c26664087d7c86925880c0f944fc5107730d571b409ad8fc5129804fe1f91236dae60a206da53110d0c43f0f04d4c2739b68936d8106c1b3f1f0041a0d81f7113b749a8998483e21042da2481e6d0ed89983e7f07afb983e0f0be7f730983c7456b60acda2e1e4fa5f06878beda2b210291b3f1ac148dafce8f8187309838bb1b1f04cad0d2c26a385605035445c4d49806436b0841b867e1982e0058c85f433510c6020035e073a2180d5f033f1f0b60647002be333f0f0fe01bf0ccfe0280ad80d00af9fa98d832b9cd8632614c79030d510fa2f819f8f88806bb0846600c7c42be1e1f48689212b4b1724caf80881b915a487f198d8282228844cc341d74131b5fc399442e1a13030fa422b14db41b5110c711098df46331131444cb68d92cd220cb60627d36e1280151368036d991b00db2a88bf19b289442da067e36888627d3451211043a25327506da2bb703139b00c2744c0d12560084c235cc22061aa2318eb582244cac0b8443426a2051733f088691226da060fc511b088683fb34e9083ea2e76fc2226a615e2b137d439f02e18c4da5f41ce243446c485c4c0c4a92924890d7f0715)
(k 8 13 0x2389cda962fae9cecf41944cf41b68339b35a7c145486082da962897d26ba368a2d619c9a7c54fc1480cc66243070f6e663a0c3341bd818f25ba7e754c10ae813159d630dae6530a38e25b998e4ba30300c519440cc5ac6d0acf9f8487e4b1758c1faea98ba4585d2d0c0a60aba7e0a5f47d5d430ccc60145d455c1c3f01a5201a5236073f16c299d434b08e4f3117d0c073f5d030276e25ae41a522d98d5c73298ca0601b5825730ccb6291b28839f848f8f2575b896821ccccc60e18c7eae0c6620200d7c31631313a362fa3cc8a60313d7cfd7406c3b6266799f516035f4b1f09c28bc8fdb4270d607bb3f0fdb4077b7328ca2b60d9240dc987f3e070d0e21b07c4edd2607335303e5d1363090f))))
(br 143
(k 8 13 0x5314d243983ab84753094539702669b72ce4d1d14549f04dac9202c9b218d53e0e624fb5807e328b6d98310bdb45c69b6815a45b07bd3d01c162fe050b228b9a43502838d2331162e164ba286a1982838d9e82ddf51c62170b036424b9289e2cd7d1cb32569450940a0e2ac60f297312c5b4f414d8be8da1e42a622905c2a39dbb69e9a80d0d5a46c1c210a87c3d6d00d6b0c5b5cc31106e6da2f52148520842ada29695f03f6221637d0dae6170abf8581b5e96316d60daf4561586d7a58b5b98d25e958aa380d34f0867b1a31a473b1158b8a15f0d90b6a292e1f9e4634108563162f98e5dac7d3087c10b1a0a3807208687379331631a3c984847d1f5f1266121456d0f4b)
(br 149
(k 9 14 0x1243f0387e66021a9440d158847100a8c4ad84b21005458c0707e1207010020ebe0481225949441d6c25a48040107430ba4b010256c5d25a3b18f8024ba6d73013f0da297d052e20ef20353c491c5e4a4795d0795d7304878490fc048f1a248047e38bc839be1705e348d03b981b6c48666310c69632b067b73ea18f82b3f2d856c6069cc7d2b030f12c7e790333f01265c49606db3a3188611ef58cac249482e795d0700439c49598c214b0f0931a0092d7c3e8081b6c183c86dd85d2102b18b616cfd1cac5b1b5e42f8aa3b88126d068fa6d048a80a8858260491cfc21a8b488e00247097b0067e1f121491d0cacb30a40a01a38b976d2c602404090247c090f5b06afa1f06ac62cf1c217d030f474b6f124c29f2ed3ece24896023e23d248f4f80b681a631596c15c7a485d0d5b63c5b9f01073d)
(br 155
(k 9 15 0x6ab117d1c1b6c4cc0d1b6ee146d01f270a8e9601f5f474b1448a2a288792d944cca61e1a84ca6331f03c0e8a12e2144114d5c45fa12252e8211a9e835d308a6ae29f0910c8a4b762248b26049be7d1cac0bc0e0a088f83ebc4981c0f2f00705cf33036d0c43e1886239b387c154c0b3680b531cdb6043d6714c7c24299146612288315305429e8683351038bf5f17c0e66da452bc39988241c3d59c3380c14135f7ea67a2a07a0a0f730159c05078663d21f48f81f07af831050f80a0700609311fbf3daf04c19ba4f414090f00c0e3ea60342a161f03e3f8583d7c0b0799b99d24c8557c0373c44cf0b33c7ccc0c67b1d3a16a6daba0200e299143c3e1a068a6026612114177e04806090b51028ab88350084c1c13008f8472e826248b239757c8b23825143c14838122f8f4a47c22a38243eec9301c1f3d09062090707f681a0880b583e530a0542c3e06804078099834be9fc1e16bee60443e0397c2c3433010328c2e4981bbe39af90a02428ada963603a7ca23301c0a0242d4454049e82194af8386a1b0256c8e3e1880e122fa387a583d10c7a3e360a2be8e0542c058397c7c054170cf46ebc49a3bdae812079287a28817a45407af83e7aba174120e048f83d2c072f81b313d0d00e66150c48e07c1c252c218fae8129303d7dbdec04510540d259bc6b03a7cde2a0627dbc2a860274cd315e633e2a7a128359b1e81c2516ec0d01b260190e7dbc454b470de0c74cf4543d0d012b4d)
(br 161
(k 8 13 0x22b0d49296b62e856354b63007764b0f24b2eddb181a022211256630900e6d01004ac54475d82e072b0ad8c6d0341d2574072043c132b00c155f6d4b0b0121298d74d14b0f0344724ae8170b4b6d00e2a23ae88e96568a11424456d01cbf5136914540f0c4a205156301f6ed8c2c14451156c1ca21768a4a09573af450125d760424ab645af630f093010b007b98580af8279f4042c0c0692812c083447730b01ee69e028adaba114160e0e7125f0858c092ea2d784731aedd8781087f73150b5f0421606042175e05a3a2b6a58d80d15804354b03ad80083a58882fdd868a2071501c210f4b0060a003bb150d510244b7d3c87ae86b1f4a52c09128a958583d81c549656042120491e652c811ede2350d5d0f454d)
(k 9 15 0x2574f40112c2a012e8584a5d318983863009887480ae85828020b510f4014b1f009630c6f52c01128fe4b12deae87803998291422908781a15014058283845af0f5d0102a09337102c1e1501ca25787ae8a257828123e02839eb183e407c6216318784818c1c942c540502c121f3b40a2907633d07c624c8c6121e1883fb4068f94a5c29021f03c0b08905730f090d02c541502c00998a20fd0f09710109469ccc2c0915630333180414a216508cc05c30340fd013187aea98965d024f6660badcaf1581597b7030376e127a378de0aca52c7c2e808ac3d1f07174568a864482a5d1b024baa20042a130706c7c2e8d83e020a02454ba0a8340546bc0512ca6140a92cc512512b0b104330cd440228958821c4cd441c248900b78369906ca20e0946c1b01af00e02f6ba15835da00313461b1ec566a1203e4477b5d4b0f4d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch79 : ClosedState 0 238 (0x2000048204010000000000000000000000000, 0x124b1998400000000000000000000000000) :=
(br 95
(br 104
(k 8 13 0x4fbd198c21d13114330d858663a0da78688a693081f694a8e92a9e4a0984b3499af817e101702d2132504cbe39828d808c332822c21f8e82e652fa79285f3f02b3f25c6c080b3f0ad2c741dc3e64453f08a78683e8faf8ca0f85c16be2642ebfc27e0c43c16199f86502d7e64b90299c188857418e63abe96044c4310f07c2a160f82c1f7308c1862830b92c7402c364c1705af9f8d80d085f0b17ddc2259ddc1e15c5d142ba0dccdd2b115122616374beee0f1ba560ba4c4cbe171f022043c6c85e2506eec2098398c42c543ed2284ac13334b03e4514dbace6615be8b8e8ee2997c05331b115a477198ba7a48810746c4c0363f8d0b81016363a1a05cd21608b081e1719c2a170b1d259f)
(k 9 15 0x93e90802038edfc540240a424f930541c34cd04815242c0e8929e161844e1d0f41076ee074ec921e963e8020a11194017d0b151baee40878513b04489289d86808483e29c0b1e02897423b01054a11d925f457051d0553c2c46c087e2bd081a053b010967e0392c06ec9da08e8829e1ee6660e2d21603878171d4081e9e1a4755c078ea0a48773b0383a1cc6c0e9e570b09e0e08474479e4753d043c340edf5dc7d1d15c3a0e0fa04423e9fdcc2c210d8411f00942423a1e96be07e961f8a8581a4b7701e1a0fc2d5c50908ec210f4b0ca62045942c541dbb8161a24816773b4b0e6162b1f02258425107e76965d8a859d29f1d8093b4b77011e73f2b9063b4b5f1dc098106c223b0d330112c2a0f132a2090822e92248ed1e794b77611dc5f4105c363f13b12760b838aa78181d005337301ca53c2c109448b1d01d3c2c821a0ee040eccc3c341360fb409987b08489e0463c3f1cd1b76020fc0e4e9d81a78923f0b8e858aa991e07b08133b348fa2e071d29c2e32b495e1e0e83c1d3c4683e0407998e866711f8e20e9e1a009024a128fc0f4200c1f02e21f86671070d074042177d1d6909db82ebe40825731d074957204509f81c761a01c760f811dc810f4961090043a1d92427462b876010eb98b87661274fa49878e9763b01214b45))
(br 137
(br 87
(k 9 13 0xfc62120483a3f598a91e96ce0ed9c121a03ec43507a587e123e2b83e821f42e2a16082fa354b1f46a2a0746a9602df4b33515db675f29c7e034fd5c7b0eccc358ce1f3b333f09012ce1d8690abe0b87e7b0926c99b96723cf61d9f8f99a5818691fb384a92338681710a6d9c670d4b0134981158264987806a21a128a308ac1a0377c0fe8545c2c1723c0d1451a080b99031ec678dcc98848060eaf427c0e243a35b33b1c609a30145ca2048d4bd0515692246a478ea595e1d33e64029992a96e30680a2b1e36ce7a468823e20dc8411f7d264ae036241db13317c4a8517d628919c3e3a67e217f9ca112ce84fa11db300c19f38670f99c1cc9420ec2f8827d0af83ad767c27e11584120324c458d0b0ae8a031a8b88a0911b02150b0d214922342a1617a12b02c1a8b818f898468159c19c96347fa41f0142299e36048d1f33852f4931edf8ac09338befa3e92d21ac9302248f9060d63d06d649bd0f67e1d854b37)
(k 9 17 0x114353d0f49f0d03b3104b32cd14f47433d660b0322bc8670f89f3c7e30a28486a329fc2c5405c787404bc932621441a15f52bcf3320a82b3866288681e784118fa8c231990280ea47f19d89e8d8208e8d57c13451e81a410a81212bc8184a09451ede9660b27ae413a7824291997de40c794508a3a0199c7927cf0cc0b52148cec4f46d241882c7e12358ed24a1128364909452cc8a0eb4c6705c79c6d347d9a480b8f0d5843a1aa783a350749e1a0ffd26fc1d1069c164c98d48d9e9320fe84171fcf82ed63a2749506096641d170d40fb485c749f7fba926e5601b0a7a1840c17024c4ce05c9f52067a3627866078d4361a06024ce1b332c4364c81e369e1a8a018993317e80d85f12142885c7984028580d3c6cf5e41705e4c27c48d44abe27ac46a8a588d402e24a405c489c29e89e13e4c352653d7c0c2b8b80d794f4502712331040317611a88a034f3dbf0fe9e05c810b27c99024f3313d7c0c05bc81e5f4f45001c7dc8b8a9034f02f1e610fe050b22a7bc9e8da4b892a1590a1a061ad0b5e8a4ba3c350d616bcf4b117e3cb1610acd483bd19eb9058ccbe0658a291e7a36924b86a376701a0c1e9990a339dd98a70ba4dec786ae23382c0a77c0b5f71068180b852c59c1a8a162ce0b8f0c409b1613d1b792c4921d9a4209ded96251854d4f4331a614926ece17d8424afa08b141370f047d990ac46ece1b86ece2b17451d4b))
(br 143
(br 99
(k 8 13 0x15e3424aba082100455f40d1dbf83c2c41104411f0f0b1a909306fa161d84941b10f733312b627d1a82e69e7084fa7f0a803eda41b52348843e11da455f4170abfb98597a10e883e45a08423c9076c892c62dce344147b30f5f1622e692c42e696707c17b104c040111a2f626608ebe1b69852343e132495858264098473410f8083e410d1241f1f5068343621e6e5892415c5431b7951a40f85edcc410988aa49a83649371fc62570541b312ba4838922119c622a1b8b859e869831a40d3767004b33b9b19e8c955086a0f8d0faae8e2c6841ab9808d909a22b8fb636e429b91a072c442109ae8b986a37670d413372b1745)
(k 9 15 0x11a0e3106d668a288142c1cef4cc175f05244c08387976131286c0b58a3c3625bd45490b30e766254f0d0f4109e6a7f05c9e8a0b194fe0d02e8a1885c2f67d44fdd9620d13c1c170b1b051fc7f19de8297f194ff7234828da49e86613c343c0fa6616d2071a42e19c2f1e24be85ee60e8aae1f42ebe11ad2fa17531a43f3481df43f0b9120efee62a749060f93582522c8b43668e24c62161f1312616450411b1f7d17003e40ae70a0be56270b9d0ee91c12a85ac49d0a3d98be9311aa102b9b59668e367e1988eae49025e9812340a57170c51a2a162f99c15d7e342c7da4dc350280a6e0146c5c24836ca35313b076491980a2a429bc786c2b9980a2b3ed2189263b055a59c37170b0d2ce22e3c5d149523d24310b9a882177f19c2e27b484f2bc985c54141cf404348014907571f47d07151251418ec97a76248920515690146a2e1a59c97310a45c2c611a59c491745062173502cae0b98bf80b856a46b7e1b49004360a0e7a09813328955ed212b3c5c099955ed21284c5efd24690162669e3b319c170b078d82e1319a92d242966d63d1b01372b))
(br 149
(k 9 14 0x60b81d16ec5111c0c4745b302c1f5f0340dbd370061e130d41c1a93c1ef4357f454900c8a018dc8ad60580b03c79e889df13c07355d4501e454f13c5eba6e01c06161a80f1e7a03f7c355d45b3492b07c851a53c2c4293c2c0c33e7813036102e4f0589e0f5235493d0d4c20a22e46aeda40e660393c35e40d470d2351701d3d2515c421515e4468d5151c2c41e9168c6ad31e0340c693722c1a488a22c7a3dea583f3312c121a8386a0f5f1f03cfa9f1fc1e23bec980aa35acfc1c512585c07d25a49706224a2d67e661fc1f1201e0f9239f88d4c9f839a6fd7c2c4189da12589e839305e7c1739a0c1e2433510b0302617b480b97b48834923a5de8f82607d7c819369126d24b0bde859b828b4b380333c483e6a0e259a41a8b8f8a2170b1fc670b9a83c7806e23481c0b0380ece7cf40f1a54421279440c0e47a140d41fb66ba71cf00734b98486e69610b80e0de34a2076967254501)
(br 155
(k 9 16 0x485496058350d4510a8a4288a771e96f22780d8f1a86a93854b08b269f2b0510b5f02c9e0605c066a09453b470cca6370255d234062a04cca81932257cdc1f20a8240d25b98ba00efc557c660aa24ddac7317403155f2342a6e8e160484aba259757c9d0be8c6a6e3e1da843b470425117c8d63b03cc80c8e1213e844f9924d1cdd1404050d45e4f0300f90b178d49e6e1a82c0f410a623a28a60f9473c0cd428a28311f2881978481a988180601c08a64d81a7858a81793c3c1627af91e1f1f46a0f87c68161f9913c14cdcc05cc8154c0cd3a1633c7e3e0406862e6091133c623e5e043726391cc444d49d33ccc52198fa781ae9d827ae85812278a84f0b09e1712ba060bc836b1f2050a160bc7c9f1285ae9b9be511ba2958071780ca61d81c5e8a1143e0e509790201a64343e766612265fc332651a475f09b4ac5afbfb9932a6448cc3fb98ce0dbf5f03152840502c15279323eb907ed089917f4c293f40b03e398a85af88a4685c2e4c1f242a4d1c069323e851283f40fac6660dacdc238bcdc410dc3c37398481204906bc1a1085c5ee6062201a2b031c60da11dba5ce241538dcc1abe1cd624fd3310232cdc685cdc2c0913c3c0a02f9e762f030cafa0f13c0d7c7d0482c7d6b2f80a519ac0cbcdc7d74045d01a2104a2c299e00f3cbb1ef200cbc6a010031f229780fd26c428ab901a101786f1818dc0d450cf93179b80942bf0a008026650af842a70473c010b035d27e8021fc1e0205caaf80107ea0c0c03f647c010b370d44201456b04501a106e0b8d20c28028f93474b1b)
(k 9 14 0x611a93eec278581a8a059145c2602c3e064507491591abb235e4359a9851c18878310ab9ac42c8a92962485496059242a4b031a4224b04496066600c4c6605a492d1407c7b1103e9044cc03509ad2c133493a96926e0200d4f5f1b8f80299a78580b2786a286e1b8f96219a78581a8b7a0d49e06588d49e6e0161b0201de48e9e8a4a1242c0b068549204a494f0b5d0306127b5cc89e920f82e16ba6e13d7a27a49b86e128581a254f5d452b3d43e02c6607a2848680d74af806662a7a91cbe0587dac1cd3d148d0b3d4699d13ce7323e0343fea23d20f80f028687e84ccdc4f81b261647998991cc552a470b5f09e3e4088407150f8e69e164783fea220613c622513e642e3e469323e170b0060d0ffa889b87300f99901e795f1a470b33caf00eceaf23ccdf80647734f455d010226e124dca12e9ac8e021606ac4498f2c403313511456c21b86b3731010f4b1b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch88 : ClosedState 0 238 (0x2000040204010000000000000000000000000, 0x124b9998400000000000000000000000000) :=
(br 99
(br 143
(br 128
(k 8 12 0x11441631b861125056c8a37771488a37191845f9301cc242a30fc7c6b2f51c2f8fbba08de065cc52f20587cfc1bb59dc5f19411fe9bf48d0c6228c90c98265886431d894be8f8290cc6838ae1b5e98e7d471f43eee58834265f1f4de423283a220837411907ddc49b08ae820dd062c379707c452100d215f4119a12145f1b9147917d062c07976b0dc0062dcd7c8a68834db3b22908c80fafa0bbc6882162d6831603cbb193a46be90221930ac5b6f610c6fa31c58f8217d3b96c3eb787c6e638b4147b3)
(k 9 18 0x21485af4b876492b05c1f85dac321d85cd21d8ca3a1b786a25c8e776b0c89820b5a384741770d626322e17c65a47c428ae543bc28ad244e82b36be8e458f2610acb9368e3163042321a5623e661087c2a0c84269771dcd28e822c4d23e0a5a432b1410aed88e10a2c65cd7c4b86484d234c587c34db8eddd0cb1214bed2348fb1be80fb1a38be3d1250ddc31a38a5cc2b2366c14af8f4c63fc60a50c3415bb8a9a824b4942025982e627772069a41711c04d236239a4b37b77850ec6b0d86774acdd9c18de86cb912f1f7a1fee415d48566a7f311b4912e298f0a47f1abccc46d8c1c0c81c62421cd9c213115004663e0682a8e2f8cc2a0b854f4b1636ba905c2a06484005ad1c15909246455cc190647c52663485c1cc663473472111c3269148f88e2abe08458db8f82bb715472a42e2c6a47c2ad65887c4252c6fa3987363471892e311cc645c11c32e6022afe035ac932362c8b1707c7632262cc36d60689240b586c4c64acdc2c670dc3415858a115d9abaf4098aecc16b104cde2dac131b9f4ce33cd936350ac576715dcdf484691584c212b9a8b75715be8b9167d21476588ddadcc068ad6c13b104c366f6e86214262e7d0378501732159c1b5e958aa38761710c342382a6a43af068693767850d43bbd2b7711c730842acefa086be762550c35fc3b10c344c1ac84bd137d2541a13372b1945))
(br 128
(br 155
(k 8 14 0x2602362e836211ab5e183e030d5ac0981ae86a01714d08bb22cc040c8e760c9742280c8e42d67100c45473506401a6acd1dbc284ba8e71b318809bfc733c862191111c0923b58a4d41911ecc620200d1dbeec188887c23d9804b89756c8e9a6a0c873451c48e125180c7ecc810f8dcc4040268404760488e6a9adef60d4321b5d11d023511c9adf1204e041326b79b914ac0107d1c091125f7177035e420af8de6fc7c9a3d983c804246f4714c485214bc91cd5347704bb422b891dac03291b85)
(k 9 16 0xbd1c4ba1488eba6a2e8084ec3763e8426a30b880d71ed034c6530a0c77a8e565c812472e898342903402ba37984e2292e8c28f3204984296f27890c285df10a8ebe18809746c309bd1c1087f648e09e248a921242924a47b0def68eba6a9a18cd46349009e40183ec64735d105b0307d8cd4920f8091af247310ec92610063e09352709c37470b145319a862035e5098c475dbb1846a563600c8e6a05d3530dd8351f497b23cc91a005eccc013731029118d308126a4e9b06173660271184128d1344d09218917431949763c2298c25c4d48d0f85d352d812314900a6c18ba292360c0926b8bc83e932087d0b22c68210f8c63793092089a042fb3b6606de8eae03e265f17c856c5c9b8cc11cde041a0de04031f1307c8abe2857c8a421fb9d0923b270126e0322bd81bc0a483437818de5ec09b9144c1f22afce87b2e89834130566f026f491843ebeb746248c24e17c0c2b3722a3850d8b0942022b5b1b19106fa371c401830906acf09004dcc4711331e9228e3c644e8f80818524796297610c41a2917f83e400c1d78297147bd8298f0a5c406d48a46e15e4333c81f15a640e3c3d8ac0cd43b16cf22da08bfc372b61271ec3e84f1206139163ebe00a14dc03458d042fa0ae764c3e3c96c4995cea8c0e3c23482064e2d8fa6e452b614777))
(br 138
(k 9 16 0xbb4703d0131a30a433cf424b70120fb9b044f40cc4d4009e85f0317c2d1c17804f416120f4d45e1520d35034305948d97609a480624805ac03292e83b07d80425ec8e2d91c188ec0c4e5b0bf762b49239a8189b97412f6029a148bb01471b83035095b0063d9b98824ba020d4ed1c11a6f6b1d819a8521a84ad8031ba3c3701b79da387a1da39743d090fa034700d741d9b8f425ec053469588d45d5c8084c47048a6ec47004d2120f4bed20d29850f46b372b1b3f08e160900342009351cdc00a3847376718c268c072386e0901830fa016718c240914839aab803b10eee4561d8163f031b89972024166e260188c08b91a426be437d10c21c1bd8f67e0609017a10670677721d899b8082b1d818761bab806868ede32006f66605c0c4c04d7c86162d91df47b158182e672e45613033e9bc789251a380b471b8511c23beb3824471c49d470ed25ec5b23c28ac0cd4018de140b1729a855f134768537470b735431073209ae6741206136066a83377b0177)
(k 9 14 0x25ddc308c81b5d3d07a4127429eddc0c0dad864690648604370d06ab6811384e06a0fba37b0302a766eee0e2066a2ed746c359746cfc00b886c0081a042a6aee7a1206c2f836b00c6e0dc287a370177004642c089ed0c1b1a8025d2ec61851b3d0a4ba192148a008530a7a362147a525d3543002ba088c826bb086146c2d6c149762405684ba02360f69a027a1743312228bb9e362e9a898354d0c412291b853f17432451c4027a2e91e713d35570a44e7b0042c7904836ba1900411008c8586a1087b5d430d451383070322611e06371915126ae2d912ae838d47102321b2e829851741e245d4311c3619373f013a30e6954d09c48d55c47268424d1d8c9f88e4d17a04d6d1c255dedbc191420ab88486aba195715cb71bb0a381b2f1f40e47353f450c2620545e04b0988d85d178d9f8714d573d0ed0a3506c45219a81ace818a91a9da186a6f1e2a4dd851c5b2390c30a39b8151b02584f4c4430541ee997a5d130304c0892018dd1e145d135e2e2338760645471146e4d49357b772b))))
(br 95
(br 147
(k 8 14 0x5c76067700e2a1604cdc3c0f0f205845cc0c0588b2ae8159442c0c542982a56161f079b8ee02c7c05a4879b801a981c2c563e04370a8a2018dcaddc370f6100489bd806372b7704c093c8d82486e1563dd1b530b0166e09848f88251849460b370885331848166e361e069041202606162a0f0e03819a9ae8580600e062a16560380c6e3e0220e410d06c220cc141a766e1e9e18c2c28998ba3b15048ce9e22c062601c48d25889974c6019dce876a216a66e9ac2fa080ce14780dacfc45a8c24c203f60ddf22c6e0da303092635b00e8d044c031040746513b0f6f)
(br 155
(br 129
(k 9 16 0x83124fad9263b05c2b3e063738cba0876b210553476e6498423fa1c4dac0aa6cf99e7607125fa246b4f8eecc098ee24543b5d4300b1521ce88e09a3372b3752649818120ff02c128f5d005d319c16038f893b005738922c13036edf8ec4982b950a81c480b8d0acba0d274540c8b014120d19c540fd6fd367d4c5f11e8c02a990c6ece086fa378d0b2fc6e4151848264f094babe2bc561fb17c677ed63b031f03e41132f8036b2114c8d37398247d1f06b2bd30ad1c7d13dcc3e4a13c967c0e7409af824130697c8b250364c0d0dcbe4b3e3b0304cbe3b1fa31ac2122c9ee6be498420d0844c66d6208944106908029ebe0684cbf3e066e81fe47ae8122541a9a073ea77e1e0483c07af92853932f8cd740f17dcc7d4323d4cec2fbe94c17ccb1afa050b07cfa887611ccf8b135f2343b471f0a64a85fb347730abe8479d99876a60a1993e2b252e45cd99ad1c0a766ece1fe3407ccb1afa7f02b9916a624c2e26052347cdc2c04b16e6be0b077467d1f0f1d)
(br 109
(k 8 12 0x79623b1f022730a818060a85b28132b37162399d8340c421e0d60710cec0c7c070f87c7c080d0f01e035f218f80e1f413031f17f661ebe028261b06cec7c01fa4d8b1b0f37af0ce0a0288822090f0cc9d198183b03370dd0c7dec050760a2205a75461e0580c0e3ea600c071d8ee3617122ccd6ca11c77a6265096676366e56021b80e2985828371f14c2cac0f83f7ebe029b89d5307cdc345607deca353330f4f)
(k 9 14 0x94d647b881f87bb07dec531461e51810ecf6531f2044105038f3071f87090870ebf83338a9818988a408040d440e80e9e160a0581c0b086046b058a27602061e0f81c3649e663a1e820387c2280806459d0f0450f8f0cc074301515700f1203e75145d87814a1058ed44cc7103a7e1c24340b008170e4f8ed4c1300f9298d8681b31045ec11530127828252785c83e684077405c08ce0b8182c04034f5f2040a06c270e7b016b07b832e40a01a98d808069e763e0fa0413096740509b648e3ba31367640a6d34a30fa98d808336c8228e3ba300ae6111b4f0f0ec4d2293e6b138108257171cc99830b871153c44a68ca1ba108e261b6b20c2747f3d0636760256194568250a6c051044dac695f1f11d9ca13584d14256c91c471f0f04c01098270200a05ce342e235cc7c2c412cc34ce808d31a00a3d8e823e1a49e8d1f6705c8d1f0b228821f0f3b1d37014a2870480520cac671d3777234018dc38760ee3d0f3ea621d1e6e29912fe40a54de34951097e9d6b20cec4793e767c0cac01c78ca09056d63b0301511fc537d04cdc743cc5887008ad0df48d18818021d1172a897f01b98385803038744c09a54050e0981c241311e4cdc133e81d0e03a781958ca0900e3b0103514515)))
(br 143
(k 9 15 0x3c0f4110c499d11486d607a08680249034632513623c7a7684c603660f21e450d0f25f98d1ecc6202d66e0fae6531b8585610c354514544a8162a920a6de1e14fd4dc1bc981f12b2afa4d98de328f840c68543e6e160f8428211ede82c61f504dc3c370a82a3743456b130141e1442c8a0f0d0ac0a0d0cc330d0f410257db30fb66238ccc64b3a145ccc61ccc73ace00573d39d1f67d1ea61607c5331b0ce87b78678b3983efa0599c824f19c657d1f9d19c8a02a787dec1b17c2500dc84ecc012e4a12b6510c3426d75e6e761990c8a7f3e92a1ddc85f058f899b8469044c7c19828026ece15cde156304cdc2c0adf4541337456b0147d068c6ae02b78262a1604d5c2a8a1d81a492e4ecac0a0ecd63e6f18c2c31b58ed144cde3c1f02a011990cdd9c3eab85469802fa266e8af62e04c0a2751e1645570ac0a829227df4e300a766611c576e9fb39d0c63b15a480a671e07df40fbe87d8d67014b30fbeb9ce91a730bc785b784910be8146509263b74fbe8584210924ac24be89a28a866430edf45f4f898862e4ed3efa5619836492b1bc8a1db3e782b0fa4a7efc450583b7d1f27d83e671253e2627c77c61da98760257673a04c66c62fd081f31898cc5692008cc56771e0ec135f1f1e4861f670044913457b3769026fa7f028521e3d8a44904dfd0c340699a08b6319cdac13068e64503d8d263c28b982e8af6ae2d91ee63eb18a2035450c9510863d1137d451507)
(br 151
(k 9 17 0x1621945140d2749f10ceded74159442c540c2754c2c8a0582e8a560b9a47cdc370ed145d110f07c144342a16ca1dd742a060581656348f9b8ba5717445321e145140f8acdc51158a96c2c5d04cdc8a990f0a2164507ab8ba370dd321e0550c13449b95bbd9c78ae5f8aca65b1a55ecc6702a165600c2d4c5d022ca69371f0c676110f0563b5d0aca6631503ca6099a4acdc5d194d26e3e2883c0d15899a514231b3a019140922ab88a0b81bb8030d0f87857032283c451500f898467c76064507ae85667076268a194ecd23e6f1af6056348f9b8372b298a85813372e8443c5d5b0992b2679cdc5110cac5451bd8ad75dc0582e8a261bb4abc78088a06ece0a0aa888f5d0a8dcaddc372e8ba3799042ba221ec21742c533193a164f8ec0c010040cdc7c411043418888223e1054c8a1aba2fe747618889b87a78032d8f815b4ce81dce8f81a188f7d19c123eae23c5f1b98e744c633b0f6f)
(k 8 14 0xae8550c154080415870b024631b8580de048f0d0fe370d8d454301b1e035c61c2d4c870350c0ab88fa7f43452040201844c70e160e4f98c06478c73a16de260681b0e1c4353c373dbb91e0ddace30e0341d3c2c1091e2e34a3d4c2dbc14570342c01a28ba1500c363e040304915843384832b18580781451500e0b27c7606861d9accc6b10ced1434041da184a8f0b6f510171e614393cba01b46411315f3a76de4f8ece227ae82600e74edbd4c0093d740581d3c34211db7af849531bcec6b11124bf6b8f01c761753c45ec0d02d1b02611cc1b0e17c353dc4cc07049cc4f038c287186044d24812790202ba0440e28c45eccc278d8467403c680e9ee21a8a4f8363b22c68451b0988a223b09f35898ec0dbe8c1b098ed04114f370f)))))
(br 91
(br 139
(k 9 17 0xa40102858a92ec4fba01054f00a034f1f06a14bfa48fe29630022a51374029e0a3f8142c2b1be0128ec82a7f00a7828851129031442f0ad9e2fdf0099f324288ec801bb42b48a424c41f0a41c15038240704808027f09dec012880c130b9e0540c012884b0988365102404510a8385a681205313529a0141c0504cfe2903311b0240aa201c0f83ec0cc415050c4a228a540a0e1887ca628e781849a8077f04d07d8d4fe62061887c0fa6ca8a2531882a0e1f992e4bf130ecd4b91a8d866154d14c0e51cf0309067bf3119d4c3e2087c34070679e622a3387c1b3387d4c33154d0501254090047c0c5796c240a6bc4412060040ae61cc242e29031f1b2f00a621a829dfa90663601731f14f2a148183e0a0e9e7e00b320289b0826514504f99615784327b080a2692010c228808282a6ace62178043300b48d47c0280892014f0498527948dd41008029e0b120ba3c9e00988260105350ce620082a883ab8860187c0ed60d5441f03868ac03ab854855ac1c2c4e5c3194485099442ea40685c1cd4350346b13278612b36436a415351b013bfd9278d524069a80819886a1a96e0331a8f983e2b00682150f973463513d92148526958a651792542b2995e3fb2360ac131fd9013f14ca2161204d53331b0a61f330100251075728cd945a086a1136516363e0029a00f646ccd442e620f8ac0206836020e9e06c622e008353c01510b058700256029459c012794514008d20b4600a1d44242882851790080b0e16008d49902d18d234cca88484e05629a328cc849325b61033177)
(k 9 14 0x248a288ac2c549a0185b79cc83e005f545a42c350785f098d5f406a28a07932690b22c78450f4f5703c060f8ad0c0f4503e1ebe114450f9900c8a2e2ba663c17c8b321e9e1aee018240883a7812152785882090f01e120242c55341f27882209444ca9866b6361ecc64e96d4e2c532da08985b39a88384878050d03609a8818a8a212170e00c141e00c3c344f1589e019587a08064c80c032b870977270a2ee16d3c0587bb1f40e0f188eece13c1c01c293c3ca5e4071cc3c34b9829140f33bb841b92fda40700f7ed20a0f1f0100682512248a6a2d88a365e114ae1c7900e3bb35117827130284d055101c365b1f87146517b2999c0f02d4604034283b0334bd94687531f0133090824f0f066032287d881e0383d14d404a981c812794c0e8a1f0331fd90821312451153c3ecc2b112355b3c878133c8197c0f45f107c5f0f4288a0f84bd81e452b017721429998144fa9c2bc8048143e677e3502626ec3508a261f0922414061c0580d4c45070288914c680e9e1e0f81c1df84cd124f0f410450f81089010f410bc7c246c3405f633d9311460612264120604a98620e10c4f034c8d88e3e84c49588e01438815f0304a88580e3e88e0601602261223824d4ac3501c24a328cd4530b035145153f))
(br 87
(br 139
(br 143
(k 8 16 0x45884c4311701a627610ca215316918c27c36664931989d80d313f1dc62d2ca254c6319d9a4c4494abb9a8b98b086858b3108fbf692e4ed248b18b19b862374383f0682e6e62108fc2e2a362e45c0d512e471dcc58dc7cec19a887c2a4107c1b5127c331b15310cd3eae4286cdda4149315ef2171fc6e7f1634994157f05c2a6e620b8a2622893da4142c14594fe4d84cde2c132898495054dd9ddd14493185b4121bf886951a50e920db18d4fe620369e1a699049e0d99b489b06c841f6db3f873210d36ea2ce278430e92109449e1a620b82e7305d3c1b5ead8bfc34e79ce9e5b8f0e73eae19f749b7331150507)
(br 137
(k 6 10 0xb9582e8a4f8561589c3849ce351fa741f8b86a2a0a01455459c5b22c87790b0a3020d8361328c3868ac247b05dbf1aa1cfc3f0842af2360a1a90f3206c7f9e7b05516731)
(br 149
(k 6 9 0xa4505cd23e06a7e34cf82b3f8767310d4a29f0ce17518706a51314780d0aa6cf8a30e0a0062b12355d07)
(br 155
(k 9 14 0xbf07cd4c4098ad774c531ac1f093b15ed83b0a8dcc43381c541402a9ae8cf279880e0d4a20ea61f090e6a6650f82ed87351b3cc48a204813706988488a685103024a3025f94401df828680ace0342406510766e08ae811e90821203bf0d05af014050b0480c6f0a33824097342958fe13c342b1505005cf6700cd600c5415ccc42b0541574032bc1a67cf2652a288280dcc241c0599e4f033122c28858a21a2b28d9c2206121cc1c158a842510a93c36ec1881888281315818220abaa6028625d029b81c0515ee60dc1f7465185eaf736527988055cb995f46ba060c664314cb9a8c3101f74639a8d940c247c6c07288fe0894c0d1f031b8061300d4457d26206c1f4aa6ce8cc071bdec3e5105e0fced995f48489a0de06f608a980d03039b2123e664a8243d99a541c3d9986cbfed3109a661b1fe905009991f0dc090a83812a31faf0de260480d446f050331b9be740caf2fc066f9d091f7b012371f2b6b87)
(k 8 13 0x18d3c1415b1ae8034f1f18485176bc44790a20ae605414bac6176bc441c173c85821436ef3c6317b3ebcf218dd2ba06dda144424c45d1742c038243e6a0487ce6365781cb94284888850902b3f5e0481de49f10c6f0a239e15b098a680e2d8360e0a22c063e0743014068283858288384f741304efde40188812261a81aa20ef604efc04f0a8d98af0660ae6bf31ee8d663791b04c0247c1a277e35034113301983e4c6420f66a24f9ba53037d9bfaf631bcf0242987c0cd93f8480a6e63af0340a612bc7c57868ac7b4c8f848981a233a02ea20e1a83e13028d80a0b07c0c12a35e09809133528bd8121f2b5b3187)))))
(br 143
(br 155
(k 8 14 0x215fc1e17ce61e820e6432502b38257d498582502b38cf2543858160f5f00acea61cfd50e2c3983d7c868ede028bf26070073331238587d4745150df0e208763e0f23476ce0f899290a0d339bc9d3c9436609c3b58de013b35f1db7c68de09d9d092c5869413386550c08543e166207c2a3ea0d08279db38411f0f8d7707c1f4105cde0f9db383e161047c3c145c9d93aee115cd3a36098ac469057c8f57a764e84412e5cceecc3b0776669468f8fa1e2e53c768509db93bb3676f4737)
(k 9 14 0xf08ad6f2284c65f8bf9b15b1a3d98ce312088a8f17d80a637901647bf43ceb59b8861f51c62161f5268e8a2a0a88a0f86f5f410f11e47bf07c94dc1bd043c86cc0f904c61e2b855144985914450d37820b2be8f9bb58988612d78ce0b188681992dc8141a598343d04359eef42f98cf64a3183d1ecdbc6503e0a36274f236d622c1f7db909d98860d338fa671f7b09d3c8db5807e98dac4a0261ff52e4271e0fd4708f3a2e59e3ddecebcdcec3595916473db7857133ba3459a39dd047c151bcec3b3515c2a6f050338d6f02aef1e1dcec8b23b7bd9bb381a57378dc73069bc8f378b0546e621609834475702b7d1aa38fa3577150ac59bb894d60d15899ba28b8050b228a32193d9c17d1c0a1612a2ab8ee2b82a0a488e718be3b1467ece7427b9bd833b9af8142dbc432f91c5f09f6e86ee050fabe3117d1c2c670936e9304d7d1c677745151240ae4cbe937e1b003e6fd24bf574702c760a42925de3c1f3388547451bc2f1dc8ebe3e2dd0c3e2379dbd9c81067b7430bbb91d16fdec0faf8ec2f094ed9ca102c7c12afb78997e470eddcaeccdda407c089ece1021e4a0518b98fe31028681a821eccc399998c1462ae0fec662051507))
(k 9 14 0x13ab33702c545315ae81a2cd4c1f07bd8ac92265ee14dcba3483dbd341f1583b0d07c566e5882c9e0787c992b371b6b0920f9d9a4dc3480a69493707d7535ee0c4501e7d0b0860f0d15a28c643016ca17371f13a7b7d2741e7b030bb7898457b03e6e4537ce822bd9ba68a2932fa7ecda55c4507d0c3ea28a81a1f03c3e2b07f81e4c8f8aeccdc0fb481e4301a5d0f450fa3e6f5e0190c5d1f45514991d83ed26e573a1742a05c87321a8a9263b69372b0860b99cfa8a2aa200d7499349b8f83e3c4322806455700c8a22ab8680322898314ca688645b33b5d114542b02e1a22958fa031f1319da41f27a241f159aa0cecddeddc0f87876122f91486ae1448d2b0b1f40351451500ace0924c0f269d818171cd3c0c20834417d030f87af83e86de3d816560ec0c3c8607c1f2080ebcf61ebeba022362e8ed34145d50b742e8daccec7c3bd99344a0f93cde113b0f01f49f8d08ec2f8ec7c3b928ec3ecc0283e4cba4683e0f4f07c1ede769af62b86fa34d05f6991b850d50a358eecc364d2b373f)))
(br 139
(k 9 13 0x8f0d828653f9acef721306619d88dda4620d85e174f0b104294f07051d029070fc280e1f07e3d5c2ecc5a4311325c5245a5c4e3c01dfca437131b1d6313c4f070bc074f01d84c4310c77d341f188d41a83c7ab857b482a0b228b8158f6e83df80a339480b22dfd782a178a42c8a2e0fe531634cfe53ba0e363a1153c678f0431b6127988151706d1475dcac2e43afe3b9b95819868d4c43a0e83b720a8d43a62560742c314114cca3d94dfc169e0b52058c43b869fd723a1f0349e1f449b205a9874ca0d21051ba42cc85c408ad78c21537310f88a059145c74ac6c0fa18afd9359b20a02bf989dc1d4504151d3ec9fc31770903456159ac0a36084154c3f8dc0a2e3a16261984c33768240b130d25c62092b0424f330c40d4fb70ccae1d0ed332131170212786998582882150590c6a0286317311d7f0787)
(k 9 13 0x16602c8a2a371b22493017a7ba6e0551cee8a29d7b480b890ee2a8a014ef1e338ee8af65484c251b6b299b8b82a43228388a0ac4a821e1143787d043dac4c0d988565f471f45e5f250a4564b89c780a95d1d15ec549fc22c08163e6e260546c13372b6b171da2617edece23a2bd97e498bc214983ebf764a114377e252bb36909425a90164a297d1a9fc82418267f8f188a4b3255702c622a0ec60568a2a3703c164513114c637162c6372289b580a33bd80533218fe3f89b196209828acdc2b1fc6e268ad62e2298c410565c0b1e7b078716612d8a282c0b85dc81a251302c17330502907810f01992dcbe825b9652c4140e18dad66319287a08160f03cd62f98c96cc02c79eef5bc254788e77028d3a1257b3742527d9ddac06828d65636098ac1325b3373b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch113 : ClosedState 0 238 (0x2000042004010000000000000000000000000, 0x124b1b18400000000000000000000000000) :=
(br 122
(br 128
(k 9 13 0x933083a8217c06f2b221c04567a128acdc3bbd88c2b0bef6023215aa849904072a3987cc404f5745dac882753d0343d10434b24ee2a506637118332711ac92aa8792e8182c410141a561ccc4b102819041a027a374e1b94c1b86b783d8194d740437b088e823a008dcde4e034197f411fcc43f804c7d424dfc2c4d80819cdb9bf98828717504fc64113689051ab99d4040cf4ec29432a6793d0a58b2ebc89c371e974ac5d03b5fa30f47465bd040cb787a6f2e9480ca99e832de560f5c4aaea0614cf40ca9ae83a068736b7f196f0b3f0c4de0214a8d56cacc4f40c4b646ba2716f2a08d745f2b65564c4f404189b81ba4c293adbca8527f05313d711bcf23d058dec21e85b3d0f4057423ca8953d2b373119110ccbe01148254cca42dc482b88be32a50d00456128e2321a821e5c54a52926f202ae2aae8f21e4654a820c808b8ca82a964c1e6a40c0a192901da5332ec361d0ce381931112b0334a03016cc4e03259292541419a50d9306419a5410f64e08c36ba591131013d07)
(br 140
(k 9 14 0x8e051d01e9404530e8d6a50c83832272ec361d33050143a0ca9bf81d93b8ba89508c0c1da56b3b89a1b07f761da50501b0dc70146b0d7f192b00c038b02e7b2b0e806a601838c8067577112e614c3a2734b9998424982e0f2a1a0a027a158560d0ae2407592712a0a014fc44532771c9d1131cf4ac644d1187e362749d6432ac8841b052b5500ef60288c053b08a38834980e742cb28831f0322415cc9c1581c0c951cc9cca4a86829e80ae91259174b2159756cf4028b8ac742ea98ba053d0940a3a0209d3b035301a9a13a06fea67e348021fbf9d8e8c84e13ac8199182ba84e074142759331740a022e0280a02d2aade1a59c0e095c6a4074aaa5154557507dc68bb283f2b0ac3a755283a7152866345dfc19038268f46654ac2511c05d42b0ad64022d8fc940bacb280209c5c2707595f550315)
(br 148
(k 9 15 0x10c34142300ab25d0aad9380150c6456947152843051906a2a829ce14804eb6e06b62a8060571006950d64790a40a02ae13801815e50d55747c33068ac8b188d404010042a563203110c64acea0238d4db89714c98561480989a832750c4325601a795164273cd486416c9cf2e2ea1508c7b1b0c95862192e906610b84e621af9a9f8c15e68525d3a9adb82b192f8a8081833590ba3643ca869761b16c9c11ad8880addba926044f32617950dbd710429538dd84a8ba18881b14e543593745ec545d112b1905b0e95bd86aea21d065608a0cae1d4387ec891a6549575b73316cf63c9ec2316c6c44c44eba225064e2be4c2f2a1a41866a6c5fe037b1b0ac74540414089188795050c854520c82a06149a8ae0d0a828086a106020a3fb076fc19112ba53d)
(k 9 16 0x2e2b1d6f056308c7d5fc330e61c14f41d0740a7a3b010747a390a9233d7f07e66151dc7ea93d05710436f0a82aa8412e9386ee21902e4e09c5de40095ae87e3d89c7e566eaa0e266270ec041406d84040a86687011b1d88c9cc40a81f8a82e18c8054c5300431871ed6ebcaf0d8ee020dd9464ec5b3b94c11ad80a3200b6712590a80d68b8193de383619533f2b0ac8715ad84eaf05c4e2b5b21c17771fbcb883bd985624b21a9d80ba9e84e159d44eb6470ec04029f94c642316c4e29015d56408e2427595b17556f094023d09411a38f4057401139bc7f20c5d87010a66f01193d3b16c711c44eaaee09c04219e40464433baaae8321656d55bc872182b07f864035a6390e25404ad2f6eb67a2e3e0607925159b8e80a938edd42ca085474042b19002ba1507e4a6eaa3482323808034aae1180c119e4041a321945d55747c1d3a9e403ae6ca362a905a5641a4c417348e919541d0d1a42e612b373908e02550c802158c8326e3a0c802095946e323a760e8ac2b0e808561f0ac2b371d1900555a40dc54370dc554c371d193f6f67))))
(br 137
(br 123
(k 9 12 0x691d9ac339f8e8b107ca54d20202405c430879d4670d03f550c878fa1db38213b0f59410d2b209564655c1a476fc010b0edd47d1f59c163382e5554557c17aa876320b91b2e25e9c29193b590f201184eaab4e191e43ad38b86a753f59410fc2e6b05dc4020fd64655c5923c64aa12061a476f207876ce3a0e8d86957198081747d983c00e5d84671d1b0ced2198b8d2b205eb43b5c806178e0582406f63602561e5042e690cc1a769519ca23382c5c146129c76f201037111233b48160317572cd0a63a5cf63656068122a1846d0bea0566c14410b819d8c9e8660d0fd94028ab4817349c8af338b8eb58591705ce43f0940a67171d10419c5f8c75acac1e4721d25170e41e6359c75a5c4250272f0a00c5d8406c2894bc8559964ad54a12f50a595703a4a099a43d7b852b1937)
(br 87
(k 9 14 0x2e904792085623c79c4aac25a1e1f42e2a1605d1c7b024ac9c795504e2eb203c568e2704e2eaaba01a1e30817b38f2b4711c2e06bcaa968185a39144091f07812f6019593998390caba8e3e1d054baaa15575ec2e8f82e5d550b0ec0d09d642abe99c545dd45d174ec10b083df6c58f96878793a8f2591ec5b275d551711e791f01f5d7b3caa9681af85a5d175e457164ad1c7d338e8e47502afa561751c0343975e5540ab38e8e674a70181aae2a80b829540de41b0b9cae8056719c052b7d151740d2eaa81f87792d7b003790d034b5c50c1a82c31092b0d544ea024c4af4106a621395d04ec5a1e14ef656159a42e3a0c42e56161ecac24058bba8930909c1b53849885d1315e9d04412d0f950d219834ec74951a4cc430d036562a054ec430a8daebd82e3114486177b0b1ec7b211ec1b1d9a4c454240b28c241382484c43c3b0342a0b458bba82803e8f8c1a1884e1e7541a7166565989d6e0294435ec16c3624a259751708f5b2b0a456f643852518f0f2d033d)
(k 9 17 0x1ed0d74048b45b372b10e438991e9a43862c236567a1d8366616c87333d7b012309e8d959386a613a8ec3b0f46f0ef64287c1f8b43ca40f10e4d5103130062600d9c527eea2b98403c0cfdd50e00dd41e01e52ae7f0a7b17e97e7b03c345236660dc1e2f8dcd4578505206ea7e4af23e869051bb38292d0f2546e3486e2d2f1dbc92867079e87d19e3c5cdc5a563a349d41a3aa08b4050331d208b8b4acdce5c4388a20f3f3dbc83e2f878546f0a0781ee2c21690c33b49b8e8870e898863c86826435d03a266ece7211eba47968590921d1e5a47ae9f8185a2ebda18c219da45a3a169c82a172e9645a05c5ac272168ec788905c745b6616aebd8208e8b6cc0b969f42ab247ae9f9b90a02f8ece3a0480d840a45c0c171d0786701b5a15ee3cf4ac645d0a89a6e134344d370a975840aa6ba80d1b870120bbc868f20bde45c753f5900fb597bc968ce7502e06f229c2f1779590a82f792d431e43abc8fd643d8b8fc540a43e5ef200d032f790f2d5f214c2389792e3c97b58138b8fd65942f09d8534dc942eb382a3c964bace860982e4a0944d9cdce4058a8b4ba05c7eb2090b22eba1ed0f8e612d13b0e590c21a1ec6c4d7423b096c481869590f62e2a2d02672ba860745af63f1c44e2fb03a4a0b61d3674133779c3f9d04c74099840c125b66135a4016a45cd22d6b1850e4e3e854fd64135d372b55)))
(br 102
(br 139
(k 8 14 0x3a56018d4ea03ab9761b0f03c951a4159c9502838eacb680141c0898878f26d835d1b00707ad99820c5b72063e4a8782e4d9889c1575341d10d9c621702e3e3504976093f8383e5431078ea2e21838863103c635a2dcc56c440f1a9681ac8080f1d02404d18623e1f2a21a3c0f03cae9a027500099b4b383c0e3a0a044da03d663e14028ad34042da1565d40dc4650382431038782d0fd901f176503824110387ca859852e46d07868562692b0a22b2021f94c111f1467e2d8887b7818c8088b47c0d074d2ecd6198e433014d2b1bc6d0d19a5)
(br 146
(k 8 14 0x164ba174de0f968184d5d1d564e416828defa3a0207f0a010eac87e238fb78c8b25d1c8065a6f00a03590e60c59174b2222d09511036f5b19c0e7d1d01cba1762ce40501969be75ac0040cb42f0b40575ec2d9040c1781969faa83c8d8045e750e86801babc81e40e145eaa3cba888ea05395905e1d0082972050042cad889e5540bde554340cb5c43c8041c71158aa1f33094567925c5b39a9de4cc1cb43e9583e2d959542d19036fa5)
(k 9 16 0x2941a2a9b564ba6f2b80e3a048780e5a05c82592e936468034a825a0eb6082571d5dac8120f15db43a020270f3f790088257168eb8801570b47694091685a7e1bc3c5a0fc3e1f2a378deea0ab2209bc072d1d5500e090f05a0bc6cf21e7ee26d02d0157a50b506059209784888125a7eaa038795895c1c3c75cc410f8011f01f057101554538346a821a836252a828fd2968381f2b80e5ae237810c68396aa87ad998fa07c34bace07cfe1a008ab1aba03eff1a0fd29683af813a0ac974090aa064638eda351c4a75575415905e59555d3f0ec22528483b0880ae8f82c8c9fb780daa8647ca31f8223eb2570b21f5536ae8592711e199388aa85b111641a7e32de1e1583c3e044f30ae2129645f0113abe4707b78c825170f24a1900838660119464ac0de79255b4d1c6be0d191fa502219199280f60f5b9b334d010365925071015299a6819a6d28068c4d1706ca54d1f0510b1a41164324d198f8687100cd8014d0c8fafaa9681805715283c0b5747227012a801aa96b8a68662d0245aaa16a946cfc1f9c40782406f6025a1683b3f849fb78c8de2d1d53)))
(br 147
(br 128
(k 8 13 0x886aa8ac15aac1856024821a159b8d9f87e5b1d4519056dbc75832b0ccde7555230de1b03aa9766d19836072b83024de528d822f23aaa9fac8460de4676ea03958462db78dce30de0752370de4682790d9e89c395237ad91c51945bc3d145bd6e1c090f47e560acfe7ab6049ede5c40f4245d8486c38251b5906612007767ede3d2ba503e1a411b8a53f09554d0627a6f01c34298a5294fccf7e2c23298f4c424a52a8560d872ca0908822080aa6209190e3b1041ccc2435806288380e0311055b4184a848169c3120824208486898050d3b07305512083c39e811d840622460282404c49dc3b78623985ac444b9ac69c358c4da7a29504241c7911cda0631115901)
(br 140
(k 9 14 0x1c4aa00e2a02bb1201404de5d0a53d031551002a515004567a360662a3d010aca5550547a0236068cc0a83ae80915a5002663706602ba04802ba2aaa9b062e856275ac545309710561214535be940ad28a50900ceaa5154d553f02b09a2633552f00848ea013d011335500a119d00a0f0602ba084249d2500108c4ada75741288974332eceaa8655d025335505516f230079d550313f2d91c8cdb66288060ada4ddb6040940a2e690144555bc550caaa01b68a8da7aea3782a5612854da360ada51c330bc66de0b81a239b5940c122aab4a1fc9d03070aab6220224aaade158c4ba6d8acbada7a369a4752a9b45c2f83bf82e18974836d0703150068318b687cd21202b21540a562a9c46e2a998a8661981a2aaa2c80ae851052e8ba020297555bc0c4574a10a0cb251235b1ac211584c146c07054c40391ae8421701a363b5105013d0131b06662020d84d548455188a800ac8d846013b1f0987)
(k 8 15 0x42466d35042823895455d408f3d0404c2b20a8be2330ac8382e0062c2f0061d740c1a8050e4643804ecd2123e0dd9cbb3f90eba0156c541ce47f0e4ac7f013a8288022a0aa50702b0558535c428b0856ea46159741507088081ad8ea1982a9a0f91846ba02054ae960c6530a9461529580311158566d6510ba80f81eec466d01f6cccba2da0cea5633c0c440564051ec561eca6262b4d711fc133f9c9b2173f99872564605c4cfe2ba50674e288d4030d427644c671719c1205ca2ce0905019d82e02a890412150701873d09a59152e8ea165d54a625d0eab2da8233824b62ed342b59a56f3f)))
(br 92
(br 140
(k 9 14 0x369bc10c14f40f8d8483e092d71009112d14c226d370336b236f552945a370dc44171bb684d1fc58e3890e8b42d0e9b8bb78c9020e99a94330754a09130be131d6d710fc13a50894a5289875bc373286e26da322a07cb4176f02b8b9b8eb68226d0b4a915204176d3715ca21f051d7105409c2838abc0b69b82a0a9b8e87d8d168b6171ea5b8d7d1d6f190b40eaf8a9be9494095bc472d22c2e6e3a07f026e298dc5408624545a0b84c2a7b1e014b4099f45cdc29be8dc54741d2348d34c162cfdbc640483e21052d00a3a0b8bd65bc098260a2e37a19baa88e198a8f48d04c54dc0511a6e2a0e9e8bb682111968aa1f85ca632de07432a6238fa32862a118a2d63685464f694ac6d11c2339b6ac8566d0632aa56510ca20a7a1543eb23385c744a07c2e3a32448e3118f8e94aa20ade1163eca1c646331f052d14c7a1988c7c2431159b446b685f5947529424717e94db9afa42944da52b7b28a63d091501)
(k 9 17 0x178563a2a9b41acace232b68b9cc08543f1c8563a821c8257305cac741d11cac5b05b472ba30a6563a321188e56aade860e90443390cf310e808021d650ae941d0c819a507c19431d2b10c331d01053d3747a00b3a461907c0ab27214c51f1958c9f856288ac0a02008ad5425166027623814ac6475bc4310c158c9e828a82b051c8508150c940150ce4ac74518c8b2028c9550c3e8c95413a3064562a8644d0c75bcdc3690472b2075c4320ccda191d2b0726219b68336d570319565028e809e82cd69c8f4a50c9f95c2b2a82f88d1caeca10ecc4657050112a1ca0873c6ca05191d6f0563a10c64158e8432b1915c04f41454158e8b7208e9c82b1d14c3a320ac7555bcdc5ca51b55c14a4a8257590a8dc74bd9c1c81d21b38446d1f01004ad6407c15c4320147423218463a19a52b0d485158322b368b8d6554a2b8662b1d0cd0c67511ccae3e0a027a1585528f6808d6a529496a49723443a5253507c3938a94940bd4d0c39064f47caced02f45f6b9a887b8b00fb95731f01052d0fa02398322e3a3ec6872218cd084a012149a56a904a86fb4a1681d389c804cc390e804390b95e950c850ac754a47807d8bab809e828a8382ba502689a98377d2b196f154555290819371508c7cb46d0dc2b0f82aa8a623a52f09))
(br 87
(br 162
(k 9 14 0x1640161d0c43830861998fa81474f4fa0da39833d0df4a861e87adaae10c767b6f06462953d1d1bc5b989ed38593920cf418a0cf50c23d288f336d066da7aae2c95c09d988e4639bdb78da218c8e66204c64632a7a3aca1190c431cae854392b81943119ec75bc310c60c0ab6ab876950a66662158a8e9e82b3886550e82a431640d151d39054aeda2183a7906456872a7a0a8f486368f55e9421ac9742a10d642b9afa294dab23d1642a620681a36ca9e8ebf81f432b83e07d0ce5742a2d95c331d8ac745723d5e3b2a16c6d06459cc74332e5748421513116c28ada1a0c2b1d03b5eae2a7a0a0e1e9bc0fae8f42dbe847cf2d8fb7db83e0fbc8471f2ab780647c0adf5a1463edeb67a1a1856c556f1500eba6d37ab865871ecb632d2928b62d95c430fc3ca8b65715134b657a508c9533de61d54148f11846877b014a62b0f9eae83e0687dec1582a1af62f856b6431fa503456530565b88ad8f9e8c80adec131fcf190560889abadef61f5b00573069bded5c06bd87d0d1cb40c02ae9bc5a0a9742e81814b5ec2d0ca665f3105afe0abe8c81a3d88dbc24dccbf20bc8e2cb414740142b069cc656dbc0f928a21f328c80d23198296862250a23f95c48c8ad281fd3989552ed80c5f4a89466e6b211846b211ab8fee6ba2bc56fa2fbf889ad23c1b2fd6ac865515703156d08b064ba6da7d904c2a9395064db4aca199263683ca8da19a57f00e530562a9a6f192e40eba6d0300d519322c0e42313c4660341c840d4395053d0b)
(br 157
(k 9 13 0x6d08c243c230b01f4ab23a48c830f5d01b4a0b1cd3812028aeda090f14a12160ea945411b6803230f5d0b64304a1e048591d2b781e0485974a52b825048121b4a46df4e260684a8b029b5cc0515db41cc8d0694245d046daae3e529741d0c694542c73062b2151d39070ba1e02c24df4a379756cb2224a82c8b128235b5d0f0424629842472a124393a4e9291ebab6060b6e2037cd1e1f7b4d01f332990dee1c07b98440f04bd91828e639828e60f928a629c981c143c16328e62f8f87823218f8860f73058b1d234ba4787c460a7207ce6230f06a1cc031f6f0f230aa2b5903c8e2dac154540f2a99a685f555903eca0f8df3a1e464a05655335b018221f03a18660ccdeb61b13495cc0d0b71666f6112305056553307c0c7b1ec8401dc82c03458cc1a9a571f2309a52d)
(br 148
(k 8 14 0x15cc75e4a514b16d61c8c89a0c8aab33882c383222f2075e55c341102c629501aa8748708904e4189c879571fa55915c561c9548f3cd283e2c4d2b87c941453456e6144421a219587dec14572951e531fce4ac642ca68acaf5e5a398c47d01aa8e92ca691e5333064acaf4a04daf250c81832fe45866420a5a46a554a21be85afe05391501e0a87dfe548f030ae940adac2b4b161c89a877908444c44d2542b8e01a94738f1c958867f0780c44642b1ca3cf20f8865439a8884c433173169a570649a562a0a7a00d230f054430aaf818460aaa0262b6b8d23cf60a7204c540e4f21139909883216a6936211b15053d5d)
(k 9 15 0xa521de4a505ac8562a5d0543a15974c4310b254625d0f3d02e9c3c878d60501654627a2948755154350c45a984a55030b0d62561c8c744ac39e89b4a1ede14a8618814f40ca521c536f6501858a810e1b9541189e87ae80f2b03d743d0f2821e0b0d10c161054b12510f6fa7130af28c3e0fb14584f40c3781f0d2e8df2a313d034300d8d2308d54029748dbc2c0140647550cb7832378616f55235d0ba066c88403ec8d74c4f43c4430a3815052e9ea94528f6bc192395805a50c91c3544a508886158354428869bc7f06958ab0bd86f250acdeba0def6112305550191fd9ec3d52954f612d793ed3447ad11c231e8c87b1e56254f48e223e02b029fc8d1e4c08bd822aa2a8a822a215a8f8ba5238f81858f252a08331d0ae474a4195856aa15c5b58269989a11235508c11b799d292819d29564c79019863411a30dfda0d309087945887b41a610340d448b0f316063e0a15c7c5606cfe4d1195d982bb34e93a8f0881868ae116f470344d1e9586120c79e4deae1443e210d1119046560c2f69a0894c2561236f0b3c38f04ade46aa4a80c7f019862b95413d5d0f2d))))
(br 82
(k 9 14 0x3a0a9890c0a0e94a05436f08221aa8874adefa1d4da190edb8561936ca8326d050a67e571b46428958ed2832570f50c470295413218c8eb78873d01405529e95ade8600a26de3a72ce1642a723d0151d397d0430d2e83a2a72158470e0a8861a32308270eba7a0a0e21caaa50d0f6aaa52d06659a50deaa0cd28683a076346419a52d12aaa19b686d590cd28ab28596d2e84a9f8c95419a56f06f8d55164325f578adb46d0ca2e9455f42b0f4de26750f4a50fa2632de1fb1554a37974ac19d2955d5cc555286f55331550c34111554a2609f881da52341aaa665a0a160345102ac9746f0acb48ce41d03c8c235d6d1740d0ab281a2d0f0fc46121b41c0d02d7415ae96d38bafa174ac6d0d0f19c6f0a8caba16184345a1fb31a2994e861769cfa158b61a1e2984f08150b174b453090bab61f1e21ccc11596511ca8ea2b0b40705ad8687e6d0447eca024fe3c08988b5cc07169940701cb63d6ccc0b0240e5a1d530b4ca8623055504a2b2d1d42d04c38058996945546f16959983a4d0ac16bc8e43a66014cc6e1c048b61c04998d8160f04a6aa8682682aa816532b1502c7e1b0660a091544a2b0f2d59a52f)
(k 8 14 0x2d2b02a2d5b11174071508cdc02c5974b4e40296856de1b0b4862b90dede42d8a85b1197e2cb4e69405807052d5b0162d8702c5ab60781205014d64e96e9434b5e4cc2d0162d07ca8162d057b1f81e00c03715b2d790b25a078b5e69494018a86b4490c3f33a52d05c5a16824fcdc0067e2a1607c24b77c092742c5b2d532b00600c54c42d2c9e4156c030582a620b4ccb2127e220a8dc052d3955))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch134 : ClosedState 0 238 (0x2000040086010000000000000000000000000, 0x124b3b18400000000000000000000000000) :=
(br 132
(br 128
(k 9 16 0x4c25a096012d93353f82f250957c25c18bc2c4b03c97d4d384a961a0604a02be56836b612ce84da9830d07073357f0b40e79011845b1ccbd220e15a725e0e4bc1cc25a4b371a3f8ac2b2d0d52c7f1192e3224864ac4c2525804013f84c5b898b2ff26120957c230089b0cdd18da02e2c04269645d928d86d38a66d04dbb6b0d15cc94e2443326c2268ac0d0114cc20319a31325cad2f3c81a0115ad8010fd824ad679cc364c2b33cf2250104d83bb1586c683c082385aca44d10258c09117035e020726d299ee4c9953b084a07a20f74f27761a361774e83092dc910d0480c0fed3b0898f606c1812ada0c353450ce8af06819ec6c652c2f20c5f160e494022b4192e11864ad1e4caf064ad1a0625edc4b159a22b258d2340d84b48441b680ff4a808610da726c47630be93610d15cc8f26304b02022b14ec22da0c2ee0ea5e6349d17f3c797b930d074f)
(k 9 14 0x21c321a9fc4d01054640105486325a064447f39910701a2d3309e1a2226a444d8d92616afa39e58c940d53c6c262193a1605c18884db28d5cc525a02008a4578d81a2e110b05c22a906a36a90886a7a984bad9284b221aa18b201148d48929ea46a1a9e0e4606b5e4e5b042c62d82e4d1c4f04506472f506475b2d02c924e80802b64da3d08f60c38e5ab60c7265a8e4a460e50c0042d1c493592cc8721cab4935b5346816fa2e0d53c1c2502335934708e1792b29ace450b28081cb5641310b34fe0349d569430642964e84f062216328937b1103a78426503968c8f68d3e863471c8d63210ea41a09a71320c72190e432f62222d8406bb0356393470bcc27208d8c1291b28ca32a9c0609bd210bd26498480cd426f65a13c340c8e6b4fe261687303811ec5e8606a79a83c8959520d85d642b08e4a19c0d07cd035940735011b08e490d928ac1b0380acc18a9251592c1286881e72be34217d194ce7304cd9024a0236033a786d38d85c8c474186729a0c6e9c4719cfa29a0ccf3637323cab5067d17590b6d))
(br 122
(k 9 15 0x10041b0a8054c145600a9c2eda0372e0a4795c882fce80802625b832bf3207fc862e0d97c5e06c94035e158c8027a7e3e158536505c7e063ece0b9051aaa6748c010961c32860150c1b15b1c18939b013dd82a681b051a919480aaf8184631139a8522706c54140400844d4ac115897c1891d481434f400674ad8d0318c7aae5491a3cdb819160a6a6349bb705431f08c522f98c46112503449051a95c883803250278de30104402036a4ca128040d4c2cd78045214cf211a90d072326c1b2f0475e27071cc4e0c934a78614ebce6361cc6d94041188836a65b8394879b71784a9188c985e2c87a3716a624c33a908c4838682811230281b0506c22465213401d35e48e74111b00a2379592519c3f0bb296e5f2e41c0c110d9724d8d8341c14047c0191a1f65028b8190089675067e3343425050708c7b4e93a7e8319112b0ac1e806be0236128ac19828064a01d4c2ff19cc2a0602367e158890301572fc4708c48010304b8e013f1b23194470311cae03c1f89263c83cd825490081a250ce1f65011b9d596d0b01c1901e1c87232640f76f224c1d4c1b01c9d1b591d217998d9620e3f236d20c1b3f0e606075321c462f88d65e401dd86c118dcbc883cb589b595f991cc067e3e4a318c65f91846b33a14c2d6d062087a1b4e1883da317c7a063e0f8341b0bf4028d92b9859f84a128354c0d189e838081ab9904c71e818063e4ea0c2cfc23248146a0c8d453cf0d072b0f)
(br 102
(k 9 16 0x3936a4807392b1241f03e03076d5f01c7a2d35010bb632482896da5d91cac6d07cda961a95abde8432510c83621a882437f0112c43299282f818067b72023e1c801394308200a183968b703a995e53010b0219798c9444478382c7a5f9ec44060c070f407c22627a038f54f0c3d9783e0e3d330105e07032180ea64a7e0a00c2c044c404f4010347c7f01c149638c1a0603a980859fb68d88624a6d04bb0f6c40b2b8687a3357c2f96dc81808f8de1f98c863e07f0c333183e0236160842406018f9687e008d836009f8b47cf431968162e410027a12804b4573943004259d0fc6c9b2d1f07054d0956200e921781c950c7a044208fe860e7236c60a1085bbd251a86383c4a495c88060b002626d0042e431f488a614c1faf0b828080210d39062eda16362384af222425266b1e80893178f40c13c22d89404a98123e0cc142c040085b68d9f86218a090c095e50c2d223c80d0309416746d1720a02430142c6c7c1c010f43d17004bcfc9d3c9042e20cbd0d220e008827e910900501488d87d49a3804932f9d0042f0616221aae4160b80200af81936179084bd82f1edc80616091f06a5606c9b250501072d23)
(br 97
(br 128
(k 9 16 0x4386407ccc654c231357623196f0f7220b53436bb873902dbb0d9184dbd9683e4d908d85a108d8364996dd9cc3872013930266dec846e449443964e461a984b0e12c88dbf86f2b918c31303f5a3649846067b2d19036a60d91ac8085a0711d5d22560d91c47574b05694c6c332e6630c6ce41911b78396b0cc7236fe0b5350e038b6cc105bc4c0e0d66a3fb2d2326c6c04cc4139312e66611344e6c6c8494210c3132127f93661909285a028846c2632399422d6f23011628206c026a3081c1b57a0d88966c4d26c82362625c2d6f4d067a226d43a2263642961a8961310de826079104c6150894b40e4656b620c2462144245a44bb5040a9508253848989a96049690c98012b03e2d1303188362d588b69d064ccfa3913416b021310647c4c07242621f139925806018f96af85b1880841013fd389d1ca088739310240ce18acde834e261c8828301159692cf40106202be7f19aed3fb58023fad922724e8cc72d62606c044a2da4487489ca3c4c1504a20f163f894b311958a629bf8138b0275e424a36168cc4a912c95e2b6b0c4c35b48831208b48494244c4b682fe36720b56416b5918410966dcd861f1b012f)
(k 9 18 0x8c89bc5a15118bd13119582b910acb544431f002132304a465616a887edc489888637804848c45a18b47c1690855457c15c886a0bbaf212b512d93079431f4881115a887cb4bc1195d2256530567fa725ca62713258012f113104baf009782e86006b4b47cf404e1ce4132585cf41c87a39a725c5800978f4146a2e860ace43eae06c141b378e44c5722ce4385e83110025e25ad9e95c7b1fcc4136f08e3d8d8288e4d8d9192826472b9108404ae62b37addbcd89b2b0b7362651854270956c8414109584d464c011bd6cbccf2b8f96849e67993882511fc0a2b161710e1e6360c5c443f9440a363fac8fe3f9522e270e7223d0ef223c04f4015d8ace55c159e6dc7d014fe2b8939178197b0ce05415063d2e7a0146cb2098670f8982c39cc5815050262a0fdb8ff45d0c030ac026a13636023ce6c94141aad8e4be10e24141b06c06b405048430a87c14131601534324f76265a036fe720d80a724a1a8fe2609918e4ae441c250ca320206406ec16ca8222d5f03e5aca0481217088b43eca02460445a8e43dd82e238f88401dcd6d4c1f111b06446084659b7300965216726c7c6c04a91282e1f650659b730f8dbf82944142258b51f1c855c211284a8f22006546525232b0b))
(br 147
(k 8 13 0x21c1ce4190640c4433569641303844642c865ac0201c2a13bb01c04969b0604dac5699a6c39e831191cc122bd342cb293524023581cbe28998c818f809510654dbcfc87418e68b0de6726b61f164321162a0a9a0d43f449ec153432020e5a1fc332f80884650e0289a7e0281ac30852c7b018fc44ac662400aa41410c48f44b192b0ac92db06032023e2d83e1e8c808297a3288464acb47f0054c7f14c941423924030624936027eda0c83f0056e848e39c1c48f4ad645903d99a48f183bb4d2c80399a4c3873c300c446434328c92433212b510b)
(br 87
(br 157
(k 9 14 0x32f91e86479e85a16898090b1ccaf7b2d0506625ad05a72f6530f07a261e8283dbf5787831089eb6c18120b0b47a261e87b5e57ab4117b73068291e2d8420622d04f6bc3c09078be06431e8f8091f07c3c730481b69f8d8152d0f44c3d10c093f258660187a127e360496dc8093d131f06f3f07cf65a66378362d1f4306c5a07c6cc4f4141f81c5abe0e46c7b3f330df5a1c9bded6c1f8b68c3f168f818410fca81baf313d0f4d10c07531e807094b57c2d3d06d4c0717cb6fc3c9505ad67a24a3d071256b23283106818061241879f80d0b0247c1c18df81f62260581c070f8481f4a87af9683e0d034cd06418317316824fc830be9007f99afcfdbc440902306ca0f1dbd20f9bdac4c9b3580e7087b981ede028060b65078f969280f95044c49b250127e83062127a039683f9b2087b999c110583c3476a55360a168af16c58342d943f0f1f1b23)
(k 9 15 0xac2b2d04a46de04dd191bd94dbcaf11cac256844a46de5a12618b4af298336514c34848636298659b19486bc2c98e531b7306912de7e37969182311d64fc73049695858823ca18c40284c6c54098146cb239934b28657391cca63c96ea673430ac542c2506c54afc30d415057308cacb41c1e826041ab13988b5c8941fa83af1d35e8f1c9d38e5c8341c98b9998e64b5a2f8cc33b912bd94e3f0389ba307e96273ad531e4de26f0cde07cd784a20a041a66104d4252d6fad26c1a19896044b0664a5adef69a07b864223a86744b09d195a19bd862a6363d8acb4644a8c46c16cd9280b3f1041c831f96b980d8f76512821a038b4ac250d64a1ad08994226c1fa4d252d6f230f03eae10c6c833d050ae722b9e9a86b2f8f8331f3d2b8561f07edc2a861bc1413028d4ca5607e9a1f8cb28f968184d2c9c9067a1a86a050feadce60644c550c2f90ce47aae0e0d81b16af8c80e62abf7e831b2247a1fdfacb68891901c7ab2561f43eca464aa24890705a1b953d050b17))
(k 8 14 0x8d24b607c1e461182a5461c8c0e1e1af2118165b7908c2a92de07c160f231ec17af1b25036260d8347d2c16a44ae569ed6c1c16ac4f41f2503e3639839ec343ce40a9a90c572dd0ce441a2cc4f419378f4ae430d63d2b044a12b512d030fa019f56c033ec98f4ac24df43fa01b985f59156d194d132b58873c8448733651e44933088186a881a069e828588f2b3784c079281230e6894acb49615c8711878984496f201e51338711822533686801d6886f605a98282d0329879b49496360ad6ca7534880f3f6f0142a02928093f2b2585856378e6159184bd84a2b0f2d4924418a9c341b308368226128ac2b3d2d0f392f21)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch144 : ClosedState 0 238 (0x2000240084010000000000000000000000000, 0x124b3b1a400000000000000000000000000) :=
(br 128
(k 9 15 0x46119584a0d4d02b9126c4809a1128348e9c28ca232660cab804d091864ac104120ff0265764090689a69f89a96064461192ab4cc02864124795046ad33254d08cac07f8134247572d0a2467508c94392b04a4626249f82886918ac4a5a11809493f0345925144acb48423224474e0f825039d046831616d04e6127e2548ced8b34c1411ad8487e26ad97c4e96c7c8c94b404bc208820d1e936332f9688ead4b0412d6b1e95ad817c5a082b5b0922401050d4940cfd3411c0d2c5a208a612004940cfd6416af8f43d2b00651a08982b0311ed6827e0acaa825a66324e3a976209c9281a944ad6c1c92c8866641286b5b1c99a68255b02b509356c96a48c032080923d194412b58f45e128f62d06a64420df95c09208535b13cc998c8982b07b3339255b2cc2b1426b26899849402b646119d43924d1cac092380ab8092380ac8021097c945716c4e6626325a0566a8e1668eae2384a72b69a35a147247594b63)
(br 140
(k 9 16 0x2b3181ad8797519c06011f24554bc488087a23af07efab6274bcf23c8232d2f5b1f03eb217c8aac5842008027e154be46fc2308d8c2b26ad814d0c3e46f214c8c1f8448c7c04aa5f3a005340317c88b62f0790bc05962c7c009f96c5c8cb44d8080b5948c047c492b03f2590978924eea0b81699ad8085a2f05c5a664eaab24a04ab22cc4c5a56422c85722c60b45e4a2308d8de410da42d1f939582e231262eaec7760684c5a04c7b2d212f138532510cada524bd065332d06a687e17969a47f11044d22d252302d2b5b04c22691697c8808335b1782202b10445a4a068b4170ccb49cd2b22d8222d2f91550518c02004bd5411a44b202a61794e042c978039d2cbe8119318c2b02955cc632dc996bd800c888e74b2a64211846550d0d2925b40958fa2d8aa692331bd85b1fd0a454c05440465b16035b046060b4cc3f22cb48cbc040465e032d5b631f090b4265114c130a96d540c430503fa157d0a21f0feb5341f5704c5a560447c458faf80a32a8c98a67a2e022982b539d14c172b8916b48d2330f811330105a3e510b76e3d53130445a16ad805289cc5b263d177517e3d132884a1375156318d5a3182a06ea32ab43189a99b6ad55330aa2e03110b2062980c4b3fb4dccea118914c17ad3d1445a01889995938c8f21fa44a61f8f80954553a87e3e321594c915502886068bbac483f089983f03e3004eb02046667e1125908533eb48443e9f844cc7d2a9d52d0c034327e4b031f9d0058b019087b2a829d45c328aa0a46790b8158056d341792ab47e5b230fc2b5b19031f2d29)
(br 144
(k 9 13 0x5b05b51012309a592b032564e0083e320041f193323299b0cc332b082d22923006523ed6146523e7a1448c096bc8c0426964ac592891ad82b28856250091b9bd8035b1cc06023e5e006562311d8f1c5e108013f18d2cd25634a8ad8c6013487351809f92c731be0200a8d397bd842ac88e6a963eae108252f230a25e4585ee6033f0ac499cc05444b24804bd5c1fc582501004fcae5e508941497ec5cd080ab802009083480d0a897ad91bd88b5b04ab6268acae094b7165e460205b2f8b2307e5b232e4640ca423ab8252f2388f46358b2098048cbe2c4d80594260a426256b4d804d40d6d8c7cb4224e923131365091bd96958a63e94d0410ce8b40115a8c5b48820d44c22692b11d44510b72d5b9b49bd823470c80456a6c6146824616cacc6237b2a869230c98c5620bf9422b01532991)
(br 156
(k 7 12 0x17d1e3d199925802392b40a463e9440ab22cc96159d196915402ad1552cbc19568b8d24b02180b4829792e0f8c8218f829c83e8e2eae0c851431ea686b431e9585105032590d39c540c53398f405156914c3e2b81a1e8aa6828031f288c80a518b0d41f03470117164538b17ca228998065314cccac649cfc0d2098c014aa1e90c2a573a02a8c58e6412f6991)
(k 9 17 0x138a45b2f4885e0654e64150c8b809b2a085208cf58ea69c41083be7e134a6a431a089a4a26064b2c62a0a128a7a92312d65fd0c128156c0aa4a184a460657c9c2b0c84a46488869a2a8948c14a40f88ea42548866321457c8c791c91c32b2ca08cbc0c8ab582b196842119498c0c94852461c91d8d5c0c8ca8b0bb58961702a8f16bec60b81fb04a9a91a920b5819255f146b6aa5286fa004acea008a459008a40880d695827e7756b1d4f4199345639cb2a339d4622324711c324a2e12978086aa90368ca47c190f247170634b5b1f8b617472b7d3d8b647755700a9a0144cac5e71aa43d2da0b1c882a548557c010c9e8a43e959548b0ca264bb71f0d63d754c8322684a475215130ac4d2cbaa5b181a959552c15a6d48ea5541295b1f4aa2f8a4aeea00453463e00a42fa19502322cad8fdb80a5507a2cafbab18a8b8ea792a825ad8f84a5948aadb8aa75152f4318c295b05542111122b22020ca4a0b854140423db97d8c17132254d2b284be0096c948ca5ec792487ecf17c2be7494bd34052380fb13446ca4ab62f8cc561119010b2008f20125235b12eb632c618c5b2b0d41a5f014d2e41ab1ad9184a0d32866115caf8c948f85923ad8645b0ac4b225e0be4a4759112bd050144a5f22022e4142f87ccc25111929552d03)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch149 : ClosedState 0 238 (0x2000040084030000000000000000000000000, 0x126b3b1a400000000000000000000000000) :=
(br 122
(k 8 14 0x4554803a9c884e330f41152652300c1b650f21632a2d4aa80e199e42c142304127553c8386c3d640138d9982a99e8655902e3f333d1f07aa60f6a49b730515cb23e161ea287a1efe4887218a4ab8ca224141d646502c8a533f12461050706444f4ac0701d52467f00d9e98d39760e1e01c1e820795246f24a07a7e11039180e039e958954e86c1c3c640d8448489104bc3109c33393ca09e8823d1b0f0f43d0f446241c14341e81810819f88a2256108ca4a0368a0b655900cad542b0681b52030715)
(br 132
(k 9 14 0x12e3a550ca1f90b59583a54a483a1e16c84d602ccc9d549465086c4548e83c0efe162d71671cb84eb1250aa2733128c898d602ecaaa02e0b5565a9255900e1e428463a70aa81e9a0780b53552125154071d078440581866fe0f13190d7900f8b03e5ec40b0e83c64170781e321a01c3c0e8b8cbf81d2f1529713108910f492f407911d6b05c0e530881e4e32567a1ac430eb8cb8661103c9c645483884210f05c42321a18c4c974303913ac9087901c6884355449e38192448d36cae61958c631948cb8421a3a2684c1a3c92ec203210f250bd22244741d2a8997a91216b0740d04752729a1788c0b0be447594bd12644849405c0c1e26079099464acb42444d4c0f49c534bdb8a60ccbc98987811124fe4415be85722aa2a8ac9105a8c4d4c5314e441c1b29ca793130380d1b0f253b70ac332627461f02058159689816faaa04e4416a612815ec8f21726265b84e2515c58f3265a1e421226c7a1606446440181612897102d8c931e8c8980d025c4168185a1232260e16c2d8b81c26732e06816c64a12aec213458c19cbb2898c8e8253f168251b6502e3f490126533128989d3e92908c92210816ca4a0882eca51a44210b16818c86aa84991044032d344156b64416062d935220ba9136b00c554d0222dcd0b40c8494110fc220716818222d210d7a251a4416039681898c80b130840b13530427efa07092b15)
(br 97
(k 9 15 0x1411138c83e120f1ac6b10c4e390705022f2205e44f7612088460f393da925c720e9e41f39050c81e1d1e472620e99dac270c416f2079c8f23a2b53416360a0184e1e03e5cce4585c1e3e0794c9c1464f4a7358724d25d5c45bc83d1b270b0500501bc8f83e44a2c1c1f2e1ec3c9c64b410858620f8583eae9d7915c9701c9c3c1f2885ad81e05c08270f4101c5a3e32126606c2c411087c3c81007230f41a902404c98bc14791d1e41d13806f2160bde4247c1067410843673a364da5442320c8ee393a17999c89941358bc9c3c0fbcc140f99ca84600e5c4e1f3313072d2503ad6099a8720a03d04131f09044233900e1d048983c131f0f24b8eb5d88f2391e4740b098d82999e83601c7cf21d0d9981b11839cacbf81cac8723321136160c42c74950725850e40b594cd65443103616123c8c816ed00b16cd85a0b07031900e5a178584b880e311c874458396842670b251315)
(br 147
(k 9 15 0x7c1e0b0aaf2b20b242510347c2c240ac2155190b150121607812150b215302f1041c243c078680e092b2d8900e82088a8240a98819651881c131a8490c95955342ab9b2848f9f806a89ec06a88426b595579144621946c64541f2a8551f650f653051ed548410aaac81a14e9c7f16a212160bc4282178211b550902da084b58422b012a2210d55990b61220825341c3c02a887c0f82aa916123c8125e1e5ac320caaa0878552519464210855414050d451054d0701c3c1f8f9ec25ccb4cc0704d051302404cbc843c0c41e821f4d0bc8414aa1a03dadff4c0a21a620e12e1a9a1e721c862069fc3d6c4d0e4b4084146c31190b004c420a3682b6084c4e4321f5a0642c1ea6042160a190645400ea544422d144ca210b144421e1aaa6605c42622244d520596828b62f16ccdac1692414e441848921683489169992534155411168162d9b02c1e2d33192b3d)
(k 9 14 0xa8f40d110f45a07dc4241b05a3e7207cb55414089e8aa54a880e2d0fed092a2125448c54a8aa848ae3d18954554106c552d098f8111b08ce4314905a079e87fd5544143455153300f2d390cc6c33550551cd4868335503ce4b48c940707a51170f42a0b049f9220e0296a4812488a8afb33d15f66491e88f093c414ccb55402ab8f45a725604d5c2a2894c53189c8661509959e857219e813069a24a66814ad541e834cc56a25a061180a6615856e61981d332b2d0ab58b23c8685601814ccb42b298ca662aaa02862190cc14acf42c2a8680d130b4028c4344c3ce43d03cb41204b380916cb99c1403c16a62603fb47b2984a88111684aa8f2599c872531b2480b1302c443908944b55414342a660a62987848d81a55110980b2180c14093441a06aa018796928313d0a2127e0783a49124155c24df9e8a731078a216120482c544c2215b22aa2887824511287a0a090b2d2b2f21)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch154 : ClosedState 0 238 (0x2000040084010000000000000000000000000, 0x126b3b1a420000000000000000000000000) :=
(br 97
(br 114
(k 9 15 0x12838167119494015112e03d69e8b414cc048ac4c7511cac843d09e23760a23813312141c240a0b4173201c244f053d2b010e406090941c015125c220a370623cac4e058c4440880a568600cf4c4032daf01c33510067a4316828d84a2b0e456257d1a44a2b0901c7a0a1320e23c1de42b3dbba90940e7515a5c184b310141c5625c5606092d09c133aa5894092b0b01469128141ce56d343902d5b4b02404349fcc4e41c0a014c40d998ca0216008020b04b296a884b038854b03989c862470b12e10d14168eca052d755914c0d899a4c40113419808d828387523c134abe83a1a28ea26802caa2170337112db8367a2609b487d9504e06260e164b8241309c02caa224c948a0b0d63d65057525c130900c141cb43a928842181643ad418186245091305c3d270c4244f0705111900a5b0c91e020e158052395d69ec1249a340573072d026650107a32ea0c83812472b0b07f311c4b32e1649ae20a0e72ae0360ace12cff2e0d272621c4e4972ebe159a432260e456ae0a279a4324a0e11c320c99a9807192cc331b0d36e32a679250c42fe3a38952c4711c844a56162c8ac298a75a364a1c45625b31524a2b4f972dd260d2cea62646d672e4a569f52c135e95a38135314c2666299e52e25d964c97072519451d)
(br 99
(br 143
(k 8 12 0x1d4d2be11d16c4ed210ac364a07d7c5710ce41cc73c87c2e160564a2185c568f6e8b521a494718d8d37a262100e6bbb1ac3635de89d8842430b8a14714a28210bd68bc2c5911c5216ae058fafbe8098afccae05edc823ece2b8942b29070948e29453502e622c48e8b5e0af0ab20dd888a6a257301e5c2517c5e163efe16d042c5ad062c410d9288220d097a561f470b71690b081c8b1f970f)
(k 9 15 0x6212263503ec44711cd4ac08a844ca10a4461404311281c122903e039684a0f9685d685ef6261483e0797852b410896b42112c2cb879421388822589ae844a08c28386bb11087c18d8860f0a4b4128783e35bb43d7c6c1f21806930a6dc2c751a97a1f032d09c3e410578e451289cb43d1c098d812048d84103049a8f80e721c86a3e863a8370a2b0b0255f0944c0704d36126a3e7511c72565a4b9ec352b09d2e8e2c42621df3b57c6c97184820997cb49427d97c6a62721eb60440ca90b044245e89838855d94822d69ed1c95d48d2081297139093656836f68e3d8c22d20d79c928786b5ead8b6bb2a5ad1c2d14902a92503d52d67257069a0482faf310635e070d4579a9684ad86247ad09b5e042633618808459b47ad0f05b2e1a847b30c4bd42be4daf17d2e358084516a857c9a8f5aea3a82d839c9883c4d6b1e41682c7d6c242d058975b058f83e1e8f0ab20a52ee215de83eb207c241aba9480e0f970a5ec13024d434c7a0ce29a57e207c2975352844c5b8505b0985590101c072d0251e048a5c47de4290a61441b58a4ac6b18ac9c8bd2cd34ac4985ba80b5b19c5c7c10958b32b5b0f4757))
(br 89
(k 8 13 0x8e028d8160515a361e4e0f9e4090784e58d683db153051b06c051725c1c74cc1d09e821e0d88c270fc595e27310376e21d48ae832e0e722651c32264ad2d47134649c389694c16af87a509c4b6141e8b81d4c64710b8be0e1140fdfc5af9682ea63a0e8621d0c41d8b1f1702e86572142c3a0e4b8163e5af266218c419b0dc6647f0e84605570bf16620e0281d6b118868aca5a72ea288422d8c4aebeea2387c7f23084caa21cc82ca2650c62beea0d4990f4c4aebeea1a91e18b80b0784823092f01904a9a8998d842e683efe4f0780bcd3f83dae2c7909cf485119c9881f7528942331e51eaf0a13878c81e57090717c750fb281f13d695d1c2bc4eea1f6517c3c64138782f651f092d01)
(br 134
(br 69
(k 8 12 0x520781e5c104a21f05070793d68018389c720a44b2e0943c9eb42701e4a72f6698e4ad6d340f81ca4791ceda8401029070507c25e472e2ae028364a0520e388582bc8b602ab9c97e128d836b612d995e5c7407c240709d043c4d8f9d5947507c0c9b0f87af9281e07af84e7502c7d94040bf3a078edf9365c0f2701736072f8f83e1107c132e0793b88997608bd803bd938d8079701c9dc40444f3636026992e1f71750519)
(k 9 15 0x1043e02ca1187c14052f846239ed5c63a3c895835028e6ca0211c02ca56a207a79235b25c22323e061a80c25c5c9474ea8a057b73551cd8659b17a88013c85e17819aad802ae3e1208b41391306c4ead9192a5f192505eb6191cc3eae02184745b231840617a0ab958784a5f094322608c14324514cd86a284244d4411ad864010d4a55c7c128049716c3316261e2dca4d4832da5c09c4856256908c6a531a1187e2c15041c051381d6509d451906a49b2a28e8321d79bf06a0383c8b2e3a2f8eaca33423c86c0f229e474bc7517c3c1b2d845751143d1c2f96c8de744472d938652fa396cf23e9a4a0289471129195c25698092102b0ad81e050872b1602819161769922c22855c0b910159a254dc708c7b9145b70270b0483f7c235940a162881824570487e39362103d5a460d4358d9b10c8a2c9a380f4702807e3489281ec21268f7a23c8a28e95d997a4d072be4600a0e453913b88238888a2fb591ce48c0f9e82c3907057507c1f0300e722b935e49111052903c3e178260e5dba827471c8780f05a38f2b63e9a2689ab607a288e1f03c3e9ad62746cbf791c97872790709bb745097459b033a8860e228787d7c8c038d8440739910792f4b83807c7308785e790b0727973148465b81ece5d14749463c88075692918d6074bf88834d0a33a3d23bb184458d02503c702c12b6459b086510787c0c1193496ddad1c20dac7a574d1147b07910c21e07a9b063dc8a28e22507233903c160725c410f0589805128383d8405de9062f91451d2ba9))
(k 9 14 0x191e6a47d1883ce41d1c81f0103ce4331e008643a39719919c1f18874e48f388bc52190b170c452014b83e1d792fc9a720e8e6840283e52f24b8a20a720283e52022887c663c1cdf84d393116c1f790087428a69c828f21f0e9487514bc8cb883835269583e4a1224a362bbc84a3f82cad6c2308d22a611a441b3ca69289178ad9328e5618a0d22236f361189c220c41e1f4d251220f0f9456c812887c1e8e56d60960c577901e792515cad6cbc0f1343706913c84a2b0a257221f5b07013bd81fb7144bd4c6c2c4b9ec0843f6e2f0b531b0f052220146c2229a04a21f130b007da9a5c3e27130f190198f38cc832261c4198f1f07573309122a62709dd402e988cae5b0e8691d912b2f49a134e41d26ddd888c07e14bd136b2f4111b0509e91188891bf885046f4141795ce42246ea1148508a9a570edd83d881b03244244d0e49a111b07052908c56d7846352883c8808c1a68227f23bb00f835da69167f23390136b0c48e4474aea4135ac322604c536226958641c15ab44c291583e98392b035171f0784d390a4041d5c2b5d43e2e0a2ae020e00c0a0f9043ec44c663c0500e0b052905c4e26cb8218383e5c5102e0a160f27ad5b005c2c1ea60a260639ea609c141f1387d6808c88a170381645dd9162ea63a36188863613cc44f431911333d)))))
(br 93
(br 132
(br 114
(k 8 14 0x10d5535221d122ce48cb80e3f0ea46a44e858fc3a348fe45f42d9689a7e33485643f0884bc4d696c881b5821098e85b220590d64059a44c0b489085b12cd28b468590acbe97a17a424b8996c88258b42c85640c16c883a019698e0196c8c99aa38d659268349b12d9c2e423581c42d20b6443a690e12d554da9084d22c9ac9a1f92c848169cd1344724475a6a5f4912681ab20626c0cb6470e9a928ce43258440ec69d45c1d2550c1c251c29a1f8d6960e83e6ca8d24b24cfc8413654d681d1137d1a27e110380e5a19afa162d21094a316a07444c0c642991c4c7d09a8c0c0e14641c980d3413197b24c1cb42d09829f9898187e348fd6506fa1609806930aa9313a37b06a13a353106d23f7d9109)
(br 134
(k 9 14 0x3553bd9527b3ab084d750484a0965094914711c24d64c129792e1901a1e8e258344b1311c5e13d3b292c98139101e4f060e68b349d17928aa191245e4a1a3588f4268994944c0c9719463e79a984352ce44aa068e2909a59d1152d6549184bd154a68989a6a072c3663091b292cdc695a3284a6aea0f0190f136104c1e06095941d13134b391bb0029a3080e46b66e8c7b0e453934e496b43a4a9979c68ca84d0bc974426928aa061a0b2724acbc31a1343b2e2aa3839231544b549ca688e1dbd25094644c009c29b9aa91274eb709785940e9291cd5d45c128644c129354f2b9a134942603b480e1192f22274f520be9c099d5ac12898e16b12ba97c588e2386684488bc74223085ce496dd9423cd87329539792e4bd384a297307354311c4609555640480c3f0f473341e233915a2e3f0940d55347b25c3c64037346a658d11c52099b066ca091311c0623849843ef4048ca0b47590c8086a0304b36ca184072e01a38274403328244c0488f2603d10244c3463a5c171a13499121)
(k 9 15 0x1fc0b1f875b41cc5872059fd24039fd3c05b60c93035ac085f42c6543552cc026b8126c0b0102dadfd1c10a6d1c3a10c0f527203c54be8590d1cbd1d2a48e72d6385952a35d48c38116c3aca03d4a9a4870b5af4848b0683e540b22dcc390d6512a9a1f42d949229c16cad752aa4a1642c3a1f8745ca9074d50c12aa8e40f21a396c39128a9252a5ad1e0c2a4439525550834e908590d1d6495068840f08426873a320f901912c1a696421ac8330642106d22180cd5341ab6936219c9549566a4129b42c1e01803d10b06b9d030f210ddf1b46b2aa386b472a928b62e518784a154324a4d952a44c6a861a494260645c34473688e295b351dbd4b15a1e8305c742ad3846441117a3a112ec071d0740e93238e01c3c3a00c4dd49d586bc3b232e02efe26070849e910f05d03520386c5b58420b844340b93e54ca2112c221b9a248340200a0c0d9108ce80611338104c952dc4c0e99868b81a9efe323f99c0b278181ca4690b219030f006568b8c8589e3385c5f7a3a0089e720bef4747319836d3d00c26819aa9d221344666a941825990ca067eb216002db063e883bb073f1f43f0460c1e444984c646a590f8105b2ed366c0c1314c1f8440ea66e44131f87d194e7d238a60986926441fac84c12ef897062be0c7e399a60565f42c4b22cfc17cb086123a0c4c834b930f2109)))
(br 83
(k 9 15 0x2927f18720b9a4754c3f13c520f221121e35bf8080e0f4f0d0040f6b368624f7f13c95641c978a45905b482f2787817c78b2026da138858298f06c89f8356719401179a9c8d27f0749252008c7931d6d0b170e419368c4040cd0b481e9e249483ab95e4d9acfc7f0707ea24194644491442d6da407c78210f0fa4823c7c34b208834b2174203d043efe025e004e27e02cfe7e191100e3e3e9fe4524a4244901c1e722882c0b07824bc846b0387b08b2818240c8792a2109a1010c2350704c0751096903e210907b330881895942f07c240e6a525a27824526385ec35e0bb68bb04b48b46717db08657170a49e0e2a41c12d20383229008183cb63c0f00809690385db60c3482907ad0a6ef1c04b4b081a03220b80206008488822044cc64da0887dac62038443f03a49487e114f7f3d)
(br 139
(br 96
(k 7 11 0x20cca92b21983e0708868662665191ccea112b82b220eaca0d6b0fc24dab20882259652f51205c0f1e1f8899868c8085ca48c949060c86a055917015220f81464fc832985c7e1641922193f0f4f)
(br 66
(k 8 14 0xa71a84e21278040c2127878b31d09e914d550392a97908421ca68d5a401909229a9e164841e1f0131bf13427bb0fc15e167e025f7e12008721db313c2100b4c8813a8d4834514903c0f51394d0cc2734a880932f0b0cd202b2d6005545981c5e4f390557a02ae13d5472418834f9d01590ca350382e16d23481d3c75b44300f1e03734ca2e0202a9a21cd32826884567425a40b05c03110b6ad8f0b1343ccc9ca705d94cd02a9a0d110702a7e2cb28180363ccc1c3d3c64014886d491901207114880749014d29)
(br 56
(k 9 17 0x865b0e8011f189b55c57030586d574886a3a0b69164321d4b03c525a2786ad248864049a0e2489b7203a9eda6a0a96e160c9b40c031b5043c848307c576d1700cce7e0e82da44d00a441c14108e8248bb6ab80208475b6f4124162415149a8525a9a108d20a002ceae0b85b6ac8438f01f570e8b83ad23f6702eda1d0b0fc961e3202aced22d0d24f0507913fc8fec4f0da1f5705417062e0542c3e008559c1500a99f8151a8578f41a45253c1c0b15421008782e165e0082ca4b4008b912921346a2e2a3691202150b112920ed37e1541f05a4524392a8d62a924156c038ac193a682a0ae821507d83b48a6a4138313f011060a29554d4883f17138c8322695a324e26a4491010141a329e0e221ad64320b6445b2b82b237a0b4510d6b590b2ca05ccc346404352975)
(k 9 15 0x244e4585412d2178218b0f019698e5b1a49f5a0e06dc757670526d35070ca325703170862d65126ae1d1f80b761f8156d5717670fc243f1681231272787ed85a0105c5a0e0f0065a1787ad85e0f2780f5500d682eb6b206a2e0eae1699c3a82838154f168189e1e331e1340c4b070074d150b292db520a97a590c80bac18062d0d2ce091681f1c6927b08d22a349760d0700c0e5a0322488189fa4404168b9064e32060a21727988aa01834d03465220e2208554038a84eb6022494c29a4b481f299a9be53054f3f2f40501c2266028a912350d07f81b06198355e04889f806090f83d244480a2a01624356c05148340399c14122a7e029a5485321828d624690962d2d9990aa8622d8fc24056407014b4054d11686d2134d23f16a48d2aa1887e2d0882809781e1241a1105074f0432783a494c880a0f124073504215f3056900a0e0f4f0146a91291dd3))))
(br 69
(k 9 15 0x2d64052d5e9440b024095b2d012158f38a8a483fdb02a16058257a5b1e208b41222aa0c55c710383cb4e40b42dd305075b64c570e8163916a6872b22b8b545ac1d0b416b2aa1f92c512d1352416acaa85a28ab9c87e4b168e979081516828626d5910c038a858067b2d190aa2a05832065a7e168e41f168c8070b0fb6803c789ae20a6d9c5b4339e1680f1e039ca1ab85a022712d0500616127e0e70c189c80c860e10c2b1e7100a09714d3f04d71050496ab83947838098f3f024b564bc0e414129a018e40cab8542c5c1042ae20a1442c240b02c25640780c123e0b193f044b882825340d188fe12b25094c950ac78c8399a2689b44a6b8828242c95e844ad0c78c96ad809760542c1e0296802a08782c0b0903c0f0582824b56c0a9445ad60e2160f2d0503e4087c7807bb24e99c424fd342d1ac2c05b583f0b090167eda021683ce42103c092d043a617b615a9a1e0485ad3050b8f5559006222c81c2c945cc24359550444fc4b104b251090f12c01e24a21a133f8a83f590fd44242c0516c053f0b01cf6120f2d19270fc3a0c8221607c2c01193f090111faa86a0b5b4d00f82f36553464351d4b002350e90d9c120c8d41c1cc5c1c3f0652c2f0f83ce8742d5c1c5240200deab83507058e81fdba806cd1129b05710100571015b07505cd554d024ca325a520e88b0c8f83c171e038e4228207802397106ada310d47c060b170da24926033a167e478b63e1d075705c7e0700d0b1911154f)
(br 62
(k 9 15 0xe3a0e87869670fc3c190cd8f058b004a41e441d00e5e4f9109c6d4f0f0d0021d368c21e16c041ce40e81f1c260105c71736d0b10c4f030789e2907910162e1f8e60e2088414396d2f0da050b0fc3c0e9e1aae06d1715da59c410f10c01a1073910d020136802fe279fc1923808321d01c041703a7b6ab85ac81faaa686467039c95204dac32295b0645286138d6358c9b4845206163587a586d408da5321002a66d0db270271510b1d27e0701d2424a9807495b691040749299101c9208404bc004fdcc075b270f090aa9a1393c641ab38112f278187e29b484c8836b4d480ca6868a13880898ea131b4324f1785f44270b87e4b08c6e690818070101907010d7f0a71603090b1503c295482e0a16178541c03cd85e421207819271485802150708426843902404052971029910083215ea414d30094a08541cb75391c6519148d32134ce22e0a160396b4127108043ca302c8e42458a83c0e12b6328020a06a05015b004bc49009483a18d6017355402aa978324911d640341734e332239220a028373554cd09807190d1a86a0709150109b8e1553444490129032d)
(k 9 13 0xa21a150b0b219551ad44b409168094b1690835858b56416ac812254b4d552f0194b3f07851090a29a2a05534ca3983f6d090a90ac8593805a690642354b0b69a17a969a19c715432225a520b81c1f9089a3591154f0329e0c85322120fc2e42074aa16d20e494829eb20c964bb0e82621196902d3c554c0b028056712c25a902be838b2150ea0a5a02954050640afa0ed2b6168aa015f41da43fac8b40315011715c5a268aa4dbd4b2902a296712c5b4e1249a5275a90a4ae1160b134d1500442292d0300e752d244026915053f9780a7f1fd6467019fc0a2a9e0268fb71076efa96150b4267d1f4541c6f89510dbbea5948073916e0e20d346a52214b0260e2a15484b45c039682c14838e966152c8114d134944d294b552f02c0280d340335154fd143))))))
(br 89
(br 132
(br 123
(k 8 13 0x7f6b024055a4d819539fe4c0ee60069c3213420241fa0c954035a00ceae62e662b52c993495296c21d4ff2e0e0d4fee6398ea7b5a196dc6b7f97171d1fc00998fe4bb353ac66cb3024a703a90046c7e19a5c1e04049f832b11b186c209064352c843c6505dfc651f5a44705de70c949b30c8499129a60404830b8735f21097064d80139cd909f84d083625042fa9b010033a171433a399d5f4852c030b9ed6806673c8aa2a8754c55673ccc8793390a5893810067d73078fa0f09213f1cc5ccc2c1d074aa4a4e8086901ad0765c0b1c9540b0114c2e3a664099d860bbf8ff2e00c3c1605cc9022e0e8399bc90600d68177f9703c070d333d4f)
(br 108
(k 8 15 0x1700472861c86602d6218765c390657343014709aaa30e054c1d972b40b07a99549c94074cc1d25730867210c3b2e66058aa1d13a5e64811725a904a9a0c82f16667e05c747f43077902fda008163f0e99b582fa145ccc64f44711c2c2e0df650b033f00c97cd07150841d1f8a894322f9340ad0935aca126a389a335e07494070e90c1ebe23894d44db59369b6201607a235217302d46399086a2a4e96094498a8cc4b2f9a28d843c25d866c0945c12cb84a5e87c202e245425e9d84a7439b8d012c68551c97a79b93650cc790087494730b936159347352d)
(k 9 16 0x2a861c864cc0c8584799064550c19049f8084f971fde4320a8b4e46b04886329603502b1cd3f87f950a8c824041c0b81c5b2e1fc1a8d2ca2e07159739084d65096cd68e198ca58e88e092781d331cbf83f090241c041f9a47417219529e0e0938497431a46a4982d9474b4948c0125a3f2f27009e10248744810b839985a7203412058fd949c0702eca862d391ac1945c0e3a1945c0e9f2e4aa14643f0933150b4ad178271fed87d3f1681e3ccdac0b1f8d22dad10c7e2d4d470b41612021689a19df40e661986e75ac7d019351c12960e4f2ce40b469c7933a5df423a909767a396c4ba3a6cc82e2aca0b8ca5356cc806a9074f11c0d5b132677d79025324e198bc2d9e5345efa338e6b64713d6a5858b66b0bcad4b8bd94fa2e25dac1c2f17c852c743e80dccce0d02417e999343319c1a9a978e0688402a6116677d0b7915a0733178249cfc6890812a900d7c01e890b992a04909389a15007a2421a5a4aaa618661b61aa829c99f8d619048d88d6101a4cb4841ac8f32c24b8641d3c2380ed6099b06d3dfc5384962470c842164088424fc04c08f29e0e0488e090c90968080b3f09b0240a783936811081ca33f0901c270d84f5a9717e89e27a0554734b89e6fcc9713924f23c89d540e643c89e54b328e9c9b36459840e744341d97930190969283085503732b49c944d13a351c1336418fc68d0809d12aa6d78124e0be062fc9a1684394d0d214b0f)))
(br 122
(k 9 14 0x2992e576d0c4aa6d010865b004f45c79199b4aa8b1946435328085baff38d5fe647c530084a01231a554ad05cd2aeda00c01b69acc8fb386600a182f199285c0b92a1bc8f26d00ab8465482866576d0626d35013d07014057f0a8aa05270171f03bc83607190a6360ed49324a8b9520e1a0a660385f7f1f0cc8eaa025791c323f83a660a008cd54050e82e15e060b52aa5b80c2e3e018aa034bc8ea4950aba20da905077919454942a66caa61af92932177f1062e6901508e2a9005a6b40540cad6799154f23d006ca2a2e2981af20e663380cd23f8045c0307576d0b0a65e4d1e8310d06d897358a08821e9e46108ca682721b534e24d4ced1b78c36bb47ea57c35aa86cccaf2980b332bb683a1e9cd48724d3440a66361a24962331b7f99097231d031812b49cf40479016f24653082311054edb52b13d0d070f)
(br 147
(k 9 15 0x7152083fa5818247c330aa661721144c306ccd5534025cd44da04aa808aa9636805fc2f00885d4f417f9d40a310c94caa6d038a60694c736d2a865057f33093f194568bd94f4be0f8484a010942a0a0681202a22d854be3d75024094d17aa8aa750e65c55250344a269982d6839683602a3836255519404194540901510a60c818a8b5d4310b80c3f2249b5f7f730067e12db42239e42a018040d9282802a21c40dd6bc152382a324d80d684b12bc81202048aaaa68b67914c647901c3eb60b47a3619ad0423619530502405008e6335a0d864090153510253f7902a7e32054127e02da02a05ad8f1440f90a352d60b8425ba6024fc042d024fc576c4685c3eb645834fc9b0b87d34024685c3f1f651092aa998123d41ab43d001518b095300a7a1287a0a5a15116033f09552f0b00c6d3d01a4b890b57e8412d68ea25552f2b4da00b8f3f0d0620b3f25553302d5f250bf06960cc4a364707c81851c61392d5f06472660c872194b3dad30c3f05a41ad8f2246cccea0f80c94b1204331f5f4b554d09b3628978123da710436954cca6127e0c47ead41106730951070823dad03ebeea1357d552c0387d7c193d2d0120c163c824fc362f8aa06209ea583d412d210f)
(br 92
(k 7 11 0xa720bf7d29b285b6817b2a1816071c3bf0b5f6d05ef2039680b6a504860e72464a2195c573d0d4b4350daae353d810f424086155f7d04e18620907a5fbf6d0dacaa302162b862119562d0c31062aa9a2f1b55cf416ce02008e42bb58e81602d5d7c1cab9eb688e6d0f65c5f2f02c6b433b431093d4d554b)
(br 87
(k 9 14 0xc431090ae06ea23ccc554d2b838962b86a7f31073903412550241c0cc35943507752d081190715c8c6523c9b861085435540a8b5940332908421aea0340c29c08342411eb419531b024b595442c03be84a190305a0b951a84829928641c192642c622d030a623350907d8312b92c5a1204ab4ae0fe64c85f754b00cea7f430ab322aa58f20e160661a06092d8b053990b00c127e2091c16030496b28f95a155d4fc03a88aeea3203b681a4195d9c36c183988621cc7adaae0ccb6ad3108c8603fd1edaae0e723f8d4ce15a324736819f88e8b3c8f41fd16db76e73430331e90d943d356723c8f6d07571f0736506a885f32a6ab47c07ccc1f4365752d0a27ead02aea10a54be0fc5595549411bf9888107062be3e32ba8061eb2a88c8ad331e99eae2f9fdcc3fc48ca66019fc667d5f156d0b1709603078fe0e3e119542c430caea5a0383e5a1e2b57eea0b47d440d8ea5aca05bf83c8cbf0e40b8f33556b8b0167a6187323c73f1443987918d85b399c838ad750f4c383554b310810708f0c96f212d54547202c1c1f87a095e2fba9552c7c17c0d5405b2ba8be230f0060f5f1d4d40305b28f969283f3d021331edf94c3c0fdf81e0b535118e4b3d0b48f059f99aa81e144421f0baf03c0d0b0078e019fc030b8f1f3f30c1a510f8380e0f15c8b5b1f2d23092f)
(k 8 13 0x5a750786c94791e5d52c310c60cb63d1d47b7e0ae2d051c4c4cc2d0792d69c81e7902d0f3d3910c1f968720fd3302c6c1516af929628f30e0c4a3442c0b1f588377ca90b7b405f8b59866b255f4b5500c18b6a58790c554671d333b4336b4b075b5d42598814576d29944e402929a296512d04786c3414cc19b58f2ea0cc544319bcaa9281f534664aaa0cc95d52c3e8cc3fa05fd14b289d40c0ae6198af5f7d15c663caf9540c55b42c02c750d8e8b8fc2a86969985a721d4747e29d4c53052a8d8095517c061e5a4a05862721d02433030127a0485ef8fa035f554b2f21))))))
(br 81
(br 114
(k 8 12 0x122020643616088be45a4178181c2f0b4f04b4d1d4720b17006398396a44bc042f04c2ca94084ca11cbe8141da4671542c030883a7a18aa0b4148413432961b0b1680855065b4171d0b4f330d22d3f0fa671f45e16d23a0093c2d0e86a1d676991002ea00c664b01554d5f0426510da4223208c880d59c064449e18046611191301269190364d01348d203048c8983842b4b88d207102d2fa09b28c8e89a0124c0e1302e4b96c9b28cba85f32a692e111987e911c2065a074d0d12e11c3268cd033e9089226bc8b61d3314cf27e1165195545)
(br 99
(k 9 14 0x1062a81e47059385d342aa680b07ef8d81e324208eea554d022aa362c5723e75192902d392a8721b0123e0f192a93a68da0f0e9089b1b07c16cd8783eea254b5553413cd82da1b903eb62d85190106c2d8f89b01752aa687d04972063e0f82c5aea321cc2c3e3a5266035bed08266d2f1d69013408eb481f1d29bd01e4e69022fa16819481610878b4568f8b4cc1fa0c5a2e271101191523e0fba8721f05aa81c86938783e6a3a8526a136523e550303e21270f2d4d5f07caa3a9545e420182c723e89a1b16c58f9160f8d82d0322c7d34bc1906a3e260d45a9a1975135545c040b0e81da42d0e816819f56c0196978380719851341d2a46c030fa6d8aa83a17c04aa9a197529431e48e0f6ea6d01bd15a0285042661e1fb686601978fd546c7086a0096cd8843c470d45f078d4b405d44300e8c47138a90d5b09cfc6c07af8421a5aaa9a04d0c5f518843c1703e8c14afa181e5aea1f8433a336d19052b60d8165bbd6b06706d6b58ad24b5de866846714998da1b034d229bd2f1d45)
(br 134
(k 9 15 0x551789a088229a1a0341caa325203e720f9c21aaa0f85be107c15540903812aa5d878c93a684e0d21007e110a697a018d85b1f01a68289ae20480c1a4db28c9484d81c143e0f1b00e5512bc21e4e029480f3f00b160266c3d6c7d340f03ee41f651901330ca16148d4291f07032521084da68c94aa8328c8080106a689a32523e060351676cd9163e9a0f864040d210f5f03252010113c94aa819290f2ca023e060578f82c5809a4330094e2f792907430341f07ad8f20f99952e10d551c8090383cbc02f1c222dbc978f80a65384659b17e81e0b828d4018256c792f651f33011940a092a45bd100b16860ed20f8821f0505835010bde40b0c9e4440c22de47c240506594b935333840b22c247908818f86949180234e882f6926cb89a1a1a94803192a48c9114934033629de411d3cba183813190b621c89a9a29706b2918e89a2304cbe211901903290170380ea635343440d348435542311c9a6a1a80824e5ccd9465d40384d195f0bc074d0de113427019b0979d19210f45)
(k 9 13 0x7e17acc149982e148397de80ad23a30d14459713c52663216c072f910e8970027f072f91430645486cce9e291d33412f40b28cfc0f834d1145f4d01e8a228a474cc750a55444640b03a2e8a20c3bc21f87407088742c7ca42f02c0e221881d34089b5141f466885e1103f19a8163f0bc1c753c8c138a55407a443a420ea44a40f4f530aa9a211483e7e4f078523a662a554723281f08e8ca8060701c478ca41aa441c17b58374e3f0387a791a086841859381f0d2901e3250844fc15444a6454c012a82910858421e36268651b01044165232058363e0e61f1b012f0020fb28846c9c2a8d8aa2214c6c03298c8f949f99816550fc221f8f80891416902c11214323e7e00e01f8cc445043f1f0d29231760e3fef8da268655484298981953065b4195503a3042aa4e84236a612633020c90b6858115504c2116e8e5c22a6268441e440c86c5b071fc095225edd262699204fe8c1b0c81b930d210f4509))))
(k 9 14 0x164504b89540ba2ba807619e8120481cf414091eb49c4a40650c293f1f04e17278a404c48a064a41ca657b5a0227a183852008642c551cc048a38949f848397103f290555024050f9d4aa52020063e752a9489c7545192d330247a116744f3daf08b3a8e1882c498597914b14f79114e42881806454700c4675290cc46071e40c1f1889e0e7a0a0a2465e45090100c7a198f48c3d07cb40e0b1707a3c9f8180701bc859383e014f41d3c4883a28c87e9111a1f032d0a419149681c162e61812663d3c9783f030b42c9c090580e5184c88198d0a42903049096a2aa86875791c80cc2c06621a0bc3f2703055500c0b0663d10988ea06a881a33550b032700a0e9e0661aaa8a322a06a0e03310589c16a3a2885011c8023e1c8862d0175006454305868868196aa948863d04e45790a4041c45358720b51404a5d410ca63c7a39024d65e0580c9d560c1e8689c1c4a40c7c4711c8501297502c0622a38a401979142554fc01ba80b1f15a86830701a5f01751701a41dd9ec0c9c7545194b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch185 : ClosedState 0 238 (0x2000048006010000000000000000000000000, 0x124b3b98400000000000000000000000000) :=
(br 122
(br 131
(k 8 11 0x248d4490d0fc4a1b0d4ec0e03676105cd24343d7c1d86d940d1d9a80d730ac1b0886b08a71ccfc341b2b410f03d421a84a360a1a8ac352949072304a1a1f9585612a9c221ac206c8c4cf3a4849a72b4fcad9cdc22594ec072a49c764a0dc946a398d75e46119d8893b0bc767e1388c1d245e86c9403a484e2f3b890147e6eaa560611cd4352913223128d8ec1b1db093230829a707c9a4838681a06d385e492a9d8aa491a889490d072b45)
(br 89
(k 8 14 0x29194d061181c24cea642e6e194dc3b17cab32624c81e0c0c7c011485205073d25402d38ed0429030a41b0507037b73101a0c06af84a0d37991d8f849cea0d841ec1838371e8521b92ce8d91c1bc191c04c4443c0391c0c0d0f05cce2f84a463d790f4f217c46f24a470317c7a1cc3c0e0c171e41d5fc41197dcca6419ecd8363281a1ebe339181b03c19e80ea603804011b0ac03062a69c5599205520e4a073a06c1449a543cca052303c0ea60da54418d829e80a0fb28194858b73380e0c034e92603830b0439e3380dcc271a8a4610da9a70af1ea112402792503d1c14e749554290d776492a92d48030b26c530602c34535237323b04ba20de5437658d1a8b8992ede4346b2a49c4c9a80c18258d570745)
(k 9 16 0x2205bb03e0aaa0a41419859145da28386a4807552b0143700a6616038cd7e8a1a0063d29055500c6e4c8f20e8a4a0681473198dc07fa2a486a1ac2c36f4372292958028583ccc0b07c3d7c57b98e699038f818226e32823b2db86f27ce499ac651aafc681bdbb3cd86101a56bc3c8d0197e30bdcc83a2807113d011b0ce6e1581e02060e6565091c062401958be02259d0b0ec37a708d673712a4a3b0dcac0f1b80818f94e0687b124034326660a1997c0d930f31c4581dec054c731482a39949d80e6b1d8778e561941fc62f83c0ae61501030b1b3f00c6e450d435bd02c0659a2a39d8ac2fc340d890b0ac89290303cdc3b0788d0d07454902c1e031b8067a4c86a0e8a0fc3c06479e84a8b6602ae02c343d22856011287806010b00d310f0341e8a3380a06174e36194be05a483e0b078d949d8450f15206160e1840ac4bea3d1b00988782c440b91ea4d3239dd69521a8ca0f49238acec0060f458d890060215a4ce8a98d1e9a83ab8020d8069c469b83c0e5186e17878d818f8021249c03019d00d8b0a40f1c0f011b0b3f23)))
(br 132
(br 131
(k 8 12 0x767f19d2c6180e921a28ca2ce033b0510f6fa364a0d949d8260d9d95237a70395c6c081b8368c3b106fae6378d67092d625af84207835441b24d19d8184b211cc0613c1c6839a81bc68a2069cc6c04c433a560d8363b510d5503a706a42085540d2c21018aa3fa0442931a0e5e02435178248c4c552a40e4a0940f03a9d546c8429d546d44342886855c33589c4c17a882f4924c5e725513234018dc0d4d388d0192604420e56519445523cd807d1a9d24519469d54bc49239a9d8260244ca3359b01e09891a8550d1b214b61)
(k 9 15 0xd392c4b6103855c31d81c020182b619903d98dc8100c041c8dca21a2161a75912c025901c014b231642561124bc1b1280d380d88c4d848d09809bc1835958d8af1b144569217e64768eb201a047d079088e811f4842f9e0bef647990bece4997c421a2baf3a42b651ba2c6525818d136079085c6c0f10a59184a4715e996729932af8325441c6804c999e6f3e651c6c371cc6f1a1bbe8bac808587605d65fc96068a2765d8a56403868a24a35924aca32ec93123ea89d847bb0a5e40683f0c6ba925598d811ccf251b382b7d2544ca22e0992ce3069d841bc895ac4b5f2a4ec5e34249e5ac4b5f1e8a907f894c7473b032644b2103fa73108b8d6096ec922cb5c0886341cd44b0ce0d0b929184a7251944091445c0f1e05e560c59a892a49784b00cb223257904c3b5100f511325c780d15ccc18b217a754495240d25894990b95932128bac9cb0807819083b03cc8dc3b239a805e563c8f86b24a918f60b9ec1fe03932ce7b8f00c2e8f679e03e04461f45c730759250157))
(br 102
(k 8 13 0xd884531ed88060b2ba44ec05818620f05a98f5643924af40347c0c7a0341d98955cc3e067e361240e031f00662220fd240708411418ff64c431418fc7c6c3c8c5f0210387a491c89781b311e810989e82edcc84824722ce1c8f47e2c80a7aae1088247220e1e82353254f484b916604420611a31b721070f3517c06019e816088621e0b0300d2a3380c0e11313d07f5f19858825c8f81fe307c342c0c0385a99f8d816030fc070f02e3f95036242d4c08ca80b7f0c43c6cf564050181c051f0fc441f07d0fd9087c142c1f03883b11125806179881f7d8301d162f3f1b0f2301)
(k 9 15 0x610f41ec1839a8fc164e4f55c1606cf403089180a6e9181255033f09225395707e063d06c56461e0389215ee9184b730ec4a1a11a48760708125068d97edce6155503912f0f41f230aabe231e8dd640300c7cfc371c80e833d570ccfa4480605335086e4a0df9c8caf159022b370a86e0519b98d9f807789f6255c398dc7a361b91c18ca398be2afe3702aca28594810faf9bf885f3287f45f1503e81652057cddf5642c1b036063e1101a2b0f8d8443c578187c033d03e06024c4227a188955e110447cdc3c0900c443e5784c0e3e888791c1842118360537410461e1b8481a09fa36e6090311036120d8797c028480a8d0f2306c7d0f00a36126e08c0d078db981a830901a0f1b419b818f9f91e0f0920e1f8920e1ebe03006266e0780c8fb33d07b1e0fc183e4a46ae5e020ad54923090602018047c010388918013d0020622b20930624ceac81bc1888118301c233a41a755564042c4900c222485ac8d408919790658838132320cdc2439c487389a12749425419181b88cae0c231b92ac858b20dcaf03590b11013f05ece9d912560602cacdc37046374109234420e2387e5f224ec0e92066a00c0e92084079d03552f08c6e124491d8893bbd559d03619127))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch192 : ClosedState 0 238 (0x2000048004010000000000000000000000000, 0x124b3b9a400000000000000000000000000) :=
(br 93
(br 132
(br 104
(k 9 15 0x7d20c5e121f4260245c8b3932c21f877610e80664b705a48832c809843f00664751e4c2f1a40440aa8d202ee04bced24b008e86509abc25816904d369656d3c888323b484900956741e284a9659d910bd5e9c41bb874af32c2499549d130d63a24807341d256915d06338ea59060111d063b3220c3a260084e666c4589801e9095ada4bd6e80666042e3415c3a2615c4c1f036e488a11304e6c043f49848969901f3302c35b46419844a8be495b71d1847730de8079c2b978023a930d45e5b8ecabe80ea16544292b2f09064196532ee2a494023a0caf402af031a11a6100f38d449008660ddc17c8f56e50808e81d1fd892248c80604391a83a492f25571317102d22c86c0959635a6dc45a4cfcd35a07893a74c83c6c4940b4b0926346579c2492a24075076e57d1958d174f)
(br 144
(k 7 12 0x2f05e960b950c2011b2cb289103350ee572f04ca12483c182f02e0d24834793811847e3080c7f66570c2354b910c203771f81e3200ab86a07869263f499181a303b03399a8071fd0a446a5904c0e0f059039f06022ccfc3577049a701830055cbc910ae5e83a720c590ca464c3d8484470fc1d82cfc0c711de78094e5701924bc8314722f6036151)
(br 139
(k 7 12 0xe55c0b1320619c35ece2ee571a53207830102e2481b5503a77705139248b80206ae5e2a80324e980237661905c06124bca75b8bed872017157610e70641838ee936100e42a3125459c2b9a8e6fe0d601570cc18bce36e2e3a093070f03c0e061fb264179506c0c07308950717331944295590c3ce20f341c1e936e4185c0dcd83c0dcc2660e4c1b1db09067b070d4f)
(k 9 16 0x839d388e55cf0106b8301772dd26071de10d47f238086b13b08783f0d808a91b0e49585dc512a5840e3b662491c77850fc339fd092639cd9ac6ccf8333d1c0449a386c925e87381516b08efa17011d0b003061260dfc011c8768405dace48132a48caaa4a068da782f230bce37a179ad4410b59c417d09c48ce413145427632288a2264d37e19428ef6c6905c1c19858338e78089e512043e83c849fbe31cd63a38b0a88c23f185a41d2783c897f44f0065e1087ef8c213c5e067e1093c1e44171669934dbb0803db274f63f913497a88feca93283a321ae04caa24a922146495349024a92205a40450918066c095240332108fa00b0d5273d22e00925020a2ca924ad36e12a6690db8b82e3f0311a51171f902256973076a5ac4f2049f6e7f10232392546bbd1d17085db2550b079e020eb20d439a8db8b251098a7511a9dc6b380fb75481e2651874a71a85e1ea276c21d83b8d810c21e42184643f0118402d62497832013b51031060224a640ede80636041669dcc848d4f070d570bc033511d06098340c34b9c1605b9ca84c850e86b385748818aea7548983a910955cd66e3413178d4246a44d84032a44c03359ba304a0715df6a4a915c59850ee8ca8ae6a094e2ae262e0c87219573b83bd9864162dc392f7d0bc0d5c3f60bd5c16e63086ef86a09543663a0d5cc8c3e8ea14677400e2f7d1d1ccd65466c485e3a831a80683578591214b))))
(br 104
(br 122
(k 8 11 0x2a90632170c50636094e2aa008b2aa2e1385cfddc9d5384e733f9107a02550c855831b0b8192ace80a179ab99f8f9224a84a92d22b8ae725e86a02ee4d849a7911b21431469259416594c655a6dc3747ce4328c8d6a101489f8729569ad0ab2a16556f4331a9c4044adb9061ddd0837202724082571b2c68f8bb384aaa92924490b26241390c4823d190d20c3a2252a8322204c244a086d383a0eb9cc8d8911380a4486b9a084e730300c7cfc2f5b81a4c8164d84214376e810d03223b79531110f)
(br 137
(k 9 14 0xe965941e265a5260f611a55a099949569b7672b424990c83fdd48a483f4c9a64c042c3483d8491008646155064aa963f0315465258258169b71a4554b4cd6b38dd48a495455329a426020080227361f87e91491a4697b1902732359f9a406042e34ad224225f4d4c3534e1c5841c58556f407d099774a13880cc802d93f0ab7a1a8931322968205904ce0c8a113019b1ba923e99ce4023e8eb58ce8500aa8aa010245503d916492328c95465408b34202167e24954590eb5a5812c0be816179559e35a47c6912c7e82418ab5224a58894969612b45500cc8fc4935a252c00c2925a59c691246bb20d4f6b42445898c4310c83f91492ac68d2508980858a90217875072a22e64928d49b090209594095acaa0bc6818d1f0c2b2351c404011d410f4321c6242559551031ea12e46ae2020607b16419643a35b7952142f55bd21483491069302208c46b49cc86a17898ad086ae202ce248326ea4c0881509c6250654acc28ca13010b17)
(k 9 12 0x410f0746c18aba4459c88dd38031f0820d8f8783e13b250a440fd0918f66b1bad3f03c0f01c18fca3019064444a31a86cb21f2b8995718844b906c0ea0f0b293257811f7d0e2ae1d20426408163413194a1131d411f11a41572341b09a08e9cb38621f028ae26162e0d9652206e0c1b3f104413f912f24584830d87c3d11034328304844fc990b0cf4e110486a8322ca0d87c3d110f4260187c443c13165062e0185c443d1b0b064b2102e63f061362fb32cb98d844fc131acaa493f1044644049c074940302150912b9290a030215610af021ad5e348d2f1f01d951728c2a0055c3a2e7a2045c5717c68f916138bc25818d0ae8e8504c143f49159167013107266115918b0907eaa11c046b8d811242640808a81f15634049c24ac86b258120caa0d836b38f0a469268d810b2d63d1b01042966924bba3dc711bc6dd6b125021b011d170b69)))
(br 139
(br 137
(k 9 14 0x28a4a64997b05f1641a723d064c81bb2491b6505c1a1512a2e15b729cae826a2c88fb31d2a91e320114e19170abd829664d84c0b4e1d877c651b910499612bcbcc433c7926316111e209446ebcbd24188d8051ba70a71b2f4cb0aa8a72f29d9c9934c1932bd710837231266fcb90169c62f6360247a0c8f7f0c48323d8e02f63632121780d1b4f1394e0098862a72f0903a4fd313c6c0d9793e9c1d4b410f03659944367605dee1464933397293458ba4926831896e1463e4d9ce30a8b808839339d72050a8ba7858824f13d722e42a58a705c2e3c20d38c5840bbda783fc38a3c9f321714e178f23c7199610766a0bac86d3c1fe0ba8a493ab303532360226442999465114db8b92e3c4793e6497060b944024cb093c0127bd8d8c85e69882171b38b08e21b06e6441174f5503)
(k 9 15 0x1249c2761008065e008025e03ad02201d68084ec2b20d8455a025a4020193b08c8568bb4849428c964a42ce38620304295590a8bd680858398443e6203046b404008c859046b404c4a44900978780e0e49262522701c1213818523919a66330a018f80e0449cc43c270545c2c04171be010b8594c78392ad382255248927a88878110106d540cc4be0c191c88f039a906324781ce5a42c8d41c5b9047c162c83c780f0671072350581e3c078338dc80807c1a480b0781d6446338465907391240f03c28cc786a1aae524461905cd26d83ac80948d2510d50634a89c94e5e91f662317010e202060634e021e5eae198d4672f19c354180a3671064ae4c8146d0602b883866710b1701092ca0514683572f05e35b7015cc35028a8b8a9064ae0a2b9a8b83833170b6905c8218904d40a0f08424bf8145c2c410635218bcdcc5c1ca4742c8041f190e702ab0671064ae2e0c95cec3104659319d0ab3306362c81b088c966740b86a02555909c2209dec2202551b0236e1719830d5c64780a35056e45c055c9524817013500414741c0715dec99132e6279303c18738338823009667473831b03632573b038180e050a6e419654143fa5c815cc2a2e1638859492ac189259104740da70c42ab9c1cc8d8461907efc1910474aee6762081dbf9713838232c81a951931110f4f))
(br 83
(k 8 12 0x598c473910f002a3912706a0e0ea440e509acfc3d3c0e948071d3909c178e83bba9e1e038fc520c41c353f2706c3989c3cfc35074f91490043a01cd4a431079381e114f590746a0e83983124d439838ec897891178e86a92d202c1e3a00e5e3a3b0bcb938c6cc522926a52960742c25690d6a159010071f48a481e0d722920e3a12b42b202520780f220368522021f41c1e3a5091ad6710d41e4883a49c97872911289269124ecd4160f8380791030fc494b8387a7ab92237403013f124019f808f841972af42021e5e126440f2f03e7ecf018367f73012709)
(br 69
(k 9 15 0x5e27142120204aa85e07a786b1d87e173486a0f7e3e24cce9e419442a2e160234804349a8893501071a401071aeccbc173483d3ce55c01d5c965215c1cbc3b0685434a48ef8c3b055a40e029e3a028524f1d011651f024d234e6c280b1703c0f04859f81c9d1f88d08081605b48a48b07c162e0203c16024e4f555900b1517124a441014553c6127938c3024b223423484614150495cec04642b8741c050b0e43a5e0e81e15049f8c31d83ab8355715c741612a3502ab9cb38b8083e3f12c74075acab06071f412013f0b08f395715c7403a3c3aaece428754e2b82858b80f849f82a3a0e81d0739572f690123e024043c0a9321202164e0ae0e1e0095c0f428752c2ca4a70045e6a538142c1fab93212404fd043d3dcc4184e17aa804fc104049c64442a9f8644b2094841049f808aa9e3e214a44e0e6ae108a8b8592a99e59419f8a93808365502e3f0157084553c2c0938865093b05e6b891a9449317df89e2f1d8da481b0264cd61ec24fa77320595c6b1da086b0b1d849f808598515c13260a342ae093b197703)
(k 9 13 0x54ae0a859225e0481e0b59122422a4e108d420c28d4850b59290272520aa81921488aa78415902cd9058ecfc246b4b03f9b42ac8219b4b1d8c827a0ac82448c28bd2d55dc5703497220ec7e024e1246c9fdac1d3b1b0d4f074028b93c692597ab81a490d2294b0abe882348a8292f4b3591670fc009780a2eae15cbc0517078e8539789d244094ab8553b085a43b294b910720428879783f01076072480c89384807150282afa2884892050148415011710a015925948288492a8d0fc1c54049c6703e0c49570aa7858064522700a0824fc445712cb2e61512cb2522705c389645d5c3f090fc2a9f81d64511fd645c540417399c65706dcd6400ca91a0721154f0b1cc01c34055c2a27404c21fa480701d2404249d00366008bc6a927e11152708f139fa08353b0846a7e2a9f222a64caa0210f61551243b191c4c2ab32961d9c43b910ece2912c87e610d01244655c0125892016b004320da4524ec01274911b245c5841b2ca7aaa08016b28c1726058ae0b0106d2432760c804016b3ccbc19249d9f81a0da45243b194b09770389))))))
(br 89
(br 103
(br 122
(k 9 16 0x1461e988f1651485e1804252df0c213297c04c319c0779250085ce83d750cabe018dc7c9401e93867a520f8f4060c0063e01b093acf6e3385cc852d22085452451bb74293d17770f44a13803ce57c1fa1ca38bee24e9c4673925c305f032388ac20180332cebb88e8ace1b984ce73877f320a594651b80ce21b9caf816229c928b85f3714b4d680b85b280721205946502eee060f5f7500a0f3d228360b650794503c067aef0a532e108ca2e078820f2107348752123c3f522282e71b385b283e45370843e642b4150b5f9902a0aaf858b84e0e06328dc1e12d488a32aa42a162e0fb4841938191e1e0f2a09c3e06070943c2501c2eea160a660cce28a38bb9040517c420600f4d94f43281e4e167722904073283c6507a4817d30d8191233328ee360a7a5202703650b153b)
(k 9 16 0x2f9c8f4569c844833d205626e0230a142052a665fcf1e8cf81370f43f1602d20883e66018060222d9406ea7a523080320cf4cc0311010f5d49c290031700c124e6602104291046e022e105d49c0c12220a63ccf479621202750340d8142801e795b4f320926cdc04037533035020a71e14794cba9da29f82a1bb485f510d75a3b4b45054d21092d14451e9484799844fdae141f148370aaf82a37491711d3a3f45112459511e47b35f08eca0ce47991fa28fa2ebf7f5a13ab4699d01f375f17c0c0a8182654fc670b80c8b22ceab417229fc783e292652a2e4c80c9e0c1949c3e7e13f092c94cc1b9388808520280ae6328a90842328a9391a175896e01e89948515d42c610110321751061ba54067e6600cf444040587ce6660113fc7853a8040c088ee14588386218818880806ea7a5224a652e04926168e1092f7628884ec3ba31d42de409ccc29109de78273309e5e7410a5d6818ea149d4031e5191f320089c0ccc753b3f450f06e3f851940fb2a480c0542d7c8a0b9bc680825992480d840582fc2659904b323f037508a4c9a4966ece0325458e1af8be4a17c4a2e69bf01114692585cdc1b1146537250372565bf990286e1c434f40d84129b77e451ecc8140b258c2173d0375ad1a41e03228966e068a401d4a5c286e0869d321a1e8dc0696c22288338a5a657c02c1b284b5f3881bacb8791e4a442b8a581881794509d38e18692d84813884201b29e8812132a28426530ce332189943121035f753b77))
(br 99
(br 137
(k 8 13 0x15e75011146e722284a6e3a0d9e885193c81ddb1e40c1b54862ea05c293e57c6b0643b0a6e006c2363a8c81e671d3d970d4ea41852678f010e91e4dc09a26a751671e3f010d53675392c4970e41e3f3222962ce1f951d6b1d475390dd623ae225c740ec1809025f1920d2e730a662bdac3f8505f3385190fc451b8cdac993d05f331b8be8a3d851911a8af31e3087e02229c928178d184ea8d451842975030cc174539715723ce246a291e0595dc40c086142975db042be5899c78c86d83c857c8a02e8b1e71991d3b)
(br 132
(k 9 14 0x1d00c010b0298333808ef481080c18d60248404eb5a086b48e086b40c9b02c860c3c6b4292a17d8941bcdb5893210ba3809f82fb034175f11c1e438e02d635e0d07dad0b732c41a6ed605c5f60e45dcc3712b38421a023b42074d706359f8011cc186b013fc32b5063abc8019b0f0040185359f80d46e2fb176b008eb98026b05cd1210b15a376b06e6bad011d671d4a12c5ac041e0b1ac4ab3808e949988ead11e14217511c4711eb4843c429d46463c293621351cdd51cfc10afa842147284a1992651dac74ec012398463a38040c3a818be3b17c76e6ce00dc40333928e26b2fbccdc68ea1c4767f7919c74339280cdd186a1a614be95b70d50a6e428d43a0587601aff0c68060e17f85d5cc018385f4a92c6b38b8850643b420d45ec44a0f910a320b9c8fa171d40d1f7c0a6173c4a0201841c6a648efa035bd7868e6dbb38722359c8d0b2351df467039a86a75037300c030f0d5f2157)
(k 8 12 0x5f31074ae0e1a919c86275074ae0e033d20411be87f43457c57073a81b98d12fa14ea062a161a8e47a2f8255f371f42c73421e803730a8855f370b10b9a371a8f9981882c6f0b021f82c7c443d3a8724a9e8388f071f03e6639cf0cc7d5f0f9d4464aae021f4123e371180f858dc765c390e81d731085502164281752091f3311a3e17c463731074ae7a1b8fb383a1c4e4010e9eab8382b8ea9dcc1d3d03a0142cc85fe32162485818d08d0b2a6e162ed23381c1e0b007350e8047c1a8f878310f2043a87744842dcccc5705874ea35062421e462383c23e3804827e1f18f0a011d402420f86858183aab89531356701783350d4740b9aab83862750b0c4071887e643c1156a0c7157033d29)))
(br 95
(br 122
(k 8 13 0xbf00c0b531dc726f42389989206925c52e25434ccf4328ee1f3767018ea8a25494ca49c3172c422bf8dc1eb1012c42e58cc852e26600c1d990bb983d29b1971b0841a069e82c1ec1906750b031d4140c4f43d00c2e74011dbf0520d7907506c43c1c05a980b655f194750687814cc0281ebe1381bba09763f80e204343e621f32194a52407e3c36ca38c82cafe0601a16ca0a7a0469d675940c2c54ec050e706530a858be37298be5317c5f0d009b9321f3d310f11)
(k 9 18 0x2f8540f8957c1b92ab8720ae730ae69082acb12289983e02c3a418b073c24b7e755f0251f5f5f9bd081f1cd08cce15701f413f11850cc22573d0102c1e650f41ec20ecf411054ec2dd40480c1e3a91233c30d8584684049c7538a14d142874a1753b102160eb360d40a542c0b0f337302c117a8220b02e271e143301016caea063a8447e3a80c0e1e4089b03d08082eea160b8ec754c32988ae0c4ea2e0e9db2b381c751d4ec0e170b0af0a088080b85b2ba818ea1b074ea7609c0c445bc083879e9487a0f46e64293a8b8c241049d493005043f09891d47501128013af08023682be03a4a0117002167e6f420fcea4a0b85f0117dd4fc0c814283f12d0809b8013a8b9eab8c381308743f28809d4290e986eae20be3d01ba8bc2998520f2c41a29752cd3651195d6840ad99d4147f10994eabe0a41a14835e4131e610345219b2ba8185202994332930dc5d4f4eddc10944045110843263da70ca6e3a9e8a27501881251e44b6e6da0cf23992afc6802752040275b71d4f70d5c5c009d55c1d55c0d7c409bc99f85f17c92feae0e8021e10a25bb8d57810fe58a05d49520494055c5c5d8785fc7008e90201809024094894951280dd8033e8fa4a022eae420e289c41d215c5fc85142032181292045265753b45))
(br 122
(k 9 15 0x3bc80c0d82ef28a1e88d18663b0f2663b3d08e1e22620191c0308c060ef20370c4e663380c018aa39d8442c0ec7c0c4bdd9fd140ee640cc34b89cf422620ff869203bca841b01de4cc760dcc4443c2fa8497af0301c93018060f2e348060e66f2173a0821e1d819e807ca9eee81e030d64a6e4c858451c670371ee1844c43ce6b44cd08be0701f6c07330d207dbf1f5016450dcc816451709452d202f6c02bacb838ef1c950bed2e03d08be050164502d48b80ad202839988e76d63a05262030f058068a228f433a28f45f1ed7a491c1b8f43c8a73861b8ea0600de43d1d0b234812f8d552ea8a2e2281645471ac74ec129b82c6114a2b48030ba28067a0f48a521e915d5240b0184bddc685d15e419c78ea5fc701775c73d12f1a3a8ba28e83ab87219bc81e86998d8527f1e43a390d1289239c30dc339c8751684229cab8451d114e458948d99cc8be0322857c3549b8790322bf806523c875d45c3707ccc0ba2ab88a52d219834fe1d3b77)
(k 9 14 0x1840f350221e0b750d4c2308c272ae08ab4ae161881fa940ab42c6e058166eae3a2b80e3a0dc7437810b15690c27540d380f12c09d42c7f0ec2c6e691d416376b1d0990385cd47961c314502d2358030f03e1986761a01a3546177f05c060b8380e145248e062491c5f0dd55d1400d155c688b85831b10f0f43b0881c81310f03b79170b0038b858060745f50e4f2238163dac0300e0f3d22d49a479239de3abc28723d05c2c3106878761ea487a2e4557750163303c8ca603a2fa97e2285cd24a9241d5c778e058e666029192a053d15d15ac74a47908a0b9be19a4944529007321734867450194c78363b3f853bc818ae8a115e47a22abc794c28723c8e664761866e724a1e55c76fe6a081990b9be1892d244839991d8363b85810d6117c7a4503ed26e3a11406f2390744539990f4f21e914745c1d3b7577)))))
(br 85
(br 99
(k 9 15 0x64542c23350e846c48158903910cf223a5e1a9122f8e27a6aae0f97c44dc998c8e61a9c4f474570f474071cc2a0602b12350359afc897808350303c74350417d891f4746abf222f963460580c1b12122e6be0f1d1901e3a0743ec48911c757c0f9052447d103fc621313523292246a01313720242a41b9350118482209843c41671d23c0989184823a322240f1d082577d002ce6a0d48441890f07cc68423a8086de18082c610f890b36701351f4210f1d99074410a82a6a0b1043e25257c2080f92dc9980820e1af57d5400dc8668c8f205244115c824884d991e7148cc80814c7bc95c1a30a09461232488b3d3388ce97919d3c8c230d38670130c8a0aac489d3344842be48ae524b90797c414c91e91b3890135032246a056240433806c312aa008e2aa47a4de93224b383c7419c776c0304807461d8f193d770340cf36037a23130bcc2754dd890a1f42c1e389f45d36be0499c4c1a0680f2b91c8d22190921890a30913602060b80d1c4901080c271ecd1c8cfc3c84cea06170040346a3cd8855c4d80925dc2351c73019b10c89a82f005f59c739b06acf461aadcb13f8d5ccce2e3355c1e6882fcd67b71a24886735f46ae60d211d45)
(br 103
(k 8 13 0xd2048093c0d14425140a5144e04978689e2a36348750583cf4a4490490a750b186610d048f43d141503d843286855d49c4c80c05b283d24ea7a006ca162a9e32138bc0ce0f2f8901148be010be0e529e92138126054405142405018120d861890db297a02064e0e76589034f15911e432b382c1f323e83c0f414919c1630c02657d99248a85214af912010a53d0419224be365113ac2013aa0868240c1b289845e3886436510d06d4620525442514149c614360db2826290c4ce9d14ed8ca0d13ca46c2906b8cc852146bdb65e5f8ca0687c4e980f291b49052014905f12261b328281306912520ff0bc2f27c4e982f27948d88913148321b0d71033d77)
(br 95
(k 9 16 0xc3771149eea619141b2fa7bf8035f2640bb61fc06bf1e1dc3b323b818146c040107c3a522099c20b3d18160f33a8882a31d402a206ee23407464680474a73e83c134081a8a2875a7328620d84d043c0ea78a4512f8084e3abb93e9c0b27b28524f0f9902c9e1c665dcae11031d4b31384433d19a7348907fc6c0414f445146518f10402e1d1947025161771730205077b981890ef72051b015440424cc48b09d4d21a4cabe013021d13331fc667aee0fcef1e61145d47d198e8750b144c2ee198e9e8ea891fcfa33128e84aa2ae3084a2866199ea78ca0f20441653f83c743283cf53c0f2f816caea52920427a01c883d843d751123309042510b06c3cf4041d289d4670583d7c333890409208da8c0151145d40c0d9080907de8120f1b51104015133389ebb83a07c085705d383c3f03004254406f643dc51407af9c489330162eccc1e6492653f80d98907641986cc664921e05829ea78895f00b7f079e8d81622bf80e1e3a0cb4ecd41750caea07194fe0c46c3cf53ca434019393c5302461008193832c481a7c888919808e6468054da400e2466027527019f3a75940d3c2c6704ae42084c480a0951770124901938e2ae3641b990180858ce0c42efe161fe24a2004679e7b1b097701c655181865030b4f3d15)
(k 8 12 0x244d200e8ca391450368aee3a9fc455704127bf8dbb89e0b1d5141f0f1d07903ca46ddc27915acee3b3213d5cee7913cee291b033d0ee1da90743c11417520f7799002ee0605169264077202ee121768a145148de434c4972a234ae6f404450028afa01cbc3c755ccc45278fe0f011fc1e3a04c049fe66fc05dc07a081e9e03e040780a089c888a228753c2fcf44f450177114824f913508e9e30eec474f450f48a02228f5dc4f1391c03221480b07b98f53c4f451dbd01e5245031993d4f114458080e522fa7a0c880202de4019903229322081831994f3d771b0d006bd011fcd2355ea782781809e8470d895a42f264fe092640c9c045f0d4015f034f9115))))
(br 81
(br 99
(k 9 13 0x1061d5f19074be032f0070206aae72ce3e8f8ae3f8ae6a3a0cd43061d195f05f7f1f23102ae2bb384470af84c8509c085857e3264af0215a271a412dd5d9c7cdc391cc1ab9b38e8e6031f1663a1a80e457c030072386670ae133f8487e063e46244238302ece3b4219c757a920f8cf22066e5e02408aece1f82c0b1d02c5eaee62b874058bdf42f09731f2440abe8e8d4910925e3a1f0d43aae0e02e66571d0b5f11c8c1d02ccc11074578d1f0e43ace2480223404ce0c05f71a6649a355c742c5c1f2443e925e6ed205cc209810027583082fa3a004d55d9c1d3499a3507824047c1a808e4aa4099c691f330697d0e8d22b809ab388210b08823e490fdb5f1540bbc954be5e0668c0135570123d8fd9c7b1f8f8099818691d2a8390eb5808790480e04126e4060207635a59cb11a8741d19e35a41a78d02ce35902befa023e6633893e603afa923e274040cbc010d67235809aab9bbb8062b9c2d20e90be842121366aae15dfc74588b80b8ec6f0b4922488d83619853a817571782f85abbe8e90b9855238e419a1ad1cc1201bb80373912f136193cd18f23aa3c18479b3557c303a0b5f0988500c18fa099b8eb481b1ad3cd803460e5dc3f0bc6a3ae6256341d4c899b8011cc18d4371d5717004910cc182f911b11c46abbe8e90b3819210d45)
(br 103
(k 7 10 0x4f3313cfcee22813b2a7998c85e33411224e2fbb86119450d0663f3b97877610fcbd14240103216914f034a2ee2a244bc1b0cb282f3f0be4514bf1c6145fd6b08f29d20d7e925eee1993a569324917bf7704d7e2f08c88080bdfbba447e5f93322e22f4361e0a2570c1b33194f37)
(br 95
(k 8 15 0x38816670f91a1d738510651673980c3e42b480806ee17c5c810709902d28a1de143bc2b488a1b07da4042475108665f7703ca0d5e04a10755c841d143319c11070cc07a10f414f0d00d5f4f0074f0d13f0c128aa1214ea07c130ad23283c829e66074bed2771a4fe288b81d289ccce2e30875a6dcbe3a817211d074557491a49e110818524b48d2ee3980cca9e662a20c09998ebb85732c083a7e15e048165174507757811d25f57205845fc08cc75c41f0b81f178d15c22331302c661108a7748f497d5e06141d1980f89c282e3aae92d23845c26016af02d240816225f82f8fa045c1717e0f981697d5719c282e651c22ebf42020b84945695682e30eb4fe842f8b86c4969331326293114f37)
(k 9 16 0x2cdda479069799d374f01c0f82c1f7d371717c6e230f80e428057c5f37288586e491c97b480724c2e7f0b078d57c0605cd2349cb38721e6e038f2161a4d41e72469e1781ca219aa5025f124bc490769124020b81c496979144d21747bd01a957912a5e724723455705e352baf82e66150925767370dd140ae16e6104af726e451700d0f5f0348c8a0e9e0f808e15cccc33455702c673315016ae02f8467059155c2f3382c7efc0b05c9ece1791ace0b1f2337691d02a089b808122f8a8164695e042f1537690d26e5483528b3cc91a0e69574508c9207914070d5719c062a00c57679902f2b8eb3b4844dd3e44618024f348f83427a4abaf8bd4f008011cab8810f8084b499851348481779009446a23402393317cce92d2ae8a2789e2b6fc17efc04339a9cabe1cc8660bde40fbc8e53c10786e406fc671d0e4673eab9e439a9351709e09201bf0eb3c681d6717e1001812345c9f7eae19c2f7d19e36fc671d1f693777))))
(k 9 15 0xfe008a414a78246957454906c575f2c43658cc9329e8a1a0085214e181e02922489e75790ecb8950281a1703790e8260bdfa49798e63a3f0c02ae7a1e4937e350e97e15e642b8f6ff0c5cc30fa04aed2026e58892010e44e241e948e4290f80b486e1043c6f323a0a524491c89362264b88903ca41fe92739c83707f8088a309043c76642920802791cab814a4d489201033d19c3ec30e9b8b8122494824e651b021f370169bf330527a151b82a37a11242a0084cdc09a28ce8f389ed1ab83704809240f46f320301589245c15328db2bd0817cd950547a478f55e040475509c41409228f6c70c44ee97d62006ae019e904993384c4b8898ae0599cf400c087c2440809b81b80c08ab4998c81a24808fc0da9037b138cc86e920b8e3327b861bb488a4c97c8a1a15035360d9481ae27a2c44c1a6f2e018128a2c41b664948802e20340293066e5883717713486c1b41a481a17033d2f5509f20ced8327903064dc1d03c060b1b0ea52327a074922e46212367a125a40271370dc1220f846e9117f802490dc7a281b490087e3d551c436f2065e008291c8b9fc641f864063c4a80c9202191cc88f2397107e02191e81a7f1e5c5168c05d14e4d55c8f0e88a72491723ae236d060ecc856e41b824fda40461a051e1ef360d249523c8f3d3dc080932695f19334b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch222 : ClosedState 0 238 (0x2000040006010000000000000000000000000, 0x124bbb98400000000000000000000000000) :=
(br 131
(br 128
(br 122
(k 8 10 0x1c350d98918623204622c2de118362d8c48c1ca4351142931918d8362302aa85599154ec231b9146e5c1ab99043b616f18c789a91847760635ec61896c8c6c449441019141ab1b080641309169c01cb914231b8250d45613b1048f1571c0cfc630d4378e4508c8a31edc0c2163610701a357300a351b6313a32028d41a367a318051b3706f890d1a91b088d830364c3d3107112b)
(k 9 16 0x4902838463924b78721b2a88c946f20894031e849d3232b04cc211154f41b248c21155030d2118636438c8308d866bce4410c9241785e5b93610fb2a210316d048dbc1b0c2360da09c8394124b7bf8135111c8c02485846a36288d50e1a82fd87230d888c2352486ce47b106bc7228a4826178891c8dbc9406c460d928131b21af6126c422386c8c414d884250846eb425235b350b6c228c8c42061345f235b416f4b05f2a25844259a84d868c2f028966a225846b6f08e2c5e26820c23626a20980e924b212b63036c218d05fc0fac287af411323c6a1b98d841887a07020ddf4bc8909913024498c85869c09018f48d209b9f958068ac0e3c06c931e061e98c2431d78ac134375e2b5b0916cc672826a1581aaa154ac0c1089902b1204340d21555f06c4109884ad8d852ddc2151946fe0382387030a24628c0d54bc34308c9fc24c84a2c21a725d86caa0d90f7655990515bbb18c6c0300d45541c1846c7b51a721e665c931841ce41187303552f0e4031b16c8cd42a81c3889294e111d91c128881892419083811030c739c681839a81a030360daa8188840a8b983978119a9d8399301898aa49899441321a709341c680cc64201a883b09589d2108f26070840cd43512646c39b1540d4264c07862b0031b550d21614b450f48a18c7e563906c1b5512aaa46221592622160e422738d072f07a15a2c08963188c441122838459309213504746519f8223f0b6f29))
(br 103
(br 122
(k 7 10 0x653b0322832819db780e45379480d8c20fa2230330c361bd0ea42707050de8633984dc1b453b25124af0506e053084f5e0600c6eca8a76638362a673f0921848b6e0642224378e6105072b)
(br 132
(k 8 12 0xec42ce960a29a72288a272ce2881c3b110302a32018441b253b01c1db2b38a703ce8195c6c08962b0862221844adec218689743088b4ae5421d38b4fa3ea9c1d242d194944b231cc132d04db22240928a966c499a5a9676548ca6e1d86c44210704c425a571a038133b06888a281250898d07102362204c438e5a56159cc2b2f84cb5460985a762a336240d1b214b032f0333a2d064e4212880e51390d1442128838b494251d8538d8dc0f021a25c6e86252f43789810dc099b218d8991244898060e0196909585e108480d2d8408806ca76274647600c8c44722600f3b76249c83b1181888681083868492f04c76ce40aec116b03512587)
(k 9 17 0x3408a20296c38a21b971c8b111c68be06a188d248d0aacc0d0ac081a58659501c8623490228612c8df42b2f822879a658d0ac461280e2d2b431e8280d28838b4a7970fc890723cc25a5606c945618868f43173094565a22088565ade41a24360387ec0d823079ae6269a2361a448a8e62b3791e61055cc1b118d1841cb52c0c84092e74e05072041602ade16cabe4194416c39bc2ca9028384a20b7849182a0720c130acec68b62f49b5e0712c0ebe258159dde936bc5107899d611133a5d934342686912762a1094451232587054410582b3a42119968c06909042b274ec56248f12c15115b0ec96130ec567635bc0701c34de044c4892883b983b31152f030345621eb46728c0dbc4c67058ce09a31850e82ca6e4e0186e03614382609a18926e720dd9c061f9787a3719413d312407021e90c06374ec25619c4e060199cbc2250c4206c296ee11afa863d086928d07049b212d0ca9078d1944b7d4904e110b052f02d47209187d2f0b6f29)))
(br 148
(k 9 16 0x494b014e44b0569623dd0234b1b03094460a2584656924211806264488cac9b7f17c35234117c352304656308681a891203118fee62a48cb47f3997c2d234108c2f4398434029192a8a6826110adccbe068962b28b986a120600c12354b0d4ac8c849c491850e320d86444490641fa720d444721b24815fc351c924344841302351b0841413ad8e43dc0a484236a21a97c87308a2220d5ac9d6c36464a09d840846eb604bd0d9a8dd2f084ce276106cd48d2c258988c9202886cc0d898935149124860408604fe925e86c43a9248852cd4ad8c219286a17a185e091a90a58491a864c6720b40cfe2a463352d9b0946a1dd4c0c680d12c720db180cb74487308490863249781ace862604e5a26318fe92862490866d380c2d09216112404a481236358c8989200c832b80f363464860441968574981176924217a19a95809111c80317b980622249c868460dd68c287bb034230daedcc445b11aec0304a493892630369cfa35392506c0d09b082524e682604bb00c9b631b352b514518c23490425702092c6452b096fa11888568a4209c4504539f63d1a089f56c0524978568a866a520d421051108c028d80a35231129014a90b6220a088c613d4b0834d48c9446924c6420450408ad88a921b4e06424e3914638cb0db90818894918c31cda258443318f4446c1438d8ca1029c69b6311228d8c24549352b4f)
(br 98
(k 8 13 0x92de390b4490d1283f16a495908460457c12c38cade1888918586f23090542ba904402e04ec55cc3b158242f0ab9844c40c9c1910ce40d9e81204818f4fcaddc0c88c44720c83d09236f022275b1c81ab588eca5a112305af692328d43589baf0933b2885840596844725e364a04aa15b0b51c8c7d18984263296a486a194946a08c4aca35a7006ca5ac25386a122d13106b62f111b2b630b4120245a0622539f432720077601889d8a85bb3984e4221a18f8c1217a5c56b09c8d8723543cc87b1b21eec49273b05ee63d984e401c6826a3b0bdcb8c24e5a17976178d818892822490982a760d876838d350e41b1108d1b032d2f04c0d048d9160331a369c06e3412031306cd48b109eccd07247259b8d652d612b45)
(br 93
(br 168
(k 8 11 0xc961f986969312230a725b0848473b024827e0610484968604c76321fa49bbb8355b058096f104426a46432908c105846b360a496046c232484649130c23f9acd82993811ba7035285bd6c8c351064b0236220bc896f2308d7a1b131031242037025221354b6306e26054643676548de9c0d8640c44098852c1b112f0244d8546ebc032181246224d884860bfcae03154b3545)
(k 9 15 0x721a9188a321391c611153c64ec19c1341631481503453500381451058d846c0bc722712830266a09ceeec8c4f25c822181c4a0c640321803613d1fca41abf8ce2621905858c1795209619b05ec68d810bd0d146e9c239186c11b7837674f193f05f666f5d8e430b1914632505b6145bb1143b6147230d4c2290636509b08659b0a9aa28d9682327076061da18367aee1081246352904cbd049a8bd35470061a84898db18362a44d8423de8862398e4c079a238e494230198c6cd5152c111bcb42d08db8367a7700b5e3b1fa78524f13d842a0f5dc1b1bb1898c2153b02a9e7ece0445aa3231845b351b0223702169086a16a8dbca4318546ca78f770918c1b1699c46a18897852124b422c6de16789dc78b08ca3701a7b58d4230c898018a9a86381610dc6a31b080d3c6c970123621d49a81b24cb8e4bc33868ed3e9c0590c6c97491c94e46a1824066a06323918259409359b04c6a860190b0968060188cd42d91886365e0da788a2bd842770a50c02c942636c6318263b8ab38463b9e82612d6c458c24d403006860d9ebb8354b0367a06518a79b1b0375e10a59a84b1b08923f0f45b1b110fc318d8885978ca3501b4e3543318c23586a7b5e08ebcec273f034f31))
(k 8 13 0x4b0c33a32308bd7c0c9c3906b62214b77124811a8d8124900c12324e0481236191121c6a721789abd0db08d52d8c04b19141a2182c125211c92c60d05aa309296f0228a1a9bca4350d46c228266c865a06cd50e22098445a16a3b7b19289e290244c269946a4e2908e261a8db186a1b4f250820b27104123286a364ac6179493c440456c0c21610099bd9108a4d52cc48c2110ca414968b621218db182f06c958c524f110dc13433918c42049493c1491a4b7852037532e9e0d42161278db18a91d91832c64e1dc5286723190e2f2106452120b1131124461bbb8321cbf859b08d46c958c250223b236f297d05))))))
(br 135
(br 128
(k 9 17 0x428d1b08421190f61c440ca1c446f06a5b096223dcc790d158d92d04069090441131350e920691e3d4105102362b577020d15f9c6838a60711ade216114c196f15cad04b4533d8fe5314c66257b5b00e2d8d095443d168fd68fe920389554128346c7b166b692a6034c4827a422087a6116d046c43964c44447a48141c0700ee66f9b0f4566f2115d043e5a025e2c8fe0f89c383f894a241109a8a24110882fe2515b0ad81ec5a092e421f1043efe0d1b7169087dec961c6c2da0bcc42084832e458fc38c22da0b78c85a072083d53c31043dc396b78ac3e020ad8412a09840d65a4a82de9a1aaba5b181a83659016303696008bcb2227a620bd5cb6630011b63210729004872f0e60336124c65e00a39082d2592804010b49634991e41bb7a704d4e2cccc98252ad381b0d998d8100d5b1b2dc4c934b09d1b2586d3825258ae34b484572a835d3868d821b7130844a359596a8b0830b5cc86143cea48015f068fe4b0d4066c5b2b819799d0f2022a86c7c0c693243b18632f8b18d844c868b64c16ad95c973cce859291e4363c794b8d21184734909456c61e5ac56275ac9635441d143091c1f8fb3114c70e20944643f8ad043086882febe14584821f07c82fe2915b188f93451b0dc1e5268d458108a1a42c21b98c9d224acc636834e0d4c41b15a08d67d06c82fe115ac3423a488a36553595b0cc88e7f008ac0ad6c7f008ae3cbd84630c8c657adbf83e02185acad04b42381b10b1988c6826a18c7c82319880810d784c412b1b154c64547614b77)
(br 132
(k 9 15 0x992d9c2e0b92df413308fa1f63c645d44170974ea93fc68d424ac8966a564782b21c97346a92a20e008029a0051a6308cec381bdb84674647f1a902069a80534011aab90201190ce0d8d3180d0c806349254adc2ac71f0e0e01c038cbd808ae9601c376b5901c64990cf3a0e4b578d1ac960ba99ed84ac1b04a2d864ae93020e23c6119248c2d61b4e0ca3d0efa10e1a0e0a8074d0d1b35511840200c78990041e74291ac3437018f5901c226104ca71b86c78c8260700407498f8755430029a0ba4e1c610f45d26320c6434e3510dfc1c469781c8d610b80e861842f66075700e574926c5e6b138f40564211940464ac308ac430ad8432274e17a1c870cc6856250941b2bb7616506c860571b4ec206cac1cd54424c6e02b21b8c86624c9c4e1d54b413808d7424719d3a6b0d52c6c178d91df4190082d014714e19670b45c3f808d50c6dec3d8681a352b184616501b1a6a15bea488f17308ca88ce17178320d1592d84673e9941337012642e3e9941737010dd851c49875577)
(br 148
(k 9 16 0xbc320149c272109c061c4d1fc56050121c9a0d8290ad80214852272dd0c680229991340229495f06a8721148171b013d16e0504a1325d79ec172b350d5fc6cb2008c80b8544c49517b00451bb270267f1b009ec3b180a3501a0b0e1f5cc7d810989924ac9590ea147828479a856ff321e8870cf3c7828b808098ae3c213505626023600ac82a03e360a02324580a490c83efe2ef3c042b1e188942af604cfe360981404f61d8c01044fe0d1e9a8b922414045b354d0046ab2528614829109ab1821353f8f60a9e82808fe2a828297b014bc04050f64905610949621bf9a87f4909814056d3427158c6fe29056427f1a80ac8636116c4e7f0119004a606413053fa68920501270f4010c9380f8d928041f1307dfded8e1cb44b10c098f61c146a25979082f5f23c9609c08345982b991e565dafad8bb23cad0412cd6640a2e860ba1cf4043510e3c962f80d8f25a18f404a42b2240409808c84a2b1a8b22c8663c5602d621c04f4354b6357)
(k 8 15 0x13358d6c6088ca82158b82e3e020ac011f6b5703e2e04c5716158bb1a183e23c8f32508b958891911c0135d0958aa010c8f89bb8015504e02a637052360acaa022eb2318dc2593b084e299ec36591e8146e2e02320f93a3d130f49c0106e637bb72a81b131ec04f45e1c028ac6c1e8d93a32264b002b2522b46a01591bc3d1b808c81a028998c371547a0a030e2e860dc7a4b2f07c2b099a82b015904d445d5c1707caa516506c3d828092c1b358326992c6ebc0c936ddec4c194047b311b2b630f61a291587b47c589954412f8011b56942108a46dec576e559911e1abddb8b82b1b0acd52d0c2b2a856204acaa022e459668705c599ae36b406fc413513377767))))
(br 139
(br 103
(br 88
(k 8 15 0x5a598365989c39985b613789a26912bf330d8708733378ac1316cab662c158342b2ad95b81979081116b09bc332682d4d13872705e89e986c578db095bb8210719419329d912651b2b4f1649a0b4cc0f11230ac0f1107e2d3315847646c116f0fcbb328ccec79198d87e3b14cbb19bc8d858333b0acfc3c19a69da19d48d83a7948b92fc1332d9e9a0ddc4f0780e0f2d03c5ab62749d1e037345f60384e5a67069a11e83335c8397e331101c95d32d23112ca5c8120f02cb6548c653387cdf660b65512534d00793fb4840d89070bc4e0780d6c440f0b89a3e272d338701)
(br 160
(br 82
(k 8 15 0xd94481c231308ee5625e867c2b90de263780436257c378cc4c9519ae40401e24cc361c43208225a06604ac0d8b4bcde960d82e77613789a33870d05e872d0670e164f151725e6f29d10c42ed6408989dc09342f1b0d00e9e5e979589a1b4b00e3b810961131952fc772db90110c5a16dc822013129cd0c4510042b00844bc9e62e62789e628202f44590d98836a21a4390632058c49e362aca179dc831dc4f0e612c483731cc44bcc4258da0c872c4bcc4a216120bebc8f618ec221da7c09bc8a37a58b2770bf341127c09585a52008230e6f0ec36112f0d0f)
(k 9 15 0x77278ca0f899189613c6ca6c443a68a40f453b868b94309c7c6521c4c54043b93c6c4b3288a26464088cca11934b326c389808460c88d94228ca1ccc0992e040999c3a68664b03d140b293b8d868260092d344b1bb11fe8b22591840a6a589a53621996445230861f291b10c3306d2cbcc24084ca30e9a1a2c88c22c08544d510d93a901aa2438a47c2a58a78de8700944651527b647fa0a6c41dd1452360be050e4080a68689e3ba59028701b90b387012280213c3bb898ffc0c4a40f890d006e4273b898890d09c4c0127dc8be4291390eee2e41b4198b2a783e504135c82a0aa7b289e26868242b0203412158143815654fe912c4e7705514524f1845e6f13604130ac393c9fa03e040d09c38be6a43f20c9cee3284c0f8145204a41b855953c1f3267612cbcee28ca21a15452780f2796c5a03e248c2d598f13e0c22022187c9e523780465228a47717810332f0d510ec022a2e47e0a838ec053e4c61378ca171486e271487e2e7717f82f6e274b71e838b010a43f1d80a7a0af80f451489a11452361a1143407889481fd94b23023860db0ca5641b08a361a565e14b7805919349cef0e15a784f0796cc30f968264b16919663c3f168334d4b83164440bca766333f01f0fdd98985e078c4b666222d870195))
(k 8 12 0x1169c6e0f8c4150f8d848730f8481f518093cc43c259184fb906c52058ab29d8bf650102e8a0f848621e1a1ff01b09b9022020dc2b0e0c454772b1b3b650244c0103d2ec66c410fc833ba5e687eca3b9b90e4f12c565b80e689f52418230d2c8061d946e160bc2e5a008582e9e8a438291b2c978961602252012f3f21c870177091140c44564a4089095817c396444210f8b61f412d010f95)))
(br 95
(br 97
(k 7 11 0x123700f1e1994c6c03ad88b08bf6b0ad9b17e8a77e0b0e0f806410f6f1bc08808ec8d99b093cde0a2a0894c090704c5a110b54c1131039182d950b59426198437e23eb4ad53c31360e21855eca6ce360a1b88606111681205071f00620c794c6c108d9cc1c5a0c674315b110f01)
(k 9 17 0xee4f229589e3c809882d4527a989e3e23cde82313b9142b0f2531b014f0f1bd1e05c7e02365112c270128809024eddcc23b86c22024f2b7b1dc090127988790921c2262168ad8f1b41012411e4c405dc8a4f0f08a56438041609c0424c43f114b54c1f8489e62479bcee4f410ff5d905aa613c264380b28dc87092309cee09025060483f0922bf8d84404116f1153cac83048f847a08d8fc3111168561680bb8028a158047e5b8b70d31114f0f9509c07168eccc27085dcac06878172b778109ca6114b4ef1e14514ee36116108c771389c38a6276f10c2e1883f16a9ce90c4c2981d9c21ca94c0e310d0c49cde461698e533f00e8a278316c4410a54b43bbd81d0e3cde562198e7e4e938f8a310888561086c78a3116f0962d8f77085143c31218862d2306c2256c2020fc0e46478770e3987cf2361e1507e0f9db280e42569e0601a860761439bc6104c5b0e6f270c202e4ef70e663d984addc0f03a54071503c0ef20782a0f1e6f03c21311105a578f15a8636299be1c224350c2b298c73f1f2d20c36ce3d85ca8a679089891e1b20c36ce4186c1c545c0d8343c1b06d9dec0b6ce3cc33d8d95bb8ee8f07bb3131dc3877061116938083f03fe36ca1f8ca762987c6c04329d80217004fc6cac530023656298011b7b0d0b0cc0fcd8d8372a0c44436560fc232a1a1e0084244958620ae6c54046c1576ac42b06c482701036024d159b33074f05))
(br 87
(br 88
(k 9 16 0x5ce603adab8ce0f02db37b277704d2a6506217d9878278907254f207b789ea67e9a13c9b2a070ad0b0fca9691972bf04ccb6619d9535df4c0825a1e0d6e41ecc1d81d3c1e5b02a0eae16c542722c541c1f07e543cb5340319c5a15d9bd85a1eee1383e138397e4d01eb74cb48e3c13168237931031677719d34540b5cc0716bda685a464f06188240e5c9060913c3e574c44072e4ca099343ebc2d5301c3f536704c652d1f0ec430789b78ceb30444f0f9ddc81f1133312e4b90b596cc41299bd343da78445a664e3387c4f531ec3ede188241e18a789e66221161e3e5a4d81e0483c3f62db31395871eca64396c163f0793cc75e218849e278843c3f53c310c7e1090ddd9c27b0cfc633d83ddcac2d078072d0793e1c17279f8f817218864f0b1174605908484206a193c0dec1716842170b02d3d4c2d0b8033f29278f829091094e5b31a08523e01b463e414f0f9505c1714c584203f9b738b4f0a74f73410f0a72114a0848438b022b642290b81a9e0e0a5048629a7818633ba1f4c9b1081a9ef6198422927aec47a63bbdbc8421090d6c2e0fd065b0f4f11f109f201e5f875a3f0bc9e638713c9d875685c7ea627a2de42787888f988631898ef6b64aa787e23deddd9c159f8ce2b77090733f5b0c2790ae3c5b639b8b2e45c2130c832b9b4f07151b)
(br 97
(k 8 13 0x11e7706a0f0e0384b0bc6b5e12439dd9cc46c7b19844ae1fc1c65bb5903105cdc6c4e1c7c8f3b8ef6631eb41b93e3c4f1990c460c333d8c5dc6cac2cc1e3c8f7717c5a5d88ac92a3787c4e1c148f8be18caa7852420c39b0f898d96694908ff5660f94cc418986835e530f83f760f8983e4f2b958b1b0f01f3707cd812370443dac0f21136e31b3501f761b83c62360f8de1e0f98827cc393b589836058b5ec1710f5a5aa63106c2e112b8b47d941f0780f0706a0f730f96d981a8dc1f3636620445aca350445a6e4e259946f0fbb5f12c22098441f2d65062ce27a29a85da5988495e378ae3e261880c441f2d0f9523)
(br 160
(k 9 14 0xe62d0490c5b2b8b8570c46f8d3caf438fc090b854860e0494c3f4390eb6220d61c9cc44c58b584c8f1be1ecc832701bce04dc85a43139502e161ceb4525a05b722e4f3f5302e4fb3138381093c6c2127c3d78363f5301c964e1cd5e7e2708486b62262460f71f6641906225ca574c8c4a9681d061888ac843ad0b423063d8456c7b188f65aee56a0cefa629acc2a21844c4d61493cee760c5ccf61888ca9f8d9582b46d0f5e41a8c44bc258460c9c7928c44118694837ad174308c260dc5c52be03fe5eca33c9a5f2a5a2c4ad3996695a3b91b8b86e2d639620ec24d91bb91695e11314ab9823465e7e2f841a1ee4ec0e41b7c95a317dccff343b08d7cdc3b0b86e7eca9e3e5884c77149729e76039045a42168465415822df46479bd043f045bc842b7705a4208ca9481b3b1a882be18904852a9e5ff04d9522c52731bc0d182b8f379dd043503f8bb318afa553cff65191e0da1de50442448561321254623e5e25836134abcbb84d0da547ca43426d185a148377c847914cec93074f450f)
(k 9 14 0x3641a282e2d19cfd4c171626f161b8584e3c84622b6126215d06ca37048f80456de47e8309096618acb63cde1d8f2531b4f411e4211115e3f1b08c44a4299d85b0ecfdcc6c5b5b88a798878d3479bc6f87b3138178d8d424351b84e06d6d04248cc4b30448c310c4fc1f84831650bad024821702e2af631771b2b15c6243815f72e65e367e123e0bc7c2f37cfc3f1f0903c8d84823470200fb1b3b8485b11a39b026f0eb46c73112f1f3105b1e2b49b1e362e41b5e069bc4e1c4d11a1c0904cadb18b1b0267f8b15f5a136615a375e625e0623612ee821e20c151b090b47ea605cd4370b05e360d95906034565e588846a523608546b6224612620c5941b41841ad06dcc1b293f091f0fc210b0f2b639a2cfc5191c18487921dbca7258b63c7fa1875e2d8fb31ccaf16db8134e0fc26ccbd047908c4412c7e1107d8d94807c82e6375e53a981f1b1188979887faec89a18914d431090b4ce1685816a63114c0da59889e8a6a4582ca6439e4cf068a4440dd792c4110889789cc4248c8f045a646418624511590a416451a82a1722bf8b6830c4f6ee104a631733d9f844246cac4b0fd941b258732f3f091f05f229458b7114f0583f458f8262d88a2e8c240a47c9e2f90bc9f4e22c7c4c07c524f17c8d9f81f518be44388edd6c0f836dd3c44c40901b450911f862b2da3022122d21044110d4f9329c53ecad81a0be2c424fafb108c6f870da9c4c37a68de460f88b2f731b419f85bc31594c8b1f2d410f95))))
(k 9 14 0x1b3caec2dc3889bc6f06fd52a03e1ef2113781978210f05a0fd92ec0d451437819e5762d270be58a1dada617843d3877921c6c441883e5cce1f0b49eec082d620ddad87b7b180b82c1f0ef23cb78c2146a43c99a6c38de870670ea2164e01fb203ccd7606a28a3c822362285b88989043f645306c2e8a1886c6f3f2dc1e6a6dcc4443e540cc1e1c07078d8360c445121f2a0a9e1a114120c407b21e227914cf2189141200c7c5b9880f643c446c218d80f03ad8d9211b33045211bbb3505b3185c6c053b0360a0f761e4fc05071d86a0f0180e3f051b330311b052280e0cc1a36621e229e02c06761a61ef27e006b61e22de5237886091683c0f1e03dbc660b9bef4446318c22c26f0ec0e0788a789e378069e4e27b1e9dd80f1440c0f952f00cca044241f2a352901e2669996f431612bc866ac603f64b903114232a1b8221e3563364c24aa281e22b6638cc227e9e36560ad1435630ac479e4d43ddc086b683350d58c1c791f03bbc96e3cd45b6f0f4d062227900c12c2022f60f5b6f18c2194884ccbe6a4603442770906a090446a5262461a91418868d5dcac291f06241350f0a42b7704c210848c5662148f978462b6103d02430a884d40c0f9d245024a48c149188a26565e0a48a4614959aca83e2b024831f07c8c132b2f0c45498918ad844db64c4210f1362646044c243312b35631b4b))))
(br 129
(br 95
(k 8 12 0x44857cefa06019450c16e3d54b40ac0c0a044ac2afa7e160591c5182c05875302c471990c0c7c051ce82150328cddf4fc449f8113f2b0fd4c470892c032088e0188d19f8b43d6c04230a82e260b04c1f049685f2d1773a117a72abb23130f476302e02c3c45e43702a76061d8043d1c01028a601c7844ac0285856063e518039d00e8c040b0184546561e7e9e04812a6511542b2ab3a7821439fcb6a65a10e762d530ac042b622062aaa158549311510b27)
(k 9 17 0x513cb3824674f0b64904c528ea6568899337ca32892c5adbd9687e2d888a73a284ac23121ed6c8b0145ca45b2495968652506593a90886a885824c25ecb449bd8780c342b61e2224c3c51a4ca6120964c8b10af87ad96918f6448dcac37278f8122b278783e0f0ce0f1d9b8ce0307afbda681e1f4063e3e8069e1ebe467e198dc0b415cd62a6588b43f16804ad96bd82a6816059683f3b1685a26a70e0442c1aa8c1609533f23426e3594dc0a29802c5ad88546f6125a464e0202da100c5a4a012033516bda3ad8782844ab6472b210bc470f010bc3440ca43d34fc2b4250897d6dec3d8086c985128b18c8f4736127734242f6b6125a4e82e218916c125a1122d5b7b270b11c7b2491c84a1249420947290d445cd84a5e12048f809f802470949a7e016cd8088586840311284227e4997d1c5ccd936be4d97d8c9b29255b0f234b03b129784a4e1608e96521e19466769e023e9896e40ca44e5a0093c0194812025a00229252d144012d0b27ad00f1116948526600c1e22089980892297480f8f03d1ef52c328581e26c24b92fa543cb404078880b07dea58be052d2905d3c956c031682d7b0b06e33c0cb5ec0305833230f5b0100c11b2a88010b2d2704b52008060b273b4f8755))
(br 137
(br 99
(k 9 13 0x6a41906351ec6d8c2447013064727030b10c89818637d06c24588ec40b58c8981c78637b0074618dec6de4bc21e6819bd8d848fe430833b3309d5a0da0c5af6be07720bf666b030489808f8024797ebc991461219c18c236b628c521f1acbe1b1e06025340206b0a2bc912210354db30db189b23c864d145b0ec0c9b06c85141b1487d8eb51c3e9e40c04c6c32060b486ce3c49a8c2410b19888d8110819a8c60d898be23a298c0901c087ecc0d8258cc405ec3c204664209cccd60c4085f7235834918422466d61f62404c0999d818762140a1c78c8663583e5e06114bc632280c6317848980905c49143463357b1b2f4351b03c06078d5141a8db1c986a0cc48b30343229da39581e31d1c21274ec68dbd8be84c4700fd1b11b790301f794306d14419f9e40cbc024b10f0d158d90601ebf6236f2271f421d48181a034857c8a1e8ec208f86418183d7c618a5f4474511a2d82df7340c2100c8ebe490f89186bf623db4c3387c0c3087d7c3d1ecc16ad88903831f41041b122dc303083122d0f474d0155)
(br 87
(k 9 14 0x333b1ac4c1f1143cc65c814cc6dec0699c143e9b8f2063e0686e3e1e07c1ebe26cfa3e168789a0a6f5e20c5a6e07814b78ef602c06fa35a3c3b35819983eb58b82c2d419d9b959f81bb3bd86718ca5f41b4d86f260a50c6e76f60a2fd9416098182d3b05a185f7b630fc5a3380c4c9b13ace03b93b371f0f766479ed8c7b30a2841b33183e6e451317c6e07cdc8af676228a4371f3d810a2c987c22c987e563cb40faf87daf0f9b9f8788a371692622b1e64762db30dc15d3076064304c5a3b3709ba11b63b38f166262d18c8a361b85a8b2600d0c6e453b7b07606498ecdcfcad1c0306b626e1ab18093f1d8dcc628c24279b9d9465af60a1b824479f8833b7b031f07e664500c4f0f87f02d317c9b876114ec2404a296bd85ac6564e2c44c5a0f84de42e41f372d003cf58898865f1b9d88a2b0f96d9a39e674450340c1e636fcdc0de1dac472246f0e228debecc0de1ecd344c00e261c036261de410f1c877989d31138f66762281f0304e396bd85a0b1e40c7d07c3c618ce1fbf59a39e40d7c4d3c9122d07ea0cc7268ce0ef1c7c57668e224b22db3359e42d0eeccd78f0e6e7e018b20f9ec0db1035f112762d135ed14030b24d471129216a6c38be4131d8b5ec1652604596bb1372755)
(k 8 13 0xa23591fa62602a780d1b01a17d33589c3bd86e61438c621c9e66f60a1b8244f0ec33137b031f0240361512703baf7b10659373f0dd324e0483e214985a7606448cab20f969b80686198336b012fa04999d8182e3f068d689133721c0c783721c789d841d818dc0322803413b274f2b0dc133c819143730c7613030351584450eca53c04d15261c114610997ec6dacaf0032d57d9b0a3806372bd140da297815228146c37229da7bd823c086c0c6e7e1b91445105026ec20760637834f272b55)))
(br 95
(k 9 15 0xb2181826c6478e662108381f912218373030ad942c9c4703c86f62701aaa131866b0d0f8f45086066301c9d840590dec033f05d8c109ac3c6b2301a46aa8a099ac133b04c8c2d0345a177602816f600c4c8c228983554cc9e1c7b1182ca981e8f1e1991c8ca17b01ef6234b066f649a980d332305b9e592b3f5b01c8e3e9320f1e4b0b6862d01fe5b0b7b01416bd94c56218f6950988d7c2d3b1f030861a028c41a462b31c8ddd1f0b3f1705a43069185a5612b268e4080d9321790f45042b920dcc8262450b68316c685c871ce34c4031f0b0840b8f81a42160e4e020681a5365044b9c994c34140369c176502bd95805171f0dc0b21868930d5315a280d2723cf6139982839263102cb73103bc86e730f82cfc561891e239305bb73104617261ac0a660ef20ed4e620b3f0d0f4f)
(br 103
(k 9 15 0x370280c525e03514c20344a2b032f0430d15a2856252930842652f7b086c22f228a4b108a07430d0370c56d71e10c3440d8834a4d930a04852d6c2d8b71e52027651a0512c09810301fb28d02816198ac97b206525e7e1488a0b0781f1b2a109ac6b95030a414a72283c18908480f0480b1bb729050868a01a62521f1a148520b332580d148d81a29335b052667e07b22d89d8489168ca0904a521ed6068946e66219626503d7efc0b04998062d07c521e4a7e033033f01f14999f929781a128cca56c0f7d35e162be354673032783012311e03c0cfca48a0c4fc9c14852b646271141b879165412ad9071e27024fc0e04bc5b00c9d8402d951c454197601b5adc7816030c4dc468580e0c9c0480c84236518606be0b8060907e1ca80785ca82e07ebc2c0dacfc0564050342c06a181a06bd8596c0d3f0310c237b0142a03c16f63f0d33006b646815ec1af340cfc94bc230068606858b5ec0b0661a067e0621e3721a3423057b02c331b8486b7304819f9780d330661ed601e0fd817b2047306999acfc0f1b9121a46b6021131a821f0a2371448d944263abd04c40e08c064a00ccc8433118661291a882a370948d65942d05b5e4637010b270461aa308d0c1440c8c2c2c805ac28851330f1531a861a46b600d51030b274587)
(k 9 13 0xbc7c870830f5e5b239882d9aa1cb5147909b6559289e45a14594361c9e16209442e5d85d8c422901b0e1603552358d16c153c1c2b07825b702c2d0907c9bd8f60f158031f13c3d7c27bd82e566e7e13e747e0a69e459d1f8793a5b1f95ac89e05a281eb6049147d0b12afa610fdd03c620781e9e459d1f8097b034c4290f5b9307e0627858168a0629e1a1f0f5f2303773830d6821f3f229123f4e8b40fc686e2d2f830b0164f5b04e0c1c1b85aecbb3591c651b858063e1a83918a123228dcad640b48c2c2320883230b310bc7e0bc0c2c7c0506a4662118583c393808561eec456c60f83c565215a288a062021eb61083e0f2903d1401149f899010120101c08861a26172426a61094043d6dec3500907898d56d8c8a56360260c4e3f00ba73e81b21097b5b13a16f223812b6270120f5b636109c459531852451f83c62f218a3936128790c432917c9b1b630cc5fbb215b350be2f3f09516ada281cd40d20c0e2d9894848d90681b311294ad93621450f01234b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch255 : ClosedState 0 238 (0x2000240004010000000000000000000000000, 0x124bbb9a400000000000000000000000000) :=
(br 103
(br 122
(k 9 15 0x7a1c5217e449991803bf44c3ba84601c38460198646fc941430ad89c53138439194c15e42c199388c3c275e419adc781e4e06520a42725030a42331c0d0cd33c8cc2c15d564251980645402060a8059efe44290758b33244944909c961c16a664046663a0a21c8e2b4650e598f23d0e7a8607533158c8320587890941392814cc862094870b28f814dd656c0cce1678c49b291223452cab20605730872248ccc141d1392d481946b28325903150b17153a633016ca02999488e194145f21a3ba807f4d9486060b00c3ca56415638068602e3cf420b28dc062740c3c150b2719016ca194f5d402258709c0a27584942f8dc940a024b894126246eca3205150be65308cab9372514c655c9b80623595726e8e0217cdc559c00a4e020612b087c88256719bc4470cc14756711c3f1c329726537470142c1e023a760de2c370b91d373b470dc37192b03a32051940a020c8740559290b69)
(br 102
(k 9 15 0x29c0a7d12c5ce3888973a0685f20dea58a30d115b0300cbe22c7c661785e97ca92a58332f139dce8587600600c347e8c456c3c0480c4a0199dc812178280c2c030bc0612026e40b938582d680b050480c698292496850d6b905252f014090240ee40487801b90697c0e144403124061201878f675088f61106e99364a0a66b65a538b60a1048e17258456df44b5393a6b258227b624ea3c2e256f45e2b4b2a41f0d115b0311c2187d6c140294c8eb6122343e46b34846b1182ad819683e0f44e222d13a4f4e1ed8818791e1f0952c1f3e8b8430b9f43eb6220ede46515ada48698b16c0ccd622b6eaf2348b4225e56926b62e0a119a62f9d23c96008b9e84217270348f254952c1f2d16e0ddf0b81a860690a9532db8f88ad8185ac8336516df41d4345c8f01a773a3dc705c562c88ad818b6271a4762d88bc87637d644e22062c8b8587a1d8442c11470f433118f45951939d80da309d64440c3c06631d7cee75e41f158be23115b03172210f8194c2408c941f0d16c840c3cb4642e4322e31c64ed945b050ec960478e76239052d0df47d07d4c7d14c145c2c3b1691c3c7412c5a5e7d430783b16a982d2f0b54c843ec594e5e8616077468e51a08f401530991)
(br 92
(k 8 13 0xb88e3e910563209828bd2c95a388e2e0745ca612e5c764e95a3c5a180a0fb2a6e05590ac2e323e882ca158041402b982b0541b90d34133104ac6413008274604e540a866e23864970579e8e34ccc5632ca198ac230105014064cc56272a0148fcf1a6e2e3a4b93a5e0dc972e2897c2865053b05e862384e322090c1624431b8e95c8b38b61b85e5685e335b7b238b084532d28c88483a2d1b8240a0e8440e8b45ccc641ba183a3e219443e0a09010252c431b8241705e872210ac8282e322462c1f5652292210509cce1719cd2b0b)
(br 147
(k 9 15 0x8414451214e5e4a331dce80a328116505255105c961106554998b802961125144245104a662e3b0882ac82225084140b84494120885cca21055919401051ed2612a30e144252b438981510ce9d85b02a675a2e0435e06c684259155b03111908c56aca1c29c388c010045cdc9437191442e0983484142ca321c041ec8e2c5b9321092d05a5e1d818009296861019288ad816049795a8212814251d92e740d6411158031d8680656423208dd403088b49401ab606222d210f46e0140c443d918dcb4061c3c028b4bc651094651258b4bc2da8c0c44946705832822980c5ea984d18162a0a83ca22d2103725f100a51929bde809d8088caf40c25b38ce19028583c113341411190389004a325003af1316b59b9580b24c254c82234dc99530dc9d533b670ead62108826651086b1300854de74190084d918dc4dae8c010844dd3a08282a2773cea26111989038791)
(k 9 13 0x2c814055bb39f41f56d643d00b7e3d1916d64340c23ac8f70e1908c11190451d6cb4638350c0a1062c8efa03d41136502b38e84a190b2ea510d16454fa16dac4a0556c640c0310c1eaca1ccc3408d0e060d332d050b016ea4b19c060f05c0912a58065b82824442c018256cb56400c94ec220ac4a05032d912f15a2540a464a5a2f4376b2f416440523964224140c0d23814dc13225a56014651b89489059103065231b9283a0a1600746519109870f40f024f61c0f1d30e01998280a2bcb40c240f47230244382843d79f68c240e444447258f45b25805877b2d09643bd92866111ec7b0e0a164591c1291d943d0511cdd9c0f61e2c2c745c4e9682d25330880b4b12cb564371581503248066e53829d84a960197e0a2209d5325044861505032d912f01)))))
(br 99
(br 128
(k 9 16 0x11c755a42812475cd0ab80647244464718403a3168cc28885a090ca68224d2b49b162104d9b0757e848ca34091a47018f9b9283a591347a391b6c23b2e0466a21912b9042403006ae1d8d00e8c5722475041f504bb1f6cc0d5c2cedc5ac249a08e90a38ae11cb8221a886442d57013891ac8a08486a11c4966232106a9b328e11c7c106a44e4cb311922012ae6a470a16a6cd8b11aacc7401cd95ead4111c06411f03e1ccd9a96a6b5882be21255b0942f8840c5b04627464890848235b0e8fa38ed168ac4ab6129195ab20234ded1322613132208e848e6b128ea0c5b188d3f1ec11b986f467e12224431a0456ded8415844fc112486e0449b3646024a26c4d8d5b51a38560126cb29a06908c81859a118c3f006b4b6be3d4d05f4d3f2cb5811809f803319a8a1319196ad9284d15ada38893f01391631ed182ba307aad4d159aad848b22d1589ba33b194127093210b07e2dd26b649b1a3d19163184d634793210918c63471f8f85a5881a43be08c1b121391d640d31c2201212d8d1343d190b48cb902246b616e22b69a6a11cd82b00a69643303460d626534f4d40d2d5b1f0329)
(br 108
(k 8 11 0x2b2d955b6b00c2da12517c8611e245b23ac81820be85f1dab81a39a93a0340d646a5e4204d9c2513422320609c88b40308c9417190b270740fe3a831686168275b5916475ac1165a9a1785abe46b609a35035b24c882e8b1d250cf8b5900c1192bead8b48b0977f3ec5ad8e82e670b6421a8b81ab8860322546216791476301a860f8b287522d8fc23318e854c58b9ba3b3f0b6e62cd4a38b2350ec75050df40ed669c0c888765f41a32b826af86a768e2c9ea181843a710d9afa0861b121087a110d59030b29)
(br 143
(k 8 12 0x2ba38a18b238b946238b8b7470462b3f026d68f16508d72a47174311c47171f6911c5b4585d0c251a5ac409295a1446c2c61a86a2348e4a6e0217c4604b9e8215b9a1be94608df425b90ac6ba113433717c7a431a81589ca825e78d37176925c9d0866c6910be8826a349ba3837130266a8e2e03ed2245a735f446811f6b4a1bea6c2308da44cde2d8d9c22c6e2e020ae2c7d064134c802138d253717690dc1304e5d5c670b92b186357290b)
(k 9 15 0x8e2905fbe0be8408d1a68084803250284049d238958f7c5c89684012911c4ac74736b612ae0b98c520490a242c0115d8c4585c0494b9084d4a40102e06521609aa15b0104c15c956cd58c272848e2526c456e8c2e684048424b41098c9452208b22d2109224c613ac8c61201807a6537621a44e405895673704b482e088192211092902522045ac2c9c6408ad8522523011030062225095b0dc630d4a40cad05336215b09232d06ed2025a452462d92409474d3f04a47631484a162d8c6508424ab62612aef62c8246b1c92a44471f90c190b0127e912f21047576b0c92212979184a748c9ad0c2468440b5ad928d6720b286d68e749ac64dda42308c2c2d84812351c928a1232242535b3475708cae0b66a1ff4d026359b0b66a42518d604241787ec9b179a92c8b187e0ed1d0c51a38fc51a394683221210e54439d00c6b95590b297d2b016031040b168192424025ae554203255b1c81291d5a9a110309a0c88818589b230948e9a57092f4b202c598b5f214dc354282d7fa1232507e591ecb6842d1f80cdc7a125e07ece4a00d6c7d13476067e0dd9d5d1c218f4111d9f818760f40c448e6e322e021f91a8e11d5c473f2515c85359f8c88d37670b2fa16c024a19370b0bd1612d206a060b00c2f238496ad801afa382c11c0c2f095b2d2302416ada3ac8339c9282e6747003ecd4948eb612aec61a9641a966a4851186d1859952f92a6a16c6a9a2dacd494621735646a1a862d8251701064255b112d0047a00818357d5706ab90317206025a1200cb40352ab22d033f0b291f))))
(br 101
(br 87
(br 144
(k 7 11 0x1e168a2761f4511bcec589c88350f13a359329842a303146fa3598cd5049328c0c46441b92a46fa3eee8b27b146592b02be87dac5128ca2f6018f9e9fad81bee9f8512d7b09d1a944ee44cf144ecfc5aa6146765196bd9463b410f27)
(k 9 15 0x2da187c2727b38272b13c7c0c3086e063088ad8229e019387818c750c4c3e8dcfc1e90cc6ca29874dc4d9c09c7b9e09c734ec6822d0f0590b168b63d9f9e8371316c89587c1f488064127244ec5a1e0fe5522098b47e162445a3b410f03099e342efa4313371d6b8b0ca923709cbf916305b2a6b05b3616a45ad8c8c04c77231604d942d443e10c4637670582e3f4883f169988cc61638477721f486d6266f163a2444c4a83ad6463734d766b6308ad93c0308cc6820188863412d1d9387928a6431b82c67059382e7b2989e3e0b339e8160187807224890c3e09c0c3cf444910e82e860783a2e1043c9e247b0f82c410f2cc6a430e82c5c2087939e8861f04fd2749e9ac5cdc20c88821e10c3ed66ec6261ec3c0648922d7160cc2c5c109464c1e4e5a1acdc7a06f122665910d66e3d172241ba983e453c7b0dc4598d9e445a0b5310441278187939d8281f898ec5c17051220eb589b187e910b6fa19b1c5b7d6b4889c7a562785ac62fe445a76a60ecb45b28c5c9e7a026656b1e8ec5c4a83e4769e7e3e061ac7a3a0e83ad62183e9e0f93f037433f074f44e0e8546b37631304e4f530fc7c0b8dd8c74ed9c1f08863051b89876231ea441d8f40c1f05279fdf8231f8f9683b1e4b58c099b8d6461b9f80a7a2e3a162541d6b231e823410f40c9c0314f168237630dc13633b016f20f56c4e06221c8a341272d0f19))
(br 122
(k 7 11 0x112b19dd412b0878560f2a476ea07c881e721d4630f91250f46b112ea7b523b054903c750781ed64a058ec140f02856d60787e117f066d663757903cfe1d6a4760a927a248766bbf08b01a1ba8221f13221843c2e72463a87a0ab586ece0b2983fb5818f805433382c931fc66248ab58f40dd4fc0f1100b7f050f87e05416ca7aea1fcf47f910f3b19)
(br 97
(k 9 14 0x133d85181ad8af5b413f81fb1a92878b6ea3a8ce050ee2c4c339862c9474750981e911d40b48898eb581e2d05cf6099d42ad63a16dd416098781e0b858e9ecb81316879160ba2dac74513a9521e098b4d609944ee2e4494510b6261e09544209444c3e4425240f059620b2a52a6e3a05e54f41d14e7a1c87a3a6ece0a73d418b0fed02c20ad878b7220b6a3032087938ce33cb8329bcac58eb586b5b1224a87ad9e820b58f56c0f4927091e40b1ac3d6c49910762d6b058e8e40b1043c9dfc0985cf43903a17bf3d9710c161043c86b61d489222d4e93b581d6b05c227a13874ec15d4130885a3a22c4c5a7217639a90f2701e1c8744f37532607a441f78c5c5a3ad64a460e87c16ca8785410efdac7235c889d39017333d0b169263b094253bbf915317ed61d9ac8c723d1f0ec666b1246e0287a33359b8bb38670546e2f7e163a24c7a9225104722093dd84e13ddb583a0243ea6413d00c824e661e26088270f2d0444108de4165a168741d21a48d63d138a9db2805b2968ca760a2182c058a818d63301dbf411168286923e80cbf0b15651042d075ac0bdf9e998283d13866ed8b410f137519)
(k 8 14 0x5a1ee5c4a1fba41409414cc86d63a0759c430301a15650b016567516c16260a7a15806430580a3aea461f88cd6119263b3f1ea981f7a4d7ce7e0594cf45a560a8fa163a3200dd45b056b6061e0061e0280a09891da9c88510500a063594e0a823d8135b41090f3d4903296bac98f42d0a310898187856019043c2d7501e263f5b03ceaf316d624c5a9a3a806410f6b2519ca908c88a2161442cb40f3d1fcec1420b58ec4124c0f3d131fad82d1d8f54c7b07ab6821e9212461b8d6120fd9e441624416262d112bd5dc882c5a76a614d9c060ac882c0b2d750d606908184208dae8d04031109b46763c8a623412d0f1927))))
(br 95
(k 9 16 0x8e2a1b9642306e8e119d0111617bf2c8aa182c088ec0644170be4ad22d478f40126c88d22d09534653b230ec1da18b454140b8bf2fd1e762cdcd31189a3b271e858062313969265f56934bf4492489373b911353054175704c76499124429c89284825b31187623531e8a72205eb4331da99385a885a570d266571d9289a571d8575f2508918ae0588c7803a32180891ad824b40bb38255d1c570dc8f57673906e1b81a19e8f813810a8bf652fe2c653b04c2325694308e26691f11e6617c951eae129d8b9220bb5fb347488093a91251246e478f4cc130f93c942ad20a84a15510cc46288ec0419b48944d9415050464a11a14d62f998944cdc5d9c0a825bf371717e6e0aefb66331b92826251569244912505cdcec0dc95e42e5a163a1d884139688e232a13922271116af81d5f0af2a5f2d11c912d89c0c4404030f47c2c818885a4211c7c12076673a08ac81d89488e3d498113d0de440c1d1ea091e309048e1d6b0449a46209ead84a488487a3e094243e8e37d47223d030cc72911297e3b19afa0c58a60de8c0c1996a09389878918508e3d48df8cd244a218fa3a6e84627288663abe4a06682beb22195c4e0590cf70c5c0aa182c150338c43094750425156513416910500c5f12a0878988616452061e10ab2f2162204c3c030b815053e80d1c7a8614ca22e3d138582ed7c8d1d5c5d8ce3c24b58b2b3bb4717c9474ec4b934933b0869226154708c4e824e874274ef4c4b4ef2198ca3c9982a9a0b91c9d793bd3051e41d138b8592608c4e265f410f2d75)
(br 131
(k 9 17 0x6914894ea06ed2265621904f63f8c20304a8cb11aa08989a2f0d444943c54844112d2f01404496a4d40dd4569288b04f89a44c448037f2da94d2b5b0b6821ba18765727bd8260af12fad20496958862d75012a322d044c2730824824f3b0f47082437d06e2634be959d40b71626821e72086d20f6104a764589a08130864f372b69671d04a29449453428a69589a6b1285612260a5346b052d75a562f2d0fe2505148259328c4206122203d0311093a84d35849582d2f0bc449453e224c94410ada4762d8b148e882082be2f1288607a0b5c58988b6769169c8be1bc98bed2698698baf139d8575194c0c5b16dec24b51c8c1dbd8222d2f22c76820988211169188e56238943c410503116991304c0a35289db3962169181395354083b533e8238b1322c3e8c1e89844353b4126c7a3b5109051810957cec2b028a2050b0659b2b0294424b6cc050244427df8ac0a7623486238266d940a5a11c2f1d88e2e34bf1289b238b24c768e28447363d8763d9b0326e4c268c652862d0c4cdc0425148243a23288d67f1ac0452250f0a24a2389451092b690ce533a81189a0879462c0f291ec26ada987f09a087865255109a70a4fe1304c04754d04aa277322890c15a394c0c290b1445153092d49)
(k 9 15 0x3c7a01e524b8edd4f564290ac1311cb44a1ed6ae2cf6c15b49643a9d96634df95c7b58766b3d8790b692502d0b92bd9320a8bc7815173d970863b7d194fe16168794886098b4771604c4a2b690d4ed9c132cc4f6b3b184b43d1c7407f8940ff54e9ed660b9ac1587ca20f3b0241e5b668e0227a3e0b425443d138ae39139687ac84a471f4ca376b08e6ef63d02e2484705cc9b855ac7b7e26128f40f0d68e921291c7a6b37bf081028de2c945f1f4051bc585d9c1e8f6676458377b1708ec22388eb6824ec98c2f61e5a3a0215c5c371581201a4c3d5cb40f0125a128dc3d6c442c9131b4e01889125917025442084aa2ca0505105932b45b7b8b0b0a6b617d684968769d082560188ad8793805c95115b031f02e495796e2c3c96ecc0dd4029fd0c2d8b8ec0d3c0254c75430ac021eca752fe9e51a70295b00d68b8580112e826b0bc256c4c493b05206221e7a012ada2c2e2fb49bbe8698b0bb3a1886348f9d46908e971f17675700ab65a1290412ce91c3e359164a17aba08982862c0a6fa2c956d0417ad92e4712abc996879c82b2ba08dc2510cddf44725d84572da2d043c4f458652fdd86ea11303c16ff2e051f41e0b2919cb37d05620bf84c3ebc6707dda39d8aeb1058d6a1370ce8e563382c30a7809a19bc5af92b483b0508e8205742258b0ad1cddf44b91c4bc2b32b81409cb8028e6a25425a1073c6218e57dac4c026ece12a2c139714858b8b312856b6ca05045e3a3c985f8b0a68eb6824b92e471acbe4ab6c21e3c84b164b8144a29170b2d1d23))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch272 : ClosedState 0 238 (0x2000040004010000000000000000000000000, 0x126bbb9a400000000000000000000000000) :=
(br 131
(br 101
(br 134
(k 9 13 0xa02661088295aa805073901a72218a606aa8192809456b554c715492c20e2a9242cac842a9440c8b128384aa1944530580c8414340188c45b29be38064302cf41337052b01064720183a392f01c128b0243ad619af0511083bd80d161d524bdcc949304c0e04966caa2060060965510bdd5cc058c6100215371794c2cad124e2a61200a093f22cbc8c04a890405144349202064aa1a492153124fe249280a49016307270070918c921e924647109935315492498c86f16458735107093f09256068e4232a9384e571608c3908cd63ae60093b18260d5483a536549252f0920e108355402544ab5e020a935866bc4c090d551107113554035e120a8c8aa2884864354cc745817a9a4842aa4a1080e6b512b4555315090841315192b0307209865492b12496354413b88e4321c88c56510ac099459494bc09c993a4a982b4686525492f0ac4ac23a26c2b260be9c498b43284bb0cc6865514961759745)
(br 114
(k 9 14 0x254c9c0d2500c4a4a82b3d030919c4e8c8186e5313aaa06124e0dd9c2b008482ddc2b2980b2b1dcd402dacac026ece09dad0595b58551c54c04ad05958493a32068a08ae2298c93894156bc24670c4eb5e7b19d55dc04d799c095345006ea4e03322627819530254444a484c818c826ed549c1b9155424a28aa9ea64a1381904a289d4c299284eee2289c25540681806453511453270951013b0249e065d4310c8a2552984dd93832115d4a2922288a92aa2493d4c947d1b824e703194437f0161ef3b281ba88a0908aca06a22fe64250322524350184e12a2765088a061a80c453706a061302018686e456702477752713011426b010069e45190244a6b552ec44ca812260255b30ee6b01114655c025355404ca80c04a67a1e8fa27a9a28777d018262404ec82cdd24acfc550c4324e0a2064e1609126a6288b6e2144244aaa19034511)
(br 104
(k 8 13 0xec53090ec3b0f13aceaa82049543222032c646722481e76551c8434527888685889aa87651aab281e32aabb81d0ed55243f1db5a2892231029278924671d13b58988519111aced8c2f1d824b29daa8c611034ec3d3c941259420a4c48d5dc491aa28926b3b8d60b11235ada74513082ee45116090cd6d187749353f0868a4f112b07d412b10512aa02572462511025b91dc4a12a4b2aa82f530689e4127053b024162498e4c610ed9c67990eece45578d0320545b388a270900c57156659c9309ad13a09273ba30063b9585e7767652b40d3b14c1a679919cf62c67458a64cb3c6a2a1809ad14ece5e04a3d63ad154af1d18d4d9c1d2986835d7d695c58763977076a604865a344b3aa8892f11f5ad63b0f27411301)
(br 139
(k 9 14 0x8a319d4fe7111ad88aaa08c11a149a12aa194500a46194f0d0c403196fdd43104aa944b1029352a19e2c6209e10701477670a2aa71091303caa1328814ec752a94405042124f9507024ee451120aaa7113024997713c14ec3455318341d2d9148b04f0a49026701554092640ece920e80aaa1a262a812a2051ecaa1d490eea2052a869dc780902838e22604814ec1888a1302098bc8ace923881c38925144c224174c650621f037eb301ffdf8644c0b7a761aa6015ec95231355431079780a1887a7803094511010925577155142a804bc0ca9a28490c9565ddc1a9c42454b5851518184a28055577af1311477550c4ee091dc22b884898089ea67e0d4a21204814340d24c78510300d4d14124063ca69e0e74af4009880110988797805010ca780d0345112b)
(k 9 16 0x4b8a63f2b032a64486513a355270eefa10ca60a02218a63bc488c1da9b1b2829d39dd0c29d3c48289b392e270ef125605e77892b08c2331ee8a65e4e2618c05893f8044a4e761e3384eb19288b02b380a986701094fec6721793cac0761ec62622c0b1263013f938380153002a60a0ee860a2618844a9829dcec1180b124e775503124892700ffe9c760b12125fc1dc482c5808bf088290800c789ca623d0c44153c1c14c8402a98097842231520b124e1549c13397701c1d829de2407234f0f0d0a21d4501c3ac6075165c770fc0ebb0ee380843772a5148911914fc4f2283958c6450fa0f89115444c0c90a4ac64507390e401d0c1404158040ddc074f1443a4b8a2061e0c83a286ab88a2715863113f835630d48c94231c5dc8a56b61448c07d1a2dd823a3289dc2983c1303a34555051071ec4f1c5601ca3762b3d88822460d4a20e4e9126a27420a19303c489b8846aa03cab461a88c530041c1f128204c5602552100e3b011529aaaa24e1540ddc2a81c990f810ac1e098093aaa42027423b0104d32dda040d554514340704251077b01cac13176a20ea601e7b1fad95bb8260704ca2a6288ce2602c61fa5c01cba880410944fcac4bb0878a201144ac1c3b24c1c0721013551dc0d1825009d81d454d14513189d5527425511a9da9862539ba26299da08786301ea71314c062504318987389318090273455107274909)))))
(br 103
(br 93
(br 104
(k 8 13 0x2740c9216a397ab90917a260a00cb413052f0240589854bca961013024090585945c829ac13bd0ec7e5c96a48093800b38260401098262719026024a84e3c15040ea3814162f06b0c8fd25f440ce8b43226058b43690cf1a338a80271410cac233c68ce6115027ad578cf7d3f0122585079c0304d9c5e016bd023b10c82d20209897af3b10d02d2129129296c33a308fa0b33986346100a087e5ea58ac1bb87e1843b268e0be549346178746117a8c3b6e12c74c22f9d05f2a45a396a188e16a485a47130b42d2f1265a3b2a2a0987b43690ca7611e744ebc8118486ca19477814920494273b4e02f6b2595184430da38f632179ac944cb6351405194652502d384a050940b16773f12449456904b72248020624a2b281b03053b4f)
(br 139
(k 8 15 0x45a90340b2293c6d941e0a848150a45e4f4d1dc5202a932db85e279886427b2bbd385e4f10804013b914343cbd51a0c5b45c784ca8ee0b038ee29a90043c30bb8a42461048424f0703c123d838ffd14193b8535202cfc193bd3b2807290f8949022623aa28021dcba78e20858514244780f8e154f191849e3093e5c75279f81b613aa5bb8197a63a3c229a598b68223e2d0da4c73a89a02522a41bb2084820f8fb33a87630e25241a023f11e530305968363886d341e225e4b8f61ddf966bd5f8480806806b69cd30d9a60a8d84d7b09d5dc1ec6c0c0320878530112a9a21c71c5841cb90fcc73a83c4a483f03154f05)
(k 9 13 0xc212109a4525a178849e2a10854051280a25212d02441a6a74543a92a593812085d412414b77014053f4f0303a421480e5e7719d3d241340c3a42691845e134840c82ee478248dc7979d45b1d294b0149d030093a4b7700a069e2a0bca9290ea018f0507116212f032d430c24e00d85dc23878e20a0221a0c4e7714c536701a0a770fa703cfc4f0c8010020fb4f8f05004a41d240421ec2178474d7543184ea0641771024abaa681e92529602984054322c3229004d303404843ac7a1828380a138040b1a00414842c18423a6710531d160841a020a5e065a0ee96ce1dedc2c3f1783aa5a1bbbe816b5978929d1d4649c9e062b120523ace46978b60f3ea384d2a44c1a21771d4940c212689a0d10928ea108e94b9849a3204692151b0848253aca8492f08d5b4349a3908424914c4906894be569c490c2754d251491ea461090bc259b3444712cd8981a1d89d199a1288e25cd8d21032d05e6710a58442524d1c425a2390c168be2c2ea41791d2c7efa1f8b4248d2781a0089825754b9d07e1125ca95a0913a306419096a59b1a12978a609012d031545)))
(br 85
(k 9 14 0x4f02a29451242a9e9a06e328a228681945032069e2a125f42d4529c30245a089674161370bc0640b12822d610d0122dd3229480a01b08121240c66040dd940a06454f15270f4090c8a812198500ac24e01a6205032f11012309b8849c0489c0c8630a146142b29bbb8492f0e9482a2d0b40c370a91c5f61de143b321785e4e81494514c2759d94b932b0914dc9906d4c5c9bb3914553c943b8a21332049dc0c1311226ce0a08a4a0622848140902d99684e29238411305013023ba2d0447328ee063b8bc150d3481510d0a28a0b47a5e4f050241ec48294809a06f494671045a5e4f050248905295317c5314c488a1204814b49d2411c2d142711d159432a7a3c4a061e9462d28a28497233a18ce7a0a2a03514599259d3c19635249c04ef449b927090cf1a2099e640997ecd1c135c9337a4ea493bb8495eb280fec9f86063c49c674f9909d26e4942704ef42712dc829b8089205b72062197a0619ee4dc0494231b8248100c208b6e4dc04949c61168741084cb424bd254510c0193806ce0780d857c096e404dc431e84e8a2e4040e8c2f0c201035f1e8c201378325c8a104138d376712ec21e1051ace009385e619703002160a82a6ece1b83d843ff12ee46924210cd7d895f010b149a95e8e87a4381294b)
(br 81
(k 9 15 0x4509116643411c044c360e44e8a4f2f4bd1301993701ff6e4a2bdc3011c8a8218a223390d45148061497a8a23092e4dc04b4b1162c28a5888a36420e8864511ba9480780d7c6f721166d2b7a23a548c052c00d3cbe2a370b46e16cee380199114545a737e3b93c1dc8ac20146d3cde9c451b8377785115d4451d0cf8e4500c8a2a9f3230806ea0c286364208dd40f08df474a52e5c228462922ba9681228884b4ea1a098b5d24c90ddc67097432fcc81a78030cba87e9e0145150876210c06ee03d1c068ac22f8be2fa55144603a341812032d010faa943229a2a90310c8a2309c8a074611c188a5aea969a028865f49014261b0824e7e6e21914062a1489a211486e022293ce80e0b1b8020d1181a6e8b2a008295311ba8284d22804730683ce82126806754c0c07058215303172ed013701c025145492d05a9a431b9144617a4d17fa288a6e268a48e545f2f51458ae57a026e920543701109468ae62a4a9b106a68364226886044510842954d8e3529aea25514be37019d1844542805ccb40d2cbc4c9b92c168546e2fb08c2d030082d03214b2f00c030080642962d004dc9c091682f430eb2a4696521b8013a81a372f951441a065a3aa34062a00e14020abacc80b48c2d0b952f214ea01034b4511)
(k 8 13 0x99a57e2f0dc7a61dfe3845153910c720d1f48639014b8721ecb97a581a0ea1abe451508a2a7244a04ce20826bc09024fc0969490737eb13a809c33f098684509098fa05049f8a808863d055144319c7e2f451845e7b4610ea40f410eb9a0f010c35230879d436240583c2abe048ce5e25c2584f48be601f12078260c045e21baf09522f04ca904c0b0946226a675d4832046ec48133904674089c24042f30912ea1a0696228b412750f50275290242d048312f3d030065a410a243013d0510c272280a5243013acc86839989e82c0c8140c9c03048121e818ca28a81180cbc4e62228492a04c085aea16907329501294b114d))))
(br 93
(br 102
(k 8 12 0x1d80e0f491f40ec63181c1e3181c07437d1060e231a0583639451882145408894d0dd48383644aa525f4bc450949523388ec21916a524c6fa0f1d1240f2308a4a33552c6454d11ca8834d0748c85d402526041f412495bd34119c4a98e7d498907432ec954d0d84307493d0120b6fa1195074102f9507431a669a4dc909181063c1cce09d3024310710d9f1c410131e1dfc55e0442fa03117ea68877ab63910c6c458c668132a42234bc7d07434535)
(br 137
(k 8 14 0x1e150d4c2821f4542c30b881e9212068d4760d85e47714d0828e1f614648404c8ee3362f09c8e193b890302390db8189a104d4eb12e22497847c48c91ced0c3380e6d262f1d8ae2b82457153517be86a429087823ab854d5d5143b5e8ce428ed851c72190d4470cc285e9223864edf481225043cdc01c290b7a0492a069a0be5406711b1846467054245e02f9970925c0d84c40d91e926a1e108d432ea7a1081e6a1306a26121066c5efa2689abd1310412189e9ab081f6dc820935bd26897c4252f4d47d3a98534851f48a6a61932cced1c0d52a698f7d11e47b089e243d248940a14752b81e829a723380c1217be91421c7b488271b0812d245350bc0f3d2b4240f1aa08099b25131b63)
(k 9 14 0x1ea14e2b61ea2446923902d035b1c803431cb8928b6390e9246e9245a1d4325210ea3249095c4090cc488cbb23812151902433120491909380e23184ce7a1852437674701c308d4848c6e1a9e8485707284925e076848c1b1c8c22f7d31c0b5b178e9b9287a2188df43d0908c3a4088c92fa42899b89c65a4231d9a43acaa0484576c9a5024300702426a134842d9acd845b3ca8c7748909a54b6f3184ea138b08c8966a690c98060df1d9c219a82be3b390c7423757d003349a89a433a2d610ffa38260982682211f6063c23d1a04038c5240307a39080309862224ff03cfa07cf5b139a8b60718904449a908470d8d45b319b130213534be8c60584241186cbc339f4bc7d1d3ac58c21d20534811b130ae0e03074730a3c56c3a039c91c7f66a210822140c98ce4e8745a165e5484c425095e041da4958c43108469acd8357d4306aa18521b310c0d4c63a87360e93618e6cb634350d4b4864e543e8744c4201a4cd454433e83c430aabc932d8d0d4063700cb41ec23382b2630ad82193631d0d5d43fe2f684e21b1f403a300d9e0ff908067d15350630706b261e42c2124a803571b8b44c0f09a568c11d8e143a750b412261d8ea8d47268031b1d85a8d4763359b0fcce06eb435070e97a190a752684c56ca91c066a09b48a96620df40e1dcd26909281505636545e8d8985a89128ce1cc1e6908891303c858410a38860abe8dd9c7415751945)))
(br 97
(br 108
(k 7 15 0x1dc525095d1c9200657ad470ea850a1dc8f0a2649710b30a6857c275a2851c523a239de14041d15d241301bd0a44a1d1672abd0124d1c129dc048e062f4050a1d2f09452222388a4a5799ddc0ea4af4a55cd4390a43516bc49440908a4e6bc096dc40884964d1eb473188be934711c72ef0a9a1da42622a4be864a0864c2d1cd0c73215f4703cbd352923)
(k 9 14 0x1eb0d7953022709c2cce51a0442412c4111b1a80902c2120c21241a30725e04b0829093f80c19da2916c445e361290486211487657670222d847666c950d90849a9181b00d685e611a98962308b4729a408d81b9b54a04d49400d68c2012106a8baf3386a4e821206d069a33d68bc348d8c306621c8726a088d928692686c5a35212b5061aa0d6d0426140da09fc4a0bc6d063531003062d1a84e56ada08484a90808ad952250c426a52460e30904099bb380391b98fa37672f1fc16673122c730b077268a1f46e1088edf1c7606e352324e171d5d9d1c3b2b963421b18e8e6686d6659d0978ce455785039dd2f08a8eae464a0d97a6a523a588ee13a390a064598af808a12c2376209d8400d789c244c229284a7711d140c6215cc4312b846b67720c8e8b26126a052376204e8e06315f094d6366c3524d1c114264d8435030d4024730c4e09612840926919883701098fa4535039ba3214004c23635310fe80318e88461b42e18a6dc1aa6830cd8c2275a231b06c93344c4d5070a12422b49a121093494478fee70a1cc1bafa11d808762c85004614d1d8faaf5eee1184add22d7c1b23c26020f5a04ac2be1a83a68ad013b27410f))
(br 85
(k 7 12 0x9432064e0851c02588cbb84e29230040d57c04940b6e49481008c84a19412ec02192127004124290c6514249a9483841610dc4a00e8c6e32022bc4e2080c6ec28e1908f5e27017720c012c46a8d479b0d48514010f4426a521e08637012519c023c4cd1a80af88df41e521284701190d400be8866b760f29451d)
(br 81
(k 9 18 0xbc022134802695f0044269430364d849fc6a021ab480235292305e01210a41ab9c085e01348a50442be2b404732f43002695f067ad0117a180221219fc71b389eb5144c418b4321b0120442436910c088c86c851614398b4042d451485a1a8090a16d0b480235294110a363516a191838070dc5c9ba49780814216e71a410abe82a2140c284c673ea1882432308e163384121b3d690243978b08615671c63467492f37690e617a095df486232919c85238676900d0d68015188d7d210dd1a2aceae38a147333d0a3413492f451d0474211a684622308d4105857c844db99046e509180938570093442be42984026eee2903a6a003061d5fe120c010909d840103184a98d479b0745708c290a2878470c8185e86118bead78b88be2d470ca681d16c59162a2302a06056b45e1d16c5a1808be1ddf4061d43210fa35670388c07168d42308f3a570e8d57c0efa8652088466108f1f0c470c8478e5897c353f86a2b2a02238a1010c85a8f5a234d10b989b7326cb4ada310938be2fde86b2aa9294575)
(k 8 14 0x10812d2a90041a084665c011c8726aae1e0e42a3d010067a390ccb802392f0864501072e20199c062467228e4d55dd43d1845e0256c73064608da4212284885451910646520e188324e018733f094508ca43c272288a320e2735a23297521552b121812613d0247f30ab5042b8bfc97ad030d4ae09c040193b0a0af8992484a2831209a892027a1898412410f43d0954c0834032f8f65e143c191c95a862198514ad0c8180117f80239ad7108b6e3390221312246a86be21821916bcce0d01a30e4d55c01158575774d)))))))
(br 128
(k 8 14 0x1644f159b89e7a228dd84273b80a754f4109e27830c8410c5cc13929b875313d4f22ac8ea0d1651409d3c94612b377711427c1a68c21e9491e1e8fa7915644507c9e30959bbbd4cc8084f4c4bc8a220951452108a4191261c3a8a1a1887419c393a081880b98824e29042510ebca2ac810868061c970ac6514527a0e20d3430cc8823747590b27a046149a46522c8c23a8a2c83e0043f06829a03ebeb22b1043e9a6e45774b14451010f484796dbb8770d1dcbc0d15a380211d64ad3ba6afcd8560d035e48f00a390a2841c69384237772340950f1a1aa2035e4f6a72145610328a2921c525e3c9ec4914814bc8412a2a8838420f40401498b06e3d0105094329d439388b41a68870d128ac8b013777412d)
(br 132
(k 9 14 0x370948e960019d4b1b929189d095443425151b8c809825a9079d4913a922a24819139d378708f0708bc92c670dc2a2e088322ef32a21e75246b1c4964a298a74e53322356eca7d1b86e7da933c5c7d6925a3ac83aca8024256254bc56c985d1d650e159a44611eb5650f52148c2012512aa9252325411ca952c201250f28652b24a8c8210d04e924a2cc84661e9c12a4a47590c8898d09c38b81291eb534b21943a19b9682f1701c322a2d0cc5eb14b12c5a549ace7490be540138864471a2e6e3386b25caa66b4255ce8d371731c1e5c71038b4254b2f59166192d258d6711ac94dcacb11281a3215046923284e34dc0aa48384a1905c266e5b0e3a138654f0adac4e8e26b88f60949a871713443cec6d38693a34aa5c565e42f1288e2f5904ab238d9959522f805520d8918402711d4fa8eb29a9609a257b258b8a8008992e349e099331a4f610654d0948e56879d0ac743c80aca18f626895c43895a1e242f4b8e256871d1c44d4aa5ac8b9b85e930ac5c219842f6f52179e4423cb090c06f38563d92dc21b1a54898bd38861ac3412c687654871317372d77)
(k 9 15 0x13c3a92821500a9e7b0e0f43d4305590643a13455dc1e8cc141e9889e8752b33207b4e1e82c38983a5910ddd2c77104874e1589c5277a906429590861f018710c1f234d052d0ca11909890c26a588220a5ac82b990a8b24d15a5a1bb84b5917e0c2c90d060f8ac745c048310c3a2383e9202b20d707020c8030600ac801831743002862f1ad062e3a56d20983e9620c7c040112e2f5f07c029a96b212d84433099417178fc0874258f809282e13870816147059816b25929c4130bc384ea3b59ece20256ee6efa2c90c4e0c8566e09d9413929baca781a590021a71430944e71377706e3d8306e9eb277014832c8822777370117086ee0e886ee820c44305873d20c172721874b100534252b1242f0eee6e26104869a124821f01371dc3a00433067a0c849017712474dcac8b1252a62218dddc4f0dddd1c4320801493720cf4ac432787c0a52b2d204217731eac8834d02e02b26e0b2022e86009a4fa11a2e4a69371d1341f0d3ce82fa5396e417d134fa3e86132475f4aac826560bc41615f07c0534dddd2d9c190061c348a6a40ab20a86434d4acaf896594a92417094b2874105230179959438d229a921c8723053d134853a8054e2682ac88f00ac80a53160282b8f190322902c78cd99015907a0b0e2e86095350e1788c2497ac8421e80c3c586421092b352520c8149192a68752711e23ad2f59134422b5349e1c14b4433e88623052544b11a4814bc3110e2188d649716fa1182808409982e8656d20ac235905291d07))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x2000040004010000000000000000000000000, 0x124b1118400000000000000000000000000) :=
(br 119
(br 140
branch25
branch40)
(br 117
(br 115
branch69
(br 123
branch79
branch88))
(br 121
branch113
(br 115
(br 109
branch134
(br 129
branch144
(br 101
branch149
branch154)))
(br 123
(br 109
branch185
branch192)
(br 109
branch222
(br 129
branch255
branch272)))))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false), (64, false), (98, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := OMA.Board238.result
